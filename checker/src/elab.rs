//! Elaboration of `.ktt` files into kernel terms, and the driver that runs
//! each item through the kernel and records measurements.
//!
//! The only conveniences above the kernel's own syntax are:
//! * `name(args)` for a coherence head: only the locally maximal arguments are
//!   written; the others are read off their types (spec Q1.2, option B);
//! * `let` abbreviations with implicit `{…}` parameters solved by first-order
//!   matching. A `let` adds no definitional equality: a use is replaced by
//!   the body under the substitution, and the result is checked as a kernel
//!   term. Sharing comes from hash-consing, so the replacement costs one node
//!   per new subterm.

use crate::check::{Checker};
use crate::parse::*;
#[path = "glue.rs"]
mod glue;
use crate::stats;
use std::rc::Rc;
use crate::syntax::*;
use crate::fxmap::{HashMap, New};
use std::time::Instant;

mod draw;
mod rw;

#[derive(Clone)]
pub enum Def {
    Head { head: HeadId, explicit: Vec<u32> },
    /// `names`: where the entry names of a body that is a signature come from
    Let { params: Vec<VarId>, explicit: Vec<bool>, body: TmId, names: Option<EntryNames> },
}

/// The names that an expression for a signature gives to its entries. Signatures
/// that differ in these names only are one term, so the names belong to the
/// expression.
#[derive(Clone, Debug, PartialEq)]
pub enum EntryNames {
    List(Vec<String>),
    /// those of the argument for this parameter of the `let`
    Of(VarId),
}


/// What is in scope after a file that was read with nothing in scope
#[derive(Clone)]
struct Names {
    defs: HashMap<String, Def>,
    def_file: HashMap<String, String>,
    let_src: HashMap<String, (Vec<Binder>, Option<Type>, Expr)>,
    notation: HashMap<String, String>,
    fams: HashMap<String, Vs>,
    star_cells: HashMap<String, (Val, Val, Vec<(TmId, TmId)>)>,
    prefixes: HashMap<String, String>,
    imported: Vec<String>,
    head_order: Vec<String>,
}

pub struct Elab {
    pub ck: Checker,
    item_note: Option<String>,
    /// names of `lim`-target cell entries that stand for other entries and
    /// name no term here: the message to give at a use
    notation: HashMap<String, String>,
    /// variance and side of the families named here, and the ends of the
    /// cells between families
    fams: HashMap<String, Vs>,
    star_cells: HashMap<String, (Val, Val, Vec<(TmId, TmId)>)>,
    /// item 2: give objects with a `Grpd(C, 1)` binder their datum entries (check
    /// contexts only, for now)
    datum_here: bool,
    pub defs: HashMap<String, Def>,
    scopes: Vec<HashMap<String, TmId>>,
    pub results: Vec<stats::ItemResult>,
    /// accepted checks: (label, context variables, type, term), for export
    pub checks: Vec<(String, Vec<VarId>, TyId, TmId)>,
    /// the grpd₁ data of the items that have them, for the export (S176)
    pub item_datum: HashMap<String, HashMap<VarId, (u32, TmId, TmId)>>,
    datum_snap: HashMap<VarId, (u32, TmId, TmId)>,
    /// the entries of `checks` that are lets (S174)
    pub let_labels: crate::fxmap::HashSet<String>,
    pending_check: Option<(Vec<VarId>, TyId, TmId)>,
    /// a `check` or `fail` whose type and body elaborated but which the
    /// kernel rejected: (context, expected type, elaborated body)
    pending_reject: Option<(Vec<VarId>, TyId, TmId)>,
    /// the variables of the `check` or `fail` at hand
    item_vars: Vec<VarId>,
    /// the rejected `fail` items (negative controls), for the export's
    /// `checks Γ t A ≡ false` claims (ledger S77(g)): (label, Γ, A, t)
    pub rejected: Vec<(String, Vec<VarId>, TyId, TmId)>,
    /// the coherence of the `coh` item at hand, and those of the rejected
    /// `fail coh` items, for the export
    pending_head: Option<HeadId>,
    pub rejected_heads: Vec<(String, HeadId)>,
    pub imported: Vec<String>,
    /// the names that `import "core"` gives
    core_defs: Vec<(String, &'static str, Def)>,
    /// `import "file" as p`: the prefixes in use here, and the names of the
    /// files that have been read
    prefixes: HashMap<String, String>,
    alone: HashMap<String, Rc<Names>>,
    /// the files that are being read, the innermost last
    reading: Vec<String>,
    /// reading core.ktt
    in_core: bool,
    /// reading core.ktt or trunc1.ktt
    in_own: bool,
    /// reading the checker's own files (the prelude, core.ktt): their
    /// coherences give the canonical names (`Store::gen_names`)
    own_src: bool,
    /// the file in which each name of `defs` was defined
    def_file: HashMap<String, String>,
    pub file: String,
    /// The variable of a closed telescope is canonical in its prefix: two
    /// definitions with the same parameter telescope share their variables,
    /// so a definition applied to its own parameters (the common case in
    /// chains of lemmas) instantiates to nodes that already exist.
    sizes: stats::SizeMemo,
    matched: Matched,
    canon: HashMap<(Vec<VarId>, TyId, String), VarId>,
    /// automatic coherence insertion (T₁) is on in this file
    /// (pragma `-- kcheck: insert`); an untrusted producer, see insert.rs
    pub insert: bool,
    /// the entry names of the signature literal read last
    last_sig_names: Vec<String>,
    /// the definitions of families.ktt, for `glue`
    fam_lib: HashMap<String, (Vec<VarId>, TmId)>,
    /// lets as they were written: context, declared type, body
    let_src: HashMap<String, (Vec<Binder>, Option<Type>, Expr)>,
    /// for the lift that an entry with a `lim` target stands for: the entry
    /// names of that target
    lift_names: HashMap<TmId, Vec<String>>,
    /// named heads in order of declaration (the library a hole searches)
    head_order: Vec<String>,
    /// --hole-sweep: (item, replaced head, verdict)
    pub sweep: bool,
    pub sweep_out: Vec<(String, String, String)>,
    /// open sections (Q3.3 D): name and assumptions
    sections: Vec<(String, Vec<Binder>)>,
    /// --goals: a goal display for every hole and a calc trace for every rw
    pub goals: bool,
    /// --rw-sweep: (item, content cells, verdicts)
    pub rw_sweep: bool,
    /// --rw-sweep's results
    pub rw_sweep_out: Vec<(String, usize, Vec<String>)>,
    /// open opaque blocks: name, line, and the lets defined in the block (in order)
    opaques: Vec<(String, usize, Vec<(String, Item)>)>,
    /// --unfold-opaque: after the run, unfold every opaque head and re-check
    pub unfold_opaque: bool,
    pub unfold_out: Vec<String>,
    /// --opaque-all: every typed `let` outside an explicit opaque block is made opaque as
    /// soon as it is checked (an experiment: which proofs use unfoldings)
    pub opaque_all: bool,
    /// --draw: print the 2-cells of each item as string diagrams
    pub draw: bool,
}

type R<T> = Result<T, String>;

/// Does elaborating `e` need its expected type (a hole or a match in it)?
pub fn needs_want(e: &Expr) -> bool {
    match e {
        Expr::Hole(_) | Expr::Match(..) | Expr::Draw(..) | Expr::Drag(_) => true,
        Expr::App(n, g, _) if n == "rw" || (n == "rewrite" && g.len() == 1 && g[0].len() == 1) => true,
        Expr::App(_, g, _) => g.iter().flatten().any(needs_want),
        _ => false,
    }
}

/// The expression with its node number `i` (preorder, as `coh_sites`
/// counts) replaced by a hole.
fn replace_nth(e: &Expr, i: usize, k: &mut usize) -> Expr {
    let me = *k;
    *k += 1;
    if me == i {
        // keep the numbering of the skipped subtree consistent
        let mut skip = 0;
        count_nodes(e, &mut skip);
        *k += skip - 1;
        let line = match e { Expr::App(_, _, l) => *l, _ => 0 };
        return Expr::Hole(line);
    }
    match e {
        Expr::App(n, g, l) => Expr::App(n.clone(), g.iter().map(|xs| xs.iter().map(|x| replace_nth(x, i, k)).collect()).collect(), *l),
        Expr::Sub(n, xs, l) => Expr::Sub(n.clone(), xs.iter().map(|x| replace_nth(x, i, k)).collect(), *l),
        Expr::Lim(c, xs) => Expr::Lim(c.clone(), xs.iter().map(|x| replace_nth(x, i, k)).collect()),
        Expr::Match(b, cl, l) => {
            let b2 = replace_nth(b, i, k);
            Expr::Match(Box::new(b2), cl.iter().map(|(n, x)| (n.clone(), replace_nth(x, i, k))).collect(), *l)
        }
        _ => e.clone(),
    }
}
fn count_nodes(e: &Expr, k: &mut usize) {
    *k += 1;
    match e {
        Expr::App(_, g, _) => g.iter().flatten().for_each(|x| count_nodes(x, k)),
        Expr::Sub(_, xs, _) | Expr::Lim(_, xs) => xs.iter().for_each(|x| count_nodes(x, k)),
        Expr::Match(b, cl, _) => {
            count_nodes(b, k);
            cl.iter().for_each(|(_, x)| count_nodes(x, k));
        }
        _ => {}
    }
}

/// The levels a head type mentions.
fn lvls_ty(st: &Store, t: TyId, out: &mut Vec<u32>) {
    if let Ty::Arr(b, s, u) | Ty::Eqv(b, s, u) | Ty::Gap(_, b, s, u) = st.tyd(t).clone() {
        lvls_tm(st, s, out);
        lvls_tm(st, u, out);
        lvls_ty(st, b, out);
    }
}
fn lvls_tm(st: &Store, t: TmId, out: &mut Vec<u32>) {
    match st.tmd(t) {
        Tm::Lvl(i) => out.push(*i),
        Tm::Coh(_, s) | Tm::MM(_, s) => {
            for x in s.clone() {
                lvls_tm(st, x, out);
            }
        }
        _ => {}
    }
}

/// rows of chapter 8 §8.3 by name: l, r, pairN, unitN (N the slot, from 0)
fn parse_row(r: &str) -> Option<Row> {
    match r {
        "l" => Some(Row::L),
        "r" => Some(Row::R),
        _ => {
            if let Some(i) = r.strip_prefix("pair") {
                i.parse().ok().map(Row::Pair)
            } else if let Some(i) = r.strip_prefix("unit") {
                i.parse().ok().map(Row::Unit)
            } else {
                None
            }
        }
    }
}

/// What `match_ty` has found, kept while the values of the variables it rests
/// on stay the same. The types of a definition's parameters share most of their
/// parts, and without this each one goes through them again. It is only used to
/// find the implicit arguments; the kernel checks what comes out.
#[derive(Default)]
struct Matched {
    /// the variables of the terms below, each with its value in the solution
    vars: HashMap<VarId, Option<TmId>>,
    /// pairs (p, a) that match
    pairs: crate::fxmap::HashSet<(TmId, TmId)>,
    /// terms with the solution substituted
    subst: HashMap<(TmId, u32), TmId>,
}

impl Matched {
    fn note(&mut self, st: &mut Store, p: TmId, sol: &HashMap<VarId, TmId>) {
        for v in st.facts(p).0.iter() {
            self.vars.entry(*v).or_insert_with(|| sol.get(v).copied());
        }
    }
}

impl Elab {
    /// K-I23: mcomp(x; y) with both arguments unary (maps, or one a
    /// 2-cell between unary maps) as the canonical composite; None when
    /// the arguments are not of that form (left to the multimap rule).
    fn unary_mcomp(&mut self, x: TmId, y: TmId) -> Result<Option<TmId>, String> {
        let t = self.ck.mcomp_canon(vec![x, y])?;
        Ok(if matches!(self.ck.st.tmd(t), Tm::MM(Mm::Comp, _)) { None } else { Some(t) })
    }

    pub fn new() -> Elab {
        Elab {
            ck: Checker::new(),
            item_note: None,
            notation: HashMap::new(),
            fams: HashMap::new(),
            star_cells: HashMap::new(),
            datum_here: false,
            defs: HashMap::new(),
            scopes: vec![],
            results: vec![],
            imported: vec![],
            core_defs: vec![],
            prefixes: HashMap::new(),
            alone: HashMap::new(),
            reading: vec![],
            in_core: false,
            in_own: false,
            own_src: false,
            def_file: HashMap::new(),
            file: String::new(),
            canon: HashMap::new(),
            let_labels: Default::default(),
            checks: vec![],
            item_datum: HashMap::new(),
            datum_snap: HashMap::new(),
            pending_check: None,
            pending_reject: None,
            item_vars: vec![],
            rejected: vec![],
            pending_head: None,
            rejected_heads: vec![],
            sizes: Default::default(),
            matched: Default::default(),
            insert: false,
            last_sig_names: vec![],
            fam_lib: HashMap::new(),
            let_src: HashMap::new(),
            lift_names: HashMap::new(),
            sweep: false,
            head_order: vec![],
            sweep_out: vec![],
            sections: vec![],
            goals: false,
            rw_sweep: false,
            rw_sweep_out: vec![],
            opaques: vec![],
            unfold_opaque: false,
            unfold_out: vec![],
            opaque_all: false,
            draw: false,
        }
    }

    fn lookup(&self, n: &str) -> Option<TmId> {
        for s in self.scopes.iter().rev() {
            if let Some(&t) = s.get(n) {
                return Some(t);
            }
        }
        None
    }

    /// a name that is bound to nothing still may not shadow (Q1.1)
    fn no_shadow(&self, n: &str) -> R<()> {
        if self.lookup(n).is_some() || self.notation.contains_key(n) {
            return Err(format!("name '{}' is already in scope (no shadowing, Q1.1)", n));
        }
        Ok(())
    }

    fn bind(&mut self, n: &str, t: TmId) -> R<()> {
        if self.lookup(n).is_some() {
            return Err(format!("name '{}' is already in scope (no shadowing, Q1.1)", n));
        }
        self.scopes.last_mut().unwrap().insert(n.to_string(), t);
        Ok(())
    }

    // ---------------------------------------------------------------
    // Contexts.

    /// Elaborate an open context: fresh variables, bound in a new scope
    /// (the caller pops it). Returns (vars, implicit flags).
    fn open_ctx(&mut self, ctx: &[Binder]) -> R<(Vec<VarId>, Vec<bool>)> {
        self.scopes.push(HashMap::new());
        let r = self.open_ctx_in(ctx);
        if r.is_err() {
            // the caller pops the scope only on success
            self.scopes.pop();
        }
        r
    }

    /// The data a context gives each of its variables, as a key part: a
    /// variable with `Inv(x)` entries and the same variable without them are
    /// different variables (canonical variables are shared between items, and
    /// what is registered for one must not hold for the other)
    fn data_tags(ctx: &[Binder]) -> HashMap<String, String> {
        let mut m: HashMap<String, String> = HashMap::new();
        for b in ctx {
            if let Type::Datum(d, i, base) = &b.ty {
                if *i != 0 {
                    continue;
                }
                let (x, k) = match d {
                    Datum::Trunc(x, l) => (x, format!("trunc {}", l)),
                    Datum::Grpd(x, k) => (x, format!("grpd {}", k)),
                    Datum::Inv(x) => (x, "inv".to_string()),
                    Datum::Ps(x) => (x, "ps".to_string()),
                    Datum::Mix(x) => (x, "mix".to_string()),
                };
                if let Expr::Id(n, _) = x {
                    m.entry(n.clone()).or_default().push_str(&format!("\u{0}{} {}", base, k));
                }
            }
        }
        m
    }

    fn open_ctx_in(&mut self, ctx: &[Binder]) -> R<(Vec<VarId>, Vec<bool>)> {
        let tags = Self::data_tags(ctx);
        let mut vs = vec![];
        let mut imp = vec![];
        for b in ctx {
            for n in &b.names {
                let ty = self.ty(&b.ty)?;
                self.ck.check_ty(ty)?;
                // canonical, as in closed_ctx: the open type already names
                // the earlier canonical variables
                // a datum part is keyed by its datum too: the filler entry of
                // `Trunc(C, -1)` and of `Trunc(C, -2)` have one type, but
                // they are different entries
                let tag = match &b.ty {
                    Type::Datum(d, i, _) => {
                        let (x, k) = match d {
                            Datum::Trunc(x, l) => (x, format!("trunc {}", l)),
                            Datum::Grpd(x, k) => (x, format!("grpd {}", k)),
                            Datum::Inv(x) => (x, "inv".to_string()),
                    Datum::Ps(x) => (x, "ps".to_string()),
                    Datum::Mix(x) => (x, "mix".to_string()),
                        };
                        let x = self.expr(x)?;
                        format!("{}\u{0}{} {} {:?}", n, k, i, x)
                    }
                    _ => format!("{}{}", n, tags.get(n).map(|s| s.as_str()).unwrap_or("")),
                };
                let key = (vs.clone(), ty, tag);
                let v = match self.canon.get(&key) {
                    Some(&v) => v,
                    None => {
                        let v = self.ck.st.fresh_var(n, ty);
                        self.canon.insert(key, v);
                        v
                    }
                };
                let t = self.ck.st.var(v);
                self.bind(n, t)?;
                vs.push(v);
                imp.push(b.implicit);
                if let Type::Datum(d, i, base) = &b.ty {
                    self.datum_bound(d, *i, base, t)?;
                }
            }
        }
        Ok((vs, imp))
    }

    /// The type of part i of a datum binder named `base` (sheet §4, §6, §9)
    fn datum_ty(&mut self, d: &Datum, i: usize, base: &str) -> R<TyId> {
        let part = |me: &mut Self, s: &str| me.expr(&Expr::Id(format!("{}.{}", base, s), 0));
        match d {
            Datum::Inv(x) => {
                let x = self.expr(x)?;
                let tx = self.ck.infer(x)?;
                let (b, a0, b0) = match self.ck.st.tyv(tx) {
                    Ty::Arr(b, a0, b0) | Ty::Gap(_, b, a0, b0) => (b, a0, b0),
                    _ => return Err("Inv(x): x is not an arrow or a cell".into()),
                };
                if i == 0 {
                    return Ok(self.ck.st.ty(Ty::Eqv(b, a0, b0)));
                }
                let c = part(self, "c")?;
                let ac = self.ck.coh_abs(c)?;
                Ok(self.ck.st.ty(Ty::Eqv(tx, ac, x)))
            }
            Datum::Ps(x) | Datum::Mix(x) => {
                let x = self.expr(x)?;
                let b = if matches!(d, Datum::Ps(_)) { self.ck.ps_box(x)? } else { self.ck.mix_box(x)? };
                let tb = self.ck.infer(b)?;
                let Ty::Arr(bt, s, t) = self.ck.st.tyd(tb).clone() else { return Err("internal: □".into()) };
                if i == 0 {
                    return Ok(self.ck.st.ty(Ty::Eqv(bt, s, t)));
                }
                let c = part(self, "c")?;
                let ac = self.ck.coh_abs(c)?;
                Ok(self.ck.st.ty(Ty::Eqv(tb, ac, b)))
            }
            Datum::Grpd(c, k) => {
                if !self.datum_here {
                    return Err("Grpd(C, k) here: the datum is entries of a check's, a let's or a section's context".into());
                }
                let c = self.expr(c)?;
                if i == 0 {
                    return self.ck.grpdk_datum_ty(c, *k, None);
                }
                let cc = part(self, "c")?;
                self.ck.grpdk_datum_ty(c, *k, Some(cc))
            }
            Datum::Trunc(c, n) => {
                let c = self.expr(c)?;
                if i == 0 {
                    self.ck.trunc_s_ty(c, *n)
                } else {
                    let s = part(self, "s")?;
                    self.ck.trunc_e_ty(c, *n, s)
                }
            }
        }
    }

    /// After the last part of a datum is bound: record it, so that Inv of
    /// x, use₁ at C and the filler of C are read from these entries
    fn datum_bound(&mut self, d: &Datum, i: usize, base: &str, t: TmId) -> R<()> {
        let Tm::Var(pv) = self.ck.st.tmd(t).clone() else { return Err("internal: datum part".into()) };
        let first = |me: &mut Self| me.expr(&Expr::Id(format!("{}.{}", base, d.parts()[0]), 0));
        match d {
            Datum::Inv(x) if i == 1 => {
                let x = self.expr(x)?;
                let Tm::Var(xv) = self.ck.st.tmd(x).clone() else {
                    return Err("Inv(x) in a context: x is a variable of the context".into());
                };
                let c = first(self)?;
                let Tm::Var(cv) = self.ck.st.tmd(c).clone() else { return Err("internal: datum part".into()) };
                self.ck.inv_hyp2.insert(xv, (c, t));
                self.ck.inv_bound.insert(cv);
                self.ck.inv_bound.insert(pv);
                self.ck.inv_param_of.insert(cv, (xv, false));
                self.ck.inv_param_of.insert(pv, (xv, true));
            }
            Datum::Ps(x) | Datum::Mix(x) if i == 1 => {
                let x = self.expr(x)?;
                let Tm::Var(xv) = self.ck.st.tmd(x).clone() else {
                    return Err("Ps(x), Mix(x) in a context: x is a variable of the context".into());
                };
                let c = first(self)?;
                let Tm::Var(cv) = self.ck.st.tmd(c).clone() else { return Err("internal: datum part".into()) };
                let (hyp, of) = if matches!(d, Datum::Ps(_)) {
                    (&mut self.ck.ps_hyp, &mut self.ck.ps_param_of)
                } else {
                    (&mut self.ck.mix_hyp, &mut self.ck.mix_param_of)
                };
                hyp.insert(xv, (c, t));
                of.insert(cv, (xv, false));
                of.insert(pv, (xv, true));
            }
            Datum::Grpd(x, k) if i == 1 => {
                let x = self.expr(x)?;
                let Tm::Var(xv) = self.ck.st.tmd(x).clone() else {
                    return Err("Grpd(C, k) in a context: C is a variable of the context".into());
                };
                let c = first(self)?;
                let Tm::Var(cv) = self.ck.st.tmd(c).clone() else { return Err("internal: datum part".into()) };
                // of two data for one C the one with the lower k says more
                if self.ck.grpd_datum.get(&xv).map_or(true, |d| *k < d.0) {
                    self.ck.grpd_datum.insert(xv, (*k, c, t));
                }
                self.ck.grpd_param_of.insert(cv, (xv, *k, false));
                self.ck.grpd_param_of.insert(pv, (xv, *k, true));
            }
            Datum::Trunc(x, n) => {
                let x = self.expr(x)?;
                let Tm::Var(xv) = self.ck.st.tmd(x).clone() else {
                    return Err("Trunc(C, n) in a context: C is a variable of the context".into());
                };
                self.ck.fill_of.insert(pv, (xv, *n, i == 1));
                let last = i + 1 == d.parts().len();
                if last {
                    let s = first(self)?;
                    self.ck.trunc_datum.insert(xv, (*n, s, t));
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// Elaborate a closed context (coherence heads, diagrams): returns the
    /// context in level form and the names.
    /// An entry n : (S⃗ ▸ T) of a first signature whose target T is `lim`
    /// (no carrier inside a μΔ′) and not a carrier: the entries a map into
    /// T consists of. A\F gives (A, S⃗ ▸ F) and n := [it]; F/A gives (S⃗, A ▸
    /// F); a last Δ′ with one source S gives Δ′'s entries at W := S, named
    /// n_e, and n := their lift. `tgt` is T as it is written, for the names e.
    /// Returns n's term, or None to keep the entry.
    fn lim_expand(&mut self, n: &str, ty: TyId, tgt: Option<&Expr>, es: &mut Vec<Entry>, names: &mut Vec<String>, vs: &mut Vec<VarId>) -> R<Option<Option<TmId>>> {
        let star = self.ck.st.star;
        if let Some(t) = self.lim_expand_cell(n, ty, es, names, vs)? {
            return Ok(Some(t));
        }
        let ret = |t: TmId| -> R<Option<Option<TmId>>> { Ok(Some(Some(t))) };
        let Some((ins, out)) = self.ck.op_parts(ty).filter(|_| ty != star) else { return Ok(None) };
        let car: Vec<VarId> = vs.iter().copied().filter(|&v| self.ck.st.vars[v as usize].ty == star).collect();
        if matches!(self.ck.st.tmd(out), Tm::Var(v) if car.contains(v)) || !self.ck.st.mentions_var(out, &car) {
            return Ok(None);
        }
        let push = |me: &mut Self, nm: &str, t: TyId, tgt: Option<&Expr>, es: &mut Vec<Entry>, names: &mut Vec<String>, vs: &mut Vec<VarId>| -> R<TmId> {
            if let Some(x) = me.lim_expand(nm, t, tgt, es, names, vs)? {
                return x.ok_or_else(|| format!("signature entry {} is a map, not a cell", nm));
            }
            let v = me.ck.st.fresh_var(nm, t);
            es.push(Entry { ty: me.ck.st.close_ty(t, vs) });
            names.push(nm.to_string());
            vs.push(v);
            Ok(me.ck.st.var(v))
        };
        match self.ck.st.tmd(out).clone() {
            Tm::MM(Mm::LRes, v) if !self.ck.st.mentions_var(v[0], &car) => {
                let mut i2 = vec![v[0]];
                i2.extend(ins);
                let t2 = self.ck.st.multi(i2, v[1]);
                let inner = match tgt {
                    Some(Expr::App(f, g, _)) if f == "lres" => g.iter().flatten().nth(1),
                    _ => None,
                };
                let x = push(self, n, t2, inner, es, names, vs)?;
                let t = self.ck.st.tm(Tm::MM(Mm::CutC(Row::L), vec![x]));
                self.ck.infer(t)?;
                ret(t)
            }
            Tm::MM(Mm::RRes, v) if !self.ck.st.mentions_var(v[1], &car) => {
                let mut i2 = ins.clone();
                i2.push(v[1]);
                let t2 = self.ck.st.multi(i2, v[0]);
                let inner = match tgt {
                    Some(Expr::App(f, g, _)) if f == "rres" => g.iter().flatten().next(),
                    _ => None,
                };
                let x = push(self, n, t2, inner, es, names, vs)?;
                let t = self.ck.st.tm(Tm::MM(Mm::CutC(Row::R), vec![x]));
                self.ck.infer(t)?;
                ret(t)
            }
            Tm::Sg(SgK::Car(0), b2, a) if a.is_empty() && ins.len() == 1 => {
                let Structure::Sig(true, es2, _, st2) = self.ck.st.structures.get(b2).clone() else { return Ok(None) };
                if !st2.is_empty() || es2.is_empty() || es2[0].ty != star || es2[1..].iter().any(|e| e.ty == star) {
                    return Ok(None);
                }
                let written = match tgt.and_then(|e| self.entry_names(e, false)) {
                    Some(EntryNames::List(ns)) => self.fitting(b2, ns),
                    _ => None,
                };
                let nm2 = self.names_or_only(b2, written)?;
                let mut vals = vec![ins[0]];
                for (i, e) in es2.iter().enumerate().skip(1) {
                    let et = self.ck.st.open_ty(e.ty, &vals);
                    let sub = format!("{}_{}", n, nm2.get(i).cloned().unwrap_or(format!("{}", i)));
                    // a leg into an object over Γ is given by the display
                    // (signature-places.md §1.2): S's map to B, which is p
                    // for S a carrier X over B; it is a term, not an entry
                    if let Some((li, lo)) = self.ck.op_parts(et).filter(|_| et != star) {
                        if !self.ck.st.mentions_var(lo, &car) {
                            let p = match self.ck.st.tmd(li[0]).clone() {
                                Tm::Var(xv) if li.len() == 1 && car.contains(&xv) => {
                                    let k = vs.iter().position(|&w| w == xv).unwrap();
                                    vs.get(k + 1).copied().filter(|&pv| {
                                        let pt = self.ck.st.vars[pv as usize].ty;
                                        self.ck.op_parts(pt).filter(|_| pt != star).map_or(false, |(pi, po)| pi == vec![li[0]] && po == lo)
                                    })
                                }
                                _ => None,
                            };
                            let Some(p) = p else {
                                return Err(format!("signature entry {}: a leg into an object over Γ is given by the map to it, so its source is a carrier over {}", sub, self.ck.pp(lo)));
                            };
                            let x = self.ck.st.var(p);
                            self.bind(&sub, x)?;
                            vals.push(x);
                            continue;
                        }
                    }
                    let x = push(self, &sub, et, None, es, names, vs)?;
                    self.bind(&sub, x)?;
                    vals.push(x);
                }
                let t = self.ck.st.tm(Tm::Sg(SgK::Lift(0), b2, vals));
                self.ck.infer(t)?;
                self.lift_names.insert(t, nm2);
                ret(t)
            }
            _ => Ok(None),
        }
    }

    /// A cell entry n : u → v of a first signature between maps into a
    /// residual A\F or F/A, where u and v are entries expanded by
    /// `lim_expand` (so cutc(l; u′)): the free arrow in the gap of the
    /// cell (sheet §6), an entry n_arr : (S⃗′ ▸ X) with I := ⟦D¹⟧ at the
    /// gap, and its ends n_0 : n_arr[0] ≡ u′, n_1 : n_arr[1] ≡ v′. Nested
    /// residuals peel one at a time. n is bound to mv(n_arr[i]; n_0, n_1) :
    /// u′ → v′.
    fn lim_expand_cell(&mut self, n: &str, ty: TyId, es: &mut Vec<Entry>, names: &mut Vec<String>, vs: &mut Vec<VarId>) -> R<Option<Option<TmId>>> {
        let star = self.ck.st.star;
        let (base, mut u, mut v) = match self.ck.st.tyd(ty).clone() {
            Ty::Arr(b, u, v) | Ty::Gap(_, b, u, v) if b != star => (b, u, v),
            _ => return Ok(None),
        };
        let Some((mut ins, mut out)) = self.ck.op_parts(base) else { return Ok(None) };
        let mut g = self.ck.cell_gap(ty)? as usize;
        // into a last Δ′ of operations: a cell for each leg, named n_e
        if let (Tm::Sg(SgK::Lift(0), b1, a), Tm::Sg(SgK::Lift(0), b2, b)) = (self.ck.st.tmd(u).clone(), self.ck.st.tmd(v).clone()) {
            let Structure::Sig(true, es2, _, st2) = self.ck.st.structures.get(b1).clone() else { return Ok(None) };
            if !st2.is_empty() || b1 != b2 || a.len() != es2.len() || b.len() != es2.len() || a[0] != b[0] {
                return Ok(None);
            }
            if es2[1..].iter().any(|e| matches!(self.ck.st.tyd(e.ty), Ty::Eqv(..)) || matches!(self.ck.st.tyd(e.ty), Ty::Arr(b0, _, _) | Ty::Gap(_, b0, _, _) if *b0 != star)) {
                return Err(format!("signature entry {}: a cell between maps into a last signature with cells is not yet notation", n));
            }
            // the names of the legs are those of the two ends
            let nm2 = match (self.lift_names.get(&u).cloned(), self.lift_names.get(&v).cloned()) {
                (Some(x), Some(y)) if x != y => return Err(format!("signature entry {}: its ends name the legs {} and {}", n, x.join(", "), y.join(", "))),
                (Some(x), _) | (None, Some(x)) => x,
                _ => self.names_or_only(b1, None)?,
            };
            let gap = self.ck.cell_gap(ty)?;
            for i in 1..es2.len() {
                let tb = self.ck.infer(a[i])?;
                let (ins_i, _) = self.ck.op_parts(tb).ok_or("a leg is a map")?;
                let ct = if gap as usize == ins_i.len() { self.ck.st.arr(tb, a[i], b[i]) } else { self.ck.st.ty(Ty::Gap(gap, tb, a[i], b[i])) };
                let sub = format!("{}_{}", n, nm2.get(i).cloned().unwrap_or(format!("{}", i)));
                // a leg given by the display is the same on both sides, and
                // the cell's component there is determined
                let car: Vec<VarId> = vs.iter().copied().filter(|&w| self.ck.st.vars[w as usize].ty == star).collect();
                let (_, lo) = self.ck.op_parts(tb).ok_or("a leg is a map")?;
                if !self.ck.st.mentions_var(lo, &car) {
                    if a[i] != b[i] {
                        return Err(format!("signature entry {}: a leg into an object over Γ is the map to it on both sides", sub));
                    }
                    continue;
                }
                match self.lim_expand_cell(&sub, ct, es, names, vs)? {
                    Some(Some(x)) => self.bind(&sub, x)?,
                    Some(None) => {}
                    None => {
                        let x = self.ck.st.fresh_var(&sub, ct);
                        es.push(Entry { ty: self.ck.st.close_ty(ct, vs) });
                        names.push(sub.clone());
                        vs.push(x);
                        let x = self.ck.st.var(x);
                        self.bind(&sub, x)?;
                    }
                }
            }
            // n itself names no term here: its legs n_e are the entries
            let legs: Vec<String> = (1..es2.len()).map(|i| format!("{}_{}", n, nm2.get(i).cloned().unwrap_or(format!("{}", i)))).collect();
            self.no_shadow(n)?;
            self.notation.insert(n.to_string(), format!("'{}' is notation for the cells {} (one for each leg); the cell into the limit made from them is not in this slice", n, legs.join(", ")));
            return Ok(Some(None));
        }
        let mut peeled = false;
        loop {
            let (Tm::MM(Mm::CutC(r1), a), Tm::MM(Mm::CutC(r2), b)) = (self.ck.st.tmd(u).clone(), self.ck.st.tmd(v).clone()) else { break };
            match (r1, r2, self.ck.st.tmd(out).clone()) {
                (Row::L, Row::L, Tm::MM(Mm::LRes, w)) => {
                    ins.insert(0, w[0]);
                    out = w[1];
                    g += 1;
                }
                (Row::R, Row::R, Tm::MM(Mm::RRes, w)) => {
                    ins.push(w[1]);
                    out = w[0];
                }
                _ => break,
            }
            u = a[0];
            v = b[0];
            peeled = true;
        }
        if !peeled {
            return Ok(None);
        }
        let push = |me: &mut Self, nm: &str, t: TyId, es: &mut Vec<Entry>, names: &mut Vec<String>, vs: &mut Vec<VarId>| -> TmId {
            let x = me.ck.st.fresh_var(nm, t);
            es.push(Entry { ty: me.ck.st.close_ty(t, vs) });
            names.push(nm.to_string());
            vs.push(x);
            me.ck.st.var(x)
        };
        let bi = self.ck.interval()?;
        let iu = self.ck.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        let tb = self.ck.st.multi(ins.clone(), out);
        let mut i2 = ins.clone();
        i2.insert(g, iu);
        let ta = self.ck.st.multi(i2, out);
        let c = push(self, &format!("{}_arr", n), ta, es, names, vs);
        self.bind(&format!("{}_arr", n), c)?;
        let c0 = self.ck.arrow_end(bi, c, g as u32, 1)?;
        let c1 = self.ck.arrow_end(bi, c, g as u32, 2)?;
        let ci = self.ck.arrow_end(bi, c, g as u32, 3)?;
        let t0 = self.ck.st.ty(Ty::Eqv(tb, c0, u));
        let t1 = self.ck.st.ty(Ty::Eqv(tb, c1, v));
        let k0 = push(self, &format!("{}_0", n), t0, es, names, vs);
        self.bind(&format!("{}_0", n), k0)?;
        let k1 = push(self, &format!("{}_1", n), t1, es, names, vs);
        self.bind(&format!("{}_1", n), k1)?;
        // review L-2: mv(n_arr[i]; n_0, n_1) is u′ → v′, the transpose of
        // the declared u → v; the cell back into the residual is not here
        let _ = ci;
        self.no_shadow(n)?;
        self.notation.insert(n.to_string(), format!("'{}' is notation for the entries {n}_arr, {n}_0 and {n}_1; mv({n}_arr[i]; {n}_0, {n}_1) is its transpose, and the cell into the residual is not in this slice", n, n = n));
        Ok(Some(None))
    }

    fn closed_ctx(&mut self, ctx: &[Binder], lim: bool) -> R<(Vec<Entry>, Vec<String>, HashMap<VarId, TmId>)> {
        let tags = Self::data_tags(ctx);
        let saved = std::mem::take(&mut self.scopes);
        self.scopes.push(HashMap::new());
        let res = (|| -> R<(Vec<Entry>, Vec<String>, HashMap<VarId, TmId>)> {
            let mut es = vec![];
            let mut names = vec![];
            let mut map: HashMap<VarId, TmId> = HashMap::new();
            let mut vs: Vec<VarId> = vec![];
            for b in ctx {
                for n in &b.names {
                    let ty = self.ty(&b.ty)?;
                    self.ck.check_ty(ty)?;
                    let mut memo = HashMap::new();
                    let lty = self.ck.st.subst_ty(ty, &map, &mut memo);
                    // keyed by the earlier (canonical) variables themselves
                    let key = (vs.clone(), lty, format!("{}{}", n, tags.get(n).map(|s| s.as_str()).unwrap_or("")));
                    let v = match self.canon.get(&key) {
                        Some(&v) => v,
                        None => {
                            let v = self.ck.st.fresh_var(n, ty);
                            self.canon.insert(key, v);
                            v
                        }
                    };
                    vs.push(v);
                    let t = self.ck.st.var(v);
                    self.bind(n, t)?;
                    es.push(Entry { ty: lty });
                    names.push(n.clone());
                    let l = self.ck.st.lvl(map.len() as u32);
                    map.insert(v, l);
                }
            }
            Ok((es, names, map))
        })();
        self.scopes = saved;
        res
    }

    fn ty(&mut self, t: &Type) -> R<TyId> {
        match t {
            Type::Star => Ok(self.ck.st.star),
            Type::Arr(a, b) => {
                // a drawing takes its ends from the other side
                let (s, u) = match (a, b) {
                    (Expr::Draw(..), b) if !matches!(b, Expr::Draw(..)) => {
                        let u = self.expr(b)?;
                        let tu = self.ck.infer(u)?;
                        (self.expr_want(a, Some(tu))?, u)
                    }
                    _ => {
                        let s = self.expr(a)?;
                        let ts = self.ck.infer(s)?;
                        (s, if matches!(b, Expr::Draw(..)) { self.expr_want(b, Some(ts))? } else { self.expr(b)? })
                    }
                };
                let ts = self.ck.infer(s)?;
                let u = self.at_type(u, ts)?;
                Ok(self.ck.st.arr(ts, s, u))
            }
            Type::MorAt(d, s, t, i, prev) => {
                let b = self.structure_of(d)?;
                let sg = self.exprs(s)?;
                let tau = self.exprs(t)?;
                let h: Vec<TmId> = prev.iter().map(|n| self.expr(&Expr::Id(n.clone(), 0))).collect::<R<_>>()?;
                let (_, es) = self.ck.sig_entries(b)?;
                let m = self.ck.sig_comps(b).len();
                if *i >= m || sg.len() != es.len() || tau.len() != es.len() {
                    return Err(format!("Mor{{…}}: {} names, and {} terms of σ and of τ", m, es.len()));
                }
                self.ck.sig_structure(b, &sg, "Mor{…}, σ")?;
                self.ck.sig_structure(b, &tau, "Mor{…}, τ")?;
                self.ck.sig_mor_ty(b, &sg, &tau, &h, *i)
            }
            Type::Part(t, n, i) => Ok(self.star_ty(t, n, *i)?.0),
            Type::Datum(d, i, n) => self.datum_ty(d, *i, n),
            Type::Of(e) => {
                let t = self.expr(e)?;
                self.ck.infer(t)
            }
            // the gap of an arrow between multimaps: the last gap is `Arr`
            Type::ArrG(a, b, g) => {
                let s = self.expr(a)?;
                let u = self.expr(b)?;
                let ts = self.ck.infer(s)?;
                let n = match self.ck.st.tyv(ts) {
                    Ty::Multi(ins, _) => ins.len() as u32,
                    Ty::Arr(b, _, _) if b == self.ck.st.star => 1,
                    _ => return Err("a gap is named only at a cell between maps or multimaps; a cell above it is written ->".into()),
                };
                let t = if *g == n { self.ck.st.arr(ts, s, u) } else { self.ck.st.ty(Ty::Gap(*g, ts, s, u)) };
                self.ck.check_ty(t)?;
                Ok(t)
            }
            Type::Eqv(a, b) => {
                let s = self.expr(a)?;
                let u = self.expr(b)?;
                let ts = self.ck.infer(s)?;
                let u = self.at_type(u, ts)?;
                let t = self.ck.st.ty(Ty::Eqv(ts, s, u));
                self.ck.check_ty(t)?;
                Ok(t)
            }
            Type::Multi(xs, z) => {
                let ins = self.exprs(xs)?;
                let out = self.expr(z)?;
                let t = self.ck.st.multi(ins, out);
                self.ck.check_ty(t)?;
                Ok(t)
            }
        }
    }

    // ---------------------------------------------------------------
    // Expressions.

    /// The second end of a type s → u or s ≡ u at the type of s: with insertion
    /// on it can differ from the type of u. Where it can't be moved u stays, and
    /// the check of the type says so
    fn at_type(&mut self, u: TmId, ts: TyId) -> R<TmId> {
        let tu = self.ck.infer(u)?;
        if !self.insert || tu == ts || ts == self.ck.st.star {
            return Ok(u);
        }
        Ok(self.ck.coerce(u, tu, ts).unwrap_or(u))
    }

    /// Nat{ Δ | σ⃗ | [t⃗ ; k⃗ => C] | τ⃗ | h⃗ | p }, NatB{ Δ | σ⃗ | [t⃗ ; k⃗ => C] | p },
    /// Unit{ Δ | τ⃗ | [k⃗ => C] | h⃗ | p }, UnitB{ Δ | τ⃗ | [k⃗ => C] | p }:
    /// the names bind the generic τ and h of the displayed type C
    fn sg_form(&mut self, kw: &str, d: &Expr, lists: &[Vec<Expr>], binders: &[Vec<String>], cty: &Type) -> R<TmId> {
        // Con{ u | [y c => C] | y′, c′ | p }, ConB{ u | [y c => C] | p }: the
        // rows of (con) and (con-β) at (≡), sheet §4, with C displayed over
        // y and c : u ≡ y
        if kw == "Con" || kw == "ConB" {
            let con = kw == "Con";
            if lists.len() != if con { 2 } else { 1 } || binders.len() != 1 || binders[0].len() != 2 {
                return Err(format!("{}{{ u | [y c => C] | … }}", kw));
            }
            let u = self.expr(d)?;
            self.scopes.push(HashMap::new());
            let c = (|| -> R<TyId> {
                let tu = self.ck.infer(u)?;
                let y = self.ck.st.fresh_var(&binders[0][0], tu);
                let yt = self.ck.st.var(y);
                self.bind(&binders[0][0], yt)?;
                let tc = self.ck.eqt(tu, u, yt);
                let c = self.ck.st.fresh_var(&binders[0][1], tc);
                let ct = self.ck.st.var(c);
                self.bind(&binders[0][1], ct)?;
                let g = self.ty(cty)?;
                Ok(self.ck.st.close_ty(g, &[y, c]))
            })();
            self.scopes.pop();
            let c = c?;
            let p = self.exprs_at(&lists[lists.len() - 1], &mut |me, _, _| {
                let r = me.ck.refl(u)?;
                Ok(me.ck.st.open_ty(c, &[u, r]))
            })?;
            if p.len() != 1 {
                return Err(format!("{}{{…}}: one term of C at u and refl", kw));
            }
            if !con {
                return self.ck.conb_pt(false, u, c, p[0]);
            }
            let at = self.exprs_at(&lists[0], &mut |me, l, i| {
                let tu = me.ck.infer(u)?;
                Ok(if i == 0 { tu } else { me.ck.eqt(tu, u, l[0]) })
            })?;
            if at.len() != 2 {
                return Err("Con{…}: y′, c′".into());
            }
            return self.ck.con_pt(false, u, c, p[0], at[0], at[1]);
        }
        // ArrUnit{ p | q, r | [c k₀ k₁ kᵢ => C] | c′, κ₀, κ₁, κᵢ | p_C }, ArrUnitB{ p | q, r | [… => C] | p_C }
        // ResUnit{ σ | l | [f k => C] | f′, κ | p_C }, ResUnitB{ σ | l | [f k => C] | p_C } (r for C/A)
        if kw == "ResUnit" || kw == "ResUnitB" {
            let unit = kw == "ResUnit";
            if lists.len() != if unit { 3 } else { 2 } || binders.len() != 1 || binders[0].len() != 2 || lists[0].len() != 1 {
                return Err(format!("{}{{ σ | l or r | [f k => C] | … }}", kw));
            }
            let row = match &lists[0][0] {
                Expr::Id(r, _) if r == "l" => Row::L,
                Expr::Id(r, _) if r == "r" => Row::R,
                _ => return Err(format!("{}{{…}}: the row is l (A\\C) or r (C/A)", kw)),
            };
            let s = self.expr(d)?;
            self.scopes.push(HashMap::new());
            let res = (|| -> R<TyId> {
                let vs = self.ck.res_generic(row, s, &binders[0])?;
                for (n, v) in binders[0].iter().zip(&vs) {
                    let t = self.ck.st.var(*v);
                    self.bind(n, t)?;
                }
                let c = self.ty(cty)?;
                Ok(self.ck.st.close_ty(c, &vs))
            })();
            self.scopes.pop();
            let c = res?;
            let mut args = vec![s];
            let k = if unit {
                let h = self.exprs(&lists[1])?;
                if h.len() != 2 {
                    return Err("ResUnit{…}: f, κ".into());
                }
                args.extend(h);
                args.extend(self.exprs(&lists[2])?);
                ResK::U(row, c)
            } else {
                args.extend(self.exprs(&lists[1])?);
                ResK::UB(row, c)
            };
            let t = self.ck.st.tm(Tm::Res(k, args));
            self.ck.infer(t)?;
            return Ok(t);
        }
        if kw == "ArrUnit" || kw == "ArrUnitB" {
            let unit = kw == "ArrUnit";
            if lists.len() != if unit { 3 } else { 2 } || binders.len() != 1 || binders[0].len() != 4 || (lists[0].len() != 2 && lists[0].len() != 4) {
                return Err(format!("{}{{ p | q, r | [c k0 k1 ki => C] | … }}, or {{ s | t, p, q, r | … }} at j = 1", kw));
            }
            let mut f = vec![self.expr(d)?];
            f.extend(self.exprs(&lists[0])?);
            self.scopes.push(HashMap::new());
            let res = (|| -> R<TyId> {
                let vs = if f.len() == 5 { self.ck.arrow_generic1(&f, &binders[0])? } else { self.ck.arrow_generic(f[0], f[1], f[2], &binders[0])? };
                for (n, v) in binders[0].iter().zip(&vs) {
                    let t = self.ck.st.var(*v);
                    self.bind(n, t)?;
                }
                let c = self.ty(cty)?;
                Ok(self.ck.st.close_ty(c, &vs))
            })();
            self.scopes.pop();
            let c = res?;
            let bi = self.ck.interval()?;
            let mut args = f;
            let k = if unit {
                let h = self.exprs(&lists[1])?;
                if h.len() != 4 {
                    return Err("ArrUnit{…}: c, κ₀, κ₁, κᵢ".into());
                }
                args.extend(h);
                args.extend(self.exprs(&lists[2])?);
                SgK::ArrU(c)
            } else {
                args.extend(self.exprs(&lists[1])?);
                SgK::ArrUB(c)
            };
            let t = self.ck.st.tm(Tm::Sg(k, bi, args));
            self.ck.infer(t)?;
            return Ok(t);
        }
        let b = self.structure_of(d)?;
        let (last, es) = self.ck.sig_entries(b)?;
        let n = es.len();
        let star = self.ck.st.star;
        let nat = kw == "Nat" || kw == "NatB";
        let (want_lists, want_binders) = match kw {
            "Nat" => (4, 2),
            "NatB" => (2, 2),
            "Unit" => (3, 1),
            _ => (2, 1),
        };
        if lists.len() != want_lists || binders.len() != want_binders {
            return Err(format!("{}{{…}}: {} lists of terms and {} lists of names", kw, want_lists, want_binders));
        }
        // a name for each entry, or for each part (component) of it
        let m = self.ck.sig_comps(b).len();
        let mut names: Vec<Vec<String>> = vec![];
        for (i, bn) in binders.iter().enumerate() {
            let tau = nat && i == 0;
            let l = self.part_names(b, bn, tau);
            if l.len() != if tau { n } else { m } {
                return Err(format!("{}{{…}}: name each of the entries of the signature", kw));
            }
            names.push(l);
        }
        let binders = names;
        let fixed = self.structure_exprs(b, &lists[0])?;
        if fixed.len() != n {
            return Err(format!("{}{{…}}: a structure has one term for each of the {} entries", kw, n));
        }
        self.scopes.push(HashMap::new());
        let res = (|| -> R<(TyId, Option<(SgK, SgK)>)> {
            let mut blk: Vec<VarId> = vec![];
            let (tt, sg) = if nat {
                let mut tt: Vec<TmId> = vec![];
                for k in 0..n {
                    let ty = if es[k].ty == star { star } else { self.ck.st.open_ty(es[k].ty, &tt) };
                    let v = self.ck.st.fresh_var(&binders[0][k], ty);
                    let t = self.ck.st.var(v);
                    self.bind(&binders[0][k], t)?;
                    blk.push(v);
                    tt.push(t);
                }
                (tt, fixed.clone())
            } else {
                let up = self.ck.sig_upsilon(b)?;
                if last { (up, fixed.clone()) } else { (fixed.clone(), up) }
            };
            // the h names: h : σ → τ for (nat); υ → τ (first) or τ → υ (last) for (unit)
            let (src, tgt) = if nat { (sg.clone(), tt.clone()) } else if last { (fixed.clone(), tt.clone()) } else { (sg.clone(), fixed.clone()) };
            let hn = &binders[binders.len() - 1];
            let mut ht: Vec<TmId> = vec![];
            if nat {
                self.note_names(b, &binders[0]);
            }
            for k in 0..m {
                let ty = self.ck.sig_mor_ty(b, &src, &tgt, &ht, k)?;
                let v = self.ck.st.fresh_var(&hn[k], ty);
                let t = self.ck.st.var(v);
                self.bind(&hn[k], t)?;
                blk.push(v);
                ht.push(t);
            }
            let c = self.ty(cty)?;
            let heads = if nat { Some(self.ck.nat_heads_of(b, c, &tt, &fixed, &blk)) } else { None };
            Ok((self.ck.st.close_ty(c, &blk), heads))
        })();
        self.scopes.pop();
        let (c, heads) = res?;
        let mut args = fixed.clone();
        // the last term has the type C at σ and its identity, or at the lift
        let mut point = |me: &mut Self, _: &[TmId], _: usize| -> R<TyId> {
            let mut at = vec![];
            if nat {
                at.extend(fixed.iter().copied());
                at.extend(me.ck.sig_id(b, &fixed)?);
            } else {
                at.extend((0..m).map(|i| me.ck.st.tm(Tm::Sg(SgK::Lift(i as u32), b, fixed.clone()))));
            }
            Ok(me.ck.st.open_ty(c, &at))
        };
        let k = match kw {
            "Nat" => {
                let tau = self.structure_exprs(b, &lists[1])?;
                let h = self.exprs_at(&lists[2], &mut |me, h, i| if i < m && tau.len() == n { me.ck.sig_mor_ty(b, &fixed, &tau, h, i) } else { Err(String::new()) })?;
                args.extend(tau);
                args.extend(h);
                args.extend(self.exprs_at(&lists[3], &mut point)?);
                heads.unwrap().0
            }
            "NatB" => {
                args.extend(self.exprs_at(&lists[1], &mut point)?);
                heads.unwrap().1
            }
            "Unit" => {
                let up = self.ck.sig_upsilon(b)?;
                let h = self.exprs_at(&lists[1], &mut |me, h, i| match i < m {
                    true if last => me.ck.sig_mor_ty(b, &fixed, &up, h, i),
                    true => me.ck.sig_mor_ty(b, &up, &fixed, h, i),
                    false => Err(String::new()),
                })?;
                args.extend(h);
                args.extend(self.exprs_at(&lists[2], &mut point)?);
                SgK::Unit(c)
            }
            _ => {
                args.extend(self.exprs_at(&lists[1], &mut point)?);
                SgK::UnitB(c)
            }
        };
        let at: Vec<TmId> = if kw == "Nat" && args.len() == 2 * n + m + 1 { args[n..2 * n + m].to_vec() } else { vec![] };
        let t = self.ck.st.tm(Tm::Sg(k, b, args));
        if let Err(e) = self.ck.infer(t) {
            if !at.is_empty() {
                let ty = self.ck.st.open_ty(c, &at);
                self.refuse(t, ty);
            }
            return Err(e);
        }
        Ok(t)
    }

    // ---------------------------------------------------------------
    // Families and cells between them (sheet §§6-8, starsig.rs).

    /// the names of the parts for a list with one name for each entry
    fn part_names(&self, b: StructureId, ns: &[String], tau: bool) -> Vec<String> {
        let all = self.ck.st.structure_names.get(&b).cloned().unwrap_or_default();
        let st = self.ck.sig_stars(b);
        let mut out = vec![];
        let mut j = 0;
        for n in ns {
            match st.iter().find(|s| s.at as usize == j) {
                Some(s) => {
                    for q in 0..if tau { s.size() } else { s.comps() } {
                        let suf = if tau { all.get(j + q).and_then(|x| x.rsplit('.').next()).unwrap_or("?") } else if matches!(s.k, StarK::El(_)) { ["E", "p", "i", "j"][q] } else { ["m", "c"][q] };
                        out.push(format!("{}.{}", n, suf));
                    }
                    j += s.size();
                }
                None => {
                    out.push(n.clone());
                    j += 1;
                }
            }
        }
        out
    }
    /// The entry names that the expression `e` gives to the signature it stands
    /// for: a literal, or a `let` through other lets and through parameters.
    /// `now` says that `e` has just been elaborated, which gives the names of a
    /// literal whose entries are expanded (`lim_expand`).
    fn entry_names(&self, e: &Expr, now: bool) -> Option<EntryNames> {
        let flat = |ctx: &[Binder]| ctx.iter().flat_map(|b| b.names.clone()).collect::<Vec<_>>();
        let list = |ns: &[&str]| Some(EntryNames::List(ns.iter().map(|n| n.to_string()).collect()));
        match e {
            Expr::Id(n, _) => match self.lookup(n) {
                Some(t) => match self.ck.st.tmd(t) {
                    Tm::Var(v) => Some(EntryNames::Of(*v)),
                    _ => None,
                },
                None => match self.defs.get(n) {
                    Some(Def::Let { names, .. }) => names.clone(),
                    _ => None,
                },
            },
            Expr::App(n, g, _) => match n.as_str() {
                "Pb" => list(&["W", "e", "s", "i"]),
                "Interval" => list(&["X", "x0", "x1", "i"]),
                "car" | "ups" => self.entry_names(g.first()?.first()?, now),
                _ => match self.defs.get(n)? {
                    Def::Let { names: Some(EntryNames::Of(v)), params, explicit, .. } => {
                        let at = params.iter().position(|p| p == v)?;
                        let k = explicit[..at].iter().filter(|x| **x).count();
                        // a family among the arguments stands for its parts
                        if !explicit[at] || g.len() != 1 || g[0].len() != explicit.iter().filter(|x| **x).count() {
                            return None;
                        }
                        self.entry_names(&g[0][k], false)
                    }
                    Def::Let { names, .. } => names.clone(),
                    _ => None,
                },
            },
            Expr::Sub(n, args, _) => match self.defs.get(n)? {
                Def::Let { names: Some(EntryNames::Of(v)), params, .. } => {
                    let at = params.iter().position(|p| p == v)?;
                    self.entry_names(args.get(at)?, false)
                }
                Def::Let { names, .. } => names.clone(),
                _ => None,
            },
            Expr::Sig(..) | Expr::Glue(..) if now => Some(EntryNames::List(self.last_sig_names.clone())),
            // only a first signature has entries that are expanded
            Expr::Sig(Some(false), _) | Expr::Glue(..) => None,
            Expr::Sig(_, ctx) => Some(EntryNames::List(flat(ctx))),
            Expr::Lim(ctx, _) => {
                let mut ns = vec!["W".to_string()];
                ns.extend(flat(ctx));
                Some(EntryNames::List(ns))
            }
            _ => None,
        }
    }
    /// The signature that `e` stands for, and the names it gives to the entries
    fn sig_named(&mut self, e: &Expr) -> R<(StructureId, Option<Vec<String>>)> {
        let b = self.structure_of(e)?;
        let ns = match self.entry_names(e, true) {
            Some(EntryNames::List(ns)) => self.fitting(b, ns),
            _ => None,
        };
        Ok((b, ns))
    }
    /// names that are one for each entry
    fn fitting(&self, b: StructureId, ns: Vec<String>) -> Option<Vec<String>> {
        match self.ck.st.structures.get(b) {
            Structure::Sig(_, es, ..) if es.len() == ns.len() => Some(ns),
            _ => None,
        }
    }
    /// every list of names under which the signature was written
    fn all_names(&self, b: StructureId) -> Vec<Vec<String>> {
        let mut out: Vec<Vec<String>> = self.ck.st.sig_names.get(&b).cloned().unwrap_or_default();
        if let Some(ns) = self.ck.st.structure_names.get(&b) {
            if !out.contains(ns) {
                out.push(ns.clone());
            }
        }
        out
    }
    /// The names of all entries: those of the expression, and if it gives none,
    /// the only list there is
    fn names_or_only(&self, b: StructureId, written: Option<Vec<String>>) -> R<Vec<String>> {
        if let Some(ns) = written {
            return Ok(ns);
        }
        let mut all = self.all_names(b);
        if all.len() > 1 {
            return Err(format!("the names of the entries are not clear: this signature was written with the names {} and {}. Name it by a let", all[0].join(", "), all[1].join(", ")));
        }
        Ok(all.pop().unwrap_or_default())
    }
    /// The place of the entry `nm` in the signature `b`. If its expression gives
    /// no names, `nm` has to have one place in all the lists under which the
    /// signature was written.
    fn entry_place(&self, b: StructureId, written: &Option<Vec<String>>, nm: &str, read: impl Fn(&[String]) -> Vec<String>) -> R<usize> {
        let place = |ns: &Vec<String>| read(ns).iter().position(|x| x == nm);
        let none = || format!("no entry '{}' in the signature", nm);
        if let Some(ns) = written {
            return place(ns).ok_or_else(none);
        }
        let mut found: Option<usize> = None;
        for i in self.all_names(b).iter().filter_map(place) {
            match found {
                Some(j) if j != i => return Err(format!("entry '{}' names two entries: this signature was written with its names in different orders. Name it by a let", nm)),
                _ => found = Some(i),
            }
        }
        found.ok_or_else(none)
    }
    /// the names of the components of a morphism, or of a lift
    fn comp_names(&self, b: StructureId, all: &[String]) -> Vec<String> {
        let at = |j: usize| all.get(j).cloned().unwrap_or_default();
        self.ck.sig_comps(b).iter().map(|c| match *c {
            crate::starsig::Comp::Part(j) => at(j),
            crate::starsig::Comp::El(j, k) => format!("{}.{}", at(j).trim_end_matches(".E"), ["E", "p", "i", "j"][k]),
        }).collect()
    }
    /// the families and cells of a structure whose parts have these names
    fn note_names(&mut self, b: StructureId, ns: &[String]) {
        for s in self.ck.sig_stars(b) {
            if let StarK::El(v) = s.k {
                let n = ns[s.at as usize].trim_end_matches(".E").to_string();
                self.fams.insert(n, v);
            }
        }
    }

    /// The name of an entry over ⋆ in a list of terms stands for its parts,
    /// and `El(Δ; F)` for the parts of the universal F
    fn parts_of(&self, e: &Expr) -> Option<Vec<Expr>> {
        match e {
            Expr::Id(n, l) if self.lookup(n).is_none() => {
                let of = |ps: &[&str]| -> Vec<Expr> { ps.iter().map(|s| format!("{}.{}", n, s)).filter(|x| self.lookup(x).is_some()).map(|x| Expr::Id(x, *l)).collect() };
                let v = of(&["E", "p", "al", "o", "l", "c", "j", "k"]);
                if v.len() == 8 {
                    return Some(v);
                }
                let v = of(&["m", "c", "i", "j"]);
                if v.len() >= 2 { Some(v) } else { None }
            }
            Expr::App(f, g, l) if f == "El" && g.len() == 2 && g[1].len() == 1 => {
                let Expr::Id(n, _) = &g[1][0] else { return None };
                Some(["E", "p", "al", "o", "l", "c", "j", "k"].iter().map(|s| {
                    Expr::App(if *s == "E" { "car" } else { "ups" }.into(), vec![g[0].clone(), vec![Expr::Id(format!("{}.{}", n, s), *l)]], *l)
                }).collect())
            }
            _ => None,
        }
    }
    fn with_parts(&self, es: &[Expr]) -> Option<Vec<Expr>> {
        if !es.iter().any(|e| self.parts_of(e).is_some()) {
            return None;
        }
        Some(es.iter().flat_map(|e| self.parts_of(e).unwrap_or_else(|| vec![e.clone()])).collect())
    }

    fn vs_of(opts: &[String]) -> R<Vs> {
        let mut v = Vs { cart: false, before: false };
        for o in opts {
            match o.as_str() {
                "cart" => v.cart = true,
                "before" => v.before = true,
                "cocart" | "after" => {}
                _ => return Err(format!("a family is cart or cocart, and before or after, not '{}'", o)),
            }
        }
        Ok(v)
    }

    /// A family: the name of an entry Fib(X), `El(Δ; F)`, or
    /// `family(N; E, p, α, o, ℓ, c, j₁, j₂; cart, before)`
    fn family(&mut self, e: &Expr) -> R<(TmId, Fam)> {
        let (v, g) = match e {
            Expr::Id(n, _) => {
                let v = *self.fams.get(n).ok_or(format!("'{}' is not the name of a family", n))?;
                let ps = self.parts_of(e).ok_or(format!("the family '{}' is not in scope", n))?;
                (v, self.exprs(&ps)?)
            }
            Expr::App(f, g, _) if f == "El" && g.len() == 2 => {
                let ps = self.parts_of(e).ok_or("El(Δ; F) takes the name of a family in Δ")?;
                let (b, wn) = self.sig_named(&g[0][0])?;
                let Expr::Id(n, _) = &g[1][0] else { unreachable!() };
                let at = Some(self.entry_place(b, &wn, &format!("{}.E", n), |ns| ns.to_vec())?);
                let v = self.ck.sig_stars(b).iter().find_map(|s| match s.k { StarK::El(v) if Some(s.at as usize) == at => Some(v), _ => None });
                (v.ok_or(format!("no family '{}' in the signature", n))?, self.exprs(&ps)?)
            }
            Expr::App(f, g, _) if f == "family" && (g.len() == 2 || g.len() == 3) && g[0].len() == 1 => {
                let opts: Vec<String> = g.get(2).cloned().unwrap_or_default().iter().map(|o| match o { Expr::Id(s, _) => s.clone(), _ => "?".into() }).collect();
                (Self::vs_of(&opts)?, self.exprs(&g[1])?)
            }
            _ => return Err("a family is a name, El(Δ; F), or family(N; E, p, al, o, l, c, j, k; cart, before)".into()),
        };
        if g.len() != 8 {
            return Err(format!("a family is given by its eight entries, not {}", g.len()));
        }
        let n = match e {
            Expr::App(f, a, _) if f == "family" => self.expr(&a[0][0])?,
            _ => self.ck.ends(g[1])?.1,
        };
        self.ck.note_family(n, v, &g);
        Ok((n, Fam::Fib(v, g)))
    }

    /// A term of ⋆: a family over N, or `pull(t; F)` for a map t : S → N
    fn value(&mut self, e: &Expr) -> R<Val> {
        if let Expr::App(f, g, _) = e {
            if f == "fam" {
                if g.len() != 2 || g[0].len() != 1 || g[1].len() != 1 {
                    return Err("fam(S; G) for G := glue S { … }".into());
                }
                let m = self.glue_map_expr(&g[0][0], &g[1][0])?;
                let el = Expr::App("El".into(), vec![g[1].clone(), vec![Expr::Id("F".into(), 0)]], 0);
                return self.value(&Expr::App("pull".into(), vec![vec![m], vec![el]], 0));
            }
            if f == "pull" {
                if g.len() != 2 || g[0].len() != 1 || g[1].len() != 1 {
                    return Err("pull(t; F) for a map t : S -> N and a family F over N".into());
                }
                let mut t = self.expr(&g[0][0])?;
                if self.ck.surface {
                    t = self.ck.idx_map(t, &[])?;
                }
                let (n, f) = self.family(&g[1][0])?;
                return Ok(Val::Pull { s: self.ck.ends(t)?.0, t, n, f });
            }
            if f == "U" {
                if g.len() != 2 || g[0].len() != 1 || g[1].len() != 1 {
                    return Err("U(Z; Δ) for an object Z and a signature Δ over Core(Z)".into());
                }
                let z = self.expr(&g[0][0])?;
                let s = self.ck.core_of(z)?;
                let b = self.structure_of(&g[1][0])?;
                self.ck.struct_starts(b, s)?;
                return Ok(Val::Struct { z, s, b });
            }
        }
        let (n, f) = self.family(e)?;
        Ok(Val::Itself { n, f })
    }

    /// the family over the object x: the one named, or the one in scope
    fn family_over(&mut self, x: TmId, f: Option<&Expr>) -> R<(Vs, TmId, Vec<TmId>)> {
        if let Some(e) = f {
            let (n, Fam::Fib(v, g)) = self.family(e)? else { unreachable!() };
            if n != x {
                return Err(format!("a family over {} is needed, and this one is over {}", self.ck.pp(x), self.ck.pp(n)));
            }
            return Ok((v, x, g));
        }
        let mut names: Vec<String> = self.scopes.iter().flat_map(|s| s.keys()).filter_map(|k| k.strip_suffix(".p").map(|s| s.to_string())).filter(|n| self.fams.contains_key(n)).collect();
        names.sort();
        let mut found = vec![];
        for n in names {
            let Ok((m, Fam::Fib(v, g))) = self.family(&Expr::Id(n.clone(), 0)) else { continue };
            if m == x {
                found.push((n, (v, x, g)));
            }
        }
        match found.len() {
            1 => Ok(found.pop().unwrap().1),
            0 => Err(format!("there is no family over {} here: say which one with `in`", self.ck.pp(x))),
            _ => Err(format!("{} families over {}: say which one with `in`", found.len(), self.ck.pp(x))),
        }
    }

    /// the type of the part i of the entry n over ⋆, and what the entry is
    fn star_ty(&mut self, t: &StarTy, n: &str, i: usize) -> R<(TyId, StarK)> {
        let mut vals = vec![];
        let mut el = None;
        let k = match t {
            StarTy::Fib(x, opts) => {
                let v = Self::vs_of(opts)?;
                vals.push(self.expr(x)?);
                self.fams.insert(n.to_string(), v);
                StarK::El(v)
            }
            StarTy::OverV(d, _, f) | StarTy::OverC(d, _, f) => {
                let dt = self.expr(d)?;
                let td = self.ck.infer(dt)?;
                let (_, x) = self.ck.sig_entry_parts(td)?;
                let fam = self.family_over(x, f.as_ref())?;
                vals.push(dt);
                let k = match t {
                    StarTy::OverV(_, w, _) => {
                        if self.ck.op_parts(td).is_none() {
                            return Err("the value of a cell is over the transport along the cell: write (w, c)".into());
                        }
                        StarK::OverV(self.value(w)?)
                    }
                    StarTy::OverC(_, ws, _) => {
                        if self.ck.op_parts(td).is_some() {
                            return Err("the value of an operation over ⋆ is a term of ⋆".into());
                        }
                        self.ck.star_cell_type(td, fam.0)?;
                        let ws = self.exprs(ws)?;
                        if ws.len() != 2 && ws.len() != 4 {
                            return Err("the value of a cell is (w, c), or (w, c, i, j) for a cell u == v between maps".into());
                        }
                        StarK::OverC(ws[0], ws[1], ws[2..].to_vec())
                    }
                    _ => unreachable!(),
                };
                el = Some(fam);
                k
            }
            StarTy::Cell(eq, f, g) => {
                let (f, g) = (self.value(f)?, self.value(g)?);
                self.star_cells.insert(n.to_string(), (f.clone(), g.clone(), vec![]));
                StarK::Cell(*eq, f, g, vec![])
            }
            StarTy::Cells(r, s) => {
                let get = |me: &Self, r: &str| me.star_cells.get(r).cloned().ok_or(format!("'{}' is not a cell between families", r));
                let ((f, g, mut bs), (f2, g2, bs2)) = (get(self, r)?, get(self, s)?);
                if (&f, &g, &bs) != (&f2, &g2, &bs2) {
                    return Err(format!("the cells {} and {} do not have the same ends", r, s));
                }
                for r in [r, s] {
                    let p = |x: &str| Expr::Id(format!("{}.{}", r, x), 0);
                    bs.push((self.expr(&p("m"))?, self.expr(&p("c"))?));
                }
                self.star_cells.insert(n.to_string(), (f.clone(), g.clone(), bs.clone()));
                StarK::Cell(true, f, g, bs)
            }
            StarTy::Between(f, g, ends) => {
                let (f, g) = (self.value(f)?, self.value(g)?);
                let mut bs = vec![];
                for e in ends.iter().flatten() {
                    bs.push((self.expr(&e[0])?, self.expr(&e[1])?));
                }
                self.star_cells.insert(n.to_string(), (f.clone(), g.clone(), bs.clone()));
                StarK::Cell(true, f, g, bs)
            }
        };
        let at = vals.len();
        for s in &t.parts()[..i] {
            vals.push(self.expr(&Expr::Id(format!("{}.{}", n, s), 0))?);
        }
        Ok((self.ck.star_part_ty(at, &k, el.as_ref(), &vals, i)?, k))
    }

    /// The first or last structure of a signature that has just been elaborated
    fn sig_term(&mut self, last: Option<bool>, es: Vec<Entry>, names: Vec<String>, stars: Vec<Star>) -> R<TmId> {
        let star = self.ck.st.star;
        let c0 = es.iter().position(|e| e.ty == star).ok_or("a signature needs a carrier X : *")? as u32;
        let b = self.ck.sig_mk_star(last == Some(true), es, stars);
        let al = self.ck.st.sig_names.entry(b).or_default();
        if !al.contains(&names) {
            al.push(names.clone());
        }
        self.last_sig_names = names.clone();
        self.ck.st.structure_names.entry(b).or_insert(names);
        let t = self.ck.st.tm(Tm::Sg(SgK::Car(c0), b, vec![]));
        // Any{…} has no table of places: it is a signature only for (mor).
        // `infer` asks for the table at its first or last structure
        if let Err(e) = self.ck.check_structure(b).and_then(|_| if last.is_some() { self.ck.sig_table(b) } else { Ok(()) }) {
            self.refuse(t, star);
            return Err(e);
        }
        Ok(t)
    }

    /// keep a term that the kernel refuses, if it is over the context of the
    /// `fail` item at hand, for the export
    fn refuse(&mut self, t: TmId, ty: TyId) {
        let mut free = vec![];
        self.ck.st.vars_in(t, &mut free);
        self.ck.st.vars_in_ty(ty, &mut free);
        if free.iter().all(|v| self.item_vars.contains(v)) {
            self.pending_reject = Some((self.item_vars.clone(), ty, t));
        }
    }

    fn structure_of(&mut self, e: &Expr) -> R<StructureId> {
        let t = self.expr(e)?;
        match self.ck.st.tmd(t) {
             Tm::Sg(_, b, _) => Ok(*b),
            _ => Err(format!("expected a first or last structure (First{{…}}, Last{{…}} or Lim{{…}}), got {}", self.ck.pp(t))),
        }
    }


    /// The components of a map out of w into a limit, one per entry. A
    /// component that needs its type (S73(a): holes in cones) gets the
    /// type of its entry at w and the components before it.
    fn lim_cone(&mut self, b: StructureId, w: TmId, es_in: &[Expr]) -> R<Vec<TmId>> {
        let es: Vec<TyId> = self.ck.sig_entries(b)?.1.iter().map(|e| e.ty).collect();
        let mut c = vec![w];
        for (j, e) in es_in.iter().enumerate() {
            let want = match es.get(j + 1) {
                Some(&t) if needs_want(e) => {
                    let mut pad = c.clone();
                    pad.resize(es.len(), w);
                    Some(self.ck.st.open_ty(t, &pad))
                }
                _ => None,
            };
            c.push(self.expr_want(e, want)?);
        }
        c.remove(0);
        Ok(c)
    }

    /// A model σ : Δ[A/X] (rec, β and β on cells over an initial model):
    /// entry j has the type Δ gives it over the entries before it, so a hole
    /// there has a known type, and with insertion on a gap to that type is
    /// closed (T₁ under the former, K25).
    fn model_exprs(&mut self, b: StructureId, es_in: &[Expr]) -> R<Vec<TmId>> {
        let es: Vec<TyId> = match self.ck.st.structures.get(b).clone() {

            _ if self.is_first(b) => self.ck.sig_entries(b)?.1.iter().map(|e| e.ty).collect(),
            _ => return self.exprs(es_in),
        };
        // the entries of an Inv or a grpd_k datum in Δ may be left out: they
        // are filled from the datum of the term they are about, as a let's
        // implicit data are
        let data = self.ck.sig_data(b)?;
        let filled = es_in.len() != es.len() && es_in.len() + 2 * data.len() == es.len();
        if es_in.len() != es.len() && !filled {
            return self.exprs(es_in);
        }
        let mut m: Vec<TmId> = vec![];
        let mut given = es_in.iter();
        for j in 0..es.len() {
            if filled {
                if data.iter().any(|x| x.1 + 1 == j) {
                    continue;
                }
                if let Some(&(i, _, lv)) = data.iter().find(|x| x.1 == j) {
                    let t = m[i];
                    let (c, d) = if lv > 0 { self.ck.grpdk_datum_of(t, lv) } else { self.ck.inv_coh(t) }
                        .map_err(|e| format!("a structure of this signature needs the datum of {}: {}", self.ck.pp(t), e))?;
                    m.extend([c, d]);
                    continue;
                }
            }
            let e = given.next().ok_or("internal: model_exprs")?;
            if j == 0 {
                m.push(self.expr(e)?);
                continue;
            }
            // Δ's entry types mention only earlier entries
            let mut pad = m.clone();
            pad.resize(es.len(), m[0]);
            let want = self.ck.st.open_ty(es[j], &pad);
            let mut t = self.expr_want(e, Some(want))?;
            let tt = self.ck.infer(t)?;
            if tt != want {
                t = self.close_gap(t, tt, want)?.0;
            }
            m.push(t);
        }
        Ok(m)
    }

    /// Terms whose types are known one after another: `ty(ts, i)` is the
    /// type of term i, given the terms before it. A hole gets that type, and
    /// with insertion on a term is moved to it. Where the type cannot be
    /// computed the term is read on its own.
    fn exprs_at(&mut self, es: &[Expr], ty: &mut dyn FnMut(&mut Self, &[TmId], usize) -> R<TyId>) -> R<Vec<TmId>> {
        let es = self.with_parts(es).unwrap_or_else(|| es.to_vec());
        let mut out: Vec<TmId> = vec![];
        for (i, e) in es.iter().enumerate() {
            let hole = needs_want(e);
            let want = if hole || self.insert { ty(self, &out, i).ok() } else { None };
            let mut t = self.expr_want(e, want)?;
            if let Some(w) = want.filter(|_| self.insert) {
                let tt = self.ck.infer(t)?;
                if tt != w {
                    t = self.close_gap(t, tt, w)?.0;
                }
            }
            out.push(t);
        }
        Ok(out)
    }

    /// The terms of a structure σ : Δ, each at the type that Δ gives it
    fn structure_exprs(&mut self, b: StructureId, es: &[Expr]) -> R<Vec<TmId>> {
        if !matches!(self.ck.st.structures.get(b), Structure::Sig(..)) {
            return self.exprs(es);
        }
        let tys = self.ck.sig_entries(b)?.1;
        self.exprs_at(es, &mut |me, ts, i| {
            let e = tys.get(i).ok_or("too many terms")?.ty;
            if e == me.ck.st.star {
                return Ok(e);
            }
            // an entry's type mentions earlier entries only
            let mut pad = ts.to_vec();
            pad.resize(tys.len(), *ts.first().ok_or("no carrier")?);
            Ok(me.ck.st.open_ty(e, &pad))
        })
    }

    fn exprs(&mut self, es: &[Expr]) -> R<Vec<TmId>> {
        if let Some(l) = self.with_parts(es) {
            return l.iter().map(|e| self.expr(e)).collect();
        }
        es.iter().map(|e| self.expr(e)).collect()
    }

    pub fn expr(&mut self, e: &Expr) -> R<TmId> {
        match e {
            Expr::Id(n, line) => {
                if let Some(t) = self.lookup(n) {
                    return Ok(t);
                }
                // `t.fill`, `t.ctr` of a `Trunc(C, n)` binder t: notation for
                // the filler and the centre derived from its entries (§9)
                if let Some(base) = n.strip_suffix(".fill").or_else(|| n.strip_suffix(".ctr")) {
                    if let Some(Tm::Var(sv)) = self.lookup(&format!("{}.s", base)).map(|t| self.ck.st.tmd(t).clone()) {
                        if let Some((cv, m, _)) = self.ck.fill_of.get(&sv).copied() {
                            let c = self.ck.st.var(cv);
                            let (f, ct) = self.ck.trunc_witness(c, m).map_err(|e| format!("line {}: {}", line, e))?;
                            return if n.ends_with(".fill") { Ok(f) } else { ct.ok_or(format!("line {}: no centre: {} is the datum of trunc {}", line, base, m)) };
                        }
                    }
                }
                if let Some(m) = self.notation.get(n) {
                    return Err(format!("line {}: {}", line, m));
                }
                match self.defs.get(n) {
                    Some(Def::Let { params, body, .. }) if params.is_empty() => {
                        let b = *body;
                        self.ck.fold.entry(b).or_insert((n.to_string(), vec![]));
                        Ok(b)
                    }
                    Some(Def::Head { head, .. }) if self.ck.st.ctxs.get(self.ck.st.heads.get(*head).ctx).len() == 0 => {
                        Err(format!("line {}: empty head", line))
                    }
                    Some(_) => Err(format!("line {}: '{}' needs arguments", line, n)),
                    None => Err(match self.notation.get(n) {
                        Some(m) => format!("line {}: {}", line, m),
                        None => format!("line {}: unknown name '{}'", line, n),
                    }),
                }
            }
            Expr::Lim(ctx, args) => {
                if ctx.iter().any(|b| matches!(b.ty, Type::Datum(..))) {
                    return Err("Lim{ Θ | θ }: the cells of a cone over Θ are lax; for an invertible one write the cone as Last{…} with an entry of type ≡ (sheet §6, lim^μ)".into());
                }
                let (es, names, _) = self.closed_ctx(ctx, true)?;
                let th = self.exprs(args)?;
                if th.len() != es.len() {
                    return Err(format!("Lim{{ Θ | θ }}: {} entries and {} terms", es.len(), th.len()));
                }
                let c = self.ck.st.ctxs.intern(es.clone());
                self.ck.st.name_ctx(c, names.clone());
                self.ck.check_sub(c, &th)?;
                let b = self.ck.cone_structure_of(&es, &th, &names)?;
                Ok(self.ck.st.tm(Tm::Sg(SgK::Car(0), b, vec![])))
            }
            Expr::Sig(last, ctx) => {
                self.scopes.push(HashMap::new());
                let saved_notation = self.notation.clone();
                // `(g : Grpd(X, 1))` at a carrier X stands for its two entries
                let saved_here = std::mem::replace(&mut self.datum_here, true);
                let res = (|| -> R<(Vec<Entry>, Vec<String>, Vec<Star>)> {
                    let mut es = vec![];
                    let mut stars = vec![];
                    let mut names = vec![];
                    let mut vs: Vec<VarId> = vec![];
                    // the generic entries that stand for vs (indexnf.rs)
                    let mut gen: Vec<VarId> = vec![];
                    for b in ctx {
                        for n in &b.names {
                            let ty = match &b.ty {
                                Type::Part(t, n, i) => {
                                    let (ty, k) = self.star_ty(t, n, *i)?;
                                    if *i == 0 {
                                        stars.push(Star { at: es.len() as u32, k: self.ck.st.close_star(&k, &vs) });
                                    }
                                    ty
                                }
                                t => self.ty(t)?,
                            };
                            let ty = if self.ck.surface && !matches!(b.ty, Type::Part(..)) {
                                self.index_entry_ty(ty, &vs, &mut gen)?
                            } else { ty };
                            // sheet §6: in a first signature an entry with a `lim`
                            // target is notation for the entries of a map into it
                            if *last == Some(false) && !matches!(b.ty, Type::Part(..) | Type::Datum(..)) {
                                let tgt = match &b.ty {
                                    Type::Arr(_, t) | Type::Multi(_, t) => Some(t),
                                    _ => None,
                                };
                                if let Some(t) = self.lim_expand(n, ty, tgt, &mut es, &mut names, &mut vs)? {
                                    if let Some(t) = t {
                                        self.bind(n, t)?;
                                    }
                                    continue;
                                }
                            }
                            let v = self.ck.st.fresh_var(n, ty);
                            let t = self.ck.st.var(v);
                            self.bind(n, t)?;
                            es.push(Entry { ty: self.ck.st.close_ty(ty, &vs) });
                            names.push(n.clone());
                            vs.push(v);
                        }
                    }
                    Ok((es, names, stars))
                })();
                self.notation = saved_notation;
                self.datum_here = saved_here;
                self.scopes.pop();
                let (es, names, stars) = res?;
                self.sig_term(*last, es, names, stars)
            }
            Expr::Glue(b, cl, line) => {
                let r = self.glue_entries(b, cl).and_then(|(es, names, stars)| self.sig_term(Some(false), es, names, stars));
                r.map_err(|e| if e.starts_with("line ") { e } else { format!("line {}: {}", line, e) })
            }
            Expr::Draw(h, rows, line) => self.draw_expr(*h, rows, *line, None),
            Expr::Drag(line) if self.lookup("drag").is_some() || self.defs.contains_key("drag") => self.expr(&Expr::Id("drag".into(), *line)),
            Expr::Drag(line) => Err(format!("line {}: drag needs a known type, from one layout to another", line)),
            Expr::SgF(kw, d, lists, binders, cty) => self.sg_form(kw, d, lists, binders, cty),
            Expr::Sub(n, args, line) => {
                if let Some(m) = self.notation.get(n) {
                    return Err(format!("line {}: {}", line, m));
                }
                let args = self.exprs(args)?;
                match self.defs.get(n) {
                    Some(Def::Head { head, .. }) => Ok(self.ck.st.tm(Tm::Coh(*head, args))),
                    Some(Def::Let { params, body, .. }) => {
                        let params = params.clone();
                        if params.len() != args.len() {
                            return Err(format!("line {}: {} takes {} arguments", line, n, params.len()));
                        }
                        let map: HashMap<VarId, TmId> = params.iter().copied().zip(args).collect();
                        let body = *body;
                        if params.iter().all(|p| map.get(p) == Some(&self.ck.st.var(*p))) {
                            return Ok(body);
                        }
                        let mut memo = HashMap::new();
                        let r = self.ck.st.subst_tm(body, &map, &mut memo);
                        self.ck.renorm(r)
                    }
                    None => Err(match self.notation.get(n) {
                        Some(m) => format!("line {}: {}", line, m),
                        None => format!("line {}: unknown name '{}'", line, n),
                    }),
                }
            }
            Expr::Hole(line) => Err(format!(
                "line {}: a hole needs a known type here: put it where the type is given (a check, a let with a type) or in an argument of a coherence whose type the other arguments fix",
                line
            )),
            Expr::Match(_, _, line) => Err(format!("line {}: match needs the type of the map (B -> A): give it", line)),
            Expr::App(n, _, line) if n == "rw" => Err(format!("line {}: rw needs its goal: put it where the type is given (a check, a let with a type, an argument whose type the others fix)", line)),
            Expr::App(n, g, line) if !matches!(n.as_str(), "El" | "carry" | "carryc" | "carryid" | "Tot" | "tmap" | "pull") && g.iter().any(|xs| self.with_parts(xs).is_some()) => {
                let g = g.iter().map(|xs| self.with_parts(xs).unwrap_or_else(|| xs.clone())).collect();
                self.expr(&Expr::App(n.clone(), g, *line))
            }
            Expr::App(n, groups, line) => self.app(n, groups, *line).map_err(|e| {
                if e.starts_with("line ") { e } else { format!("line {}: {}", line, e) }
            }),
        }
    }

    fn app(&mut self, n: &str, g: &[Vec<Expr>], _line: usize) -> R<TmId> {
        let one = |g: &[Vec<Expr>], k: usize| -> R<()> {
            if g.len() != k {
                Err(format!("{} takes {} ';'-separated groups", n, k))
            } else {
                Ok(())
            }
        };
        match n {
            "inv_l" | "inv_r" | "inv_lam" | "inv_rho" => {
                one(g, 1)?;
                let x = self.expr(&g[0][0])?;
                let k = match n {
                    "inv_l" => DesKind::L,
                    "inv_r" => DesKind::R,
                    "inv_lam" => DesKind::Lam,
                    _ => DesKind::Rho,
                };
                return Ok(self.ck.des(k, x)?);
            }
            // refl(a) and |c| = abs(c): definitions, each a coherence
            // (notes/invertible-cells-by-coherence.md §2)
            "refl" | "abs" => {
                one(g, 1)?;
                let x = self.expr(&g[0][0])?;
                return if n == "abs" { self.ck.coh_abs(x) } else { self.ck.refl(x) };
            }
            // §2.1 (eqv) with two inverses: eqv(t, s, l, s', r) : x ≡ y and
            // eqvo(t, s, l, s', r) : |eqv(…)| ≡ t
            "eqv" | "eqvo" => {
                let xs: Vec<&Expr> = g.iter().flatten().collect();
                if xs.len() != 5 {
                    return Err(format!("{}(t, s, l, s', r) takes five arguments", n));
                }
                let mut v = vec![];
                for x in xs {
                    v.push(self.expr(x)?);
                }
                return self.ck.eqv_op(v[0], v[1], v[2], v[3], v[4], n == "eqvo");
            }
            // chapter 8 (multimaps)
            "tensor" | "lres" | "rres" | "mpair" | "evl" | "evr" | "tt" => {
                let k = match n {
                    "tensor" => Mm::Tensor,
                    "lres" => Mm::LRes,
                    "rres" => Mm::RRes,
                    "mpair" => Mm::Pair,
                    "evl" => Mm::EvL,
                    "evr" => Mm::EvR,
                    _ => Mm::Tt,
                };
                one(g, 1)?;
                let a = self.exprs(&g[0])?;
                return Ok(self.ck.st.tm(Tm::MM(k, a)));
            }
            "lst" => {
                let a = if g.is_empty() { vec![] } else { self.exprs(&g[0])? };
                return Ok(self.ck.st.tm(Tm::MM(Mm::Lst, a)));
            }
            "mcomp" => {
                one(g, 2)?;
                let mut a = vec![self.expr(&g[0][0])?];
                // `_` is an empty slot: this input of f is left alone
                let empty = |e: &Expr| matches!(e, Expr::Id(x, _) if x == "_");
                let mut ins = vec![];
                if g[1].iter().any(empty) {
                    let mut t = self.ck.infer(a[0])?;
                    ins = loop {
                        match (self.ck.op_parts(t), self.ck.st.tyd(t)) {
                            (Some((ins, _)), _) => break ins,
                            (_, Ty::Arr(b, ..) | Ty::Gap(_, b, ..)) => t = *b,
                            _ => return Err("mcomp: `_` is an input of a multimap".into()),
                        }
                    };
                    if ins.len() != g[1].len() {
                        return Err(format!("mcomp: f has {} inputs, given {} arguments", ins.len(), g[1].len()));
                    }
                }
                for (i, e) in g[1].iter().enumerate() {
                    a.push(if empty(e) { self.ck.slot(ins[i])? } else { self.expr(e)? });
                }
                // K-I23: a unary mcomp is surface syntax for the canonical
                // composite (spec §8.0: maps are the arity-1 multimaps), so
                // the kernel term keeps one spelling: mcomp(g; f) is
                // comp(f, g), mcomp(α; f) is f ◃ α, mcomp(g; α) is α ▹ g.
                if a.len() == 2 {
                    if let Some(t) = self.unary_mcomp(a[0], a[1])? {
                        return Ok(t);
                    }
                }
                return Ok(self.ck.st.tm(Tm::MM(Mm::Comp, a)));
            }
            // the residual case of sheet §6: rescell(l; σ) : [σ] ; υ ≡ σ, [σ] = cutc(l; σ)
            "rescell" => {
                one(g, 2)?;
                let row = match &g[0][0] {
                    Expr::Id(r, _) if r == "l" => Row::L,
                    Expr::Id(r, _) if r == "r" => Row::R,
                    _ => return Err("rescell(ROW; σ): ROW is l or r".into()),
                };
                let s = self.expr(&g[1][0])?;
                let t = self.ck.st.tm(Tm::Res(ResK::Cell(row), vec![s]));
                self.ck.infer(t)?;
                return Ok(t);
            }
            // tcut(s) : [T; Z, b] → [T; Z, c] for s : b → c
            // between multimaps (W⃗ ▸ Z), T := First{ (X : *) (m : (W⃗ ▸ X)) },
            // derived through the residual (curry, lift, evaluate)
            "tcut" => {
                one(g, 1)?;
                let sc = self.expr(&g[0][0])?;
                let st = self.ck.infer(sc)?;
                let (mty, _, _) = self.ck.cell_parts(st, "tcut")?;
                let (ws, _) = self.ck.op_parts(mty).ok_or("tcut: a cell between multimaps")?;
                let (tb, _, _) = self.ck.ac_tsig(&ws)?;
                return Ok(self.ck.ac_cut(tb, sc)?.0);
            }
            "cutc" | "cute" => {
                one(g, 2)?;
                let row = match &g[0][0] {
                    Expr::Id(r, _) => parse_row(r).ok_or(format!("unknown row '{}' (l, r, pairN, unitN)", r))?,
                    _ => return Err("cutc(ROW; b): ROW is l, r, pairN or unitN".into()),
                };
                let b = self.expr(&g[1][0])?;
                // C-1: at the residual rows, ε is |rescell|, the arrow of the
                // sheet's ≡ cell [σ] ; υ ≡ σ, not a primitive
                if n == "cute" && matches!(row, Row::L | Row::R) {
                    let c = self.ck.st.tm(Tm::Res(ResK::Cell(row), vec![b]));
                    self.ck.infer(c)?;
                    return self.ck.coh_abs(c);
                }
                let k = if n == "cutc" { Mm::CutC(row) } else { Mm::CutE(row) };
                return Ok(self.ck.st.tm(Tm::MM(k, vec![b])));
            }
            // sheet §6 (form): the carrier U at X, and υ at an entry e
            "car" | "ups" => {
                one(g, 2)?;
                let (b, wn) = self.sig_named(&g[0][0])?;
                let nm = match &g[1][0] {
                    Expr::Id(s, _) => s.clone(),
                    _ => return Err(format!("{}(Δ; x) takes the name of an entry of Δ", n)),
                };
                if !matches!(self.ck.st.structures.get(b), Structure::Sig(..)) {
                    return Err(format!("{}(Δ; x) is for signatures First{{…}} and Last{{…}}", n));
                }
                let j = self.entry_place(b, &wn, &nm, |ns| ns.to_vec())? as u32;
                let k = if n == "car" { SgK::Car(j) } else { SgK::Up(j) };
                let t = self.ck.st.tm(Tm::Sg(k, b, vec![]));
                self.ck.infer(t)?;
                return Ok(t);
            }
            // sheet §6 (lift): liftS(Δ; σ⃗; e) is [σ] at entry e (lift is FULL-lift until item 5)
            // sheet §6 (arrow), j = 0: dlift(p, q, r) is [p, q, r]; dlift0, dlift1, dlifti its cells
            "dlift" | "dlift0" | "dlift1" | "dlifti" => {
                let xs: Vec<Expr> = g.iter().flatten().cloned().collect();
                if xs.len() != 3 && xs.len() != 5 {
                    return Err(format!("{}(p, q, r), or {}(s, t, p, q, r) at j = 1", n, n));
                }
                let a = self.exprs(&xs)?;
                let bi = self.ck.interval()?;
                let k = match n { "dlift" => SgK::ArrL, "dlift0" => SgK::ArrK0, "dlift1" => SgK::ArrK1, _ => SgK::ArrKi };
                let t = self.ck.st.tm(Tm::Sg(k, bi, a));
                self.ck.infer(t)?;
                return Ok(t);
            }
            // dmove(s, t, p, q, r; c, κ₀, κ₁): c[i] moved along κ₀ and κ₁, at j = 1
            "dmove" => {
                one(g, 2)?;
                let f = self.exprs(&g[0])?;
                let c = self.exprs(&g[1])?;
                if f.len() != 5 || c.len() != 3 {
                    return Err("dmove(s, t, p, q, r; c, κ₀, κ₁)".into());
                }
                return self.ck.arrow_move1(&f, c[0], c[1], c[2]);
            }
            // dcyl(x) = x[i], the cell of x and the arrow of I (sheet §6)
            "dcyl" => {
                let xs: Vec<Expr> = g.iter().flatten().cloned().collect();
                if xs.len() != 1 {
                    return Err("dcyl(x)".into());
                }
                let a = self.exprs(&xs)?;
                return self.ck.dcyl(a[0]);
            }
            "gmv" => {
                let xs: Vec<Expr> = g.iter().flatten().cloned().collect();
                if xs.len() != 4 {
                    return Err("gmv(c, e, κ₀, κ₁)".into());
                }
                let a = self.exprs(&xs)?;
                return self.ck.gen_move_c(a[0], a[1], a[2], a[3]);
            }
            // dmv(c, κ₀, κ₁): c[i] moved, the frame read off c
            "dmv" => {
                let xs: Vec<Expr> = g.iter().flatten().cloned().collect();
                if xs.len() != 3 {
                    return Err("dmv(c, κ₀, κ₁)".into());
                }
                let a = self.exprs(&xs)?;
                return self.ck.arrow_move_c(a[0], a[1], a[2]);
            }
            // gcyl(x, e) = x[e]: a cell x in the gap before an input J (or a
            // multimap with input J) and a cell e : a → b of points of J
            "gcyl" => {
                let xs: Vec<Expr> = g.iter().flatten().cloned().collect();
                if xs.len() != 2 {
                    return Err("gcyl(x, e)".into());
                }
                let a = self.exprs(&xs)?;
                return self.ck.gcyl(a[0], a[1]);
            }
            // mv(m, k_a, k_b): m : a → b moved along k_a : a ≡ a′ and k_b : b ≡ b′
            "mv" => {
                let xs: Vec<Expr> = g.iter().flatten().cloned().collect();
                if xs.len() != 3 {
                    return Err("mv(m, k_a, k_b)".into());
                }
                let a = self.exprs(&xs)?;
                return self.ck.mv(a[0], a[1], a[2]);
            }
            // the interval I = ⟦D¹⟧ and its entries
            "Interval" => {
                let bi = self.ck.interval()?;
                return Ok(self.ck.st.tm(Tm::Sg(SgK::Car(0), bi, vec![])));
            }
            // β and η of a cone as the
            // sheet's terms. betaSE/etaSE are the cells of type ≡, betaS,
            // betaS' and etaS the cells → they give
            "betaS" | "betaS'" | "betaSE" | "etaS" | "etaSE" => {
                let (b, wn) = self.sig_named(&g[0][0])?;
                if n.starts_with("beta") {
                    one(g, 3)?;
                    let sg = self.structure_exprs(b, &g[1])?;
                    let nm = match g[2].first() {
                        Some(Expr::Id(s, _)) => s.clone(),
                        _ => return Err("betaS(Δ; σ⃗; e) takes the name of an entry of Δ".into()),
                    };
                    let j = self.entry_place(b, &wn, &nm, |ns| ns.to_vec())?;
                    // at a map of another cone, and else for the cones of cone.rs
                    let e = if self.is_cone(b) || self.is_acone(b) || self.ck.cone_legs_at(b, j).is_none() { self.ck.cone_beta_eq(b, &sg, j)? } else { self.ck.cone_beta1(b, &sg, j)? };
                    return match n {
                        "betaSE" => Ok(e),
                        "betaS" => self.ck.coh_abs(e),
                        _ => {
                            let s = self.ck.esym1(e)?;
                            self.ck.coh_abs(s)
                        }
                    };
                }
                one(g, 2)?;
                let h = self.expr(&g[1][0])?;
                let e = self.ck.cone_eta_eq(b, h)?;
                return if n == "etaSE" { Ok(e) } else { self.ck.coh_abs(e) };
            }
            // the components of 1_σ: oneS(Δ; σ⃗; e)
            "oneS" => {
                one(g, 3)?;
                let (b, wn) = self.sig_named(&g[0][0])?;
                let sg = self.structure_exprs(b, &g[1])?;
                self.ck.sig_structure(b, &sg, "oneS(Δ; σ⃗; e)")?;
                let Some(Expr::Id(nm, _)) = g[2].first() else { return Err("oneS(Δ; σ⃗; e) takes the name of an entry of Δ".into()) };
                let j = self.entry_place(b, &wn, nm, |ns| self.comp_names(b, ns))?;
                let t = self.ck.sig_id(b, &sg)?[j];
                self.ck.infer(t)?;
                return Ok(t);
            }
            "liftS" => {
                let (b, wn) = self.sig_named(&g[0][0])?;
                if !matches!(self.ck.st.structures.get(b), Structure::Sig(..)) {
                    return Err("liftS(Δ; σ⃗; e) is for signatures First{…} and Last{…}".into());
                }
                let sg = self.structure_exprs(b, &g[1])?;
                let nm = match g[2].first() {
                    Some(Expr::Id(s, _)) => s.clone(),
                    _ => return Err("liftS(Δ; σ⃗; e) takes the name of an entry of Δ".into()),
                };
                let j = self.entry_place(b, &wn, &nm, |ns| self.comp_names(b, ns))? as u32;
                let t = self.ck.st.tm(Tm::Sg(SgK::Lift(j), b, sg));
                self.ck.infer(t)?;
                return Ok(t);
            }
            // terms of ⋆ (sheet §8): the total object of w and its map
            "gluemap" => {
                one(g, 2)?;
                let m = self.glue_map_expr(&g[0][0], &g[1][0])?;
                return self.expr(&m);
            }
            "Tot" | "tmap" => {
                one(g, 1)?;
                let w = self.value(&g[0][0])?;
                return if n == "Tot" { self.ck.val_total(&w) } else { self.ck.val_map(&w) };
            }
            // carry(r; F): r ▹ F for a cell r into the base of F (sheet §7): the map
            // from the pullback, and its cell over the base
            // carryid(r; F) is the second part of the value of 1 : r ≡ r, over
            // refl(carry(r; F))
            // a cell of any shape between maps, after or before a map
            "whiskl" | "whiskr" => {
                one(g, 2)?;
                let (x, y) = (self.expr(&g[0][0])?, self.expr(&g[1][0])?);
                return if n == "whiskl" { self.ck.whisk1(y, x, true) } else { self.ck.whisk1(x, y, false) };
            }
            "based" => {
                one(g, 2)?;
                let (w, o) = (self.expr(&g[0][0])?, self.expr(&g[1][0])?);
                let to = self.ck.infer(o)?;
                let Ty::Eqv(_, _, q) = self.ck.st.tyd(to).clone() else { return Err("based(w; o) takes a cell o : f == q".into()) };
                return self.ck.based(w, q, o);
            }
            "carry" | "carryc" | "carryid" => {
                one(g, 2)?;
                let r = self.expr(&g[0][0])?;
                let tr = self.ck.infer(r)?;
                let x = self.ck.sig_entry_parts(tr)?.1;
                let (v, _, f) = self.family_over(x, g[1].first())?;
                self.ck.star_cell_type(tr, v)?;
                let t = self.ck.transport(v, &f, r)?;
                return match n {
                    "carry" => Ok(t.t),
                    "carryc" => Ok(t.s),
                    _ => self.ck.conb_pt(false, t.t, t.s_ty, t.s),
                };
            }
            // E ×_X S for p : E → X and f : S → X, a last structure with the
            // entries W, e, s, i
            "Pb" => {
                one(g, 1)?;
                let a = self.exprs(&g[0])?;
                if a.len() != 2 {
                    return Err("Pb(p, f)".into());
                }
                if self.ck.surface {
                    let (p, f) = (self.ck.idx_map(a[0], &[])?, self.ck.idx_map(a[1], &[])?);
                    return self.ck.pull(p, f);
                }
                return self.ck.pull(a[0], a[1]);
            }
            "pi" => {
                one(g, 2)?;
                let (b, wn) = self.sig_named(&g[0][0])?;
                let gname = match &g[1][0] {
                    Expr::Id(s, _) => s.clone(),
                    _ => return Err("pi(B; g) takes the name of a diagram entry".into()),
                };
                if self.ck.is_lim(b) {
                    let j = self.cone_entry(b, &wn, &g[1][0])?;
                    return Ok(self.ck.st.tm(Tm::Sg(SgK::Up(j as u32), b, vec![])));
                }
                let _ = gname;
                return Err("pi(B; g): B is not a cone of the sheet".into());
            }
            "rec" => {
                one(g, 2)?;
                let b = self.structure_of(&g[0][0])?;
                if self.is_first(b) {
                    let m = self.model_exprs(b, &g[1])?;
                    return self.ck.mf_rec(b, &m);
                }
                return Err("rec(B; model): B is not a first structure of the sheet".into());
            }
            "Lam" => {
                one(g, 3)?;
                let (b, wn) = self.sig_named(&g[0][0])?;
                let w = self.expr(&g[1][0])?;
                if self.ck.is_lim(b) {
                    let mut sg = vec![w];
                    sg.extend(self.lim_cone(b, w, &g[2])?);
                    let t = self.ck.st.tm(Tm::Sg(SgK::Lift(0), b, sg));
                    self.ck.infer(t)?;
                    return Ok(t);
                }
                if self.is_first(b) {
                    one(g, 3)?;
                    let c = self.under_first(b, &wn, &g[2])?;
                    if c.len() != 1 {
                        return Err("Λ over a first structure: one body".into());
                    }
                    return self.ck.mf_lam(b, w, c[0]);
                }
                return Err("Lam(B; W; c): B is not a structure of the sheet".into());
            }
            "beta" | "beta'" => {
                let inv = n == "beta'";
                let (b, wn) = self.sig_named(&g[0][0])?;
                if self.ck.is_lim(b) {
                    one(g, 4)?;
                    let mut sg = vec![self.expr(&g[1][0])?];
                    sg.extend(self.exprs(&g[2])?);
                    let j = self.cone_entry(b, &wn, &g[3][0])?;
                    let e = if self.ck.cone_legs_at(b, j).is_none() {
                        if !self.is_acone(b) {
                            return Err("β at a cell entry: built for cones whose cells are lax arrows of the diagram".into());
                        }
                        self.ck.ac_beta_arrow(b, &sg, j)?
                    } else {
                        self.ck.cone_beta_eq(b, &sg, j)?
                    };
                    let e = if inv { self.ck.mf_esym(e)? } else { e };
                    return self.ck.coh_abs(e);
                }
                if self.is_first(b) {
                    one(g, 4)?;
                    let m = self.model_exprs(b, &g[1])?;
                    let c = self.under_first(b, &wn, &g[3])?;
                    if c.len() != 1 {
                        return Err("β over a first structure: one body".into());
                    }
                    return self.ck.mf_beta(b, &m, c[0], inv);
                }
                return Err("beta: B is not a structure of the sheet".into());
            }
            // betaCE is the ≡ whose |-| betaC is (as betaSE is to betaS)
            "betaC" | "betaC'" | "betaCE" => {
                let inv = n == "betaC'";
                let (b, wn) = self.sig_named(&g[0][0])?;
                if self.is_first(b) && n == "betaCE" {
                    return Err("betaCE: B is not a cone of the sheet".into());
                }
                if self.is_first(b) {
                    // betaC(N; σ; W; l) at a cell entry l
                    one(g, 4)?;
                    let m = self.model_exprs(b, &g[1])?;
                    let _w = self.expr(&g[2][0])?;
                    // or at the identity cell id2(c) of a body c
                    if !matches!(&g[3][0], Expr::Id(..)) {
                        let l = self.under_first(b, &wn, &g[3])?;
                        let c = match self.ck.st.tmd(l[0]).clone() {
                            Tm::Coh(h, a) if l.len() == 1 && h == self.ck.canon["id1"] => *a.last().unwrap(),
                            _ => return Err("betaC over a first structure: the body is a cell entry or an identity id2(c) (other bodies: not built)".into()),
                        };
                        return self.ck.mf_betac_id(b, &m, c, inv);
                    }
                    let Expr::Id(en, _) = &g[3][0] else { return Err("betaC over a first structure: the body is a cell entry or an identity id2(c) (other bodies: not built)".into()) };
                    let j = self.entry_place(b, &wn, en, |ns| ns.to_vec()).map_err(|e| format!("betaC over a first structure: the body is a cell entry or an identity id2(c) (other bodies: not built): {}", e))?;
                    return self.ck.mf_betac_entry(b, &m, j, inv);
                }
                {
                    // betaC(L; W; c; c'; m; g), S74(a)
                    one(g, 6)?;
                    let w = self.expr(&g[1][0])?;
                    if self.is_acone(b) {
                        // at a leg of a cone with arrows
                        let c = self.lim_cone(b, w, &g[2])?;
                        let c2 = self.lim_cone(b, w, &g[3])?;
                        let m = self.exprs(&g[4])?;
                        let j = self.cone_entry(b, &wn, &g[5][0])?;
                        let e = self.ck.ac_betac_leg(b, w, &c, &c2, &m, j)?;
                        let e = if inv { self.ck.cone_esym(e)? } else { e };
                        return if n == "betaCE" { Ok(e) } else { self.ck.coh_abs(e) };
                    }
                    if self.is_cone(b) {
                        // item 4: the β cell of (lift→) at a leg
                        let c = self.exprs(&g[2])?;
                        let c2 = self.exprs(&g[3])?;
                        let m = self.cone_legs_want(&g[4], &c, &c2)?;
                        let j = self.cone_entry(b, &wn, &g[5][0])?;
                        let e = self.ck.cone_betac_eq(b, w, &c, &c2, &m, j)?;
                        let e = if inv { self.ck.cone_esym(e)? } else { e };
                        return if n == "betaCE" { Ok(e) } else { self.ck.coh_abs(e) };
                    }
                    return Err("betaC: B is not a cone of the sheet".into());
                }
            }
            "LamCU" | "betaCU" | "etaTri" => {
                // S83: Λ on cells with given ends, LamCU(B; u; u′; m…), its
                // comparison betaCU(B; u; u′; m…; σ… | g), and η's triangle
                // etaTri(B; f; σ… | g), the comparison of η_f's Λ on cells
                let (b, wn) = self.sig_named(&g[0][0])?;
                if self.is_first(b) && n == "etaTri" {
                    if g.len() != 3 || g[1].len() != 1 {
                        return Err("etaTri(N; f; σ)".into());
                    }
                    let f = self.expr(&g[1][0])?;
                    let m = self.exprs(&g[2])?;
                    return self.ck.mf_etatri(b, f, &m);
                }
                if self.is_cone(b) {
                    // item 4: Λ on cells between any maps into a cone, its β
                    // and η's triangle, from (lift→) and (unit)
                    if n == "etaTri" {
                        if g.len() != 3 || g[1].len() != 1 || g[2].len() != 1 {
                            return Err("etaTri(L; f; v)".into());
                        }
                        let f = self.expr(&g[1][0])?;
                        let j = self.cone_entry(b, &wn, &g[2][0])?;
                        let e = self.ck.cone_etatri_eq(b, f, j)?;
                        return self.ck.coh_abs(e);
                    }
                    let want = if n == "LamCU" { 4 } else { 5 };
                    if g.len() != want || g[1].len() != 1 || g[2].len() != 1 {
                        return Err(format!("{}: L; u; u′; components{}", n, if n == "LamCU" { "" } else { "; entry" }));
                    }
                    let u = self.expr(&g[1][0])?;
                    let u2 = self.expr(&g[2][0])?;
                    let legs = self.ck.cone_legs(b).unwrap_or_default();
                    let mut c = vec![];
                    let mut c2 = vec![];
                    for jx in 0..legs.len() {
                        let up = self.ck.st.tm(Tm::Sg(SgK::Up(jx as u32 + 1), b, vec![]));
                        c.push(self.ck.comp(u, up)?);
                        c2.push(self.ck.comp(u2, up)?);
                    }
                    let m = self.cone_legs_want(&g[3], &c, &c2)?;
                    if n == "LamCU" {
                        return self.ck.cone_lamcu(b, u, u2, &m);
                    }
                    let j = self.cone_entry(b, &wn, &g[4][0])?;
                    let e = self.ck.cone_betacu_eq(b, u, u2, &m, j)?;
                    return self.ck.coh_abs(e);
                }
                return Err(format!("{}: B is not a structure of the sheet", n));
            }
            "eta" | "eta'" => {
                one(g, 2)?;
                let b = self.structure_of(&g[0][0])?;
                let f = self.expr(&g[1][0])?;
                return self.ck.eta_s(b, n == "eta'", f);
            }
            "cone" | "cone'" => {
                one(g, 5)?;
                let b = self.structure_of(&g[0][0])?;
                let s = self.exprs(&g[1])?;
                let t = self.exprs(&g[2])?;
                let h = self.expr(&g[3][0])?;
                let cs = self.exprs(&g[4])?;
                if self.is_first(b) {
                    return self.ck.mf_cone(b, &s, &t, h, &cs, n == "cone'");
                }
                let _ = (s, t, h, cs);
                return Err("cone: B is not a first structure of the sheet".into());
            }
            "LamC" => {
                let (b, wn) = self.sig_named(&g[0][0])?;
                if self.is_first(b) {
                    one(g, 3)?;
                    let wt = self.expr(&g[1][0])?;
                    let c = self.under_first(b, &wn, &g[2])?;
                    if c.len() != 1 {
                        return Err("Λ on cells over a first structure: one body".into());
                    }
                    let ups = self.ck.sig_upsilon(b)?;
                    let t = self.ck.mf_inst(b, c[0], &ups)?;
                    let tt = self.ck.infer(t)?;
                    self.ck.mf_lamc_apex(wt, tt)?;
                    return Ok(t);
                }
{
                    one(g, 5)?;
                    let w = self.expr(&g[1][0])?;
                    if self.is_acone(b) {
                        // Λ on cells into a cone with arrows
                        let c = self.lim_cone(b, w, &g[2])?;
                        let c2 = self.lim_cone(b, w, &g[3])?;
                        // each component is elaborated against its type (legs
                        // first), so a hole in it has a known type and a gap
                        // to that type is closed
                        let k = g[4].len();
                        if k != c.len() || k != c2.len() {
                            return Err(format!("Λ on cells into a cone: {} components each", c.len()));
                        }
                        let mut m: Vec<Option<TmId>> = vec![None; k];
                        let mut order: Vec<usize> = (0..k).filter(|&j| self.ck.cone_legs_at(b, j + 1).is_some()).collect();
                        order.extend((0..k).filter(|&j| self.ck.cone_legs_at(b, j + 1).is_none()));
                        for j in order {
                            let want = self.ck.ac_lamc_entry_ty(b, &c, &c2, &m, j)?;
                            let mut t = self.expr_want(&g[4][j], want)?;
                            if let Some(wt) = want {
                                let tt = self.ck.infer(t)?;
                                t = self.close_gap(t, tt, wt)?.0;
                            }
                            m[j] = Some(t);
                        }
                        let m: Vec<TmId> = m.into_iter().map(|x| x.unwrap()).collect();
                        return self.ck.ac_lamc(b, w, &c, &c2, &m);
                    }
                    if self.is_cone(b) {
                        // (lift→) through (lift) in (V, I ▸ –)
                        let c = self.lim_cone(b, w, &g[2])?;
                        let c2 = self.lim_cone(b, w, &g[3])?;
                        let m = self.cone_legs_want(&g[4], &c, &c2)?;
                        return self.ck.cone_lamc(b, w, &c, &c2, &m);
                    }
                    return Err("LamC: B is not a structure of the sheet".into());
                }
            }
            _ => {}
        }
        one(g, 1)?;
        let args = self.exprs(&g[0])?;
        match self.defs.get(n) {
            Some(Def::Head { head, explicit }) => {
                let (head, explicit) = (*head, explicit.clone());
                if args.len() != explicit.len() {
                    return Err(format!("{} takes {} explicit (locally maximal) arguments", n, explicit.len()));
                }
                let hd = self.ck.st.heads.get(head).clone();
                let es = self.ck.st.ctxs.get(hd.ctx).clone();
                let mut sig: Vec<Option<TmId>> = vec![None; es.len()];
                let mut args = args;
                for (k, &v) in explicit.iter().enumerate() {
                    let ta = self.ck.infer(args[k])?;
                    let mut trial = sig.clone();
                    trial[v as usize] = Some(args[k]);
                    match self.match_lvl(es[v as usize].ty, ta, &mut trial) {
                        Ok(()) => sig = trial,
                        Err(e) if !self.insert => return Err(e),
                        Err(e) => {
                            // T₁: the argument disagrees with an earlier one at its
                            // top boundary; compose it with inserted heads
                            // (or further down, and then it is whiskered there first)
                            let a = self.move_arg_low(args[k], es[v as usize].ty, &sig)?;
                            let ta = self.ck.infer(a)?;
                            let want = self.want_ty(es[v as usize].ty, ta, &sig).ok_or(e)?;
                            let a2 = self.ck.coerce(a, ta, want)?;
                            let ta2 = self.ck.infer(a2)?;
                            args[k] = a2;
                            sig[v as usize] = Some(a2);
                            self.match_lvl(es[v as usize].ty, ta2, &mut sig)?;
                        }
                    }
                }
                self.solve_from_types(&es, &mut sig);
                let sig: Vec<TmId> = sig
                    .into_iter()
                    .enumerate()
                    .map(|(i, x)| x.ok_or(format!("cannot infer argument {} of {}", i, n)))
                    .collect::<R<_>>()?;
                Ok(self.ck.st.tm(Tm::Coh(head, sig)))
            }
            Some(Def::Let { params, explicit, body, .. }) => {
                let (params, explicit, body) = (params.clone(), explicit.clone(), *body);
                let nexp = explicit.iter().filter(|x| **x).count();
                if args.len() != nexp {
                    return Err(format!("{} takes {} explicit arguments", n, nexp));
                }
                // Parameters are canonical variables and may occur in the
                // arguments, so matching runs over fresh copies of them.
                let mut ren: HashMap<VarId, TmId> = HashMap::new();
                let mut copy: Vec<VarId> = vec![];
                for p in &params {
                    let vi = self.ck.st.vars[*p as usize].clone();
                    let q = self.ck.st.fresh_var(&vi.name, vi.ty);
                    copy.push(q);
                    let qt = self.ck.st.var(q);
                    ren.insert(*p, qt);
                }
                let mut qsol: HashMap<VarId, TmId> = HashMap::new();
                let metas: Vec<VarId> = copy.iter().zip(&explicit).filter(|(_, e)| !**e).map(|(q, _)| *q).collect();
                let mut k = 0;
                for (i, q) in copy.iter().enumerate() {
                    if explicit[i] {
                        qsol.insert(*q, args[k]);
                        let ta = self.ck.infer(args[k])?;
                        let pt = self.ck.st.vars[params[i] as usize].ty;
                        let mut memo = HashMap::new();
                        let qt = self.ck.st.subst_ty(pt, &ren, &mut memo);
                        self.match_ty(qt, ta, &metas, &mut qsol)?;
                        k += 1;
                    }
                }
                self.trunc_params(&params, &copy, &mut qsol)?;
                let mut sol: HashMap<VarId, TmId> = HashMap::new();
                for (i, p) in params.iter().enumerate() {
                    match qsol.get(&copy[i]) {
                        Some(&t) => {
                            sol.insert(*p, t);
                        }
                        None => return Err(format!("cannot infer parameter {} of {}", self.ck.st.vars[*p as usize].name, n)),
                    }
                }
                self.coerce_args(n, &params, &explicit, &mut sol)?;
                let r = if params.iter().all(|p| sol.get(p) == Some(&self.ck.st.var(*p))) {
                    body
                } else {
                    self.let_at(n, &params, body, &sol)?
                };
                // (a name whose value is its argument would print forever)
                if !args.contains(&r) {
                    self.ck.fold.entry(r).or_insert((n.to_string(), args));
                }
                Ok(r)
            }
            None => Err(match self.notation.get(n) {
                Some(m) => m.clone(),
                None => format!("unknown name '{}'", n),
            }),
        }
    }

    /// T₁ at a declared type: compose with inserted heads, then re-infer
    /// (the kernel re-checks the producer's output).
    fn close_gap(&mut self, t: TmId, tt: TyId, exp: TyId) -> R<(TmId, TyId)> {
        if tt == exp || !self.insert {
            return Ok((t, tt));
        }
        // Q8.3 B: implicit currying, one row step at a time (untrusted; the
        // kernel re-checks the inserted c or r(x))
        if let Some((t2, steps)) = self.ck.curry_path(t, tt, exp, 8)? {
            self.ck.cnt.curried += steps;
            let tt2 = self.ck.infer(t2)?;
            return Ok((t2, tt2));
        }
        if self.ck.st.ty_dim(exp) <= 1 {
            if self.ck.surface {
                if let Some(t2) = self.ck.move_objects(t, tt, exp)? {
                    let tt2 = self.ck.infer(t2)?;
                    return Ok((t2, tt2));
                }
            }
            return Err(format!("type mismatch: {} against {} (no currying step closes it)", self.ck.pp_ty(tt), self.ck.pp_ty(exp)));
        }
        let t2 = self.ck.coerce(t, tt, exp)?;
        let tt2 = self.ck.infer(t2)?;
        Ok((t2, tt2))
    }

    // ---------------------------------------------------------------
    // Surface producers (S73(a)): holes and pattern matching, checked
    // against a known type. Their output is re-checked by the kernel.

    fn app_wants(&self, n: &str, g: &[Vec<Expr>]) -> bool {
        g.len() == 1 && matches!(self.defs.get(n), Some(Def::Head { .. }) | Some(Def::Let { .. })) && g[0].iter().any(needs_want)
    }

    /// `eta(B; ?)` / `eta'(B; ?)` at an argument position of type p whose
    /// target (resp. source) level is already fixed: the map is that end.
    fn eta_end_hole(&mut self, e: &Expr, p: TyId, sig: &[Option<TmId>]) -> Option<TmId> {
        let Expr::App(n, g, _) = e else { return None };
        if !(n == "eta" || n == "eta'") || g.len() != 2 || g[1].len() != 1 || !matches!(g[1][0], Expr::Hole(_)) {
            return None;
        }
        let Ty::Arr(_, s, t) = self.ck.st.tyv(p) else { return None };
        let lv = if n == "eta'" { s } else { t };
        let Tm::Lvl(i) = self.ck.st.tmd(lv).clone() else { return None };
        let end = sig.get(i as usize).copied().flatten()?;
        let b = self.structure_of(&g[0][0]).ok()?;
        self.ck.cnt.holes += 1;
        self.ck.eta_s(b, n == "eta'", end).ok()
    }

    /// A let definition applied to arguments some of which need their type:
    /// as for heads, with the parameters solved by matching the argument
    /// types and the body's type against the expected type.
    fn app_let_want(&mut self, n: &str, g: &[Expr], line: usize, want: Option<TyId>) -> R<TmId> {
        let at = |e: String| if e.starts_with("line ") { e } else { format!("line {}: {}", line, e) };
        let (params, explicit, body) = match self.defs.get(n) {
            Some(Def::Let { params, explicit, body, .. }) => (params.clone(), explicit.clone(), *body),
            _ => unreachable!(),
        };
        let nexp = explicit.iter().filter(|x| **x).count();
        if g.len() != nexp {
            return Err(at(format!("{} takes {} explicit arguments", n, nexp)));
        }
        let mut ren: HashMap<VarId, TmId> = HashMap::new();
        let mut copy: Vec<VarId> = vec![];
        for p in &params {
            let vi = self.ck.st.vars[*p as usize].clone();
            let q = self.ck.st.fresh_var(&vi.name, vi.ty);
            copy.push(q);
            let qt = self.ck.st.var(q);
            ren.insert(*p, qt);
        }
        let mut qsol: HashMap<VarId, TmId> = HashMap::new();
        // the explicit argument of each parameter position
        let mut argof: Vec<Option<usize>> = vec![None; params.len()];
        let mut k = 0;
        for i in 0..params.len() {
            if explicit[i] {
                argof[i] = Some(k);
                k += 1;
            }
        }
        let mut done = vec![false; params.len()];
        // a type that mentions an argument still to come may not match yet
        // (inside a signature nothing is solved): it is matched again later
        let mut late: Vec<(TyId, TyId)> = vec![];
        for i in 0..params.len() {
            let Some(k) = argof[i] else { continue };
            if needs_want(&g[k]) {
                continue;
            }
            let t = self.expr(&g[k]).map_err(at)?;
            let ta = self.ck.infer(t).map_err(at)?;
            qsol.insert(copy[i], t);
            let pt = self.ck.st.vars[params[i] as usize].ty;
            let mut memo = HashMap::new();
            let qt = self.ck.st.subst_ty(pt, &ren, &mut memo);
            self.match_or_defer(qt, ta, &copy, &mut qsol, &mut late).map_err(at)?;
            done[i] = true;
        }
        if let Some(w) = want {
            let bt = self.ck.infer(body).map_err(at)?;
            let mut memo = HashMap::new();
            let qt = self.ck.st.subst_ty(bt, &ren, &mut memo);
            let mut trial = qsol.clone();
            if self.match_ty(qt, w, &copy, &mut trial).is_ok() {
                qsol = trial;
            }
        }
        loop {
            let mut progress = false;
            for i in 0..params.len() {
                let Some(k) = argof[i] else { continue };
                if done[i] {
                    continue;
                }
                let pt = self.ck.st.vars[params[i] as usize].ty;
                let mut memo = HashMap::new();
                let qt = self.ck.st.subst_ty(pt, &ren, &mut memo);
                let mut memo = HashMap::new();
                let wt = self.ck.st.subst_ty(qt, &qsol, &mut memo);
                if self.ty_mentions(wt, &copy) {
                    continue;
                }
                let t = self.expr_want(&g[k], Some(wt)).map_err(at)?;
                let ta = self.ck.infer(t).map_err(at)?;
                qsol.insert(copy[i], t);
                self.match_or_defer(qt, ta, &copy, &mut qsol, &mut late).map_err(at)?;
                for (p, a) in std::mem::take(&mut late) {
                    self.match_or_defer(p, a, &copy, &mut qsol, &mut late).map_err(at)?;
                }
                done[i] = true;
                progress = true;
            }
            if !progress {
                for i in 0..params.len() {
                    let Some(k) = argof[i] else { continue };
                    if done[i] {
                        continue;
                    }
                    if let Ok(t) = self.expr_want(&g[k], None) {
                        let ta = self.ck.infer(t).map_err(at)?;
                        qsol.insert(copy[i], t);
                        let pt = self.ck.st.vars[params[i] as usize].ty;
                        let mut memo = HashMap::new();
                        let qt = self.ck.st.subst_ty(pt, &ren, &mut memo);
                        self.match_or_defer(qt, ta, &copy, &mut qsol, &mut late).map_err(at)?;
                        done[i] = true;
                        progress = true;
                        break;
                    }
                }
            }
            if !progress {
                break;
            }
        }
        if (0..params.len()).any(|i| argof[i].is_some() && !done[i]) {
            return Err(at(format!(
                "cannot determine the type of a hole or match in the arguments of {}: the other arguments{} do not fix it",
                n,
                if want.is_some() { " and the expected type" } else { "" }
            )));
        }
        for (p, a) in late {
            self.match_ty(p, a, &copy, &mut qsol).map_err(at)?;
        }
        self.trunc_params(&params, &copy, &mut qsol).map_err(at)?;
        let mut sol: HashMap<VarId, TmId> = HashMap::new();
        for (i, p) in params.iter().enumerate() {
            match qsol.get(&copy[i]) {
                Some(&t) => {
                    sol.insert(*p, t);
                }
                None => return Err(at(format!("cannot infer parameter {} of {}", self.ck.st.vars[*p as usize].name, n))),
            }
        }
        self.coerce_args(n, &params, &explicit, &mut sol).map_err(at)?;
        self.let_at(n, &params, body, &sol).map_err(at)
    }

    /// T₁ at a let's explicit argument whose type matched only up to ≈
    /// (surface) or not at its top boundary: it is coerced to the parameter's
    /// type under the solution. Later types see the coerced argument.
    fn coerce_args(&mut self, n: &str, params: &[VarId], explicit: &[bool], sol: &mut HashMap<VarId, TmId>) -> R<()> {
        if !self.insert {
            return Ok(());
        }
        // an opaque name has its type once and for all: at arguments in normal
        // form its signatures are in normal form, or a map is put in (obj_map)
        if self.ck.surface && !self.let_src.contains_key(n) {
            for p in params {
                let pt = self.ck.st.vars[*p as usize].ty;
                let want = self.ck.st.subst_ty(pt, sol, &mut HashMap::new());
                if self.ck.idx_clean_ty(want)? {
                    continue;
                }
                for q in params {
                    let Some(&a) = sol.get(q) else { continue };
                    let ta = self.ck.infer(a)?;
                    if ta != self.ck.st.star && self.ck.op_parts(ta).is_some() {
                        let a2 = self.ck.idx_map(a, &[])?;
                        sol.insert(*q, a2);
                    }
                }
                break;
            }
        }
        for (p, _) in params.iter().zip(explicit).filter(|(_, e)| **e) {
            let a = sol[p];
            let want = self.param_ty(n, *p, params, sol)?;
            let got = self.ck.infer(a)?;
            if got != want {
                let a2 = self.ck.coerce(a, got, want)?;
                sol.insert(*p, a2);
            }
        }
        Ok(())
    }

    /// The type of an entry of a signature in normal form (indexnf.rs), and
    /// the generic entry for it; `gen` are those of `vs`
    fn index_entry_ty(&mut self, ty: TyId, vs: &[VarId], gen: &mut Vec<VarId>) -> R<TyId> {
        while gen.len() < vs.len() {
            let i = gen.len();
            let to: HashMap<VarId, TmId> = vs[..i].iter().zip(gen.iter()).map(|(v, g)| (*v, self.ck.st.var(*g))).collect();
            let t = self.ck.st.vars[vs[i] as usize].ty;
            let t = self.ck.st.subst_ty(t, &to, &mut HashMap::new());
            let g = self.ck.idx_entry(gen, t);
            gen.push(g);
        }
        let to: HashMap<VarId, TmId> = vs.iter().zip(gen.iter()).map(|(v, g)| (*v, self.ck.st.var(*g))).collect();
        let from: HashMap<VarId, TmId> = vs.iter().zip(gen.iter()).map(|(v, g)| (*g, self.ck.st.var(*v))).collect();
        let t = self.ck.st.subst_ty(ty, &to, &mut HashMap::new());
        let t = self.ck.idx_ty(t, gen)?;
        Ok(self.ck.st.subst_ty(t, &from, &mut HashMap::new()))
    }

    /// Elaborate something of the let n as it was written, with its
    /// parameters (those that are solved) standing for terms
    fn in_let<T>(&mut self, params: &[VarId], sol: &HashMap<VarId, TmId>, f: &mut dyn FnMut(&mut Self) -> R<T>) -> R<T> {
        let mut sc = HashMap::new();
        for p in params {
            if let Some(&t) = sol.get(p) {
                sc.insert(self.ck.st.vars[*p as usize].name.clone(), t);
            }
        }
        let saved = std::mem::replace(&mut self.scopes, vec![sc]);
        let r = f(self);
        self.scopes = saved;
        r
    }

    /// The type of the parameter p of n at sol. If a signature in it is not in
    /// normal form there, the type is elaborated again at these arguments.
    fn param_ty(&mut self, n: &str, p: VarId, params: &[VarId], sol: &HashMap<VarId, TmId>) -> R<TyId> {
        let pt = self.ck.st.vars[p as usize].ty;
        let want = self.ck.st.subst_ty(pt, sol, &mut HashMap::new());
        if !self.ck.surface || self.ck.idx_clean_ty(want)? {
            return Ok(want);
        }
        let name = self.ck.st.vars[p as usize].name.clone();
        let Some((ctx, ..)) = self.let_src.get(n) else { return Ok(want) };
        let Some(b) = ctx.iter().find(|b| b.names.contains(&name)).cloned() else { return Ok(want) };
        Ok(self.in_let(params, sol, &mut |me| me.ty(&b.ty)).unwrap_or(want))
    }

    /// The let n at sol. Substitution can take a signature out of its normal
    /// form (Pb(p, g) at g := f ; (h ; k)). Then the body is elaborated again
    /// at these arguments, so that its gaps are closed for the new types.
    fn let_at(&mut self, n: &str, params: &[VarId], body: TmId, sol: &HashMap<VarId, TmId>) -> R<TmId> {
        let r = self.ck.st.subst_tm_kept(body, sol);
        let r = self.ck.renorm(r)?;
        if !self.ck.surface {
            return Ok(r);
        }
        // (the type of an opaque name is fixed)
        let Some((_, ty, e)) = self.let_src.get(n).cloned() else { return Ok(r) };
        if self.ck.idx_clean(r)? {
            return Ok(r);
        }
        let t = self.in_let(params, sol, &mut |me| {
            let want = match &ty {
                Some(t) => Some(me.ty(t)?),
                None => None,
            };
            let t = me.expr_want(&e, want)?;
            match want {
                Some(w) => {
                    let tt = me.ck.infer(t)?;
                    Ok(me.close_gap(t, tt, w)?.0)
                }
                None => Ok(t),
            }
        });
        // the instance is right in any case, and then maps are put in (obj_map)
        Ok(t.unwrap_or(r))
    }

    /// `match_ty`, put off if it fails while a parameter in the pattern is
    /// still unsolved
    fn match_or_defer(&mut self, p: TyId, a: TyId, metas: &[VarId], sol: &mut HashMap<VarId, TmId>, late: &mut Vec<(TyId, TyId)>) -> R<()> {
        let mut trial = sol.clone();
        match self.match_ty(p, a, metas, &mut trial) {
            Ok(()) => *sol = trial,
            Err(e) => {
                let open: Vec<VarId> = metas.iter().copied().filter(|m| !sol.contains_key(m)).collect();
                if !self.ty_mentions(p, &open) {
                    return Err(e);
                }
                late.push((p, a));
            }
        }
        Ok(())
    }

    /// S74: the filler parameters of `trunc n` declarations get the witness
    /// of the argument object (untrusted; the result is re-checked).
    fn trunc_params(&mut self, params: &[VarId], copy: &[VarId], qsol: &mut HashMap<VarId, TmId>) -> R<()> {
        for i in 0..params.len() {
            if qsol.contains_key(&copy[i]) {
                continue;
            }
            if let Some((y, is_d)) = self.ck.inv_param_of.get(&params[i]).copied() {
                let Some(j) = params.iter().position(|p| *p == y) else { continue };
                let Some(&yt) = qsol.get(&copy[j]) else { continue };
                let (c, d) = self.ck.inv_coh(yt).map_err(|e| format!("{} needs Inv of its argument {}: {}", self.ck.st.vars[y as usize].name, self.ck.pp(yt), e))?;
                qsol.insert(copy[i], if is_d { d } else { c });
                continue;
            }
            if let Some((y, is_d)) = self.ck.mix_param_of.get(&params[i]).copied() {
                let Some(j) = params.iter().position(|p| *p == y) else { continue };
                let Some(&yt) = qsol.get(&copy[j]) else { continue };
                let (c, d) = self.ck.mix_inv(yt)?;
                qsol.insert(copy[i], if is_d { d } else { c });
                continue;
            }
            if let Some((y, is_d)) = self.ck.ps_param_of.get(&params[i]).copied() {
                let Some(j) = params.iter().position(|p| *p == y) else { continue };
                let Some(&yt) = qsol.get(&copy[j]) else { continue };
                let (c, d) = self.ck.ps_inv(yt).map_err(|e| format!("{} needs Inv(□) of its argument {}: {}", self.ck.st.vars[y as usize].name, self.ck.pp(yt), e))?;
                qsol.insert(copy[i], if is_d { d } else { c });
                continue;
            }
            if let Some((y, k, is_d)) = self.ck.grpd_param_of.get(&params[i]).copied() {
                let Some(j) = params.iter().position(|p| *p == y) else { continue };
                let Some(&yt) = qsol.get(&copy[j]) else { continue };
                let (c, d) = self.ck.grpdk_datum_of(yt, k).map_err(|e| format!("{} is grpd {} here: {}", self.ck.st.vars[y as usize].name, k, e))?;
                qsol.insert(copy[i], if is_d { d } else { c });
                continue;
            }
            if let Some((y, tn, is_ctr)) = self.ck.fill_of.get(&params[i]).copied() {
                let Some(j) = params.iter().position(|p| *p == y) else { continue };
                let Some(&yt) = qsol.get(&copy[j]) else { continue };
                let (s, e) = self.ck.trunc_datum_of(yt, tn)?;
                qsol.insert(copy[i], if is_ctr { e } else { s });
            }
        }
        Ok(())
    }

    fn ty_mentions(&mut self, t: TyId, vs: &[VarId]) -> bool {
        match self.ck.st.tyv(t) {
            Ty::Star | Ty::Multi(..) => false,
            Ty::Arr(b, s, u) | Ty::Eqv(b, s, u) | Ty::Gap(_, b, s, u) => self.ck.st.mentions_var(s, vs) || self.ck.st.mentions_var(u, vs) || self.ty_mentions(b, vs),
        }
    }

    /// Elaborate `e` where a term of type `want` is expected (if known):
    /// holes are filled at their type and `match` reads its carrier off it.
    pub fn expr_want(&mut self, e: &Expr, want: Option<TyId>) -> R<TmId> {
        match (e, want) {
            (Expr::Hole(line), Some(w)) => {
                self.ck.check_ty(w).map_err(|x| format!("line {}: the hole's type is ill formed: {}", line, x))?;
                if self.goals {
                    let rep = self.goal_report(w, *line, "hole");
                    self.push_report(rep);
                }
                let f0 = self.ck.fill_stats.clone();
                let t = match self.ck.fill(w) {
                    Ok(t) => t,
                    Err(x) => match self.fill_by_name(w) {
                        Some(t) => t,
                        None => return Err(format!("line {}: {} No named coherence has this type either.", line, x)),
                    },
                };
                self.ck.cnt.holes += 1;
                if self.goals {
                    let f = self.ck.fill_stats.clone();
                    let how = if f.named > f0.named {
                        "a named coherence"
                    } else if f.beta_paths > f0.beta_paths {
                        "β on paths"
                    } else if f.inverted > f0.inverted {
                        "the inverse of a one-head fill"
                    } else {
                        "one coherence head (or the identity)"
                    };
                    let tt = self.ck.pp(t);
                    let n = self.ck.reports.len();
                    if let Some(r) = self.ck.reports.get_mut(n.wrapping_sub(1)) {
                        r.push_str(&format!("\n        filled by: {}: {}", how, if tt.len() > 300 { format!("{}…", &tt.chars().take(300).collect::<String>()) } else { tt }));
                    }
                }
                Ok(t)
            }
            (Expr::Draw(h, rows, line), w) => self.draw_expr(*h, rows, *line, w),
            (Expr::Drag(line), Some(w)) if self.lookup("drag").is_none() && !self.defs.contains_key("drag") => {
                let (t, n) = self.ck.drag_cell(w).map_err(|x| format!("line {}: {}", line, x))?;
                if self.goals {
                    self.push_report(format!("drag at line {}: {} interchange{}", line, n, if n == 1 { "" } else { "s" }));
                }
                Ok(t)
            }
            (Expr::App(n, g, line), Some(w)) if n == "rewrite" && g.len() == 1 && g[0].len() == 1 && !self.defs.contains_key(n) => {
                let (r, row) = match &g[0][0] {
                    Expr::App(a, h, _) if a == "at" && h.len() == 2 && h[0].len() == 1 && h[1].len() == 1 && self.lookup("at").is_none() && !self.defs.contains_key("at") => match &h[0][0] {
                        Expr::Id(k, _) if k.parse::<usize>().is_ok_and(|k| k > 0) => (&h[1][0], k.parse().ok()),
                        _ => return Err(format!("line {}: at(row; R) takes a number ≥ 1 and a cell", line)),
                    },
                    r => (r, None),
                };
                let r = self.expr(r)?;
                self.ck.rewrite_cell(w, r, row).map_err(|x| format!("line {}: {}", line, x))
            }
            (Expr::App(n, g, line), Some(w)) if n == "rw" => self.rw_expr(g, *line, w),
            (Expr::Match(b, cl, line), Some(w)) => self.match_lift(b, cl, w).map_err(|x| {
                if x.starts_with("line ") { x } else { format!("line {}: {}", line, x) }
            }),
            (Expr::App(n, g, _), Some(w)) if (n == "inv_l" || n == "inv_r") && g.len() == 1 && g[0].len() == 1 && needs_want(&g[0][0]) => {
                // inv_l(x), inv_r(x) : v -> u for x : u -> v
                let rev = match self.ck.st.tyv(w) {
                    Ty::Arr(b, u, v) => self.ck.st.arr(b, v, u),
                    _ => return Err(format!("{} has an arrow type, expected {}", n, self.ck.pp_ty(w))),
                };
                let x = self.expr_want(&g[0][0], Some(rev))?;
                let k = if n == "inv_l" { DesKind::L } else { DesKind::R };
                Ok(self.ck.des(k, x)?)
            }
            (Expr::App(n, g, _), Some(w)) if (n == "eta" || n == "eta'") && g.len() == 2 && g[1].len() == 1 && needs_want(&g[1][0]) => {
                // eta'(B; f) : f -> Λ(…) and eta(B; f) : Λ(…) -> f, so the
                // map f is that end
                let b = self.structure_of(&g[0][0])?;
                let end = match self.ck.st.tyv(w) {
                    Ty::Arr(_, s, t) => if n == "eta'" { s } else { t },
                    _ => return Err(format!("{} has an arrow type, expected {}", n, self.ck.pp_ty(w))),
                };
                // a hole there is that end itself (unification, not a fill)
                let f = if let Expr::Hole(_) = &g[1][0] {
                    self.ck.cnt.holes += 1;
                    end
                } else {
                    let ft = self.ck.infer(end)?;
                    self.expr_want(&g[1][0], Some(ft))?
                };
                self.ck.eta_s(b, n == "eta'", f)
            }
            (Expr::App(n, g, _), Some(w)) if n == "LamC" && g.len() == 3 && g[2].len() == 1 && needs_want(&g[2][0]) => {
                // over an initial model: LamC(B; W; c) : Λ(c₁) -> Λ(c₂) for
                // c : c₁ -> c₂ under the binder, so the body's type is read
                // off the expected ends (S73(a))
                let b = self.structure_of(&g[0][0])?;
                if self.is_first(b) && matches!(g[2][0], Expr::Hole(_)) {
                    // over a first structure LamC(N; W; γ) is γ at υ, so a
                    // hole for γ is a hole at the expected type itself
                    let wt = self.expr(&g[1][0])?;
                    self.ck.mf_lamc_apex(wt, w)?;
                    return self.expr_want(&g[2][0], Some(w));
                }
                self.expr(e)
            }
            (Expr::App(n, g, line), _) if self.app_wants(n, g) => {
                if matches!(self.defs.get(n), Some(Def::Let { .. })) {
                    self.app_let_want(n, &g[0], *line, want)
                } else {
                    self.app_head_want(n, &g[0], *line, want)
                }
            }
            _ => self.expr(e),
        }
    }

    /// Q5.1 C: a named coherence whose type is an instance of the hole's
    /// (the last declared first). The kernel re-checks the instance.
    fn fill_by_name(&mut self, w: TyId) -> Option<TmId> {
        let dim = self.ck.st.ty_dim(w);
        for n in self.head_order.clone().iter().rev() {
            let head = match self.defs.get(n) {
                Some(Def::Head { head, .. }) => *head,
                _ => continue,
            };
            let hd = self.ck.st.heads.get(head).clone();
            if self.ck.st.ty_dim(hd.ty) != dim {
                continue;
            }
            let len = self.ck.st.ctxs.get(hd.ctx).len();
            let mut sig = vec![None; len];
            if !self.match_pat_ty(hd.ty, w, &mut sig) {
                continue;
            }
            // levels the type does not mention: read off the others' types
            let es = self.ck.st.ctxs.get(hd.ctx).clone();
            for i in (0..len).rev() {
                if let Some(t) = sig[i] {
                    if let Ok(ta) = self.ck.infer(t) {
                        let _ = self.match_lvl(es[i].ty, ta, &mut sig);
                    }
                }
            }
            let Some(sig) = sig.into_iter().collect::<Option<Vec<TmId>>>() else { continue };
            let t = self.ck.st.tm(Tm::Coh(head, sig));
            if let Ok(tt) = self.ck.infer(t) {
                if tt == w {
                    self.ck.fill_stats.named += 1;
                    return Some(t);
                }
            }
        }
        None
    }

    /// Q7.2: `match B { op => value | … }` at type B -> A is rec(B; A, values…),
    /// the values in the order of B's operations.
    fn match_lift(&mut self, b: &Expr, cl: &[(String, Expr)], want: TyId) -> R<TmId> {
        let bt = self.expr(b)?;
        let written = self.entry_names(b, true);
        let bb = match self.ck.st.tmd(bt) {

            Tm::Sg(SgK::Car(0), x, a) if a.is_empty() && self.is_first(*x) => *x,
            _ => return Err(format!("match is over a first structure First{{…}}; {} is not one", self.ck.pp(bt))),
        };
        let (src, carrier) = match self.ck.st.tyv(want) {
            Ty::Arr(base, s, a) if base == self.ck.st.star => (s, a),
            _ => return Err(format!("match defines a map B -> A; the expected type is {}", self.ck.pp_ty(want))),
        };
        if src != bt {
            return Err(format!("match over {} at a map out of {}", self.ck.pp(bt), self.ck.pp(src)));
        }
        let es = match self.ck.st.structures.get(bb).clone() {
             Structure::Sig(false, es, ..) => es,
            _ => unreachable!(),
        };
        let written = match written {
            Some(EntryNames::List(ns)) => self.fitting(bb, ns),
            _ => None,
        };
        let names = self.names_or_only(bb, written)?;
        for (n, _) in cl {
            if !names.contains(n) {
                return Err(format!("{} is not an operation of {}", n, self.ck.pp(bt)));
            }
            if cl.iter().filter(|(m, _)| m == n).count() > 1 {
                return Err(format!("two clauses for {}", n));
            }
        }
        let mut model: Vec<TmId> = vec![];
        for (j, e) in es.iter().enumerate() {
            let nm = names.get(j).cloned().unwrap_or_default();
            if e.ty == self.ck.st.star {
                if cl.iter().any(|(m, _)| *m == nm) {
                    return Err(format!("{} is the carrier, which is read off the type", nm));
                }
                model.push(carrier);
                continue;
            }
            let exp = self.ck.st.open_ty(e.ty, &model);
            let ex = cl.iter().find(|(m, _)| *m == nm).map(|(_, x)| x).ok_or(format!("no clause for {}", nm))?;
            let t = self.expr_want(ex, Some(exp))?;
            model.push(t);
        }
        let r = if self.is_first(bb) { self.ck.mf_rec(bb, &model)? } else { return Err("rec: B is not a first structure of the sheet".into()) };
        self.ck.cnt.lifts += 1;
        Ok(r)
    }

    /// A named head applied to arguments some of which need their type
    /// (holes, matches): the other arguments and the expected type fix the
    /// head's levels, and each remaining argument is elaborated at its
    /// type once every level that type mentions is fixed.
    fn app_head_want(&mut self, n: &str, g: &[Expr], line: usize, want: Option<TyId>) -> R<TmId> {
        let at = |e: String| if e.starts_with("line ") { e } else { format!("line {}: {}", line, e) };
        let (head, explicit) = match self.defs.get(n) {
            Some(Def::Head { head, explicit }) => (*head, explicit.clone()),
            _ => unreachable!(),
        };
        if g.len() != explicit.len() {
            return Err(at(format!("{} takes {} explicit (locally maximal) arguments", n, explicit.len())));
        }
        let hd = self.ck.st.heads.get(head).clone();
        let es = self.ck.st.ctxs.get(hd.ctx).clone();
        let mut sig: Vec<Option<TmId>> = vec![None; es.len()];
        let mut done = vec![false; g.len()];
        for (k, &v) in explicit.iter().enumerate() {
            if needs_want(&g[k]) {
                continue;
            }
            let t = self.expr(&g[k]).map_err(at)?;
            let ta = self.ck.infer(t).map_err(at)?;
            sig[v as usize] = Some(t);
            self.match_lvl(es[v as usize].ty, ta, &mut sig).map_err(at)?;
            done[k] = true;
        }
        let mut want_clash = false;
        if let Some(w) = want {
            let mut trial = sig.clone();
            if self.match_pat_ty(hd.ty, w, &mut trial) {
                sig = trial;
            } else {
                want_clash = true;
            }
        }
        let mut last_err: Option<String> = None;
        loop {
            let mut progress = false;
            for (k, &v) in explicit.iter().enumerate() {
                if done[k] {
                    continue;
                }
                let pty = es[v as usize].ty;
                let Some(wt) = self.inst_levels(pty, &sig) else { continue };
                let t = self.expr_want(&g[k], Some(wt)).map_err(at)?;
                let ta = self.ck.infer(t).map_err(at)?;
                sig[v as usize] = Some(t);
                self.match_lvl(pty, ta, &mut sig).map_err(at)?;
                done[k] = true;
                progress = true;
            }
            if !progress {
                // an argument may know its own type (e.g. a LamC whose cells
                // get theirs from its lists), or need only one end of it
                // (η's map is that end): try one without its full type
                for (k, &v) in explicit.iter().enumerate() {
                    if done[k] {
                        continue;
                    }
                    let got = match self.eta_end_hole(&g[k], es[v as usize].ty, &sig) {
                        Some(t) => Ok(t),
                        None => match self.rw_end_hole(&g[k], es[v as usize].ty, &sig) {
                            Some(t) => Ok(t),
                            None => match self.partial_want(&g[k], es[v as usize].ty, &sig) {
                                Some(pw) => self.expr_want(&g[k], Some(pw)),
                                None => self.expr_want(&g[k], None),
                            },
                        },
                    };
                    if let Err(x) = &got {
                        last_err = Some(x.clone());
                    }
                    if let Ok(t) = got {
                        let ta = self.ck.infer(t).map_err(at)?;
                        sig[v as usize] = Some(t);
                        self.match_lvl(es[v as usize].ty, ta, &mut sig).map_err(at)?;
                        done[k] = true;
                        progress = true;
                        break;
                    }
                }
            }
            if !progress {
                break;
            }
        }
        if let Some(k) = done.iter().position(|d| !d) {
            // an argument tried with a partial expected type that failed
            // inside (e.g. a hole the filler cannot close) says why
            if want_clash {
                // e.g. the last step of a chain ends at a differently
                // bracketed composite than the chain's target
                return Err(at(format!(
                    "cannot determine the type of argument {} of {}: the expected type does not have the shape of {}'s type given the arguments already fixed (a differently bracketed end?){}",
                    k + 1,
                    n,
                    n,
                    last_err.map(|x| format!("; inside: {}", x)).unwrap_or_default()
                )));
            }
            if let Some(x) = last_err {
                return Err(at(x));
            }
            return Err(at(format!(
                "cannot determine the type of argument {} of {} (a hole or match): the other arguments{} do not fix it",
                k + 1,
                n,
                if want.is_some() { " and the expected type" } else { "" }
            )));
        }
        self.solve_from_types(&es, &mut sig);
        let sig: Vec<TmId> = sig
            .into_iter()
            .enumerate()
            .map(|(i, x)| x.ok_or(at(format!("cannot infer argument {} of {}", i, n))))
            .collect::<R<_>>()?;
        Ok(self.ck.st.tm(Tm::Coh(head, sig)))
    }

    /// The placeholder for a level not yet fixed in a partial expected
    /// type: `match_pat_tm` matches it against anything without binding.
    fn placeholder(&mut self) -> TmId {
        self.ck.st.tm(Tm::Lvl(u32::MAX))
    }

    /// A partial expected type for a named head's application at an
    /// argument position whose type has some but not all of its levels
    /// fixed (S73(a)): the fixed levels put in, the others placeholders.
    /// Only a named head reads it, and only through `match_pat_ty`, so a
    /// hole inside, e.g. vc4(?, vc4(s, ?)), gets the end its neighbour
    /// fixes.
    fn partial_want(&mut self, e: &Expr, p: TyId, sig: &[Option<TmId>]) -> Option<TyId> {
        let Expr::App(n, g, _) = e else { return None };
        if !(g.len() == 1 && matches!(self.defs.get(n), Some(Def::Head { .. }))) {
            return None;
        }
        let mut ls = vec![];
        lvls_ty(&self.ck.st, p, &mut ls);
        if !ls.iter().any(|&i| sig.get(i as usize).copied().flatten().is_some()) {
            return None;
        }
        let ph = self.placeholder();
        let full: Vec<TmId> = (0..sig.len()).map(|i| sig[i].unwrap_or(ph)).collect();
        Some(self.ck.st.inst_ty(p, &full))
    }

    /// A head type (levels and coherences) with the fixed levels put in, if
    /// every level it mentions is fixed.
    fn inst_levels(&mut self, p: TyId, sig: &[Option<TmId>]) -> Option<TyId> {
        let mut ls = vec![];
        lvls_ty(&self.ck.st, p, &mut ls);
        if ls.iter().any(|&i| sig.get(i as usize).copied().flatten().is_none()) {
            return None;
        }
        let full: Vec<TmId> = (0..sig.len()).map(|i| sig[i].unwrap_or_else(|| self.ck.st.lvl(i as u32))).collect();
        Some(self.ck.st.inst_ty(p, &full))
    }

    /// Match a head type (levels and coherences) against an actual type.
    fn match_pat_ty(&mut self, p: TyId, a: TyId, sig: &mut Vec<Option<TmId>>) -> bool {
        match (self.ck.st.tyd(p).clone(), self.ck.st.tyd(a).clone()) {
            (Ty::Star, Ty::Star) => true,
            (Ty::Gap(n, ..), Ty::Gap(m, ..)) if n != m => false,
            // a globular head has instances in every gap
            (Ty::Arr(pa, ps, pt), Ty::Arr(aa, as_, at) | Ty::Gap(_, aa, as_, at))
            | (Ty::Eqv(pa, ps, pt), Ty::Eqv(aa, as_, at))
            | (Ty::Gap(_, pa, ps, pt), Ty::Gap(_, aa, as_, at)) => {
                self.match_pat_tm(ps, as_, sig) && self.match_pat_tm(pt, at, sig) && self.match_pat_ty(pa, aa, sig)
            }
            _ => false,
        }
    }
    fn match_pat_tm(&mut self, p: TmId, a: TmId, sig: &mut Vec<Option<TmId>>) -> bool {
        if matches!(self.ck.st.tmd(a), Tm::Lvl(u32::MAX)) {
            return true;
        }
        match (self.ck.st.tmd(p).clone(), self.ck.st.tmd(a).clone()) {
            (Tm::Lvl(i), _) => match sig[i as usize] {
                None => {
                    sig[i as usize] = Some(a);
                    true
                }
                Some(x) => x == a,
            },
            (Tm::Coh(h1, s1), Tm::Coh(h2, s2)) if h1 == h2 => {
                s1.iter().zip(&s2).all(|(x, y)| self.match_pat_tm(*x, *y, sig))
            }
            (Tm::MM(k1, s1), Tm::MM(k2, s2)) if k1 == k2 && s1.len() == s2.len() => {
                s1.iter().zip(&s2).all(|(x, y)| self.match_pat_tm(*x, *y, sig))
            }
            _ => false,
        }
    }

    /// a limit read as a cone: its signature
    fn is_cone(&self, b: StructureId) -> bool {
        self.ck.cone_legs(b).is_some()
    }

    /// a limit with arrows read as a cone
    fn is_acone(&mut self, b: StructureId) -> bool {
        self.ck.is_arrow_cone(b)
    }

    /// the entry of a cone a vertex name stands for (1 + its index)
    fn cone_entry(&self, b: StructureId, written: &Option<Vec<String>>, e: &Expr) -> R<usize> {
        let Expr::Id(name, _) = e else { return Err("expected the name of a diagram entry".into()) };
        match self.entry_place(b, written, name, |ns| ns.to_vec())? {
            0 => Err(format!("no diagram entry '{}'", name)),
            j => Ok(j),
        }
    }

    /// the legs m_j : c_j → c′_j of Λ on cells into a cone, each
    /// elaborated against its type
    fn cone_legs_want(&mut self, es: &[Expr], c: &[TmId], c2: &[TmId]) -> R<Vec<TmId>> {
        if es.len() != c.len() || c.len() != c2.len() {
            return Err(format!("Λ on cells into a cone: {} legs, {} and {} ends", es.len(), c.len(), c2.len()));
        }
        let mut out = vec![];
        for (j, e) in es.iter().enumerate() {
            let t = self.ck.infer(c[j])?;
            let want = self.ck.st.arr(t, c[j], c2[j]);
            // a leg with a gap to its ends is coerced to them
            let x = match self.expr_want(e, Some(want)) {
                Ok(x) => x,
                Err(er) => {
                    let Ok(x) = self.expr(e) else { return Err(er) };
                    let got = self.ck.infer(x)?;
                    self.ck.coerce(x, got, want).map_err(|e2| format!("{} (coerced: {})", er, e2))?
                }
            };
            let got = self.ck.infer(x)?;
            let x = if got == want { x } else { self.ck.coerce(x, got, want)? };
            out.push(x);
        }
        Ok(out)
    }

    /// a first structure takes the initial-model formers
    fn is_first(&self, b: StructureId) -> bool {
        matches!(self.ck.st.structures.get(b), Structure::Sig(false, _, _, st) if st.is_empty())
    }

    /// Elaborate expressions under the binder of a first structure: Δ's
    /// names are bound to its generic variables; the results stay open.
    fn under_first(&mut self, b: StructureId, written: &Option<Vec<String>>, es: &[Expr]) -> R<Vec<TmId>> {
        let gens = self.ck.mf_gens_tm(b)?;
        let names = self.names_or_only(b, written.clone())?;
        self.scopes.push(HashMap::new());
        let res = (|| -> R<Vec<TmId>> {
            for (i, n) in names.iter().enumerate() {
                if self.lookup(n) == Some(gens[i]) {
                    continue;
                }
                self.bind(n, gens[i])?;
            }
            es.iter().map(|e| self.expr(e)).collect()
        })();
        self.scopes.pop();
        res
    }



    /// Match a pasting-context type (variables only) against an actual type.
    fn match_lvl(&mut self, p: TyId, a: TyId, sig: &mut Vec<Option<TmId>>) -> R<()> {
        // a cell in an inner gap matches a globular pattern (the instance
        // stands in that gap, check_sub)
        let (p, a) = match (self.ck.st.tyd(p).clone(), self.ck.st.tyd(a).clone()) {
            (Ty::Arr(..), Ty::Gap(_, b, s, u)) => (p, self.ck.st.arr(b, s, u)),
            // a planar head's entry in gap g against a cell in the same gap
            (Ty::Gap(pg, pb, ps, pu), Ty::Gap(ag, b, s, u)) if pg == ag => (self.ck.st.arr(pb, ps, pu), self.ck.st.arr(b, s, u)),
            _ => (p, a),
        };
        match (self.ck.st.tyd(p).clone(), self.ck.st.tyd(a).clone()) {
            (Ty::Star, Ty::Star) => Ok(()),
            (Ty::Eqv(pa, ps, pt), Ty::Eqv(aa, as_, at)) => {
                self.match_lvl_tm(ps, as_, sig)?;
                self.match_lvl_tm(pt, at, sig)?;
                self.match_lvl(pa, aa, sig)
            }
            (Ty::Arr(pa, ps, pt), Ty::Arr(aa, as_, at)) if !matches!(self.ck.st.tmd(ps), Tm::Lvl(_)) || !matches!(self.ck.st.tmd(pt), Tm::Lvl(_)) => {
                // mixed contexts: ends that are terms
                if !matches!(self.ck.st.tmd(ps), Tm::MM(..)) {
                    self.match_lvl_tm(ps, as_, sig)?;
                    self.match_lvl_tm(pt, at, sig)?;
                    return self.match_lvl(pa, aa, sig);
                }
                let mut pairs = vec![(ps, as_), (pt, at)];
                if let (Tm::MM(Mm::Lst, pl), Tm::MM(Mm::Lst, al)) = (self.ck.st.tmd(ps).clone(), self.ck.st.tmd(as_).clone()) {
                    if pl.len() == al.len() {
                        pairs.extend(pl.into_iter().zip(al));
                    }
                }
                for (pp, x) in pairs {
                    if let Tm::Lvl(_) = self.ck.st.tmd(pp) {
                        self.match_lvl_tm(pp, x, sig)?;
                    }
                }
                self.match_lvl(pa, aa, sig)
            }
            (Ty::Arr(pa, ps, pt), Ty::Arr(aa, as_, at)) => {
                // a multimap's input list: match its entries (SLOT-coh heads)
                let mut pairs = vec![(ps, as_), (pt, at)];
                if let (Tm::MM(Mm::Lst, pl), Tm::MM(Mm::Lst, al)) = (self.ck.st.tmd(ps).clone(), self.ck.st.tmd(as_).clone()) {
                    if pl.len() == al.len() {
                        pairs.extend(pl.into_iter().zip(al));
                    }
                }
                for (pp, x) in pairs {
                    if let Tm::Lvl(i) = self.ck.st.tmd(pp).clone() {
                        match sig[i as usize] {
                            None => sig[i as usize] = Some(x),
                            Some(y) if y == x => {}
                            Some(y) => {
                                return Err(format!(
                                    "argument mismatch: {} and {} must be the same",
                                    self.ck.pp(y),
                                    self.ck.pp(x)
                                ))
                            }
                        }
                    }
                }
                self.match_lvl(pa, aa, sig)
            }
            _ => Err(format!("an argument has the wrong dimension (type {})", self.ck.pp_ty(a))),
        }
    }

    /// An argument that no explicit one displays may still occur in the type
    /// of one that is solved, as X does for a plug (A, B |> X)
    fn solve_from_types(&mut self, es: &[Entry], sig: &mut Vec<Option<TmId>>) {
        for i in (0..es.len()).rev() {
            if sig.iter().all(|x| x.is_some()) {
                return;
            }
            let Some(t) = sig[i] else { continue };
            let Ok(ta) = self.ck.infer(t) else { continue };
            let mut trial = sig.clone();
            if self.match_lvl(es[i].ty, ta, &mut trial).is_ok() {
                *sig = trial;
            }
        }
    }

    /// match_lvl at a term: a level is solved, a coherence or a composite of
    /// multimaps is matched argument by argument, anything else is left
    fn match_lvl_tm(&mut self, pp: TmId, x: TmId, sig: &mut Vec<Option<TmId>>) -> R<()> {
        match (self.ck.st.tmd(pp).clone(), self.ck.st.tmd(x).clone()) {
            (Tm::Lvl(i), _) => match sig[i as usize] {
                None => {
                    sig[i as usize] = Some(x);
                    Ok(())
                }
                Some(y) if y == x => Ok(()),
                Some(y) => Err(format!("argument mismatch: {} and {} must be the same", self.ck.pp(y), self.ck.pp(x))),
            },
            (Tm::Coh(h1, a1), Tm::Coh(h2, a2)) if h1 == h2 => {
                for (p2, x2) in a1.into_iter().zip(a2) {
                    self.match_lvl_tm(p2, x2, sig)?;
                }
                Ok(())
            }
            // a composite of multimaps, whose places correspond
            (Tm::MM(k1, a1), Tm::MM(k2, a2)) if k1 == k2 && a1.len() == a2.len() => {
                for (p2, x2) in a1.into_iter().zip(a2) {
                    self.match_lvl_tm(p2, x2, sig)?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    /// An argument t for an entry of type p: where a level that is already
    /// fixed is an end of t below its top boundary, t gets this end
    fn move_arg_low(&mut self, t: TmId, p: TyId, sig: &[Option<TmId>]) -> R<TmId> {
        let mut t = t;
        for lv in 1.. {
            let a = self.ck.infer(t)?;
            // from the objects up, and not the top boundary itself
            let mut pats = vec![];
            let (mut x, mut y) = (p, a);
            while let (Ty::Arr(pb, ps, pt), Ty::Arr(ab, s, u)) = (self.ck.st.tyv(x), self.ck.st.tyv(y)) {
                pats.push((ps, pt, ab, s, u));
                (x, y) = (pb, ab);
            }
            pats.reverse();
            if lv + 1 >= pats.len() {
                break;
            }
            let (ps, pt, c, s, u) = pats[lv];
            let fixed = |me: &Self, x: TmId, old: TmId| match me.ck.st.tmd(x) {
                Tm::Lvl(i) => sig[*i as usize].unwrap_or(old),
                _ => old,
            };
            let (s2, u2) = (fixed(self, ps, s), fixed(self, pt, u));
            if (s2, u2) != (s, u) {
                t = self.ck.move_low(t, c, (s, u), (s2, u2))?;
            }
        }
        Ok(t)
    }

    /// The type an argument should have for the levels already fixed: its
    /// own type with the top source/target replaced by the fixed ones, if
    /// everything below matches.
    fn want_ty(&mut self, p: TyId, a: TyId, sig: &[Option<TmId>]) -> Option<TyId> {
        match (self.ck.st.tyv(p), self.ck.st.tyv(a)) {
            (Ty::Arr(pa, ps, pt), Ty::Arr(aa, as_, at)) => {
                let mut trial = sig.to_vec();
                self.match_lvl(pa, aa, &mut trial).ok()?;
                let pick = |x: TmId, act: TmId, st: &Store| match st.tmd(x) {
                    Tm::Lvl(i) => sig[*i as usize].unwrap_or(act),
                    _ => act,
                };
                let s2 = pick(ps, as_, &self.ck.st);
                let t2 = pick(pt, at, &self.ck.st);
                Some(self.ck.st.arr(aa, s2, t2))
            }
            _ => None,
        }
    }

    /// Match a parameter's type p with the type a of its argument: extend
    /// `sol` so that p becomes a.
    fn match_ty(&mut self, p: TyId, a: TyId, metas: &[VarId], sol: &mut HashMap<VarId, TmId>) -> R<()> {
        // what is kept holds for the solution it was found with
        if !self.matched.vars.iter().all(|(v, x)| sol.get(v) == x.as_ref()) {
            self.matched = Default::default();
        }
        self.match_ty_in(p, a, metas, sol)
    }

    fn match_ty_in(&mut self, p: TyId, a: TyId, metas: &[VarId], sol: &mut HashMap<VarId, TmId>) -> R<()> {
        match (self.ck.st.tyv(p), self.ck.st.tyv(a)) {
            (Ty::Star, Ty::Star) => Ok(()),
            (Ty::Arr(pa, ps, pt), Ty::Arr(aa, as_, at)) => {
                self.match_tm(ps, as_, metas, sol)?;
                self.match_tm(pt, at, metas, sol)?;
                self.match_ty_in(pa, aa, metas, sol)
            }
            (Ty::Eqv(pa, ps, pt), Ty::Eqv(aa, as_, at)) => {
                self.match_tm(ps, as_, metas, sol)?;
                self.match_tm(pt, at, metas, sol)?;
                self.match_ty_in(pa, aa, metas, sol)
            }
            (Ty::Gap(pg, pa, ps, pt), Ty::Gap(ag, aa, as_, at)) if pg == ag => {
                self.match_tm(ps, as_, metas, sol)?;
                self.match_tm(pt, at, metas, sol)?;
                self.match_ty_in(pa, aa, metas, sol)
            }
            // a parameter of type V → Z at a multimap: a map out of its list
            (Ty::Arr(pa, ps, pt), Ty::Multi(..)) => {
                let Ty::Arr(aa, as_, at) = self.ck.st.tyd(a).clone() else { return Err("internal: a multimap type".into()) };
                self.match_tm(ps, as_, metas, sol)?;
                self.match_tm(pt, at, metas, sol)?;
                self.match_ty_in(pa, aa, metas, sol)
            }
            // multimap types (a parameter of type (X⃗ ▸ Z))
            (Ty::Multi(pi, po), Ty::Multi(ai, ao)) if pi.len() == ai.len() => {
                for (x, y) in pi.into_iter().zip(ai) {
                    self.match_tm(x, y, metas, sol)?;
                }
                self.match_tm(po, ao, metas, sol)
            }
            _ => Err(format!("type mismatch: {} against {}", self.ck.pp_ty(p), self.ck.pp_ty(a))),
        }
    }

    fn match_tm(&mut self, p: TmId, a: TmId, metas: &[VarId], sol: &mut HashMap<VarId, TmId>) -> R<()> {
        if p == a || self.matched.pairs.contains(&(p, a)) {
            return Ok(());
        }
        self.match_tm_at(p, a, metas, sol)?;
        self.matched.note(&mut self.ck.st, p, sol);
        self.matched.pairs.insert((p, a));
        Ok(())
    }

    fn nat_pattern(&mut self, p: TmId, a: TmId) -> Option<TmId> {
        let nat = |me: &Self, x: TmId| matches!(me.ck.st.tmd(x), Tm::Sg(SgK::Nat(_), ..));
        if !self.ck.surface || !nat(self, p) || nat(self, a) {
            return None;
        }
        self.ck.nat_word(p)
    }

    fn match_tm_at(&mut self, p: TmId, a: TmId, metas: &[VarId], sol: &mut HashMap<VarId, TmId>) -> R<()> {
        let pn = self.ck.st.tmd(p).clone();
        let an = self.ck.st.tmd(a).clone();
        match (&pn, &an) {
            (Tm::Var(v), _) if metas.contains(v) => match sol.get(v) {
                None => {
                    // a term with v was substituted before v had a value
                    if self.matched.vars.contains_key(v) {
                        self.matched = Default::default();
                    }
                    sol.insert(*v, a);
                    Ok(())
                }
                Some(&x) if x == a => Ok(()),
                // surface: a second occurrence that is ≈ to the first keeps the
                // first; the gap is closed where the body uses it
                Some(&x) if self.ck.surface && self.ck.ax_eq(x, a).unwrap_or(false) => Ok(()),
                Some(&x) => Err(format!("cannot match: {} is both {} and {}", self.ck.st.vars[*v as usize].name, self.ck.pp(x), self.ck.pp(a))),
            },
            (Tm::Coh(h1, s1), Tm::Coh(h2, s2)) if h1 == h2 => {
                for (x, y) in s1.iter().zip(s2.iter()) {
                    self.match_tm(*x, *y, metas, sol)?;
                }
                Ok(())
            }
            (Tm::Des(k1, x), Tm::Des(k2, y)) if k1 == k2 => self.match_tm(*x, *y, metas, sol),
            (Tm::Opq(o1, s1), Tm::Opq(o2, s2)) if o1 == o2 => {
                for (x, y) in s1.iter().zip(s2.iter()) {
                    self.match_tm(*x, *y, metas, sol)?;
                }
                Ok(())
            }
            // a list or a composite of multimaps, whose places correspond
            (Tm::MM(k1, s1), Tm::MM(k2, s2)) if k1 == k2 && s1.len() == s2.len() => {
                for (x, y) in s1.iter().zip(s2.iter()) {
                    self.match_tm(*x, *y, metas, sol)?;
                }
                Ok(())
            }
            _ => {
                // no metas inside: compare after substituting what is solved
                self.matched.note(&mut self.ck.st, p, sol);
                let p2 = self.ck.st.subst_tm(p, sol, &mut self.matched.subst);
                // two signatures that are equal up to ≈, one of them not in
                // normal form: the argument is moved later (coerce_args)
                let open = |me: &mut Self| me.ck.surface && !me.ck.st.mentions_var(p2, metas) && (me.ck.obj_map(a, p2).is_some() || me.ck.nat_same(a, p2));
                if p2 == a || (self.ck.surface && self.ck.ax_eq(p2, a).unwrap_or(false)) || open(self) {
                    Ok(())
                } else if let Some(p3) = self.nat_pattern(p2, a) {
                    // p⟨h⟩ against p ; T(h), with parameters still to be found
                    self.match_tm(p3, a, metas, sol)
                } else {
                    Err(format!("cannot match {} against {}", self.ck.pp(p), self.ck.pp(a)))
                }
            }
        }
    }

    // ---------------------------------------------------------------
    // Items.

    pub fn run_file(&mut self, path: &std::path::Path) -> R<()> {
        let src = std::fs::read_to_string(path).map_err(|e| format!("{}: {}", path.display(), e))?;
        self.run_source(&src, path)
    }

    /// Read one of the checker's own files, after its own prelude. Nothing
    /// that the user has written is in scope. Afterwards `self.defs` holds
    /// the names of the two files; returned are the user's definitions and
    /// their files, which the caller puts back
    fn run_own(&mut self, dir: &std::path::Path, name: &str, src: &str) -> R<(HashMap<String, Def>, HashMap<String, String>)> {
        let n = self.results.len();
        let file = self.file.clone();
        let mine = (std::mem::take(&mut self.defs), std::mem::take(&mut self.def_file));
        let src_mine = std::mem::take(&mut self.let_src);
        let (sections, opaques) = (std::mem::take(&mut self.sections), std::mem::take(&mut self.opaques));
        let mut r = self.run_source(include_str!("../vignettes/prelude.ktt"), &dir.join("prelude.ktt"));
        if r.is_ok() {
            (self.in_own, self.in_core) = (true, name == "core");
            r = self.run_source(src, &dir.join(name));
            (self.in_own, self.in_core) = (false, false);
        }
        // of the names that stay hidden, the user's own are the ones in use
        self.let_src.extend(src_mine);
        (self.sections, self.opaques, self.file) = (sections, opaques, file);
        r?;
        if let Some(e) = self.results[n..].iter().find(|r| !r.ok) {
            return Err(format!("{}.ktt:{}: {}", name, e.line, e.msg));
        }
        Ok(mine)
    }

    /// `Trunc(C, 1)`: the file src/trunc1.ktt, which the checker carries. The
    /// user sees none of its names
    fn import_trunc1(&mut self, dir: &std::path::Path) -> R<()> {
        if !self.ck.trunc1.is_empty() {
            return Ok(());
        }
        let mine = self.run_own(dir, "trunc1", include_str!("trunc1.ktt"))?;
        for n in ["P3", "A1", "d1", "fill1", "use2c", "use2d"] {
            match self.defs.get(n) {
                Some(Def::Let { params, body, .. }) => self.ck.trunc1.insert(n, (params.clone(), *body)),
                _ => return Err(format!("trunc1.ktt has no {}", n)),
            };
        }
        (self.defs, self.def_file) = mine;
        Ok(())
    }

    /// `import "core"`: the file src/core.ktt, which the checker carries
    fn import_core(&mut self, dir: &std::path::Path) -> R<()> {
        if !self.ck.core.is_empty() {
            // read before, perhaps for a qualified import
            return self.define_core();
        }
        // Both files are part of the checker, and nothing that the user has
        // written is in scope: a symbol says what these two files say
        let mine = self.run_own(dir, "core", include_str!("core.ktt"))?;
        for n in ["Core", "proj1", "proj2", "Tensor"] {
            match self.defs.get(n) {
                Some(Def::Let { params, body, .. }) => self.ck.core.insert(n, (params.clone(), *body)),
                _ => return Err(format!("core.ktt has no {}", n)),
            };
        }
        // names that a user's file may want for itself
        for n in ["I", "join_at", "back", "at_arrows", "mixed", "src_mixed", "tgt_mixed", "asr", "bk", "mv_in", "mv_out",
            "om1", "om2", "om2_beta", "om3", "om3_beta", "om4", "chain4", "weq", "zigzag", "flip2", "diag"] {
            if self.defs.remove(n).is_some() && !mine.0.contains_key(n) {
                self.let_src.remove(n);
            }
        }
        // the names come to the user's, as from any import
        let own = std::mem::replace(&mut self.defs, mine.0);
        let from = std::mem::replace(&mut self.def_file, mine.1);
        let mut own: Vec<(String, Def)> = own.into_iter().collect();
        own.sort_by(|a, b| a.0.cmp(&b.0));
        self.core_defs = own.into_iter().map(|(n, d)| {
            let f = from.get(&n).map(|f| if f == "core" { "core" } else { "prelude.ktt" }).unwrap_or("core");
            (n, f, d)
        }).collect();
        self.define_core()
    }

    fn define_core(&mut self) -> R<()> {
        for (n, f, d) in self.core_defs.clone() {
            let file = std::mem::replace(&mut self.file, f.to_string());
            let r = self.define(&n, d);
            self.file = file;
            r.map_err(|e| format!("import \"core\": {}", e))?;
        }
        Ok(())
    }

    fn take_names(&mut self) -> Names {
        Names {
            defs: std::mem::take(&mut self.defs),
            def_file: std::mem::take(&mut self.def_file),
            let_src: std::mem::take(&mut self.let_src),
            notation: std::mem::take(&mut self.notation),
            fams: std::mem::take(&mut self.fams),
            star_cells: std::mem::take(&mut self.star_cells),
            prefixes: std::mem::take(&mut self.prefixes),
            imported: std::mem::take(&mut self.imported),
            head_order: std::mem::take(&mut self.head_order),
        }
    }

    fn put_names(&mut self, n: Names) {
        (self.defs, self.let_src, self.notation, self.fams) = (n.defs, n.let_src, n.notation, n.fams);
        self.def_file = n.def_file;
        (self.star_cells, self.prefixes, self.imported, self.head_order) = (n.star_cells, n.prefixes, n.imported, n.head_order);
    }

    /// The names of a file, with those of the files it imports. A file is read
    /// once, with nothing in scope: what it says does not depend on who
    /// imports it, and one that is imported along two ways has the same `con`s
    /// and opaque names on both
    fn read_alone(&mut self, f: &str, path: &std::path::Path, key: &str) -> R<Rc<Names>> {
        if let Some(n) = self.alone.get(key) {
            return Ok(n.clone());
        }
        if self.reading.iter().any(|k| k == key) {
            return Err(format!("import \"{}\": the file imports itself", f));
        }
        self.reading.push(key.to_string());
        let outer = self.take_names();
        let file = std::mem::replace(&mut self.file, f.to_string());
        let (sections, opaques) = (std::mem::take(&mut self.sections), std::mem::take(&mut self.opaques));
        let r = self.run_file(path);
        (self.file, self.sections, self.opaques) = (file, sections, opaques);
        let mut n = self.take_names();
        self.put_names(outer);
        self.reading.pop();
        r?;
        // the prefixes of a file are its own
        n.defs.retain(|x, _| !x.contains("::"));
        n.notation.retain(|x, _| !x.contains("::"));
        n.fams.retain(|x, _| !x.contains("::"));
        n.star_cells.retain(|x, _| !x.contains("::"));
        n.imported.push(key.to_string());
        let n = Rc::new(n);
        self.alone.insert(key.to_string(), n.clone());
        Ok(n)
    }

    /// `import "file"`: its names come in scope. Each has one meaning, so one
    /// that is here with another meaning refuses the import
    fn import_plain(&mut self, dir: &std::path::Path, f: &str) -> R<()> {
        let path = dir.join(f);
        let key = path.canonicalize().map(|x| x.display().to_string()).unwrap_or(f.to_string());
        if self.imported.contains(&key) {
            return Ok(());
        }
        let n = self.read_alone(f, &path, &key)?;
        let mut clash: Vec<&String> = vec![];
        for (x, d) in &n.defs {
            match self.defs.get(x).cloned() {
                None => {
                    self.defs.insert(x.clone(), d.clone());
                    if let Some(g) = n.def_file.get(x) {
                        self.def_file.insert(x.clone(), g.clone());
                    }
                }
                Some(old) if !self.same_def(&old, d) => clash.push(x),
                _ => {}
            }
        }
        if let Some(x) = clash.into_iter().min() {
            let (g, h) = (n.def_file.get(x).cloned().unwrap_or_default(), self.def_file.get(x).cloned().unwrap_or_default());
            return Err(format!("import \"{}\": {} means one thing in {} and another in {}; a name has one meaning, so give one of them another name, or import the file under a prefix (`as p`)", f, x, g, h));
        }
        for (x, d) in &n.let_src {
            self.let_src.entry(x.clone()).or_insert_with(|| d.clone());
        }
        for (x, d) in &n.notation {
            self.notation.entry(x.clone()).or_insert_with(|| d.clone());
        }
        for (x, d) in &n.fams {
            self.fams.entry(x.clone()).or_insert_with(|| d.clone());
        }
        for (x, d) in &n.star_cells {
            self.star_cells.entry(x.clone()).or_insert_with(|| d.clone());
        }
        let have: crate::fxmap::HashSet<String> = self.head_order.iter().cloned().collect();
        self.head_order.extend(n.head_order.iter().filter(|x| !have.contains(*x)).cloned());
        let new: Vec<String> = n.imported.iter().filter(|x| !self.imported.contains(x)).cloned().collect();
        self.imported.extend(new);
        Ok(())
    }

    /// `import "file" as p`: the names of the file and of those it imports are
    /// bound as p::name, so nothing here changes its meaning. The kernel sees
    /// no difference: a name stands for the same term
    fn import_as(&mut self, dir: &std::path::Path, f: &str, p: &str) -> R<()> {
        let path = dir.join(f);
        let key = path.canonicalize().map(|x| x.display().to_string()).unwrap_or(f.to_string());
        if let Some(k) = self.prefixes.get(p) {
            return if *k == key { Ok(()) } else { Err(format!("import \"{}\" as {}: {} is the prefix of another file", f, p, p)) };
        }
        let n = self.read_alone(f, &path, &key)?;
        for (x, d) in &n.defs {
            self.defs.insert(format!("{}::{}", p, x), d.clone());
        }
        // (not let_src: the source of a let names what its own file has in scope)
        for (x, d) in &n.notation {
            self.notation.insert(format!("{}::{}", p, x), d.clone());
        }
        for (x, d) in &n.fams {
            self.fams.insert(format!("{}::{}", p, x), d.clone());
        }
        for (x, d) in &n.star_cells {
            self.star_cells.insert(format!("{}::{}", p, x), d.clone());
        }
        self.prefixes.insert(p.to_string(), key);
        Ok(())
    }

    /// The lemmas of canon/pairs.ktt, for the canonicity evaluator, as entries
    /// of `Checker::core`. Nothing that the user has written is in scope
    pub fn canon_lemmas(&mut self) -> R<()> {
        if self.ck.core.contains_key("puniq") {
            return Ok(());
        }
        let l = self.lemmas(include_str!("canon/pairs.ktt"), "pairs.ktt", &["puniq"])?;
        self.ck.core.extend(l);
        Ok(())
    }

    /// The lemmas of canon/over.ktt on points of families, for both sides:
    /// `over.NAME` for `before`, `after.NAME` for the other one
    pub fn over_lemmas(&mut self) -> R<()> {
        let names = ["over.TR", "over.SY", "over.WL", "over.WR", "over.START", "over.PULL", "over.MVS", "over.MVF", "over.POB", "over.PKE", "over.PKB", "over.ASE", "over.MOVG", "over.LET1", "over.LET1I"];
        let src = include_str!("canon/over.ktt");
        let l = self.lemmas(src, "over.ktt", &names)?;
        self.ck.core.extend(l);
        let after: String = src.lines().filter(|l| !l.starts_with("coh ab0 ")).map(|l| l.replace("->[0]", "->").replace("; before)", ")").replace("ab0(", "abs(") + "\n").collect();
        let l = self.lemmas(&after, "over.ktt", &["after.LET1", "after.LET1I"])?;
        self.ck.core.extend(l);
        // for the clause of (eqv), in the last gap and in the first
        if self.ck.st.opqs.iter().any(|o| o.prim && o.name == "eqv") {
            let src = include_str!("canon/eqv.ktt");
            let l = self.lemmas(&src.replace("~>", "->"), "eqv.ktt", &["last.K"])?;
            self.ck.core.extend(l);
            let first: String = src.lines().filter(|l| !l.starts_with("coh mM ") && !l.starts_with("coh mrA ")).map(|l| l.replace("mM(", "vcomp(").replace("mrA(", "refl(").replace("~>", "->[0]") + "\n").collect();
            let l = self.lemmas(&first, "eqv.ktt", &["first.K"])?;
            self.ck.core.extend(l);
        }
        Ok(())
    }

    /// Check a file of lemmas after the prelude, apart from the definitions of
    /// the user, and return the ones with these names (after the last dot)
    fn lemmas(&mut self, src: &str, file: &str, names: &[&'static str]) -> R<Vec<(&'static str, (Vec<VarId>, TmId))>> {
        let n = self.results.len();
        let (own, defs) = (self.file.clone(), std::mem::take(&mut self.defs));
        let from = std::mem::take(&mut self.def_file);
        let lets = std::mem::take(&mut self.let_src);
        let (sections, opaques) = (std::mem::take(&mut self.sections), std::mem::take(&mut self.opaques));
        let checks = self.checks.len();
        let dir = std::path::Path::new("");
        let mut r = self.run_source(include_str!("../vignettes/prelude.ktt"), &dir.join("prelude.ktt"));
        if r.is_ok() {
            r = self.run_source(src, &dir.join(file));
        }
        let mine = std::mem::replace(&mut self.defs, defs);
        (self.def_file, self.let_src) = (from, lets);
        (self.sections, self.opaques, self.file) = (sections, opaques, own);
        self.checks.truncate(checks);
        let bad = self.results[n..].iter().find(|r| !r.ok).map(|e| format!("{}:{}: {}", file, e.line, e.msg));
        self.results.truncate(n);
        r?;
        if let Some(e) = bad {
            return Err(e);
        }
        names.iter().map(|&k| match mine.get(k.rsplit('.').next().unwrap_or(k)) {
            Some(Def::Let { params, body, .. }) => Ok((k, (params.clone(), *body))),
            _ => Err(format!("{} has no {}", file, k)),
        }).collect()
    }

    fn run_source(&mut self, src: &str, path: &std::path::Path) -> R<()> {
        let toks = lex(src)?;
        let glue = toks.iter().any(|t| matches!(&t.0, Tok::Id(n) if n == "glue"));
        let mut parser = Parser::new(toks);
        let items = parser.items()?;
        let dir = path.parent().map(|p| p.to_path_buf()).unwrap_or_default();
        if glue {
            self.load_families(&dir)?;
        }
        // a registered datum may be one of trunc 1
        if parser.trunc1 || src.lines().any(|l| ["trunc-datum ", "trunc-lim "].iter().any(|d| l.trim().strip_prefix("-- kcheck: ").is_some_and(|r| r.starts_with(d)))) {
            self.import_trunc1(&dir)?;
        }
        let fname = path.file_name().map(|s| s.to_string_lossy().to_string()).unwrap_or_default();
        let saved_insert = self.insert;
        let saved_surface = self.ck.surface;
        let saved_own = self.own_src;
        self.own_src = fname == "prelude.ktt" || self.in_own;
        self.ck.surface = src.lines().any(|l| l.trim() == "-- kcheck: surface");
        self.insert = self.ck.surface || src.lines().any(|l| l.trim() == "-- kcheck: insert");
        let data: Vec<(String, String)> = src.lines().filter_map(|l| l.trim().strip_prefix("-- kcheck: trunc-datum ")?.trim().split_once(' ').map(|(a, b)| (a.to_string(), b.trim().to_string()))).collect();
        let lim1 = src.lines().find_map(|l| l.trim().strip_prefix("-- kcheck: trunc-lim ")).map(|l| l.trim().to_string());
        let mut lim1_left = crate::tlimone::LIM1.len();
        for it in items {
            if matches!(&it, Item::Import(f) if f == "core") {
                self.import_core(&dir)?;
                continue;
            }
            if let Item::Import(f) = &it {
                self.import_plain(&dir, f)?;
                continue;
            }
            if let Item::Include(f) = &it {
                let p = dir.join(f);
                let key = p.canonicalize().map(|x| x.display().to_string()).unwrap_or(f.clone());
                if self.reading.contains(&key) {
                    return Err(format!("include \"{}\": the file includes itself", f));
                }
                self.reading.push(key);
                let saved = std::mem::replace(&mut self.file, f.clone());
                self.run_file(&p)?;
                self.file = saved;
                self.reading.pop();
                continue;
            }
            if let Item::ImportAs(f, p) = &it {
                self.import_as(&dir, f, p)?;
                continue;
            }
            self.file = fname.clone();
            match &it {
                Item::Section { name, ctx } => {
                    self.sections.push((name.clone(), ctx.clone()));
                    continue;
                }
                Item::Opaque { name, line } => {
                    self.opaques.push((name.clone(), *line, vec![]));
                    continue;
                }
                Item::End { name, line } if self.opaques.last().map_or(false, |s| &s.0 == name) => {
                    let (n, l, lets) = self.opaques.pop().unwrap();
                    self.close_opaque(&n, l, *line, lets);
                    continue;
                }
                Item::End { name, line } => {
                    match self.sections.pop() {
                        Some((n, _)) if &n == name => {}
                        _ => return Err(format!("line {}: 'end {}' closes no open section of that name", line, name)),
                    }
                    continue;
                }
                _ => {}
            }
            let it = self.in_sections(&it);
            self.item(&it);
            let ok = self.results.last().map_or(false, |r| r.ok);
            if let Item::Let { name, line, .. } = &it {
                if let Some((sn, en)) = data.iter().find(|d| ok && &d.1 == name) {
                    self.register_datum(sn, en).map_err(|e| format!("line {}: trunc-datum {} {}: {}", line, sn, en, e))?;
                }
            }
            if let (Item::Let { name, .. }, Some(pre), true) = (&it, &lim1, ok) {
                if name.strip_prefix(pre.as_str()).is_some_and(|n| crate::tlimone::LIM1.contains(&n)) {
                    lim1_left -= 1;
                    if lim1_left == 0 {
                        self.register_lim1(pre)?;
                    }
                }
            }
            if let (Item::Let { name, .. }, Some(blk)) = (&it, self.opaques.last_mut()) {
                if ok {
                    blk.2.push((name.clone(), it.clone()));
                }
            } else if let Item::Let { name, ty: Some(_), line, .. } = &it {
                if self.opaque_all && ok {
                    self.close_opaque("auto", *line, *line, vec![(name.clone(), it.clone())]);
                }
            }
        }
        if let Some((n, _, _)) = self.opaques.last() {
            return Err(format!("opaque {} is not closed", n));
        }
        self.insert = saved_insert;
        self.own_src = saved_own;
        self.ck.surface = saved_surface;
        if let Some((n, _)) = self.sections.last() {
            return Err(format!("section {} is not closed", n));
        }
        Ok(())
    }

    /// S94: register two checked lets as the datum (s_C, ε_C) of `trunc n` at
    /// the object C, n ≤ 1. Nothing is assumed: the types are
    /// compared with those of the datum, and what is built from the datum is
    /// checked where it is used. The lets may have parameters, the same for
    /// both: objects, and `Trunc` data of these at levels ≤ 1. If C is itself
    /// the parameter, with its datum one level below, they are a step (T-cum).
    fn register_datum(&mut self, sn: &str, en: &str) -> R<()> {
        let mut ts = vec![];
        for n in [sn, en] {
            match self.defs.get(n) {
                Some(Def::Let { params, body, .. }) => ts.push((params.clone(), *body)),
                _ => return Err(format!("{} is not a let", n)),
            }
        }
        let ((sp, s), (ps, e)) = (ts[0].clone(), ts[1].clone());
        if sp.len() != ps.len() {
            return Err(format!("{} and {} have different parameters", sn, en));
        }
        // s over the parameters of e
        let mut m = HashMap::new();
        for (&a, &b) in sp.iter().zip(&ps) {
            let t = self.ck.st.vars[a as usize].ty;
            if self.ck.st.subst_ty(t, &m, &mut HashMap::new()) != self.ck.st.vars[b as usize].ty {
                return Err(format!("{} and {} have different parameters", sn, en));
            }
            let v = self.ck.st.var(b);
            m.insert(a, v);
        }
        let s = self.ck.st.subst_tm(s, &m, &mut HashMap::new());
        let mut objs = vec![];
        let mut rest: Vec<VarId> = vec![];
        for &p in &ps {
            if self.ck.st.vars[p as usize].ty == self.ck.st.star {
                objs.push((p, None));
            } else {
                rest.push(p);
            }
        }
        for o in objs.iter_mut() {
            if let Some((l, sv, ev)) = self.ck.trunc_datum.get(&o.0).copied() {
                if let (Tm::Var(sv), Tm::Var(ev)) = (self.ck.st.tmd(sv).clone(), self.ck.st.tmd(ev).clone()) {
                    if l <= 1 && rest.contains(&sv) && rest.contains(&ev) {
                        rest.retain(|&r| r != sv && r != ev);
                        o.1 = Some((l, sv, ev));
                    }
                }
            }
        }
        if !rest.is_empty() {
            return Err(format!("a parameter of {} is neither an object nor part of a Trunc datum of level ≤ 1", en));
        }
        let (st, et) = (self.ck.infer(s)?, self.ck.infer(e)?);
        let Ty::Arr(_, _, c) = self.ck.st.tyd(st).clone() else { return Err(format!("{} is not a map", sn)) };
        // at n = 1, s_C ends in C₁C, the cone of an arrow of C
        let c = match self.ck.st.tmd(c).clone() {
            Tm::Sg(SgK::Car(0), b, a) if a.is_empty() && self.ck.is_lim(b) => match self.ck.cone_legs_at(b, 1) {
                Some(o) if self.ck.trunc_s_ty(o, 1)? == st => o,
                _ => c,
            },
            _ => c,
        };
        // at a variable, from its own datum one level below, it is a step (T-cum)
        if let Tm::Var(v) = self.ck.st.tmd(c).clone() {
            let [(o, Some((l, _, _)))] = objs[..] else { return Err(format!("{} is a datum of a variable, so its parameters have to be this object and its datum one level below", sn)) };
            if o != v || l < 0 || self.ck.trunc_s_ty(c, l + 1)? != st || self.ck.trunc_e_ty(c, l + 1, s)? != et {
                return Err(format!("{} and {} are not a datum of the variable one level above its own", sn, en));
            }
            self.ck.trunc_up.insert(l, crate::check::TrScheme { n: l + 1, c, s, e, objs });
            return Ok(());
        }
        // else any object would do for it, and `reg_match` could not find it
        if let Some(o) = objs.iter().find(|o| !self.ck.st.facts(c).0.contains(&o.0)) {
            let v = self.ck.st.var(o.0);
            return Err(format!("the parameter {} of {} does not occur in the object {}", self.ck.pp(v), en, self.ck.pp(c)));
        }
        for n in -2..=1 {
            if self.ck.trunc_s_ty(c, n)? == st {
                let want = self.ck.trunc_e_ty(c, n, s)?;
                if want != et {
                    return Err(format!("{} has type {}, and the datum of trunc {} needs {}", en, self.ck.pp_ty(et), n, self.ck.pp_ty(want)));
                }
                if objs.is_empty() {
                    self.ck.trunc_reg.insert(c, (n, s, e));
                } else {
                    self.ck.trunc_schemes.push(crate::check::TrScheme { n, c, s, e, objs });
                    self.ck.trunc_match.clear();
                }
                return Ok(());
            }
        }
        Err(format!("{} is not the first part of a datum of trunc n, n ≤ 1", sn))
    }

    /// S74: the lemmas for (T-lim) at n = 1, checked lets. What the checker
    /// builds from them is inferred like any term, so no type is trusted here
    fn register_lim1(&mut self, pre: &str) -> R<()> {
        for n in crate::tlimone::LIM1 {
            match self.defs.get(&format!("{}{}", pre, n)) {
                Some(Def::Let { params, body, .. }) => self.ck.trunc_lim1.insert(n, (params.clone(), *body)),
                _ => return Err(format!("trunc-lim: {}{} is not a let", pre, n)),
            };
        }
        Ok(())
    }

    fn item(&mut self, it: &Item) {
        self.datum_snap.clear();
        let t0 = Instant::now();
        let c0 = self.ck.cnt.clone();
        let (name, line, expect_fail) = match it {
            Item::Coh { name, line, expect_fail, .. } => (format!("{}coh {}", if *expect_fail { "fail " } else { "" }, name), *line, *expect_fail),
            Item::Con { name, line, expect_fail, .. } => (format!("{}con {}", if *expect_fail { "fail " } else { "" }, name), *line, *expect_fail),
            Item::Let { name, line, .. } => (format!("let {}", name), *line, false),
            Item::Symbol { name, line, .. } => (format!("symbol {}", name), *line, false),
            Item::Check { label, line, expect_fail, .. } => (
                format!("{} {}", if *expect_fail { "fail" } else { "check" }, label.clone().unwrap_or_default()),
                *line,
                *expect_fail,
            ),
            Item::Import(_) | Item::ImportAs(..) | Item::Include(_) | Item::Section { .. } | Item::End { .. } | Item::Opaque { .. } => unreachable!(),
        };
        self.pending_check = None;
        self.pending_reject = None;
        self.item_vars.clear();
        self.pending_head = None;
        let res = self.item_inner(it);
        if let (Err(_), Some(pr), true) = (&res, self.pending_reject.take(), expect_fail) {
            self.rejected.push((format!("{}:{}", self.file, line), pr.0, pr.1, pr.2));
            let d = if self.ck.grpd_datum.is_empty() { self.datum_snap.clone() } else { self.ck.grpd_datum.clone() };
            if !d.is_empty() {
                self.item_datum.insert(format!("{}:{}", self.file, line), d);
            }
        }
        if let (Err(_), Some(h), true) = (&res, self.pending_head.take(), expect_fail) {
            self.rejected_heads.push((format!("{}:{}", self.file, line), h));
        }
        if let (Ok(_), Some(pc), false) = (&res, self.pending_check.take(), expect_fail) {
            if matches!(it, Item::Let { .. }) {
                self.let_labels.insert(format!("{}:{}", self.file, line));
            }
            self.checks.push((format!("{}:{}", self.file, line), pc.0, pc.1, pc.2));
            let d = if self.ck.grpd_datum.is_empty() { self.datum_snap.clone() } else { self.ck.grpd_datum.clone() };
            if !d.is_empty() {
                self.item_datum.insert(format!("{}:{}", self.file, line), d);
            }
        }
        let sweep_now = self.sweep && res.is_ok() && !expect_fail;
        let elapsed = t0.elapsed();
        let (ok, msg, term, ty) = match res {
            Ok((t, ty)) => (!expect_fail, if expect_fail { "accepted, but expected to fail".to_string() } else { self.item_note.take().unwrap_or_default() }, t, ty),
            Err(e) => (expect_fail, e, None, None),
        };
        self.item_note = None;
        if std::env::var("KCHECK_TRACE").is_ok() {
            eprintln!("{} {} nodes={} tys={}", line, name, self.ck.st.tms.len(), self.ck.st.tys.len());
        }
        // the DAG size of a definition is O(size) to compute, so it is
        // reported for checks and heads only (a let shows 0)
        let with_dag = !matches!(it, Item::Let { .. });
        self.ck.last_trw = match term { Some(t) => self.ck.trunc_provenance(t), None => [0; 6] };
        let r = stats::measure(&self.ck, &mut self.sizes, with_dag, &self.file, &name, line, ok, expect_fail, msg, term, ty, elapsed, &c0);
        self.results.push(r);
        if self.draw && ok && !expect_fail && matches!(it, Item::Let { .. } | Item::Check { .. }) {
            if let Some(s) = ty.and_then(|ty| self.ck.draw_report(term, ty)) {
                self.results.last_mut().unwrap().reports.push(s);
            }
        }
        if sweep_now {
            self.sweep_item(it, &name, line);
        }
        if self.rw_sweep && ok && !expect_fail {
            self.rw_sweep_item(it, &name, line);
        }
    }

    /// Q3.3 D: prepend the open sections' assumptions to a check or let.
    /// Used-only scoping: an assumption is included when the item's own
    /// context, type or body names it, or an included assumption's type
    /// does. Section variables become implicit parameters of a `let`.
    fn in_sections(&self, it: &Item) -> Item {
        if self.sections.is_empty() {
            return it.clone();
        }
        let (ctx, ty, body) = match it {
            Item::Check { ctx, ty, body, .. } => (ctx, Some(ty), body),
            Item::Let { ctx, ty, body, .. } => (ctx, ty.as_ref(), body),
            _ => return it.clone(),
        };
        let mut sec: Vec<Binder> = vec![];
        for (_, c) in &self.sections {
            for b in c {
                for n in &b.names {
                    sec.push(Binder { names: vec![n.clone()], ty: b.ty.clone(), implicit: true });
                }
            }
        }
        let mut used: Vec<String> = vec![];
        for b in ctx {
            idents_ty(&b.ty, &mut used);
        }
        if let Some(t) = ty {
            idents_ty(t, &mut used);
        }
        idents_expr(body, &mut used);
        let mut keep = vec![false; sec.len()];
        // close under dependency: walk backwards, an included binder's type
        // names earlier assumptions
        for i in (0..sec.len()).rev() {
            if used.contains(&sec[i].names[0]) {
                keep[i] = true;
            }
            if keep[i] {
                idents_ty(&sec[i].ty, &mut used);
            }
        }
        // the data of an included assumption come with it: its `Inv(x)`,
        // `Grpd(C, k)` and `Trunc(C, n)` entries
        for i in 0..sec.len() {
            if let Type::Datum(d, _, _) = &sec[i].ty {
                let x = match d {
                    Datum::Inv(x) | Datum::Ps(x) | Datum::Mix(x) | Datum::Grpd(x, _) | Datum::Trunc(x, _) => x,
                };
                if let Expr::Id(n, _) = x {
                    if let Some(j) = sec.iter().position(|b| &b.names[0] == n) {
                        if keep[j] {
                            keep[i] = true;
                        }
                    }
                }
            }
        }
        let mut nctx: Vec<Binder> = sec.into_iter().zip(keep).filter(|(_, k)| *k).map(|(b, _)| b).collect();
        nctx.extend(ctx.iter().cloned());
        match it {
            Item::Check { ty, body, line, expect_fail, label, .. } => Item::Check { ctx: nctx, ty: ty.clone(), body: body.clone(), line: *line, expect_fail: *expect_fail, label: label.clone() },
            Item::Let { name, ty, body, line, .. } => Item::Let { name: name.clone(), ctx: nctx, ty: ty.clone(), body: body.clone(), line: *line },
            _ => unreachable!(),
        }
    }

    /// S73(a) measurement: replace each application of a named coherence
    /// head in a passing item's body by a hole, one at a time, and record
    /// whether the item still checks with the hole filled.
    fn sweep_item(&mut self, it: &Item, name: &str, line: usize) {
        let body = match it {
            Item::Check { body, .. } | Item::Let { body, .. } => body.clone(),
            _ => return,
        };
        let mut sites = vec![];
        let mut k = 0;
        self.coh_sites(&body, &mut k, &mut sites);
        let saved_def = if let Item::Let { name: ln, .. } = it { self.defs.get(ln).map(|_| ln.clone()) } else { None };
        let saved = saved_def.as_ref().and_then(|ln| self.defs.remove(ln));
        for (i, hname) in sites {
            let mut k = 0;
            let b2 = replace_nth(&body, i, &mut k);
            let it2 = match it {
                Item::Check { ctx, ty, line, label, .. } => Item::Check { ctx: ctx.clone(), ty: ty.clone(), body: b2, line: *line, expect_fail: false, label: label.clone() },
                Item::Let { name, ctx, ty, line, .. } => Item::Let { name: name.clone(), ctx: ctx.clone(), ty: ty.clone(), body: b2, line: *line },
                _ => unreachable!(),
            };
            let f0 = self.ck.fill_stats.clone();
            let res = self.item_inner(&it2);
            if let Some(ln) = &saved_def {
                self.defs.remove(ln);
            }
            let f1 = self.ck.fill_stats.clone();
            let how = if f1.named > f0.named {
                "filled (named coherence)"
            } else if f1.beta_paths > f0.beta_paths {
                "filled (β on paths)"
            } else if f1.inverted > f0.inverted {
                "filled (inverse of a one-head fill)"
            } else {
                "filled (one head, identity, or read off)"
            };
            let verdict = match res {
                Ok(_) => how.to_string(),
                Err(e) if (e.contains("needs a known type") || e.contains("cannot determine the type"))
                    && matches!(it, Item::Let { ty: None, .. }) => "no type: a let without a declared type".to_string(),
                Err(e) if e.contains("needs a known type") || e.contains("cannot determine the type") => {
                    let short: String = e.chars().take(200).collect();
                    format!("no type known at the hole: {}", short)
                }
                Err(e) if e.contains("cannot fill the hole") => {
                    let short: String = e.chars().take(300).collect();
                    format!("not filled: {}", short)
                }
                Err(e) => {
                    let short: String = e.chars().take(300).collect();
                    format!("filled, but the item no longer checks: {}", short)
                }
            };
            self.sweep_out.push((format!("{}:{} {}", self.file, line, name), hname, verdict));
        }
        self.pending_check = None;
        if let (Some(ln), Some(d)) = (saved_def, saved) {
            self.defs.insert(ln, d);
        }
    }

    fn coh_sites(&self, e: &Expr, k: &mut usize, out: &mut Vec<(usize, String)>) {
        let me = *k;
        *k += 1;
        match e {
            Expr::App(n, g, _) => {
                // only derivable cells (dim A > dim P: coherences, and the
                // Gray-directed operation cells such as the interchanger),
                // not composites (dim A = dim P), which are the proof's content
                if let Some(Def::Head { head, .. }) = self.defs.get(n) {
                    let hd = self.ck.st.heads.get(*head).clone();
                    let dp = self.ck.st.ctxs.get(hd.ctx).iter().map(|e| self.ck.st.ty_dim(e.ty)).max().unwrap_or(0);
                    if self.ck.st.ty_dim(hd.ty) > dp {
                        out.push((me, n.clone()));
                    }
                }
                for x in g.iter().flatten() {
                    self.coh_sites(x, k, out);
                }
            }
            Expr::Sub(_, xs, _) | Expr::Lim(_, xs) => {
                for x in xs {
                    self.coh_sites(x, k, out);
                }
            }
            Expr::Match(b, cl, _) => {
                self.coh_sites(b, k, out);
                for (_, x) in cl {
                    self.coh_sites(x, k, out);
                }
            }
            _ => {}
        }
    }

    /// Give a name its meaning. A name has one meaning (surface decision
    /// Q1.1), so another definition of it is refused, also when one of the
    /// two is imported. The same definition again is no other meaning.
    fn define(&mut self, name: &str, d: Def) -> R<()> {
        if let Some(old) = self.defs.get(name).cloned() {
            if !self.same_def(&old, &d) {
                return Err(self.taken(name));
            }
        }
        self.def_file.insert(name.to_string(), self.file.clone());
        self.defs.insert(name.to_string(), d);
        Ok(())
    }

    /// The refusal of a name that has a meaning. It is not a verdict of the
    /// kernel, so nothing of the item goes to the second check
    fn taken(&mut self, name: &str) -> String {
        (self.pending_head, self.pending_check, self.pending_reject) = (None, None, None);
        match self.def_file.get(name) {
            Some(f) if *f != self.file => format!("{} is already defined, in {}; a name has one meaning, so give this one another name", name, f),
            _ => format!("{} is already defined in this file; a name has one meaning, so give this one another name", name),
        }
    }

    /// Do two definitions agree, up to the names of the parameters?
    fn same_def(&mut self, a: &Def, b: &Def) -> bool {
        match (a, b) {
            (Def::Head { head: h, explicit: e }, Def::Head { head: h2, explicit: e2 }) => h == h2 && e == e2,
            (Def::Let { params: p, explicit: e, body: t, names: l }, Def::Let { params: q, explicit: e2, body: u, names: l2 }) => {
                if t == u && p == q && e == e2 && matches!((l, l2), (None, None)) {
                    return true;
                }
                if p.len() != q.len() || e != e2 {
                    return false;
                }
                // the entries of a signature have names too
                let l = match l {
                    Some(EntryNames::Of(v)) => p.iter().position(|x| x == v).map(|i| EntryNames::Of(q[i])),
                    _ => l.clone(),
                };
                if l != *l2 {
                    return false;
                }
                let mut m = HashMap::new();
                for (&x, &y) in p.iter().zip(q) {
                    let ty = self.ck.st.vars[x as usize].ty;
                    if self.ck.st.subst_ty(ty, &m, &mut HashMap::new()) != self.ck.st.vars[y as usize].ty {
                        return false;
                    }
                    let v = self.ck.st.var(y);
                    m.insert(x, v);
                }
                self.ck.st.subst_tm(*t, &m, &mut HashMap::new()) == *u
            }
            _ => false,
        }
    }

    fn item_inner(&mut self, it: &Item) -> R<(Option<TmId>, Option<TyId>)> {
        match it {
            Item::Con { name, ctx, ty, body, .. } => self.con(name, ctx, ty, body),
            Item::Symbol { name, ctx, ty, .. } => self.symbol(name, ctx, ty),
            Item::Coh { name, ctx, ty, disp, .. } => {
                // review D-1: grpd_k and trunc n are data, and a coherence's
                // context is a pasting context, so it has no place for them
                if let Some(b) = ctx.iter().find(|b| matches!(b.ty, Type::Datum(Datum::Grpd(..) | Datum::Trunc(..), ..))) {
                    return Err(format!("{} is a datum in a coherence's context; a pasting context has no entries for it (put it in a check or a let)", b.names.join(" ")));
                }
                let (es, names, map) = self.closed_ctx(ctx, false)?;
                // the type, over the context's variables, then in level form
                self.scopes.push(HashMap::new());
                let res = (|| -> R<TyId> {
                    for (v, _) in map.iter() {
                        let n = self.ck.st.vars[*v as usize].name.clone();
                        let t = self.ck.st.var(*v);
                        self.scopes.last_mut().unwrap().insert(n, t);
                    }
                    self.ty(ty)
                })();
                self.scopes.pop();
                let tyv = res?;
                let mut memo = HashMap::new();
                let lty = self.ck.st.subst_ty(tyv, &map, &mut memo);
                let c = self.ck.st.ctxs.intern(es.clone());
                // head parameter names are not diagram-entry aliases
                self.ck.st.ctx_names.entry(c).or_insert(names.clone());
                let h = self.ck.st.heads.intern(Head { ctx: c, ty: lty, disp: 0 });
                self.ck.st.head_names.insert(h, name.clone());
                if self.own_src {
                    self.ck.st.add_gen_name(h, &name, true);
                }
                // a contraction that the user writes can be refused where the
                // coherence is not; the Rocq kernel finds its own
                self.pending_head = Some(h).filter(|_| disp.is_none());
                // a head with ≡-entries carries its contraction, displayed
                // (the elaborator chooses it; the kernel verifies it)
                let h = match disp {
                    None => self.ck.displayed(h),
                    Some((steps, order)) => {
                        let ix = |n: &String| names.iter().position(|x| x == n).map(|i| i as u32).ok_or_else(|| format!("{} is not an entry of the context", n));
                        let mut st = vec![];
                        for (c, y) in steps {
                            st.push((ix(c)?, ix(y)?));
                        }
                        let mut od = vec![];
                        for x in order {
                            od.push(ix(x)?);
                        }
                        let di = self.ck.st.disps.intern(Disp { steps: st, order: od });
                        let h2 = self.ck.st.heads.intern(Head { ctx: c, ty: lty, disp: di });
                        self.ck.st.head_names.insert(h2, name.clone());
                        if self.own_src {
                            self.ck.st.add_gen_name(h2, &name, true);
                        }
                        h2
                    }
                };
                if let Err(e) = self.ck.check_head(h) {
                    if !e.starts_with("side condition fails") || e.contains("(SLOT-coh)") || self.ck.raw_print {
                        return Err(e);
                    }
                    // K6 + Q2.3: the type as written (definitions folded),
                    // the supports (option B), and the reversed type (option C)
                    let hint = if e.ends_with("The reversed type is accepted.") { " The reversed type is accepted." } else { "" };
                    let diag = self.ck.gray.diagnose(&self.ck.st, h, &names).unwrap_or_default();
                    return Err(format!("side condition fails for {} : {}.{}{}", name, self.ck.pp_ty(tyv), diag, hint));
                }
                // locally maximal variables are the explicit arguments
                let mut used = vec![false; es.len()];
                for e in &es {
                    // a multimap node uses its inputs and output
                    if let Ty::Multi(ins, out) = self.ck.st.tyv(e.ty) {
                        for x in ins.into_iter().chain(std::iter::once(out)) {
                            if let Tm::Lvl(i) = self.ck.st.tmd(x) {
                                used[*i as usize] = true;
                            }
                        }
                        continue;
                    }
                    // every variable that occurs in an entry's type (≡ and
                    // mixed contexts included)
                    let mut memo = HashMap::new();
                    let mut ls: Vec<u32> = vec![];
                    self.ck.st.map_ty(e.ty, 0, &mut |_, n, _| {
                        if let Tm::Lvl(i) = n {
                            ls.push(*i);
                        }
                        None
                    }, &mut memo);
                    for i in ls {
                        if (i as usize) < used.len() {
                            used[i as usize] = true;
                        }
                    }
                }
                let explicit: Vec<u32> = (0..es.len() as u32).filter(|i| !used[*i as usize]).collect();
                self.ck.head_explicit.insert(h, explicit.clone());
                self.define(name, Def::Head { head: h, explicit })?;
                self.head_order.push(name.clone());
                let lv: Vec<TmId> = (0..es.len() as u32).map(|i| self.ck.st.lvl(i)).collect();
                let ht = self.ck.st.tm(Tm::Coh(h, lv));
                Ok((Some(ht), Some(lty)))
            }
            Item::Let { name, ctx, ty, body, .. } => {
                // item 2 (review D-1): a let's `{g : Grpd(C, 1)}` is
                // the datum, as implicit parameters filled at each use by the
                // datum of the argument
                if !self.ck.grpd_datum.is_empty() {
                    self.ck.grpd_datum.clear();
                    self.ck.clear_inv_memos();
                }
                self.datum_here = true;
                let r = self.open_ctx(ctx);
                self.datum_here = false;
                if !self.ck.grpd_datum.is_empty() {
                    self.ck.clear_inv_memos();
                }
                let (vs, imp) = match r {
                    Ok(x) => x,
                    Err(e) => {
                        self.ck.grpd_datum.clear();
                        return Err(e);
                    }
                };
                let mut names = None;
                let res = (|| -> R<(TmId, TyId)> {
                    let want = match ty {
                        Some(ty) if needs_want(body) => Some(self.ty(ty)?),
                        _ => None,
                    };
                    let t = self.expr_want(body, want)?;
                    names = self.entry_names(body, true);
                    let tt = self.ck.infer(t)?;
                    let (t, tt) = match ty {
                        Some(ty) => {
                            let exp = self.ty(ty)?;
                            self.close_gap(t, tt, exp)?
                        }
                        None => (t, tt),
                    };
                    if let Some(ty) = ty {
                        let exp = self.ty(ty)?;
                        if exp != tt {
                            return Err(format!("the body has type {}, declared {}", self.ck.pp_ty(tt), self.ck.pp_ty(exp)));
                        }
                    }
                    Ok((t, tt))
                })();
                self.scopes.pop();
                if !self.ck.grpd_datum.is_empty() {
                    self.datum_snap = std::mem::take(&mut self.ck.grpd_datum);
                    self.ck.clear_inv_memos();
                }
                let (t, tt) = res?;
                // S174: a let is exported to the second check like a check
                self.pending_check = Some((vs.clone(), tt, t));
                self.define(name, Def::Let { params: vs, explicit: imp.iter().map(|x| !x).collect(), body: t, names })?;
                self.let_src.insert(name.clone(), (ctx.clone(), ty.clone(), body.clone()));
                Ok((Some(t), Some(tt)))
            }
            Item::Check { ctx, ty, body, .. } => {
                if !self.ck.grpd_datum.is_empty() {
                    self.ck.grpd_datum.clear();
                    self.ck.clear_inv_memos();
                }
                self.datum_here = true;
                let r = self.open_ctx(ctx);
                self.datum_here = false;
                if !self.ck.grpd_datum.is_empty() {
                    // Inv built here may use this item's datum entries
                    self.ck.clear_inv_memos();
                }
                let (vs, _) = r?;
                self.item_vars = vs.clone();
                let res = (|| -> R<(TmId, TyId)> {
                    let exp = self.ty(ty)?;
                    self.ck.check_ty(exp)?;
                    let t = self.expr_want(body, Some(exp))?;
                    self.pending_reject = Some((vs.clone(), exp, t));
                    if exp == self.ck.st.star {
                        self.ck.not_list(t)?;
                    }
                    let tt = self.ck.infer(t)?;
                    let (t, tt) = self.close_gap(t, tt, exp)?;
                    if exp != tt {
                        return Err(format!("the term has type {}, expected {}", self.ck.pp_ty(tt), self.ck.pp_ty(exp)));
                    }
                    Ok((t, tt))
                })();
                self.scopes.pop();
                if !self.ck.grpd_datum.is_empty() {
                    self.datum_snap = std::mem::take(&mut self.ck.grpd_datum);
                    self.ck.clear_inv_memos();
                }
                let (t, tt) = res?;
                self.pending_check = Some((vs, tt, t));
                Ok((Some(t), Some(tt)))
            }
            Item::Import(_) | Item::ImportAs(..) | Item::Include(_) | Item::Section { .. } | Item::End { .. } | Item::Opaque { .. } => Ok((None, None)),
        }
    }

    // ---------------------------------------------------------------
    // Opaque definitions (notes/opaque-definitions.md). A producer step:
    // what it hands the kernel is the table entry (Δ_o, B_o, body), and the
    // kernel's (opq) rule reads only Δ_o and B_o.

    /// The contraction rule (con) at (≡), spec/kernel-summary.md §4 and
    /// notes/three-simplifications.md §2.2:
    ///   `con J (Γ) (y : B) (c : u == y) : C := p`   (or `c : y == u`)
    /// with E = (y, c) the last two entries, u a term over Γ, C a type of
    /// cells over Γ, E, and p : C[δ] a term over Γ, δ = (u, refl_u). Then
    /// J[σ, e] : C[σ, e], and J_beta over Γ is (con-β):
    /// J[Γ, u, refl_u] ≡ p. Nothing else is contracted and p is any term
    /// (no pattern). Both are primitive heads with no body (Store::opqs
    /// with `prim`).
    fn con(&mut self, name: &str, ctx: &[Binder], ty: &Type, body: &Expr) -> R<(Option<TmId>, Option<TyId>)> {
        // review C-1: y and c are plain entries (data entries would
        // come after them, so E would not be last)
        let mut tail: Vec<&Binder> = vec![];
        let mut cnt = 0;
        for b in ctx.iter().rev() {
            if cnt >= 2 {
                break;
            }
            cnt += b.names.len();
            tail.push(b);
        }
        if tail.iter().any(|b| matches!(b.ty, Type::Datum(..))) {
            return Err("(con): y and c are not data".into());
        }
        let (vs, _imp) = self.open_ctx(ctx)?;
        let res = self.con_in(name, &vs, ty, body);
        self.scopes.pop();
        res
    }

    /// a primitive head over the context xs with the type ty, and its name
    fn register_prim(&mut self, nm: &str, xs: &[VarId], ex: Vec<bool>, ty: TyId) -> R<TmId> {
        let l = xs.iter().enumerate().map(|(i, x)| (*x, self.ck.st.lvl(i as u32))).collect::<HashMap<VarId, TmId>>();
        let mut es = vec![];
        for x in xs {
            let v = self.ck.st.vars[*x as usize].clone();
            let mut memo = HashMap::new();
            let t = self.ck.st.subst_ty(v.ty, &l, &mut memo);
            es.push(Entry { ty: t });
        }
        let c = self.ck.st.ctxs.intern(es);
        let ns: Vec<String> = xs.iter().map(|x| self.ck.st.vars[*x as usize].name.clone()).collect();
        self.ck.st.ctx_names.entry(c).or_insert(ns);
        let mut memo = HashMap::new();
        let tyl = self.ck.st.subst_ty(ty, &l, &mut memo);
        let o = self.ck.st.opqs.len() as OpqId;
        let dummy = self.ck.st.lvl(0);
        self.ck.st.opqs.push(OpqDef { name: nm.to_string(), ctx: c, ty: tyl, body: dummy, explicit: ex.clone(), prim: true });
        let args: Vec<TmId> = xs.iter().map(|x| self.ck.st.var(*x)).collect();
        let stub = self.ck.st.tm(Tm::Opq(o, args));
        let st_ty = self.ck.infer(stub)?;
        if st_ty != ty {
            return Err("internal: (opq) at the parameters is not the type".into());
        }
        self.define(nm, Def::Let { params: xs.to_vec(), explicit: ex, body: stub, names: None })?;
        Ok(stub)
    }

    fn locally_maximal(&mut self, xs: &[VarId]) -> Vec<bool> {
        let mut used = vec![false; xs.len()];
        for x in xs {
            let t = self.ck.st.vars[*x as usize].ty;
            let mut ws = vec![];
            self.ck.st.vars_in_ty(t, &mut ws);
            for w in ws {
                if let Some(p) = xs.iter().position(|z| *z == w) {
                    used[p] = true;
                }
            }
        }
        used.iter().map(|u| !u).collect()
    }

    /// An operation symbol of the kernel (sheet §10), in core.ktt only
    fn symbol(&mut self, name: &str, ctx: &[Binder], ty: &Type) -> R<(Option<TmId>, Option<TyId>)> {
        if !self.in_core {
            return Err("a symbol is declared by the checker (src/core.ktt), not by a user".into());
        }
        let (vs, _) = self.open_ctx(ctx)?;
        let a = self.ty(ty);
        self.scopes.pop();
        let a = a?;
        self.ck.check_ty(a)?;
        let t = self.register_prim(name, &vs, vec![true; vs.len()], a)?;
        let Tm::Opq(o, _) = self.ck.st.tmd(t).clone() else { unreachable!() };
        self.ck.symbols.push(o);
        Ok((Some(t), Some(a)))
    }

    fn con_in(&mut self, name: &str, vs: &[VarId], ty: &Type, body: &Expr) -> R<(Option<TmId>, Option<TyId>)> {
        let n = vs.len();
        if n < 2 {
            return Err("(con): the context must end with (y : B) (c : u == y) or (c : y == u)".into());
        }
        let (yv, cv) = (vs[n - 2], vs[n - 1]);
        let gam = &vs[..n - 2];
        let yt = self.ck.st.var(yv);
        let ytype = self.ck.st.vars[yv as usize].ty;
        let ctype = self.ck.st.vars[cv as usize].ty;
        let (b, l, r) = match self.ck.st.tyd(ctype).clone() {
            Ty::Eqv(b, l, r) => (b, l, r),
            _ => return Err("(con): the last entry must be a cell of type ≡ (u == y or y == u)".into()),
        };
        let u = if r == yt && l != yt {
            l
        } else if l == yt && r != yt {
            r
        } else {
            return Err("(con): the last entry must be c : u == y or c : y == u, with y the entry before it".into());
        };
        if b != ytype {
            return Err("(con): the ends of c must have y's type".into());
        }
        let mut ws = vec![];
        self.ck.st.vars_in(u, &mut ws);
        if ws.contains(&yv) {
            return Err("(con): u mentions y".into());
        }
        let a = self.ty(ty)?;
        self.ck.check_ty(a)?;
        if a == self.ck.st.star {
            return Err("(con): C must be a type of cells".into());
        }
        // δ = (u, refl_u), and C[δ]
        let ru = self.ck.refl(u)?;
        let mut sub: HashMap<VarId, TmId> = HashMap::new();
        sub.insert(yv, u);
        sub.insert(cv, ru);
        let mut memo = HashMap::new();
        let ad = self.ck.st.subst_ty(a, &sub, &mut memo);
        let pt = self.expr_want(body, Some(ad))?;
        let mut ws = vec![];
        self.ck.st.vars_in(pt, &mut ws);
        if ws.contains(&yv) || ws.contains(&cv) {
            return Err("(con): p must be a term over Γ (it mentions y or c)".into());
        }
        let ptt = self.ck.infer(pt)?;
        if ptt != ad {
            return Err(format!("(con): p must have type C[u, refl u] = {}, but it has type {}", self.ck.pp_ty(ad), self.ck.pp_ty(ptt)));
        }
        let ex = self.locally_maximal(vs);
        // each `con` is a new operation symbol with its β, so both names have
        // to be free, also if the same `con` is written again
        for n in [name.to_string(), format!("{}_beta", name)] {
            if self.defs.contains_key(&n) {
                return Err(format!("{} (each `con` is a new operation symbol, so the same one again is refused too)", self.taken(&n)));
            }
        }
        let g = self.register_prim(name, vs, ex, a)?;
        // (con-β) over Γ: J[Γ, u, refl u] ≡ p
        let o = match self.ck.st.tmd(g).clone() { Tm::Opq(o, _) => o, _ => unreachable!() };
        let mut args: Vec<TmId> = gam.iter().map(|x| self.ck.st.var(*x)).collect();
        args.push(u);
        args.push(ru);
        let gd = self.ck.st.tm(Tm::Opq(o, args));
        let gdt = self.ck.infer(gd)?;
        if gdt != ad {
            return Err("internal: J[δ] does not have type C[δ]".into());
        }
        let bt = self.ck.st.ty(Ty::Eqv(ad, gd, pt));
        self.ck.check_ty(bt)?;
        let ex0 = self.locally_maximal(gam);
        let gb = self.register_prim(&format!("{}_beta", name), gam, ex0, bt)?;
        // the same as terms, by the other form of the rule
        let flip = l == yt;
        let c = self.ck.st.close_ty(a, &[yv, cv]);
        let ct = self.ck.st.var(cv);
        let ts = [(g, vs, self.ck.con_pt(flip, u, c, pt, yt, ct)?), (gb, gam, self.ck.conb_pt(flip, u, c, pt)?)];
        for (h, vs, t) in ts {
            let Tm::Opq(o, _) = *self.ck.st.tmd(h) else { unreachable!() };
            self.ck.con_terms.insert(o, (vs.to_vec(), t));
        }
        Ok((Some(g), Some(a)))
    }

    fn close_opaque(&mut self, blk: &str, _open_line: usize, end_line: usize, lets: Vec<(String, Item)>) {
        let first = self.ck.st.opqs.len() as OpqId;
        for (lname, it) in lets {
            let t0 = Instant::now();
            let c0 = self.ck.cnt.clone();
            let line = if let Item::Let { line, .. } = &it { *line } else { end_line };
            let res = self.opaque_one(&lname, &it);
            let (ok, msg) = match res {
                Ok(()) => (true, String::new()),
                Err(e) => (false, e),
            };
            let r = stats::measure(&self.ck, &mut self.sizes, false, &self.file.clone(), &format!("opaque {}: {}", blk, lname), line, ok, false, msg, None, None, t0.elapsed(), &c0);
            self.results.push(r);
        }
        for o in first..self.ck.st.opqs.len() as OpqId {
            if !self.ck.st.opqs[o as usize].prim {
                let ps = self.ck.st.opqs_in_interface(o);
                self.ck.shown.extend(ps.into_iter().filter(|&p| p >= first));
            }
        }
    }

    /// The body t0 : tt0 over vs0, moved to the unfolded interface. The two can
    /// differ by ≈ on the strict surface: an index with an earlier name of the
    /// block has its normal form with that name as one letter in the interface,
    /// and with the letters of its body in tt0.
    fn body_at_interface(&mut self, vs1: &[VarId], ty1: TyId, vs0: Vec<VarId>, t0: TmId) -> R<(Vec<VarId>, TmId)> {
        let (mut to, mut sol): (HashMap<VarId, TmId>, HashMap<VarId, TmId>) = (HashMap::new(), HashMap::new());
        let mut vs = vec![];
        let mut same = true;
        for (a, b) in vs1.iter().zip(&vs0) {
            let v = self.ck.st.vars[*a as usize].clone();
            let ty = self.ck.st.subst_ty(v.ty, &to, &mut HashMap::new());
            let ty = self.ck.st.unfold_ty(ty);
            let w = self.ck.st.fresh_var(&v.name, ty);
            let wt = self.ck.st.var(w);
            to.insert(*a, wt);
            let want = self.ck.st.vars[*b as usize].ty;
            let want = self.ck.st.subst_ty(want, &sol, &mut HashMap::new());
            same &= want == ty;
            let c = self.ck.coerce(wt, ty, want)?;
            sol.insert(*b, c);
            vs.push(w);
        }
        let want = self.ck.st.subst_ty(ty1, &to, &mut HashMap::new());
        let want = self.ck.st.unfold_ty(want);
        let r = self.ck.st.subst_tm_kept(t0, &sol);
        let r = self.ck.renorm(r)?;
        let have = self.ck.infer(r)?;
        if same && have == want {
            return Ok((vs0, t0));
        }
        Ok((vs, self.ck.coerce(r, have, want)?))
    }

    fn opaque_one(&mut self, lname: &str, it: &Item) -> R<()> {
        let (ctx, ty) = match it {
            Item::Let { ctx, ty: Some(ty), .. } => (ctx.clone(), ty.clone()),
            _ => return Err("an opaque let needs a declared type (its interface)".into()),
        };
        let (mut vs0, mut t0) = match self.defs.get(lname) {
            Some(Def::Let { params, body, .. }) => (params.clone(), *body),
            _ => return Err("not a transparent definition".into()),
        };
        let mut tt0 = self.ck.infer(t0)?;
        // the interface, elaborated again now that the earlier lets of the
        // block are opaque: it names their heads, not their bodies
        let (vs1, imp1) = self.open_ctx(&ctx)?;
        let ty1 = self.ty(&ty);
        self.scopes.pop();
        let ty1 = ty1?;
        if vs1.len() != vs0.len() {
            return Err("the parameters changed when the block was closed".into());
        }
        if self.ck.surface {
            (vs0, t0) = self.body_at_interface(&vs1, ty1, vs0, t0)?;
            tt0 = self.ck.infer(t0)?;
        }
        // its unfolding must be the interface the body was checked at
        let mut m01 = HashMap::new();
        for (a, b) in vs1.iter().zip(vs0.iter()) {
            let tb = self.ck.st.var(*b);
            m01.insert(*a, tb);
        }
        for (a, b) in vs1.iter().zip(vs0.iter()) {
            let ta = self.ck.st.vars[*a as usize].ty;
            let mut memo = HashMap::new();
            let ta = self.ck.st.subst_ty(ta, &m01, &mut memo);
            let ua = self.ck.st.unfold_ty(ta);
            if ua != self.ck.st.vars[*b as usize].ty {
                return Err(format!("parameter {} does not unfold to the parameter the body was checked in", self.ck.st.vars[*a as usize].name));
            }
        }
        let mut memo = HashMap::new();
        let ty1s = self.ck.st.subst_ty(ty1, &m01, &mut memo);
        if self.ck.st.unfold_ty(ty1s) != tt0 {
            return Err(format!("the interface {} does not unfold to the body's type {}", self.ck.pp_ty(ty1), self.ck.pp_ty(tt0)));
        }
        // nothing about the body is stored besides its type: its Inv or an
        // object datum are exported as further opaque definitions (sheet §10)
        // level form
        let mut l1 = HashMap::new();
        let mut l0 = HashMap::new();
        for (i, (a, b)) in vs1.iter().zip(vs0.iter()).enumerate() {
            let li = self.ck.st.lvl(i as u32);
            l1.insert(*a, li);
            l0.insert(*b, li);
        }
        let mut es = vec![];
        for a in &vs1 {
            let v = self.ck.st.vars[*a as usize].clone();
            let mut memo = HashMap::new();
            let ty = self.ck.st.subst_ty(v.ty, &l1, &mut memo);
            es.push(Entry { ty });
        }
        let names: Vec<String> = vs1.iter().map(|a| self.ck.st.vars[*a as usize].name.clone()).collect();
        let c = self.ck.st.ctxs.intern(es);
        self.ck.st.ctx_names.entry(c).or_insert(names);
        let mut memo = HashMap::new();
        let ty_l = self.ck.st.subst_ty(ty1, &l1, &mut memo);
        let mut memo = HashMap::new();
        let body_l = self.ck.st.subst_tm(t0, &l0, &mut memo);
        let explicit: Vec<bool> = imp1.iter().map(|x| !x).collect();
        let o = self.ck.st.opqs.len() as OpqId;
        self.ck.st.opqs.push(OpqDef { name: lname.to_string(), ctx: c, ty: ty_l, body: body_l, explicit: explicit.clone(), prim: false });
        let args: Vec<TmId> = vs1.iter().map(|a| self.ck.st.var(*a)).collect();
        let stub = self.ck.st.tm(Tm::Opq(o, args.clone()));
        // the kernel's (opq) rule at the parameters gives the interface back
        let st_ty = self.ck.infer(stub)?;
        if st_ty != ty1 {
            return Err("internal: (opq) at the parameters is not the interface".into());
        }
        // Inv of the body, built in its own context, is exported as two
        // further opaque heads `L.c : u ≡ v` and `L.d : |L.c| ≡ L` over the
        // same parameters (sheet §10: opaque definitions export Inv as
        // further opaque definitions). Nothing else about the body is kept.
        if let Ty::Arr(b1, u1, v1) = self.ck.st.tyd(ty1).clone() {
            if self.ck.has_inv(t0).unwrap_or(false) {
                let (c0, d0) = self.ck.inv_coh(t0)?;
                let cty = self.ck.st.ty(Ty::Eqv(b1, u1, v1));
                let mut memo = HashMap::new();
                let cty_l = self.ck.st.subst_ty(cty, &l1, &mut memo);
                let mut memo = HashMap::new();
                let c0_l = self.ck.st.subst_tm(c0, &l0, &mut memo);
                let oc = self.ck.st.opqs.len() as OpqId;
                self.ck.st.opqs.push(OpqDef { name: format!("{}.c", lname), ctx: c, ty: cty_l, body: c0_l, explicit: explicit.clone(), prim: false });
                let cstub = self.ck.st.tm(Tm::Opq(oc, args.clone()));
                if self.ck.infer(cstub)? != cty {
                    return Err("internal: the exported c of an opaque head".into());
                }
                let ac = self.ck.coh_abs(cstub)?;
                let dty = self.ck.st.ty(Ty::Eqv(ty1, ac, stub));
                let mut memo = HashMap::new();
                let dty_l = self.ck.st.subst_ty(dty, &l1, &mut memo);
                let mut memo = HashMap::new();
                let d0_l = self.ck.st.subst_tm(d0, &l0, &mut memo);
                let od = self.ck.st.opqs.len() as OpqId;
                self.ck.st.opqs.push(OpqDef { name: format!("{}.d", lname), ctx: c, ty: dty_l, body: d0_l, explicit: explicit.clone(), prim: false });
                let dstub = self.ck.st.tm(Tm::Opq(od, args.clone()));
                if self.ck.infer(dstub)? != dty {
                    return Err("internal: the exported d of an opaque head".into());
                }
                self.ck.opq_inv.insert(o, (oc, od));
            }
        }
        self.defs.insert(lname.to_string(), Def::Let { params: vs1, explicit, body: stub, names: None });
        self.let_src.remove(lname);
        // error messages fold terms back to the definitions that built them;
        // the transparent applications of this name are no longer its value
        self.ck.fold.retain(|_, v| v.0 != lname);
        Ok(())
    }

    /// --unfold-opaque: every accepted check, with its context, unfolded and
    /// checked again by the kernel with no opaque head in it. By the
    /// conservativity theorem (notes/opaque-definitions.md §4) this never
    /// fails; the pass tests the implementation against the theorem.
    pub fn unfold_opaque_all(&mut self) {
        let checks = self.checks.clone();
        let mut n = 0;
        let mut bad = 0;
        for (label, vs, ty, tm) in checks {
            let mut tys = vec![ty];
            let mut tms = vec![tm];
            let mut any = self.ck.st.has_opq(tm);
            for v in &vs {
                let vty = self.ck.st.vars[*v as usize].ty;
                tys.push(vty);
            }
            for &a in &tys {
                let mut ts = vec![];
                if let Ty::Arr(..) = self.ck.st.tyv(a) {
                    let mut x = a;
                    while let Ty::Arr(b, s, u) = self.ck.st.tyv(x) {
                        ts.push(s);
                        ts.push(u);
                        x = b;
                    }
                }
                for t in ts {
                    if self.ck.st.has_opq(t) {
                        any = true;
                    }
                }
            }
            tms.clear();
            if !any {
                continue;
            }
            n += 1;
            // the context, unfolded entry by entry
            let mut map = HashMap::new();
            for v in &vs {
                let info = self.ck.st.vars[*v as usize].clone();
                let mut memo = HashMap::new();
                let t1 = self.ck.st.subst_ty(info.ty, &map, &mut memo);
                let t2 = self.ck.st.unfold_ty(t1);
                let nv = self.ck.st.fresh_var(&info.name, t2);
                let nt = self.ck.st.var(nv);
                map.insert(*v, nt);
            }
            let mut memo = HashMap::new();
            let tm1 = self.ck.st.subst_tm(tm, &map, &mut memo);
            let tm2 = self.ck.st.unfold_tm(tm1);
            let mut memo = HashMap::new();
            let ty1 = self.ck.st.subst_ty(ty, &map, &mut memo);
            let ty2 = self.ck.st.unfold_ty(ty1);
            match self.ck.infer(tm2) {
                Ok(a) if a == ty2 => {}
                Ok(a) => {
                    bad += 1;
                    self.unfold_out.push(format!("{}: unfolded term has type {}, expected {}", label, self.ck.pp_ty(a), self.ck.pp_ty(ty2)));
                }
                Err(e) => {
                    bad += 1;
                    self.unfold_out.push(format!("{}: unfolded term rejected: {}", label, e));
                }
            }
        }
        // the primitive heads copied over unfolded definitions: their
        // contexts and types are checked again
        let copies: Vec<u32> = { let mut v: Vec<u32> = self.ck.st.unfold_prim.iter().filter(|(a, b)| a != b).map(|(_, b)| *b).collect(); v.sort(); v.dedup(); v };
        for o in copies {
            let d = self.ck.st.opqs[o as usize].clone();
            let es = self.ck.st.ctxs.get(d.ctx).clone();
            let mut args: Vec<TmId> = vec![];
            let mut err: Option<String> = None;
            for (i, e) in es.iter().enumerate() {
                let t = self.ck.st.inst_ty(e.ty, &args);
                if let Err(x) = self.ck.check_ty(t) { err = Some(format!("entry {}: {}", i + 1, x)); break; }
                let v = self.ck.st.fresh_var(&format!("u{}", i), t);
                args.push(self.ck.st.var(v));
            }
            if err.is_none() {
                let t = self.ck.st.inst_ty(d.ty, &args);
                if let Err(x) = self.ck.check_ty(t) { err = Some(format!("type: {}", x)); }
            }
            if let Some(x) = err {
                self.unfold_out.push(format!("{} over unfolded definitions: {} (disagree)", d.name, x));
            }
        }
        self.unfold_out.push(format!("{} checks mention opaque heads; unfolded and re-checked: {} agree, {} disagree", n, n - bad, bad));
    }
}
