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

use crate::check::{Checker, MK};
use crate::parse::*;
use crate::stats;
use crate::syntax::*;
use std::collections::HashMap;
use std::time::Instant;

mod rw;

pub enum Def {
    Head { head: HeadId, explicit: Vec<u32> },
    Let { params: Vec<VarId>, explicit: Vec<bool>, body: TmId },
}

/// item 4, slices 1 and 3: discrete limits, ⊤ and P₁ are the sheet's
/// cones (`notes/checker-lim-mu-retirement.md`); KLIM_LEGACY turns the
/// old Lim former back on for comparison
pub fn lim_sheet() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("KLIM_LEGACY").is_err())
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
    /// slice 5: inside the entries of an old `Mu{…}` (a source there stays an old initial model)
    in_legacy_mu: u32,
    /// item 2: give objects labelled grpd 1 their datum entries (check
    /// contexts only, for now)
    datum_here: bool,
    pub no_grpd_datum: bool,
    pub defs: HashMap<String, Def>,
    scopes: Vec<HashMap<String, TmId>>,
    pub results: Vec<stats::ItemResult>,
    /// accepted checks: (label, context variables, type, term), for export
    pub checks: Vec<(String, Vec<VarId>, TyId, TmId)>,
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
    /// reading core.ktt
    in_core: bool,
    pub file: String,
    /// The variable of a closed telescope is canonical in its prefix: two
    /// definitions with the same parameter telescope share their variables,
    /// so a definition applied to its own parameters (the common case in
    /// chains of lemmas) instantiates to nodes that already exist.
    sizes: stats::SizeMemo,
    canon: HashMap<(Vec<VarId>, TyId, Marks, String), VarId>,
    /// automatic coherence insertion (T₁) is on in this file
    /// (pragma `-- kcheck: insert`); an untrusted producer, see insert.rs
    pub insert: bool,
    /// the operation names of each `let B := Mu{…}` as declared: two
    /// declarations of one context are one object (Q7.1), so the names a
    /// `match` uses belong to the declaration, not to the object
    mu_names: HashMap<String, Vec<String>>,
    /// the operation names a `let F := fam S {…}` used, for famin(op; F) etc.
    fam_names: HashMap<String, Vec<String>>,
    /// named heads in order of declaration (the library a hole searches)
    head_order: Vec<String>,
    /// --hole-sweep: (item, replaced head, verdict)
    pub sweep: bool,
    pub sweep_out: Vec<(String, String, String)>,
    /// Q3.1 M2 / Q6.3 B simulation: unmarked declared cells of dimension
    /// ≥ 2 are `ps`, unmarked arrows of limit diagrams are `inv`
    pub pseudo_default: bool,
    /// Q3.3: report marks a passing item does not need
    pub lint: bool,
    pub lint_out: Vec<String>,
    /// Q3.3 B: infer minimal marks for each check by greedy descent
    pub infer: bool,
    /// variables given a mark by --pseudo-default in the current item
    defaulted: u32,
    /// open sections (Q3.3 D): name and assumptions
    sections: Vec<(String, Vec<Binder>)>,
    /// give every item of a section all of its assumptions (default: only
    /// those its statement and proof use, and what they depend on)
    pub section_all: bool,
    /// --goals: a goal display for every hole and a calc trace for every rw
    pub goals: bool,
    /// --rw-sweep: (item, content cells, verdicts)
    pub rw_sweep: bool,
    /// --rw-auto-inverse: rw uses a cell backwards on its own when the marks allow it
    pub rw_auto_inverse: bool,
    pub rw_sweep_out: Vec<(String, usize, Vec<String>)>,
    /// open opaque blocks: name, line, and the lets defined in the block (in order)
    opaques: Vec<(String, usize, Vec<(String, Item)>)>,
    /// --unfold-opaque: after the run, unfold every opaque head and re-check
    pub unfold_opaque: bool,
    pub unfold_out: Vec<String>,
    /// --opaque-all: every typed `let` outside an explicit opaque block is made opaque as
    /// soon as it is checked (an experiment: which proofs use unfoldings)
    pub opaque_all: bool,
}

type R<T> = Result<T, String>;

/// Does elaborating `e` need its expected type (a hole or a match in it)?
pub fn needs_want(e: &Expr) -> bool {
    match e {
        Expr::Hole(_) | Expr::Match(..) => true,
        Expr::App(n, _, _) if n == "rw" => true,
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
    if let Ty::Arr(b, s, u) = st.tyv(t) {
        lvls_tm(st, s, out);
        lvls_tm(st, u, out);
        lvls_ty(st, b, out);
    }
}
fn lvls_tm(st: &Store, t: TmId, out: &mut Vec<u32>) {
    match st.tmd(t) {
        Tm::Lvl(i) => out.push(*i),
        Tm::Coh(_, s) => {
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

/// Marks encoded by the parser as `#`-identifiers (FULL/SUB profiles).
fn dec_marks(es: &[Expr]) -> R<Marks> {
    let mut v = vec![];
    for e in es {
        let Expr::Id(s, _) = e else { return Err("internal: mark encoding".into()) };
        let (h, num) = s.split_once('#').map_or((s.as_str(), None), |(a, b)| (a, b.parse::<i64>().ok()));
        v.push(match (h, num) {
            ("inv", None) => MarkAtom::Inv,
            ("ps", None) => MarkAtom::Ps,
            ("linv", Some(p)) => MarkAtom::Linv(p as u32),
            ("grpd", Some(k)) => MarkAtom::Grpd(k as u32),
            ("trunc", Some(k)) => MarkAtom::Trunc(k as i32),
            _ => return Err("internal: mark encoding".into()),
        });
    }
    Ok(marks_of(&v))
}

fn marks_of(ms: &[MarkAtom]) -> Marks {
    let mut m = Marks::default();
    for a in ms {
        match a {
            MarkAtom::Inv => m.inv = true,
            MarkAtom::Ps => m.ps = true,
            MarkAtom::Linv(p) => m.linv = Some(m.linv.map_or(*p, |q| q.max(*p))),
            MarkAtom::Grpd(k) => m.grpd = Some(m.grpd.map_or(*k, |g| g.min(*k))),
            MarkAtom::Trunc(n) => m.trunc = Some(m.trunc.map_or(*n, |g| g.min(*n))),
        }
    }
    m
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
            in_legacy_mu: 0,
            datum_here: false,
            no_grpd_datum: false,
            defs: HashMap::new(),
            scopes: vec![],
            results: vec![],
            imported: vec![],
            in_core: false,
            file: String::new(),
            canon: HashMap::new(),
            checks: vec![],
            pending_check: None,
            pending_reject: None,
            item_vars: vec![],
            rejected: vec![],
            pending_head: None,
            rejected_heads: vec![],
            sizes: Default::default(),
            insert: false,
            mu_names: HashMap::new(),
            fam_names: HashMap::new(),
            sweep: false,
            head_order: vec![],
            sweep_out: vec![],
            pseudo_default: false,
            lint: false,
            lint_out: vec![],
            infer: false,
            defaulted: 0,
            sections: vec![],
            section_all: false,
            goals: false,
            rw_sweep: false,
            rw_auto_inverse: false,
            rw_sweep_out: vec![],
            opaques: vec![],
            unfold_opaque: false,
            unfold_out: vec![],
            opaque_all: false,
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

    fn open_ctx_in(&mut self, ctx: &[Binder]) -> R<(Vec<VarId>, Vec<bool>)> {
        let mut vs = vec![];
        let mut imp = vec![];
        for b in ctx {
            for n in &b.names {
                let ty = self.ty(&b.ty)?;
                self.ck.check_ty(ty)?;
                let mut m = marks_of(&b.marks);
                if self.pseudo_default && b.marks.is_empty() && self.ck.st.ty_dim(ty) >= 2 {
                    m.ps = true;
                    self.defaulted += 1;
                }
                let is_obj = ty == self.ck.st.star;
                if is_obj && (m.inv || m.ps) {
                    return Err(format!("object variable {} cannot be marked inv or ps", n));
                }
                if !is_obj && !m.obj_part().is_empty() {
                    return Err(format!("{} is not an object; only objects carry object marks", n));
                }
                // canonical, as in closed_ctx: the open type already names
                // the earlier canonical variables
                let key = (vs.clone(), ty, m, n.clone());
                let v = match self.canon.get(&key) {
                    Some(&v) => v,
                    None => {
                        let v = self.ck.st.fresh_var(n, ty, m);
                        self.canon.insert(key, v);
                        v
                    }
                };
                let t = self.ck.st.var(v);
                self.bind(n, t)?;
                vs.push(v);
                imp.push(b.implicit);
                // S74: `(C : *)^{trunc n}` is the telescope C, fill_C (and
                // ctr_C at n = −2); the filler is an implicit parameter, in
                // scope as fill_C, supplied at each use by trunc_witness
                if let (true, Some(tn)) = (is_obj, m.trunc) {
                    let fty = self.ck.fill_ty(t, tn)?;
                    let mut extra = vec![(format!("fill_{}", n), fty, false)];
                    if tn == -2 {
                        let cty = self.ck.ctr_ty(t);
                        extra.push((format!("ctr_{}", n), cty, true));
                    }
                    let mut got = vec![];
                    for (fname, fty, is_ctr) in extra {
                        let key = (vs.clone(), fty, Marks::default(), fname.clone());
                        let fv = match self.canon.get(&key) {
                            Some(&fv) => fv,
                            None => {
                                let fv = self.ck.st.fresh_var(&fname, fty, Marks::default());
                                self.canon.insert(key, fv);
                                fv
                            }
                        };
                        let ft = self.ck.st.var(fv);
                        self.bind(&fname, ft)?;
                        vs.push(fv);
                        imp.push(true);
                        self.ck.fill_of.insert(fv, (v, tn, is_ctr));
                        got.push(ft);
                    }
                    self.ck.trunc_fill.insert(v, (tn, got[0], got.get(1).copied()));
                }
                // item 2: `(C : *)^{grpd 1}` carries the datum Inv(ev₁), the
                // entries c_C : src ≡ tgt and d_C : |c_C| ≡ ev₁ (implicit)
                if is_obj && m.grpd == Some(1) && self.datum_here {
                    let cty = self.ck.grpd1_datum_tys(t, None)?;
                    let cv = self.ck.st.fresh_var(&format!("c_{}", n), cty, Marks::default());
                    let ct = self.ck.st.var(cv);
                    vs.push(cv);
                    imp.push(true);
                    let dty = self.ck.grpd1_datum_tys(t, Some(ct))?;
                    let dv = self.ck.st.fresh_var(&format!("d_{}", n), dty, Marks::default());
                    let dt = self.ck.st.var(dv);
                    vs.push(dv);
                    imp.push(true);
                    self.ck.grpd_datum.insert(v, (ct, dt));
                    self.ck.grpd_param_of.insert(cv, (v, false));
                    self.ck.grpd_param_of.insert(dv, (v, true));
                }
                // the label inv on x : a → b stands for the entries
                // c_x : a ≡ b and d_x : |c_x| ≡ x (spec §4), implicit, filled
                // at each use by Inv of the argument
                if !is_obj && m.inv {
                    let (b, a0, b0) = match self.ck.st.tyv(ty) {
                        Ty::Arr(b, a0, b0) => (b, a0, b0),
                        _ => return Err(format!("{} is labelled inv but is not an arrow", n)),
                    };
                    let cty = self.ck.st.ty(Ty::Eqv(b, a0, b0));
                    let ckey = (vs.clone(), cty, Marks::default(), format!("c_{}", n));
                    let cv = match self.canon.get(&ckey) {
                        Some(&cv) => cv,
                        None => {
                            let cv = self.ck.st.fresh_var(&format!("c_{}", n), cty, Marks::default());
                            self.canon.insert(ckey, cv);
                            cv
                        }
                    };
                    let ct = self.ck.st.var(cv);
                    vs.push(cv);
                    imp.push(true);
                    let ac = self.ck.coh_abs(ct)?;
                    let dty = self.ck.st.ty(Ty::Eqv(ty, ac, t));
                    let dkey = (vs.clone(), dty, Marks::default(), format!("d_{}", n));
                    let dv = match self.canon.get(&dkey) {
                        Some(&dv) => dv,
                        None => {
                            let dv = self.ck.st.fresh_var(&format!("d_{}", n), dty, Marks::default());
                            self.canon.insert(dkey, dv);
                            dv
                        }
                    };
                    let dt = self.ck.st.var(dv);
                    vs.push(dv);
                    imp.push(true);
                    self.ck.inv_hyp2.insert(v, (ct, dt));
                    self.ck.inv_bound.insert(cv);
                    self.ck.inv_bound.insert(dv);
                    self.ck.inv_param_of.insert(cv, (v, false));
                    self.ck.inv_param_of.insert(dv, (v, true));
                }
            }
        }
        Ok((vs, imp))
    }

    /// Elaborate a closed context (coherence heads, diagrams): returns the
    /// context in level form and the names.
    /// An entry n : (S⃗ ▸ T) of a first signature whose target T is `lim`
    /// (no carrier inside a μΔ′) and not a carrier: the entries a map into
    /// T consists of. A\F gives (A, S⃗ ▸ F) and n := [it]; F/A gives (S⃗, A ▸
    /// F); a last Δ′ with one source S gives Δ′'s entries at W := S, named
    /// n_e, and n := their lift. Returns n's term, or None to keep the entry.
    fn lim_expand(&mut self, n: &str, ty: TyId, es: &mut Vec<Entry>, names: &mut Vec<String>, vs: &mut Vec<VarId>) -> R<Option<Option<TmId>>> {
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
        let push = |me: &mut Self, nm: &str, t: TyId, es: &mut Vec<Entry>, names: &mut Vec<String>, vs: &mut Vec<VarId>| -> R<TmId> {
            if let Some(x) = me.lim_expand(nm, t, es, names, vs)? {
                return x.ok_or_else(|| format!("signature entry {} is a map, not a cell", nm));
            }
            let v = me.ck.st.fresh_var(nm, t, Marks::default());
            es.push(Entry { ty: me.ck.st.close_ty(t, vs), marks: Marks::default() });
            names.push(nm.to_string());
            vs.push(v);
            Ok(me.ck.st.var(v))
        };
        match self.ck.st.tmd(out).clone() {
            Tm::MM(Mm::LRes, v) if !self.ck.st.mentions_var(v[0], &car) => {
                let mut i2 = vec![v[0]];
                i2.extend(ins);
                let t2 = self.ck.st.multi(i2, v[1]);
                let x = push(self, n, t2, es, names, vs)?;
                let t = self.ck.st.tm(Tm::MM(Mm::CutC(Row::L), vec![x]));
                self.ck.infer(t)?;
                ret(t)
            }
            Tm::MM(Mm::RRes, v) if !self.ck.st.mentions_var(v[1], &car) => {
                let mut i2 = ins.clone();
                i2.push(v[1]);
                let t2 = self.ck.st.multi(i2, v[0]);
                let x = push(self, n, t2, es, names, vs)?;
                let t = self.ck.st.tm(Tm::MM(Mm::CutC(Row::R), vec![x]));
                self.ck.infer(t)?;
                ret(t)
            }
            Tm::Sg(SgK::Car(0), b2, a) if a.is_empty() && ins.len() == 1 => {
                let Brep::Sig(true, es2, _, st2) = self.ck.st.breps.get(b2).clone() else { return Ok(None) };
                if !st2.is_empty() || es2.is_empty() || es2[0].ty != star || es2[1..].iter().any(|e| e.ty == star) {
                    return Ok(None);
                }
                let nm2 = self.ck.st.brep_names.get(&b2).cloned().unwrap_or_default();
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
                    let x = push(self, &sub, et, es, names, vs)?;
                    self.bind(&sub, x)?;
                    vals.push(x);
                }
                let t = self.ck.st.tm(Tm::Sg(SgK::Lift(0), b2, vals));
                self.ck.infer(t)?;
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
            let Brep::Sig(true, es2, _, st2) = self.ck.st.breps.get(b1).clone() else { return Ok(None) };
            if !st2.is_empty() || b1 != b2 || a.len() != es2.len() || b.len() != es2.len() || a[0] != b[0] {
                return Ok(None);
            }
            if es2[1..].iter().any(|e| matches!(self.ck.st.tyd(e.ty), Ty::Eqv(..)) || matches!(self.ck.st.tyd(e.ty), Ty::Arr(b0, _, _) | Ty::Gap(_, b0, _, _) if *b0 != star)) {
                return Err(format!("signature entry {}: a cell between maps into a last signature with cells is not yet notation", n));
            }
            let nm2 = self.ck.st.brep_names.get(&b1).cloned().unwrap_or_default();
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
                        let x = self.ck.st.fresh_var(&sub, ct, Marks::default());
                        es.push(Entry { ty: self.ck.st.close_ty(ct, vs), marks: Marks::default() });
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
            let x = me.ck.st.fresh_var(nm, t, Marks::default());
            es.push(Entry { ty: me.ck.st.close_ty(t, vs), marks: Marks::default() });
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
                    let mut m = marks_of(&b.marks);
                    if lim && self.pseudo_default && b.marks.is_empty() && self.ck.st.ty_dim(ty) == 1 {
                        m.inv = true;
                        self.defaulted += 1;
                    }
                    let mut memo = HashMap::new();
                    let lty = self.ck.st.subst_ty(ty, &map, &mut memo);
                    // keyed by the earlier (canonical) variables themselves
                    let key = (vs.clone(), lty, m, n.clone());
                    let v = match self.canon.get(&key) {
                        Some(&v) => v,
                        None => {
                            let v = self.ck.st.fresh_var(n, ty, m);
                            self.canon.insert(key, v);
                            v
                        }
                    };
                    vs.push(v);
                    let t = self.ck.st.var(v);
                    self.bind(n, t)?;
                    es.push(Entry { ty: lty, marks: m });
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
                let s = self.expr(a)?;
                let u = self.expr(b)?;
                let ts = self.ck.infer(s)?;
                Ok(self.ck.st.arr(ts, s, u))
            }
            Type::MorAt(d, s, t, i, prev) => {
                let b = self.brep_of(d)?;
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

    /// Nat{ Δ | σ⃗ | [t⃗ ; k⃗ => C] | τ⃗ | h⃗ | p }, NatB{ Δ | σ⃗ | [t⃗ ; k⃗ => C] | p },
    /// Unit{ Δ | τ⃗ | [k⃗ => C] | h⃗ | p }, UnitB{ Δ | τ⃗ | [k⃗ => C] | p }:
    /// the names bind the generic τ and h of the displayed type C
    fn sg_form(&mut self, kw: &str, d: &Expr, lists: &[Vec<Expr>], binders: &[Vec<String>], cty: &Type) -> R<TmId> {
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
        let b = self.brep_of(d)?;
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
        let fixed = self.exprs(&lists[0])?;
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
                    let v = self.ck.st.fresh_var(&binders[0][k], ty, Marks::default());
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
                let v = self.ck.st.fresh_var(&hn[k], ty, Marks::default());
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
        let mut args = fixed;
        let k = match kw {
            "Nat" => {
                args.extend(self.exprs(&lists[1])?);
                args.extend(self.exprs(&lists[2])?);
                args.extend(self.exprs(&lists[3])?);
                heads.unwrap().0
            }
            "NatB" => {
                args.extend(self.exprs(&lists[1])?);
                heads.unwrap().1
            }
            "Unit" => {
                args.extend(self.exprs(&lists[1])?);
                args.extend(self.exprs(&lists[2])?);
                SgK::Unit(c)
            }
            _ => {
                args.extend(self.exprs(&lists[1])?);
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
    fn part_names(&self, b: BrepId, ns: &[String], tau: bool) -> Vec<String> {
        let all = self.ck.st.brep_names.get(&b).cloned().unwrap_or_default();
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
    /// the names of the components of a morphism, or of a lift
    fn comp_names(&self, b: BrepId) -> Vec<String> {
        let all = self.ck.st.brep_names.get(&b).cloned().unwrap_or_default();
        let at = |j: usize| all.get(j).cloned().unwrap_or_default();
        self.ck.sig_comps(b).iter().map(|c| match *c {
            crate::starsig::Comp::Part(j) => at(j),
            crate::starsig::Comp::El(j, k) => format!("{}.{}", at(j).trim_end_matches(".E"), ["E", "p", "i", "j"][k]),
        }).collect()
    }
    /// the families and cells of a structure whose parts have these names
    fn note_names(&mut self, b: BrepId, ns: &[String]) {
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
                let b = self.brep_of(&g[0][0])?;
                let Expr::Id(n, _) = &g[1][0] else { unreachable!() };
                let names = self.ck.st.brep_names.get(&b).cloned().unwrap_or_default();
                let at = names.iter().position(|x| *x == format!("{}.E", n));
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
            if f == "pull" {
                if g.len() != 2 || g[0].len() != 1 || g[1].len() != 1 {
                    return Err("pull(t; F) for a map t : S -> N and a family F over N".into());
                }
                let t = self.expr(&g[0][0])?;
                let (n, f) = self.family(&g[1][0])?;
                return Ok(Val::Pull { s: self.ck.ends(t)?.0, t, n, f });
            }
            if f == "U" {
                if g.len() != 2 || g[0].len() != 1 || g[1].len() != 1 {
                    return Err("U(Z; Δ) for an object Z and a signature Δ over Core(Z)".into());
                }
                let z = self.expr(&g[0][0])?;
                let s = self.ck.core_of(z)?;
                let b = self.brep_of(&g[1][0])?;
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
        };
        let at = vals.len();
        for s in &t.parts()[..i] {
            vals.push(self.expr(&Expr::Id(format!("{}.{}", n, s), 0))?);
        }
        Ok((self.ck.star_part_ty(at, &k, el.as_ref(), &vals, i)?, k))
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

    fn brep_of(&mut self, e: &Expr) -> R<BrepId> {
        let t = self.expr(e)?;
        match self.ck.st.tmd(t) {
            Tm::Obj(b) | Tm::Sg(_, b, _) => Ok(*b),
            _ => Err(format!("expected a BREP object (Lim{{…}} or Mu{{…}}), got {}", self.ck.pp(t))),
        }
    }

    /// Elaborate expressions under the binder of a Mu: Δ's names are bound to
    /// the generic variables; the result is closed.
    fn under(&mut self, b: BrepId, es: &[Expr]) -> R<Vec<TmId>> {
        let gens = self.ck.gens_tm(b)?;
        let gv = self.ck.brep_gens[&b].clone();
        let names = self.ck.st.brep_names.get(&b).cloned().unwrap_or_default();
        self.scopes.push(HashMap::new());
        let res = (|| -> R<Vec<TmId>> {
            for (i, n) in names.iter().enumerate() {
                // a nested binder of the same object reuses its generic
                // variables; closing innermost-first keeps them apart
                if self.lookup(n) == Some(gens[i]) {
                    continue;
                }
                self.bind(n, gens[i])?;
            }
            let mut out = vec![];
            for e in es {
                let t = self.expr(e)?;
                out.push(self.ck.st.close_tm(t, &gv));
            }
            Ok(out)
        })();
        self.scopes.pop();
        res
    }

    /// A cone over a limit's diagram, elaborated leg by leg with the type
    /// each leg must have: W -> θ_j at an object entry j, and
    /// c_x ; θ_j -> c_y at an arrow entry j : x -> y (S73(a): holes in
    /// cones get their type). Legs without holes are elaborated as before.
    fn lim_cone(&mut self, b: BrepId, w: TmId, es_in: &[Expr]) -> R<Vec<TmId>> {
        if let Some(legs) = self.ck.cone_legs(b) {
            // a cone (item 4): leg j has type W → A_j
            let s = self.ck.st.star;
            let mut c = vec![];
            for (j, e) in es_in.iter().enumerate() {
                let want = legs.get(j).map(|&a| self.ck.st.arr(s, w, a));
                c.push(self.expr_want(e, if needs_want(e) { want } else { None })?);
            }
            return Ok(c);
        }
        if self.is_acone(b) {
            // a cone with arrows (item 4, slice 2): leg j has type W → A_j and
            // arrow f the (Λ) rule's c_y → c_x ; θ_f
            let s = self.ck.st.star;
            let mut c: Vec<TmId> = vec![];
            for (j, e) in es_in.iter().enumerate() {
                let mut want = None;
                if needs_want(e) {
                    if let Some(a) = self.ck.cone_legs_at(b, j + 1) {
                        want = Some(self.ck.st.arr(s, w, a));
                    } else if let Ok((ix, iy, th)) = self.ck.ac_arrow_ends(b, j + 1) {
                        if let (Some(&cx), Some(&cy)) = (c.get(ix - 1), c.get(iy - 1)) {
                            let tgt = self.ck.comp(cx, th)?;
                            let ts = self.ck.infer(tgt)?;
                            want = Some(self.ck.st.arr(ts, cy, tgt));
                        }
                    }
                }
                c.push(self.expr_want(e, want)?);
            }
            return Ok(c);
        }
        let (es, th) = match self.ck.st.breps.get(b).clone() {
            Brep::Lim(ctx, th) => (self.ck.st.ctxs.get(ctx).clone(), th),
            _ => return self.exprs(es_in),
        };
        let mut c: Vec<TmId> = vec![];
        for (j, e) in es_in.iter().enumerate() {
            let mut want = None;
            if needs_want(e) && j < es.len() && j < th.len() {
                match self.ck.st.tyv(es[j].ty) {
                    Ty::Multi(..) | Ty::Eqv(..) | Ty::Gap(..) => {}
                    Ty::Star => {
                        let s = self.ck.st.star;
                        want = Some(self.ck.st.arr(s, w, th[j]));
                    }
                    Ty::Arr(_, x, y) => {
                        if let (Tm::Lvl(xi), Tm::Lvl(yi)) = (self.ck.st.tmd(x).clone(), self.ck.st.tmd(y).clone()) {
                            if let (Some(&cx), Some(&cy)) = (c.get(xi as usize), c.get(yi as usize)) {
                                // the (Λ) rule's arrow component: c_y → c_x ; θ_g
                                if let Ok(tgt) = self.ck.comp(cx, th[j]) {
                                    let ts = self.ck.infer(tgt)?;
                                    want = Some(self.ck.st.arr(ts, cy, tgt));
                                }
                            }
                        }
                    }
                }
            }
            c.push(self.expr_want(e, want)?);
        }
        Ok(c)
    }

    /// A model σ : Δ[A/X] (rec, β and β on cells over an initial model):
    /// entry j has the type Δ gives it over the entries before it, so a hole
    /// there has a known type, and with insertion on a gap to that type is
    /// closed (T₁ under the former, K25).
    fn model_exprs(&mut self, b: BrepId, es_in: &[Expr]) -> R<Vec<TmId>> {
        let es: Vec<TyId> = match self.ck.st.breps.get(b).clone() {
            Brep::Mu(es) => es.iter().map(|e| e.ty).collect(),
            _ if self.is_first(b) => self.ck.sig_entries(b)?.1.iter().map(|e| e.ty).collect(),
            _ => return self.exprs(es_in),
        };
        if es_in.len() != es.len() {
            return self.exprs(es_in);
        }
        let mut m: Vec<TmId> = vec![];
        for (j, e) in es_in.iter().enumerate() {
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

    /// The evidence node for t from an evidence expression (S85).
    fn ev_expr(&mut self, t: TmId, e: &Expr) -> R<TmId> {
        let mk = |me: &mut Self, k: EvK, a: Vec<TmId>| me.ck.st.tm(Tm::Ev(t, k, a));
        match e {
            Expr::Id(n, _) if n == "bang" => Ok(mk(self, EvK::Bang, vec![])),
            Expr::App(n, g, _) if n == "intro" => {
                if g.len() != 6 || g.iter().any(|x| x.len() != 1) {
                    return Err("intro(s; s′; l; r; e_l; e_r)".into());
                }
                let s = self.expr(&g[0][0])?;
                let s2 = self.expr(&g[1][0])?;
                let l = self.expr(&g[2][0])?;
                let r = self.expr(&g[3][0])?;
                let el = self.ev_expr(l, &g[4][0])?;
                let er = self.ev_expr(r, &g[5][0])?;
                Ok(mk(self, EvK::Intro, vec![s, s2, el, er]))
            }
            Expr::App(n, g, _) if n == "can" => {
                let Tm::Coh(_, args) = self.ck.st.tmd(t).clone() else {
                    return Err("can(…) is evidence for a coherence application".into());
                };
                let es: Vec<&Expr> = g.iter().flatten().collect();
                if es.len() != args.len() {
                    return Err(format!("can(…) takes one evidence per argument ({}), bang for none", args.len()));
                }
                let mut a = vec![];
                for (i, x) in es.iter().enumerate() {
                    a.push(match x {
                        Expr::Id(n, _) if n == "bang" => args[i],
                        _ => self.ev_expr(args[i], x)?,
                    });
                }
                Ok(mk(self, EvK::Can, a))
            }
            Expr::App(n, g, _) if n == "dinv" || n == "dlam" || n == "drho" => {
                if g.len() != 2 || g.iter().any(|x| x.len() != 1) {
                    return Err(format!("{}(x; e)", n));
                }
                let x = self.expr(&g[0][0])?;
                let ex = self.ev_expr(x, &g[1][0])?;
                let k = match n.as_str() { "dinv" => EvK::DInv, "dlam" => EvK::DLam, _ => EvK::DRho };
                Ok(mk(self, k, vec![ex]))
            }
            _ => Err("evidence: bang, intro(…), can(…), dinv(x; e), dlam(x; e), drho(x; e) (rel and clock are not in this slice)".into()),
        }
    }

    /// `under` for one expression with an expected type over the generic
    /// variables.
    fn under_want(&mut self, b: BrepId, e: &Expr, want: TyId) -> R<TmId> {
        let gens = self.ck.gens_tm(b)?;
        let gv = self.ck.brep_gens[&b].clone();
        let names = self.ck.st.brep_names.get(&b).cloned().unwrap_or_default();
        self.scopes.push(HashMap::new());
        let res = (|| -> R<TmId> {
            for (i, n) in names.iter().enumerate() {
                if self.lookup(n) == Some(gens[i]) {
                    continue;
                }
                self.bind(n, gens[i])?;
            }
            let t = self.expr_want(e, Some(want))?;
            Ok(self.ck.st.close_tm(t, &gv))
        })();
        self.scopes.pop();
        res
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
                let (es, names, _) = self.closed_ctx(ctx, true)?;
                let star = self.ck.st.star;
                if lim_sheet() && es.iter().all(|e| e.ty == star && e.marks == Marks::default()) {
                    // rebuild item 4, slice 1: a discrete limit is the cone
                    // Last{ (W : *) (a_v : W -> A_v) … } (sheet §6)
                    let th = self.exprs(args)?;
                    if th.len() != es.len() {
                        return Err(format!("Lim{{ Θ | θ }}: {} entries and {} objects", es.len(), th.len()));
                    }
                    let b = self.ck.cone_brep(&th, &names)?;
                    return Ok(self.ck.st.tm(Tm::Sg(SgK::Car(0), b, vec![])));
                }
                if lim_sheet() && es.iter().all(|e| e.marks == Marks::default() && (e.ty == star || matches!(self.ck.st.tyd(e.ty), Ty::Arr(a0, _, _) if *a0 == star))) {
                    // slice 2: a diagram with lax arrows is the cone with a
                    // cell entry per arrow
                    let th = self.exprs(args)?;
                    if th.len() != es.len() {
                        return Err(format!("Lim{{ Θ | θ }}: {} entries and {} objects", es.len(), th.len()));
                    }
                    let c = self.ck.st.ctxs.intern(es.clone());
                    self.ck.st.name_ctx(c, names.clone());
                    let lb = self.ck.st.breps.intern(Brep::Lim(c, th.clone()));
                    self.ck.check_brep(lb)?;
                    let b = self.ck.cone_brep_arrows(&es, &th, &names)?;
                    return Ok(self.ck.st.tm(Tm::Sg(SgK::Car(0), b, vec![])));
                }
                let c = self.ck.st.ctxs.intern(es);
                self.ck.st.name_ctx(c, names);
                let th = self.exprs(args)?;
                let b = self.ck.st.breps.intern(Brep::Lim(c, th));
                Ok(self.ck.st.tm(Tm::Obj(b)))
            }
            Expr::Sig(last, ctx) => {
                self.scopes.push(HashMap::new());
                let saved_notation = self.notation.clone();
                let res = (|| -> R<(Vec<Entry>, Vec<String>, Vec<Star>)> {
                    let mut es = vec![];
                    let mut stars = vec![];
                    let mut names = vec![];
                    let mut vs: Vec<VarId> = vec![];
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
                            let m = marks_of(&b.marks);
                            // sheet §6: in a first signature an entry with a `lim`
                            // target is notation for the entries of a map into it
                            if !*last && m.is_empty() && !matches!(b.ty, Type::Part(..)) {
                                if let Some(t) = self.lim_expand(n, ty, &mut es, &mut names, &mut vs)? {
                                    if let Some(t) = t {
                                        self.bind(n, t)?;
                                    }
                                    continue;
                                }
                            }
                            let v = self.ck.st.fresh_var(n, ty, m);
                            let t = self.ck.st.var(v);
                            self.bind(n, t)?;
                            es.push(Entry { ty: self.ck.st.close_ty(ty, &vs), marks: m });
                            names.push(n.clone());
                            vs.push(v);
                        }
                    }
                    Ok((es, names, stars))
                })();
                self.notation = saved_notation;
                self.scopes.pop();
                let (es, names, stars) = res?;
                let star = self.ck.st.star;
                let c0 = es.iter().position(|e| e.ty == star).ok_or("a signature needs a carrier X : *")? as u32;
                let b = self.ck.sig_mk_star(*last, es, stars);
                self.ck.st.brep_names.entry(b).or_insert(names);
                let t = self.ck.st.tm(Tm::Sg(SgK::Car(c0), b, vec![]));
                if let Err(e) = self.ck.check_brep(b).and_then(|_| self.ck.sig_table(b)) {
                    self.refuse(t, star);
                    return Err(e);
                }
                Ok(t)
            }
            Expr::SgF(kw, d, lists, binders, cty) => self.sg_form(kw, d, lists, binders, cty),
            Expr::Mu(ctx) if self.mu_on_sheet(ctx)? => self.expr(&Expr::Sig(false, ctx.clone())),
            Expr::Mu(ctx) => {
                self.scopes.push(HashMap::new());
                self.in_legacy_mu += 1;
                let res = (|| -> R<(Vec<Entry>, Vec<String>)> {
                    let mut es = vec![];
                    let mut names = vec![];
                    let mut vs: Vec<VarId> = vec![];
                    for b in ctx {
                        for n in &b.names {
                            let ty = self.ty(&b.ty)?;
                            let m = marks_of(&b.marks);
                            let v = self.ck.st.fresh_var(n, ty, m);
                            let t = self.ck.st.var(v);
                            self.bind(n, t)?;
                            es.push(Entry { ty: self.ck.st.close_ty(ty, &vs), marks: m });
                            names.push(n.clone());
                            vs.push(v);
                        }
                    }
                    Ok((es, names))
                })();
                self.in_legacy_mu -= 1;
                self.scopes.pop();
                let (es, names) = res?;
                let b = self.ck.st.breps.intern(Brep::Mu(es));
                self.ck.st.brep_names.entry(b).or_insert(names);
                Ok(self.ck.st.tm(Tm::Obj(b)))
            }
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
                        if self.ck.unfold_inv {
                            return self.ck.renorm(r);
                        }
                        Ok(r)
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
            Expr::Fam(b, cl, line) => self.fam(b, cl).map_err(|x| if x.starts_with("line ") { x } else { format!("line {}: {}", line, x) }),
            Expr::App(n, g, line) if matches!(n.as_str(), "famp" | "famin" | "famsq" | "famfib") => {
                self.fam_access(n, g).map_err(|x| if x.starts_with("line ") { x } else { format!("line {}: {}", line, x) })
            }
            Expr::App(..) if needs_want(e) && matches!(e, Expr::App(n, g, _) if self.app_wants(n, g)) => self.expr_want(e, None),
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
                // (DES) at inv-intro evidence: the data are its components
                // (spec §3.7: linv(e) := s, rinv(e) := s′, λ(e) := l, ρ(e) := r)
                if let Tm::Ev(_, EvK::Intro, p) = self.ck.st.tmd(x).clone() {
                    // the kernel checks the evidence before its data are used
                    self.ck.infer(x)?;
                    let sub = |me: &Self, y: TmId| match me.ck.st.tmd(y) { Tm::Ev(z, _, _) => *z, _ => y };
                    return Ok(match k {
                        DesKind::L => p[0],
                        DesKind::R => p[1],
                        DesKind::Lam => sub(self, p[2]),
                        DesKind::Rho => sub(self, p[3]),
                        DesKind::GivC | DesKind::GivD => return Err("c⟨…⟩ and d⟨…⟩ are not surface syntax".into()),
                    });
                }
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
            // FULL-uni with its inv premise met by evidence (spec §3.3, S85):
            // uniby(F; h; e) and epsby(F; h; e), e evidence for c(w ; h) at
            // the generic point w : ⊤ → W, which e may name as `w`
            "uniby" | "epsby" => {
                one(g, 3)?;
                let f = self.expr(&g[0][0])?;
                let h = self.expr(&g[1][0])?;
                let (_, _, body) = self.ck.cm_parts(f)?;
                let Some(c) = body else { return Err(format!("{}: evidence at a premise is for FULL", n)) };
                let th = self.ck.infer(h)?;
                let w = match self.ck.st.tyv(th) {
                    Ty::Arr(_, w, _) => w,
                    _ => return Err(format!("{}: h must be a map", n)),
                };
                let top = self.ck.top_obj();
                let wt = self.ck.map_ty(top, w);
                let wv = self.ck.st.fresh_var("w", wt, Marks::default());
                let wtm = self.ck.st.var(wv);
                let p = self.ck.comp(wtm, h)?;
                let cp = self.ck.st.open_tm(c, &[p]);
                self.scopes.push(HashMap::new());
                let r = (|| -> R<TmId> {
                    self.bind("w", wtm)?;
                    self.ev_expr(cp, &g[2][0])
                })();
                self.scopes.pop();
                let ev = r?;
                let evb = self.ck.st.close_tm(ev, &[wv]);
                let k = if n == "uniby" { Cmp::Uni } else { Cmp::Eps(false) };
                return Ok(self.ck.st.tm(Tm::Cm(k, vec![f, h], Some(evb))));
            }
            // evidence (spec §3.7, S85): by(t; e), e ::= bang | intro(s; s′; l; r;
            // e_l; e_r) | can(e₁, …, e_n) (bang for an argument left as is) |
            // dinv(x; e) | dlam(x; e) | drho(x; e)
            "by" => {
                one(g, 2)?;
                let t = self.expr(&g[0][0])?;
                return self.ev_expr(t, &g[1][0]);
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
                a.extend(self.exprs(&g[1])?);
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
            // DESC₀ over a discrete colimit: glue(S; E₁, p₁, …), gp(S; …),
            // gin(j; S; …), gsq(j; S; …), gcmp(j; S; …) (the comparison)
            "glue" | "gp" => {
                one(g, 2)?;
                let mut a = vec![self.expr(&g[0][0])?];
                a.extend(self.exprs(&g[1])?);
                let k = if n == "glue" { Mm::Glue } else { Mm::Gp };
                return Ok(self.ck.st.tm(Tm::MM(k, a)));
            }
            "gin" | "gsq" | "gcmp" => {
                one(g, 3)?;
                let j: u32 = match &g[0][0] {
                    Expr::Id(r, _) => r.trim_start_matches('p').parse().map_err(|_| "gin(pJ; S; …): J the piece, from 0".to_string())?,
                    _ => return Err("gin(pJ; S; …): J the piece, from 0".into()),
                };
                let mut a = vec![self.expr(&g[1][0])?];
                a.extend(self.exprs(&g[2])?);
                return match n {
                    "gin" => Ok(self.ck.st.tm(Tm::MM(Mm::Gin(j), a))),
                    "gsq" => Ok(self.ck.st.tm(Tm::MM(Mm::Gsq(j), a))),
                    _ => self.ck.desc_comparison(&a, j as usize),
                };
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
            // slice 2, step 2: tcut(s) : [T; Z, b] → [T; Z, c] for s : b → c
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
            // FULL and SUB (spec §6.8, §6.9)
            "Full#" => {
                one(g, 4)?;
                let l = self.expr(&g[0][0])?;
                let x = match &g[1][0] {
                    Expr::Id(x, _) => x.clone(),
                    _ => unreachable!(),
                };
                let ms = dec_marks(&g[3])?;
                let top = self.ck.top_obj();
                let xt = self.ck.map_ty(top, l);
                let xv = self.ck.st.fresh_var(&x, xt, Marks::default());
                let xtm = self.ck.st.var(xv);
                self.scopes.push(HashMap::new());
                let r = (|| -> R<TmId> {
                    self.bind(&x, xtm)?;
                    self.expr(&g[2][0])
                })();
                self.scopes.pop();
                let c = self.ck.st.close_tm(r?, &[xv]);
                return Ok(self.ck.st.tm(Tm::Cm(Cmp::Full(ms), vec![l], Some(c))));
            }
            "Sub#" => {
                return Err(format!(
                    "line {}: SUB is not a kernel former (the spec's Core(Y) is a derived limit term, notes/groupoid-core.md); the checker no longer accepts Sub{{…}}",
                    _line
                ));
            }
            "iota" | "uni" | "eps" | "epsinv" | "etaf" | "etafinv" | "lift" | "liftE" => {
                let ar = match n {
                    "iota" => 1,
                    "lift" | "liftE" => 4,
                    _ => 2,
                };
                one(g, ar)?;
                let mut a = vec![];
                for gr in g {
                    if gr.len() != 1 {
                        return Err(format!("{}: one argument per ';'-group", n));
                    }
                    a.push(self.expr(&gr[0])?);
                }
                return self.ck.cm_surface(n, a);
            }
            // sheet §6 (form): the carrier U at X, and υ at an entry e
            "car" | "ups" => {
                one(g, 2)?;
                let b = self.brep_of(&g[0][0])?;
                let nm = match &g[1][0] {
                    Expr::Id(s, _) => s.clone(),
                    _ => return Err(format!("{}(Δ; x) takes the name of an entry of Δ", n)),
                };
                if !matches!(self.ck.st.breps.get(b), Brep::Sig(..)) {
                    return Err(format!("{}(Δ; x) is for signatures First{{…}} and Last{{…}}", n));
                }
                let names = self.ck.st.brep_names.get(&b).cloned().unwrap_or_default();
                let j = names.iter().position(|x| *x == nm).ok_or(format!("no entry '{}' in the signature", nm))? as u32;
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
            // rebuild item 4, slice 0 (cone.rs): β and η of a cone as the
            // sheet's terms. betaSE/etaSE are the cells of type ≡, betaS,
            // betaS' and etaS the cells → they give
            "betaS" | "betaS'" | "betaSE" | "etaS" | "etaSE" => {
                let b = self.brep_of(&g[0][0])?;
                if n.starts_with("beta") {
                    one(g, 3)?;
                    let sg = self.exprs(&g[1])?;
                    let nm = match g[2].first() {
                        Some(Expr::Id(s, _)) => s.clone(),
                        _ => return Err("betaS(Δ; σ⃗; e) takes the name of an entry of Δ".into()),
                    };
                    let names = self.ck.st.brep_names.get(&b).cloned().unwrap_or_default();
                    let j = names.iter().position(|x| *x == nm).ok_or(format!("no entry '{}' in the signature", nm))?;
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
                let b = self.brep_of(&g[0][0])?;
                let sg = self.exprs(&g[1])?;
                self.ck.sig_structure(b, &sg, "oneS(Δ; σ⃗; e)")?;
                let Some(Expr::Id(nm, _)) = g[2].first() else { return Err("oneS(Δ; σ⃗; e) takes the name of an entry of Δ".into()) };
                let j = self.comp_names(b).iter().position(|x| x == nm).ok_or(format!("no entry '{}' in the signature", nm))?;
                let t = self.ck.sig_id(b, &sg)?[j];
                self.ck.infer(t)?;
                return Ok(t);
            }
            "liftS" => {
                let b = self.brep_of(&g[0][0])?;
                if !matches!(self.ck.st.breps.get(b), Brep::Sig(..)) {
                    return Err("liftS(Δ; σ⃗; e) is for signatures First{…} and Last{…}".into());
                }
                let sg = self.exprs(&g[1])?;
                let nm = match g[2].first() {
                    Some(Expr::Id(s, _)) => s.clone(),
                    _ => return Err("liftS(Δ; σ⃗; e) takes the name of an entry of Δ".into()),
                };
                let names = self.comp_names(b);
                let j = names.iter().position(|x| *x == nm).ok_or(format!("no entry '{}' in the signature", nm))? as u32;
                let t = self.ck.st.tm(Tm::Sg(SgK::Lift(j), b, sg));
                self.ck.infer(t)?;
                return Ok(t);
            }
            // terms of ⋆ (sheet §8): the total object of w and its map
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
                return self.ck.pull(a[0], a[1]);
            }
            "pi" => {
                one(g, 2)?;
                let b = self.brep_of(&g[0][0])?;
                let gname = match &g[1][0] {
                    Expr::Id(s, _) => s.clone(),
                    _ => return Err("pi(B; g) takes the name of a diagram entry".into()),
                };
                if self.is_cone(b) || self.is_acone(b) {
                    let j = self.cone_entry(b, &g[1][0])?;
                    return Ok(self.ck.st.tm(Tm::Sg(SgK::Up(j as u32), b, vec![])));
                }
                if !matches!(self.ck.st.breps.get(b), Brep::Lim(..)) {
                    return Err("pi(B; g) is for limits; use rec(B; model) for initial models".into());
                }
                let i = self.entry_index(b, &Expr::Id(gname, 0))?;
                return Ok(self.ck.st.tm(Tm::Pi(b, vec![], i)));
            }
            "rec" => {
                one(g, 2)?;
                let b = self.brep_of(&g[0][0])?;
                if self.is_first(b) {
                    let m = self.model_exprs(b, &g[1])?;
                    return self.ck.mf_rec(b, &m);
                }
                let m = self.model_exprs(b, &g[1])?;
                return Ok(self.ck.st.tm(Tm::Pi(b, m, 0)));
            }
            "Lam" => {
                one(g, 3)?;
                let b = self.brep_of(&g[0][0])?;
                let w = self.expr(&g[1][0])?;
                if self.is_cone(b) || self.is_acone(b) {
                    let mut sg = vec![w];
                    sg.extend(self.lim_cone(b, w, &g[2])?);
                    let t = self.ck.st.tm(Tm::Sg(SgK::Lift(0), b, sg));
                    self.ck.infer(t)?;
                    return Ok(t);
                }
                if self.is_first(b) {
                    one(g, 3)?;
                    let c = self.under_first(b, &g[2])?;
                    if c.len() != 1 {
                        return Err("Λ over a first structure: one body".into());
                    }
                    return self.ck.mf_lam(b, w, c[0]);
                }
                let c = if self.is_mu(b) {
                    self.under(b, &g[2])?
                } else {
                    self.lim_cone(b, w, &g[2])?
                };
                return Ok(self.ck.st.tm(Tm::Lam(b, w, c)));
            }
            "beta" | "beta'" => {
                let inv = n == "beta'";
                let b = self.brep_of(&g[0][0])?;
                if self.is_cone(b) || self.is_acone(b) {
                    one(g, 4)?;
                    let mut sg = vec![self.expr(&g[1][0])?];
                    sg.extend(self.exprs(&g[2])?);
                    let j = self.cone_entry(b, &g[3][0])?;
                    let e = if self.is_acone(b) && self.ck.cone_legs_at(b, j).is_none() {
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
                    let c = self.under_first(b, &g[3])?;
                    if c.len() != 1 {
                        return Err("β over a first structure: one body".into());
                    }
                    return self.ck.mf_beta(b, &m, c[0], inv);
                }
                if self.is_mu(b) {
                    one(g, 4)?;
                    let m = self.model_exprs(b, &g[1])?;
                    let w = self.expr(&g[2][0])?;
                    let c = self.under(b, &g[3])?;
                    return Ok(self.ck.des_if(inv, Tm::Beta(b, false, m, w, c, 0)));
                } else {
                    one(g, 4)?;
                    let w = self.expr(&g[1][0])?;
                    let c = self.lim_cone(b, w, &g[2])?;
                    let gi = self.entry_index(b, &g[3][0])?;
                    return Ok(self.ck.des_if(inv, Tm::Beta(b, false, vec![], w, c, gi)));
                }
            }
            "betaC" | "betaC'" => {
                let inv = n == "betaC'";
                let b = self.brep_of(&g[0][0])?;
                if self.is_first(b) {
                    // betaC(N; σ; W; l) at a cell entry l
                    one(g, 4)?;
                    let m = self.model_exprs(b, &g[1])?;
                    let _w = self.expr(&g[2][0])?;
                    let Expr::Id(en, _) = &g[3][0] else { return Err("betaC over a first structure: the body is a cell entry (other bodies: not yet)".into()) };
                    let names = self.ck.st.brep_names.get(&b).cloned().unwrap_or_default();
                    let j = names.iter().position(|x| x == en).ok_or("betaC over a first structure: the body is a cell entry (other bodies: not yet)")?;
                    return self.ck.mf_betac_entry(b, &m, j, inv);
                }
                if !self.is_mu(b) {
                    // betaC(L; W; c; c'; m; g), S74(a)
                    one(g, 6)?;
                    let w = self.expr(&g[1][0])?;
                    if self.is_acone(b) {
                        // item 4, slice 2: at a leg of a cone with arrows
                        let c = self.lim_cone(b, w, &g[2])?;
                        let c2 = self.lim_cone(b, w, &g[3])?;
                        let m = self.exprs(&g[4])?;
                        let j = self.cone_entry(b, &g[5][0])?;
                        if self.ck.cone_legs_at(b, j).is_none() && std::env::var("KBCA_TEST").is_err() {
                            // slice 2, gap (a): betaC at an arrow entry is still a
                            // read, the old former's 4-cell over the cone formers
                            let mut a = c.clone();
                            a.extend(c2.iter().copied());
                            a.extend(m.iter().copied());
                            return Ok(self.ck.des_if(inv, Tm::BetaCL(b, false, w, a, j as u32)));
                        }
                        let e = self.ck.ac_betac_leg(b, w, &c, &c2, &m, j)?;
                        let e = if inv { self.ck.cone_esym(e)? } else { e };
                        return self.ck.coh_abs(e);
                    }
                    if self.is_cone(b) {
                        // item 4: the β cell of (lift→) at a leg
                        let c = self.exprs(&g[2])?;
                        let c2 = self.exprs(&g[3])?;
                        let m = self.cone_legs_want(&g[4], &c, &c2)?;
                        let j = self.cone_entry(b, &g[5][0])?;
                        let e = self.ck.cone_betac_eq(b, w, &c, &c2, &m, j)?;
                        let e = if inv { self.ck.cone_esym(e)? } else { e };
                        return self.ck.coh_abs(e);
                    }
                    let mut c = self.lim_cone(b, w, &g[2])?;
                    c.extend(self.lim_cone(b, w, &g[3])?);
                    c.extend(self.exprs(&g[4])?);
                    let gi = self.entry_index(b, &g[5][0])?;
                    return Ok(self.ck.des_if(inv, Tm::BetaCL(b, false, w, c, gi)));
                }
                one(g, 4)?;
                let m = self.model_exprs(b, &g[1])?;
                let w = self.expr(&g[2][0])?;
                let c = self.under(b, &g[3])?;
                return Ok(self.ck.des_if(inv, Tm::BetaC(b, false, m, w, c[0])));
            }
            "LamCU" | "betaCU" | "etaTri" => {
                // S83: Λ on cells with given ends, LamCU(B; u; u′; m…), its
                // comparison betaCU(B; u; u′; m…; σ… | g), and η's triangle
                // etaTri(B; f; σ… | g), the comparison of η_f's Λ on cells
                let b = self.brep_of(&g[0][0])?;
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
                        let j = self.cone_entry(b, &g[2][0])?;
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
                    let j = self.cone_entry(b, &g[4][0])?;
                    let e = self.ck.cone_betacu_eq(b, u, u2, &m, j)?;
                    return self.ck.coh_abs(e);
                }
                let mu = self.is_mu(b);
                let (u, u2, m, rest) = if n == "etaTri" {
                    if g.len() != 3 || g[1].len() != 1 {
                        return Err("etaTri(B; f; σ | g)".into());
                    }
                    let f = self.expr(&g[1][0])?;
                    let e = self.ck.brep_eta(b, f)?;
                    let Tm::LamCU(_, u, u2, m) = self.ck.st.tmd(e).clone() else { unreachable!() };
                    (u, u2, m, &g[2])
                } else {
                    let want = if n == "LamCU" { 4 } else { 5 };
                    if g.len() != want || g[1].len() != 1 || g[2].len() != 1 {
                        return Err(format!("{}: B; u; u′; components{}", n, if n == "LamCU" { "" } else { "; σ or entry" }));
                    }
                    let u = self.expr(&g[1][0])?;
                    let u2 = self.expr(&g[2][0])?;
                    let m = if mu { self.under(b, &g[3])? } else { self.exprs(&g[3])? };
                    if n == "LamCU" {
                        return Ok(self.ck.st.tm(Tm::LamCU(b, u, u2, m)));
                    }
                    (u, u2, m, &g[4])
                };
                let (sg, gi) = if mu {
                    (self.model_exprs(b, rest)?, 0)
                } else {
                    (vec![], self.entry_index(b, &rest[0])?)
                };
                return Ok(self.ck.st.tm(Tm::BetaCU(b, u, u2, m, sg, gi)));
            }
            "eta" | "eta'" => {
                one(g, 2)?;
                let b = self.brep_of(&g[0][0])?;
                let f = self.expr(&g[1][0])?;
                return self.ck.eta_s(b, n == "eta'", f);
            }
            "cone" | "cone'" => {
                one(g, 5)?;
                let b = self.brep_of(&g[0][0])?;
                let s = self.exprs(&g[1])?;
                let t = self.exprs(&g[2])?;
                let h = self.expr(&g[3][0])?;
                let cs = self.exprs(&g[4])?;
                if self.is_first(b) {
                    return self.ck.mf_cone(b, &s, &t, h, &cs, n == "cone'");
                }
                return Ok(self.ck.des_if(n == "cone'", Tm::Cone(b, false, s, t, h, cs)));
            }
            "LamC" => {
                let b = self.brep_of(&g[0][0])?;
                if self.is_first(b) {
                    one(g, 3)?;
                    let wt = self.expr(&g[1][0])?;
                    let c = self.under_first(b, &g[2])?;
                    if c.len() != 1 {
                        return Err("Λ on cells over a first structure: one body".into());
                    }
                    let ups = self.ck.sig_upsilon(b)?;
                    let t = self.ck.mf_inst(b, c[0], &ups)?;
                    let tt = self.ck.infer(t)?;
                    self.ck.mf_lamc_apex(wt, tt)?;
                    return Ok(t);
                }
                if self.is_mu(b) {
                    one(g, 3)?;
                    let w = self.expr(&g[1][0])?;
                    let c = self.under(b, &g[2])?;
                    return Ok(self.ck.st.tm(Tm::LamC(b, w, c)));
                } else {
                    one(g, 5)?;
                    let w = self.expr(&g[1][0])?;
                    if self.is_acone(b) {
                        // item 4, slice 2: Λ on cells into a cone with arrows
                        let c = self.lim_cone(b, w, &g[2])?;
                        let c2 = self.lim_cone(b, w, &g[3])?;
                        // each component is elaborated against its type (legs
                        // first), so a hole in it has a known type and a gap
                        // to that type is closed, as for the old former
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
                        // item 4, slices 0 and 3: (lift→) through (lift) in (V, I ▸ –)
                        let c = self.lim_cone(b, w, &g[2])?;
                        let c2 = self.lim_cone(b, w, &g[3])?;
                        let m = self.cone_legs_want(&g[4], &c, &c2)?;
                        return self.ck.cone_lamc(b, w, &c, &c2, &m);
                    }
                    let mut c = self.lim_cone(b, w, &g[2])?;
                    c.extend(self.lim_cone(b, w, &g[3])?);
                    // component j has the type the (Λ on cells) rule gives it
                    // over the cones (objects first; an arrow entry's type
                    // mentions the components at its ends), so a hole in it
                    // has a known type (S73(a)), and with insertion on a gap
                    // to that type is closed under the former (T₁ under a
                    // binder, K25)
                    let (ns, nt) = (g[2].len(), g[3].len());
                    let k = g[4].len();
                    if ns == nt && ns == k {
                        let (c1, c2) = (c[..ns].to_vec(), c[ns..].to_vec());
                        let mut m: Vec<Option<TmId>> = vec![None; k];
                        for j in self.ck.lamc_order(b) {
                            if j >= k {
                                continue;
                            }
                            let set: Vec<TmId> = m.iter().map(|x| x.unwrap_or(TmId::MAX)).collect();
                            let want = self.ck.lamc_entry_ty(b, w, &c1, &c2, &set, j).ok().flatten();
                            let mut t = self.expr_want(&g[4][j], want)?;
                            if let Some(wt) = want {
                                let tt = self.ck.infer(t)?;
                                t = self.close_gap(t, tt, wt)?.0;
                            }
                            m[j] = Some(t);
                        }
                        for (j, e) in g[4].iter().enumerate() {
                            if m[j].is_none() {
                                m[j] = Some(self.expr(e)?);
                            }
                        }
                        c.extend(m.into_iter().map(|x| x.unwrap()));
                    } else {
                        for e in g[4].iter() {
                            c.push(self.expr(e)?);
                        }
                    }
                    return Ok(self.ck.st.tm(Tm::LamC(b, w, c)));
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
                            let want = self.want_ty(es[v as usize].ty, ta, &sig).ok_or(e)?;
                            let a2 = self.ck.coerce(args[k], ta, want)?;
                            let ta2 = self.ck.infer(a2)?;
                            args[k] = a2;
                            sig[v as usize] = Some(a2);
                            self.match_lvl(es[v as usize].ty, ta2, &mut sig)?;
                        }
                    }
                }
                let sig: Vec<TmId> = sig
                    .into_iter()
                    .enumerate()
                    .map(|(i, x)| x.ok_or(format!("cannot infer argument {} of {}", i, n)))
                    .collect::<R<_>>()?;
                Ok(self.ck.st.tm(Tm::Coh(head, sig)))
            }
            Some(Def::Let { params, explicit, body }) => {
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
                    let q = self.ck.st.fresh_var(&vi.name, vi.ty, vi.marks);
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
                if self.insert {
                    // T₁ at a let's explicit argument whose type matched only
                    // up to ≈ (surface) or not at its top boundary: coerce it
                    // to the parameter's type under the solution
                    for (i, p) in params.iter().enumerate() {
                        if !explicit[i] {
                            continue;
                        }
                        let a = sol[p];
                        let pt = self.ck.st.vars[*p as usize].ty;
                        let mut memo = HashMap::new();
                        let want = self.ck.st.subst_ty(pt, &sol, &mut memo);
                        let got = self.ck.infer(a)?;
                        if got != want {
                            let a2 = self.ck.coerce(a, got, want)?;
                            sol.insert(*p, a2);
                        }
                    }
                }
                let r = if params.iter().all(|p| sol.get(p) == Some(&self.ck.st.var(*p))) {
                    body
                } else {
                    let mut memo = HashMap::new();
                    let r0 = self.ck.st.subst_tm(body, &sol, &mut memo);
                    if self.ck.unfold_inv {
                        self.ck.renorm(r0)?
                    } else {
                        r0
                    }
                };
                self.ck.fold.entry(r).or_insert((n.to_string(), args));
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
        let b = self.brep_of(&g[0][0]).ok()?;
        self.ck.cnt.holes += 1;
        self.ck.eta_s(b, n == "eta'", end).ok()
    }

    /// A let definition applied to arguments some of which need their type:
    /// as for heads, with the parameters solved by matching the argument
    /// types and the body's type against the expected type.
    fn app_let_want(&mut self, n: &str, g: &[Expr], line: usize, want: Option<TyId>) -> R<TmId> {
        let at = |e: String| if e.starts_with("line ") { e } else { format!("line {}: {}", line, e) };
        let (params, explicit, body) = match self.defs.get(n) {
            Some(Def::Let { params, explicit, body }) => (params.clone(), explicit.clone(), *body),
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
            let q = self.ck.st.fresh_var(&vi.name, vi.ty, vi.marks);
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
            self.match_ty(qt, ta, &copy, &mut qsol).map_err(at)?;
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
                self.match_ty(qt, ta, &copy, &mut qsol).map_err(at)?;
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
                        self.match_ty(qt, ta, &copy, &mut qsol).map_err(at)?;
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
        let mut memo = HashMap::new();
        let r = self.ck.st.subst_tm(body, &sol, &mut memo);
        if self.ck.unfold_inv {
            return self.ck.renorm(r).map_err(at);
        }
        Ok(r)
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
            if let Some((y, is_d)) = self.ck.grpd_param_of.get(&params[i]).copied() {
                let Some(j) = params.iter().position(|p| *p == y) else { continue };
                let Some(&yt) = qsol.get(&copy[j]) else { continue };
                let (c, d) = self.ck.grpd1_datum_of(yt).map_err(|e| format!("{} is grpd 1 here: {}", self.ck.st.vars[y as usize].name, e))?;
                qsol.insert(copy[i], if is_d { d } else { c });
                continue;
            }
            if let Some((y, tn, is_ctr)) = self.ck.fill_of.get(&params[i]).copied() {
                let Some(j) = params.iter().position(|p| *p == y) else { continue };
                let Some(&yt) = qsol.get(&copy[j]) else { continue };
                let (f, c) = self.ck.trunc_witness(yt, tn)?;
                let w = if is_ctr { c.ok_or("internal: no centre")? } else { f };
                qsol.insert(copy[i], w);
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
                let b = self.brep_of(&g[0][0])?;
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
                let b = self.brep_of(&g[0][0])?;
                if self.is_first(b) && matches!(g[2][0], Expr::Hole(_)) {
                    // over a first structure LamC(N; W; γ) is γ at υ, so a
                    // hole for γ is a hole at the expected type itself
                    let wt = self.expr(&g[1][0])?;
                    self.ck.mf_lamc_apex(wt, w)?;
                    return self.expr_want(&g[2][0], Some(w));
                }
                if !self.is_mu(b) {
                    return self.expr(e);
                }
                let wt = self.expr(&g[1][0])?;
                let ends = match self.ck.st.tyv(w) {
                    Ty::Arr(_, l1, l2) => match (self.ck.st.tmd(l1).clone(), self.ck.st.tmd(l2).clone()) {
                        (Tm::Lam(b1, _, c1), Tm::Lam(b2, _, c2)) if b1 == b && b2 == b && c1.len() == 1 && c2.len() == 1 => Some((c1[0], c2[0])),
                        _ => None,
                    },
                    _ => None,
                };
                let Some((c1, c2)) = ends else { return self.expr(e) };
                let gens = self.ck.gens_tm(b)?;
                let (o1, o2) = (self.ck.st.open_tm(c1, &gens), self.ck.st.open_tm(c2, &gens));
                let ot = self.ck.infer(o1)?;
                let bw = self.ck.st.arr(ot, o1, o2);
                let c = self.under_want(b, &g[2][0], bw)?;
                Ok(self.ck.st.tm(Tm::LamC(b, wt, vec![c])))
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

    /// The operation names of an initial model as the expression `b` names
    /// them (see `mu_names`).
    fn op_names(&self, b: &Expr, bb: BrepId) -> Vec<String> {
        match b {
            Expr::Id(n, _) | Expr::App(n, _, _) if self.mu_names.contains_key(n) => self.mu_names[n].clone(),
            Expr::Mu(ctx) => ctx.iter().flat_map(|x| x.names.clone()).collect(),
            _ => self.ck.st.brep_names.get(&bb).cloned().unwrap_or_default(),
        }
    }

    /// Q9.3 B on the slice DESC₀ has in the checker (discrete colimits):
    /// `fam S { op => v | … }` is glue(S; E₀, p₀, …), one piece per
    /// operation op : A → X of S, in S's order. The value v is the piece's
    /// map p : E → A, or, when A is the terminal object, just the fibre E
    /// (p is then the unique map E → ⊤). There are no higher compatibility
    /// cells over a discrete index; families over diagrams with arrows wait
    /// on DESC there.
    fn fam(&mut self, b: &Expr, cl: &[(String, Expr)]) -> R<TmId> {
        let bt = self.expr(b)?;
        let bb = match self.ck.st.tmd(bt) {
            Tm::Obj(x) if self.is_mu(*x) => *x,
            Tm::Sg(SgK::Car(0), x, a) if a.is_empty() && self.is_first(*x) => *x,
            _ => return Err(format!("fam is over a colimit Mu{{…}}; {} is not one", self.ck.pp(bt))),
        };
        let es = match self.ck.st.breps.get(bb).clone() {
            Brep::Mu(es) | Brep::Sig(false, es, ..) => es,
            _ => unreachable!(),
        };
        let names = self.op_names(b, bb);
        for (n, _) in cl {
            if !names.contains(n) || es[names.iter().position(|m| m == n).unwrap()].ty == self.ck.st.star {
                return Err(format!("{} is not an operation of {}", n, self.ck.pp(bt)));
            }
            if cl.iter().filter(|(m, _)| m == n).count() > 1 {
                return Err(format!("two clauses for {}", n));
            }
        }
        let mut args = vec![bt];
        for (j, e) in es.iter().enumerate() {
            if e.ty == self.ck.st.star {
                continue;
            }
            let nm = names.get(j).cloned().unwrap_or_default();
            let ex = cl.iter().find(|(m, _)| *m == nm).map(|(_, x)| x).ok_or(format!("no clause for {}", nm))?;
            // the piece A of op : A -> X
            let a = match self.ck.st.tyv(e.ty) {
                Ty::Arr(_, s, _) => s,
                _ => return Err(format!("{} is not a map into the sort; fam covers point and map operations", nm)),
            };
            if self.ck.st.has_dangling_bvar(a) {
                return Err(format!("{} is recursive (its source mentions the sort): fam covers discrete colimits, the slice DESC₀ has in the checker", nm));
            }
            let v = self.expr(ex)?;
            let vt = self.ck.infer(v)?;
            if vt == self.ck.st.star {
                let is_top = match self.ck.st.tmd(a).clone() {
                    Tm::Obj(t) => matches!(self.ck.st.breps.get(t), Brep::Lim(c, _) if self.ck.st.ctxs.get(*c).is_empty()),
                    _ => false,
                };
                let top_cone = self.ck.is_top_cone(a);
                if !is_top && top_cone.is_none() {
                    return Err(format!("the clause for {} is an object, but its piece {} is not ⊤: give the map E -> {}", nm, self.ck.pp(a), self.ck.pp(a)));
                }
                let bang = if let Some(tb) = top_cone {
                    self.ck.st.tm(Tm::Sg(SgK::Lift(0), tb, vec![v]))
                } else {
                    let tb = match self.ck.st.tmd(a) { Tm::Obj(t) => *t, _ => unreachable!() };
                    self.ck.st.tm(Tm::Lam(tb, v, vec![]))
                };
                args.push(v);
                args.push(bang);
            } else {
                let src = match self.ck.st.tyv(vt) {
                    Ty::Arr(base, s, _) if base == self.ck.st.star => s,
                    _ => return Err(format!("the clause for {} must be an object or a map E -> {}", nm, self.ck.pp(a))),
                };
                args.push(src);
                args.push(v);
            }
        }
        self.ck.cnt.lifts += 1;
        Ok(self.ck.st.tm(Tm::MM(Mm::Glue, args)))
    }

    /// famp(E), famin(op; E), famsq(op; E), famfib(op; E) for E a family
    /// made by `fam`: DESC₀'s gp, gin, gsq and the comparison gcmp, at the
    /// piece named by the operation.
    fn fam_access(&mut self, n: &str, g: &[Vec<Expr>]) -> R<TmId> {
        let (op, fe) = match (n, g.len()) {
            ("famp", 1) => (None, &g[0][0]),
            (_, 2) if n != "famp" => (Some(&g[0][0]), &g[1][0]),
            _ => return Err(format!("{} takes {}", n, if n == "famp" { "(E)" } else { "(op; E)" })),
        };
        let e = self.expr(fe)?;
        let a = match self.ck.st.tmd(e).clone() {
            Tm::MM(Mm::Glue, a) => a,
            _ => return Err(format!("{} takes a family made by fam (a glue object); {} is not one", n, self.ck.pp(e))),
        };
        let Some(op) = op else { return Ok(self.ck.st.tm(Tm::MM(Mm::Gp, a))) };
        let bb = match self.ck.st.tmd(a[0]) {
            Tm::Obj(x) | Tm::Sg(SgK::Car(0), x, _) => *x,
            _ => unreachable!(),
        };
        let es = match self.ck.st.breps.get(bb).clone() {
            Brep::Mu(es) | Brep::Sig(false, es, ..) => es,
            _ => return Err("not a colimit".into()),
        };
        let opn = match op {
            Expr::Id(s, _) => s.clone(),
            _ => return Err(format!("{}(op; E): op names an operation", n)),
        };
        // operation names: those of the family's declaration, if it was
        // made from a named colimit, else the object's
        let names = match fe {
            Expr::Id(fname, _) => self.fam_names.get(fname).cloned(),
            _ => None,
        }
        .unwrap_or_else(|| self.ck.st.brep_names.get(&bb).cloned().unwrap_or_default());
        let k = names.iter().position(|m| *m == opn).ok_or(format!("{} is not an operation of the family's colimit", opn))?;
        if es[k].ty == self.ck.st.star {
            return Err(format!("{} is the sort, not a piece", opn));
        }
        let j = es[..k].iter().filter(|x| x.ty != self.ck.st.star).count() as u32;
        match n {
            "famin" => Ok(self.ck.st.tm(Tm::MM(Mm::Gin(j), a))),
            "famsq" => Ok(self.ck.st.tm(Tm::MM(Mm::Gsq(j), a))),
            _ => self.ck.desc_comparison(&a, j as usize),
        }
    }

    /// Q7.2: `match B { op => value | … }` at type B -> A is rec(B; A, values…),
    /// the values in the order of B's operations.
    fn match_lift(&mut self, b: &Expr, cl: &[(String, Expr)], want: TyId) -> R<TmId> {
        let bt = self.expr(b)?;
        let bb = match self.ck.st.tmd(bt) {
            Tm::Obj(x) if self.is_mu(*x) => *x,
            Tm::Sg(SgK::Car(0), x, a) if a.is_empty() && self.is_first(*x) => *x,
            _ => return Err(format!("match is over an initial model Mu{{…}}; {} is not one", self.ck.pp(bt))),
        };
        let (src, carrier) = match self.ck.st.tyv(want) {
            Ty::Arr(base, s, a) if base == self.ck.st.star => (s, a),
            _ => return Err(format!("match defines a map B -> A; the expected type is {}", self.ck.pp_ty(want))),
        };
        if src != bt {
            return Err(format!("match over {} at a map out of {}", self.ck.pp(bt), self.ck.pp(src)));
        }
        let es = match self.ck.st.breps.get(bb).clone() {
            Brep::Mu(es) | Brep::Sig(false, es, ..) => es,
            _ => unreachable!(),
        };
        let names = self.op_names(b, bb);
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
        let r = if self.is_first(bb) { self.ck.mf_rec(bb, &model)? } else { self.ck.st.tm(Tm::Pi(bb, model, 0)) };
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
        match (self.ck.st.tyv(p), self.ck.st.tyv(a)) {
            (Ty::Star, Ty::Star) => true,
            (Ty::Arr(pa, ps, pt), Ty::Arr(aa, as_, at)) => {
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
            _ => false,
        }
    }

    /// a limit read as a cone (slice 1): its signature
    fn is_cone(&self, b: BrepId) -> bool {
        self.ck.cone_legs(b).is_some()
    }

    /// a limit with arrows read as a cone (slice 2)
    fn is_acone(&mut self, b: BrepId) -> bool {
        self.ck.is_arrow_cone(b)
    }

    /// the entry of a cone a vertex name stands for (1 + its index)
    fn cone_entry(&self, b: BrepId, e: &Expr) -> R<usize> {
        let name = match e {
            Expr::Id(s, _) => s.clone(),
            _ => return Err("expected the name of a diagram entry".into()),
        };
        let mut found: Option<usize> = None;
        let mut als = self.ck.st.sig_alias.get(&b).cloned().unwrap_or_default();
        if let Some(ns) = self.ck.st.brep_names.get(&b) {
            als.push(ns[1..].to_vec());
        }
        for names in &als {
            if let Some(i) = names.iter().position(|x| *x == name) {
                match found {
                    Some(j) if j != i + 1 => return Err(format!("diagram entry '{}' names two entries under different namings of this diagram", name)),
                    _ => found = Some(i + 1),
                }
            }
        }
        found.ok_or(format!("no diagram entry '{}'", name))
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

    /// slice 5: whether a `Mu{…}` is in the class built on the sheet: one
    /// carrier X, then unmarked operations S → X with S X or a fixed object.
    /// Any other Δ keeps the old former (marks, cell entries, sources that
    /// are limits or cotensors of X, multimap entries).
    fn mu_on_sheet(&mut self, ctx: &[Binder]) -> R<bool> {
        if self.in_legacy_mu > 0 {
            return Ok(false);
        }
        self.scopes.push(HashMap::new());
        let res = (|| -> R<bool> {
            let mut first = true;
            let mut xv: Option<TmId> = None;
            let mut fixed_pts: Vec<TmId> = Vec::new();
            for b in ctx {
                if !b.marks.is_empty() {
                    return Ok(false);
                }
                for n in &b.names {
                    let ty = self.ty(&b.ty)?;
                    if first {
                        if ty != self.ck.st.star {
                            return Ok(false);
                        }
                        first = false;
                    } else {
                        let Ty::Arr(base, s, t) = self.ck.st.tyd(ty).clone() else { return Ok(false) };
                        let x = xv.ok_or("internal")?;
                        let Tm::Var(xvv) = self.ck.st.tmd(x).clone() else { return Ok(false) };
                        if base != self.ck.st.star && fixed_pts.contains(&s) && fixed_pts.contains(&t) {
                            // a cell entry between points with fixed sources
                            let v = self.ck.st.fresh_var(n, ty, Marks::default());
                            let tv = self.ck.st.var(v);
                            self.bind(n, tv)?;
                            continue;
                        }
                        if base != self.ck.st.star || t != x {
                            return Ok(false);
                        }
                        if s != x && self.ck.st.mentions_var(s, &[xvv]) {
                            // a discrete cone of X and fixed objects (review N-1)
                            let legs = match self.ck.st.tmd(s).clone() {
                                Tm::Sg(SgK::Car(0), cb, a0) if a0.is_empty() => self.ck.cone_legs(cb),
                                _ => None,
                            };
                            let Some(legs) = legs else { return Ok(false) };
                            if !legs.iter().all(|&l| l == x || !self.ck.st.mentions_var(l, &[xvv])) {
                                return Ok(false);
                            }
                        }
                    }
                    let fixed_src = match (self.ck.st.tyd(ty).clone(), xv) {
                        (Ty::Arr(bs, s, _), Some(x)) if bs == self.ck.st.star => match self.ck.st.tmd(x).clone() {
                            Tm::Var(xvv) => !self.ck.st.mentions_var(s, &[xvv]),
                            _ => false,
                        },
                        _ => false,
                    };
                    let v = self.ck.st.fresh_var(n, ty, Marks::default());
                    let t = self.ck.st.var(v);
                    self.bind(n, t)?;
                    if fixed_src {
                        fixed_pts.push(t);
                    }
                    if xv.is_none() {
                        xv = Some(t);
                    }
                }
            }
            Ok(!first)
        })();
        self.scopes.pop();
        Ok(res.unwrap_or(false))
    }

    /// slice 5: a first structure takes the initial-model formers
    fn is_first(&self, b: BrepId) -> bool {
        matches!(self.ck.st.breps.get(b), Brep::Sig(false, _, _, st) if st.is_empty())
    }

    /// Elaborate expressions under the binder of a first structure: Δ's
    /// names are bound to its generic variables; the results stay open.
    fn under_first(&mut self, b: BrepId, es: &[Expr]) -> R<Vec<TmId>> {
        let gens = self.ck.mf_gens_tm(b)?;
        let names = self.ck.st.brep_names.get(&b).cloned().unwrap_or_default();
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

    fn is_mu(&self, b: BrepId) -> bool {
        matches!(self.ck.st.breps.get(b), Brep::Mu(_))
    }

    fn entry_index(&mut self, b: BrepId, e: &Expr) -> R<u32> {
        let name = match e {
            Expr::Id(s, _) => s.clone(),
            _ => return Err("expected the name of a diagram entry".into()),
        };
        let c = match self.ck.st.breps.get(b) {
            Brep::Lim(c, _) => *c,
            _ => return Err("not a limit".into()),
        };
        let als = self.ck.st.ctx_alias.get(&c).cloned().unwrap_or_default();
        let mut found: Option<u32> = None;
        for names in &als {
            if let Some(i) = names.iter().position(|x| *x == name) {
                match found {
                    Some(j) if j != i as u32 => return Err(format!("diagram entry '{}' names two entries under different namings of this diagram", name)),
                    _ => found = Some(i as u32),
                }
            }
        }
        found.ok_or(format!("no diagram entry '{}'", name))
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

    /// match_lvl at a term: a level is solved, a coherence is matched
    /// argument by argument, anything else is left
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
            _ => Ok(()),
        }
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

    fn match_ty(&mut self, p: TyId, a: TyId, metas: &[VarId], sol: &mut HashMap<VarId, TmId>) -> R<()> {
        match (self.ck.st.tyv(p), self.ck.st.tyv(a)) {
            (Ty::Star, Ty::Star) => Ok(()),
            (Ty::Arr(pa, ps, pt), Ty::Arr(aa, as_, at)) => {
                self.match_tm(ps, as_, metas, sol)?;
                self.match_tm(pt, at, metas, sol)?;
                self.match_ty(pa, aa, metas, sol)
            }
            (Ty::Eqv(pa, ps, pt), Ty::Eqv(aa, as_, at)) => {
                self.match_tm(ps, as_, metas, sol)?;
                self.match_tm(pt, at, metas, sol)?;
                self.match_ty(pa, aa, metas, sol)
            }
            (Ty::Gap(pg, pa, ps, pt), Ty::Gap(ag, aa, as_, at)) if pg == ag => {
                self.match_tm(ps, as_, metas, sol)?;
                self.match_tm(pt, at, metas, sol)?;
                self.match_ty(pa, aa, metas, sol)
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
        if p == a {
            return Ok(());
        }
        let pn = self.ck.st.tmd(p).clone();
        let an = self.ck.st.tmd(a).clone();
        match (&pn, &an) {
            (Tm::Var(v), _) if metas.contains(v) => match sol.get(v) {
                None => {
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
            _ => {
                // no metas inside: compare after substituting what is solved
                let mut memo = HashMap::new();
                let p2 = self.ck.st.subst_tm(p, sol, &mut memo);
                if p2 == a {
                    Ok(())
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

    /// `import "core"`: the file src/core.ktt, which the checker carries
    fn import_core(&mut self, dir: &std::path::Path) -> R<()> {
        if !self.ck.core.is_empty() {
            return Ok(());
        }
        let n = self.results.len();
        let saved = std::mem::replace(&mut self.file, "core".into());
        self.in_core = true;
        let r = self.run_source(include_str!("core.ktt"), &dir.join("core"));
        self.in_core = false;
        self.file = saved;
        r?;
        if let Some(e) = self.results[n..].iter().find(|r| !r.ok) {
            return Err(format!("core.ktt:{}: {}", e.line, e.msg));
        }
        for n in ["Core", "proj1", "proj2", "Tensor"] {
            match self.defs.get(n) {
                Some(Def::Let { params, body, .. }) => self.ck.core.insert(n, (params.clone(), *body)),
                _ => return Err(format!("core.ktt has no {}", n)),
            };
        }
        // names that a user's file may want for itself
        for n in ["I", "join_at", "back", "at_arrows", "mixed", "src_mixed", "tgt_mixed"] {
            self.defs.remove(n);
        }
        Ok(())
    }

    fn run_source(&mut self, src: &str, path: &std::path::Path) -> R<()> {
        let toks = lex(src)?;
        let items = Parser::new(toks).items()?;
        let dir = path.parent().map(|p| p.to_path_buf()).unwrap_or_default();
        let fname = path.file_name().map(|s| s.to_string_lossy().to_string()).unwrap_or_default();
        let saved_insert = self.insert;
        let saved_surface = self.ck.surface;
        self.ck.surface = src.lines().any(|l| l.trim() == "-- kcheck: surface");
        self.insert = self.ck.surface || src.lines().any(|l| l.trim() == "-- kcheck: insert");
        let saved_explicit = self.ck.rw_explicit;
        // S75(b): backwards only when written rev(c), unless the file or the
        // command line asks for automatic inversion
        self.ck.rw_explicit = !(self.rw_auto_inverse || src.lines().any(|l| l.trim() == "-- kcheck: rw-auto-inverse"));
        let cum_names: Vec<String> = src.lines().filter_map(|l| l.trim().strip_prefix("-- kcheck: trunc-cum ").map(|x| x.trim().to_string())).collect();
        for it in items {
            if matches!(&it, Item::Import(f) if f == "core") {
                self.import_core(&dir)?;
                continue;
            }
            if let Item::Import(f) = &it {
                let p = dir.join(f);
                let key = p.canonicalize().map(|x| x.display().to_string()).unwrap_or(f.clone());
                if !self.imported.contains(&key) {
                    self.imported.push(key);
                    let saved = self.file.clone();
                    self.file = f.clone();
                    self.run_file(&p)?;
                    self.file = saved;
                }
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
                if ok && cum_names.contains(name) {
                    self.register_cum(name).map_err(|e| format!("line {}: trunc-cum {}: {}", line, name, e))?;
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
        self.ck.surface = saved_surface;
        self.ck.rw_explicit = saved_explicit;
        if let Some((n, _)) = self.sections.last() {
            return Err(format!("section {} is not closed", n));
        }
        Ok(())
    }

    /// S74(c′): register a checked let `NAME (C : *)^{grpd k} (fl : fill at d)
    /// : fill at d + 1` as the (T-cum) step from d to d + 1; the producer
    /// then builds T-cum witnesses from it instead of a witness atom.
    fn register_cum(&mut self, name: &str) -> R<()> {
        let (params, body) = match self.defs.get(name) {
            Some(Def::Let { params, body, .. }) => (params.clone(), *body),
            _ => return Err("not a let".into()),
        };
        // C, then (item 2) C's datum entries c_C, d_C when C is grpd 1,
        // then the filler
        let datum_ps: Vec<VarId> = params.iter().copied().filter(|p| self.ck.grpd_param_of.get(p).map_or(false, |x| x.0 == params[0])).collect();
        let rest: Vec<VarId> = params.iter().copied().filter(|p| !datum_ps.contains(p)).collect();
        if rest.len() != 2 || !(datum_ps.is_empty() || datum_ps.len() == 2) {
            return Err("needs exactly the parameters C and its filler".into());
        }
        let (cv, fv) = (rest[0], rest[1]);
        let dat = if datum_ps.is_empty() { None } else {
            let c = datum_ps.iter().copied().find(|p| !self.ck.grpd_param_of[p].1).unwrap();
            let d = datum_ps.iter().copied().find(|p| self.ck.grpd_param_of[p].1).unwrap();
            Some((c, d))
        };
        if self.ck.st.vars[cv as usize].ty != self.ck.st.star {
            return Err("the first parameter is not an object".into());
        }
        let cm = self.ck.st.vars[cv as usize].marks.clone();
        let c = self.ck.st.var(cv);
        let fty = self.ck.st.vars[fv as usize].ty;
        let mut found = None;
        for d in -1..=0 {
            if self.ck.fill_ty(c, d)? == fty {
                found = Some(d);
            }
        }
        let Some(d) = found else { return Err("the second parameter is not a filler over P_{d+2}(C) (d = −1, 0)".into()) };
        let g = std::cmp::max(d + 1, 1) as u32;
        if cm.trunc.is_some() || cm.inv || cm.ps || cm.linv.is_some() || cm.grpd.map_or(false, |k| k < g) {
            return Err(format!("C may carry at most the mark grpd {} (what trunc {} gives)", g, d));
        }
        let bt = self.ck.infer(body)?;
        if bt != self.ck.fill_ty(c, d + 1)? {
            return Err(format!("its type is not the filler at level {}", d + 1));
        }
        self.ck.trunc_cum.insert(d, (cv, fv, body, dat));
        Ok(())
    }

    fn item(&mut self, it: &Item) {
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
            Item::Import(_) | Item::Section { .. } | Item::End { .. } | Item::Opaque { .. } => unreachable!(),
        };
        self.pending_check = None;
        self.pending_reject = None;
        self.item_vars.clear();
        self.pending_head = None;
        self.defaulted = 0;
        let res = self.item_inner(it);
        if let (Err(_), Some(pr), true) = (&res, self.pending_reject.take(), expect_fail) {
            self.rejected.push((format!("{}:{}", self.file, line), pr.0, pr.1, pr.2));
        }
        if let (Err(_), Some(h), true) = (&res, self.pending_head.take(), expect_fail) {
            self.rejected_heads.push((format!("{}:{}", self.file, line), h));
        }
        if self.pseudo_default && self.defaulted > 0 && matches!(it, Item::Check { .. }) {
            self.lint_out.push(format!(
                "{}:{} {}: pseudo-default marked {} variable(s); {}",
                self.file, line, name, self.defaulted,
                match (&res, expect_fail) {
                    (Ok(_), false) => "still checks, now as the pseudo statement",
                    (Ok(_), true) => "NEGATIVE CONTROL NOW ACCEPTED",
                    (Err(_), false) => "now fails",
                    (Err(_), true) => "still rejected",
                }
            ));
        }
        if let (Ok(_), Some(pc), false) = (&res, self.pending_check.take(), expect_fail) {
            self.checks.push((format!("{}:{}", self.file, line), pc.0, pc.1, pc.2));
        }
        if self.lint && res.is_ok() && !expect_fail {
            self.lint_item(it, &name, line);
        }
        let sweep_now = self.sweep && res.is_ok() && !expect_fail;
        if self.infer && res.is_ok() && !expect_fail {
            self.infer_item(it, &name, line);
        }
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
                    sec.push(Binder { names: vec![n.clone()], ty: b.ty.clone(), marks: b.marks.clone(), implicit: true });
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
        let mut keep = vec![self.section_all; sec.len()];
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
        let mut nctx: Vec<Binder> = sec.into_iter().zip(keep).filter(|(_, k)| *k).map(|(b, _)| b).collect();
        nctx.extend(ctx.iter().cloned());
        match it {
            Item::Check { ty, body, line, expect_fail, label, .. } => Item::Check { ctx: nctx, ty: ty.clone(), body: body.clone(), line: *line, expect_fail: *expect_fail, label: label.clone() },
            Item::Let { name, ty, body, line, .. } => Item::Let { name: name.clone(), ctx: nctx, ty: ty.clone(), body: body.clone(), line: *line },
            _ => unreachable!(),
        }
    }

    /// Try each written mark of a passing item: drop it, or weaken an
    /// object mark one step (grpd k → k + 1, trunc n → n + 1). Records each
    /// mark the item still checks without.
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

    fn lint_item(&mut self, it: &Item, name: &str, line: usize) {
        let ctx = match it {
            Item::Check { ctx, .. } | Item::Let { ctx, .. } => ctx.clone(),
            _ => return,
        };
        // one binder per name, so a mark is tried per variable
        let mut split: Vec<Binder> = vec![];
        for b in &ctx {
            for n in &b.names {
                split.push(Binder { names: vec![n.clone()], ty: b.ty.clone(), marks: b.marks.clone(), implicit: b.implicit });
            }
        }
        let saved_def = if let Item::Let { name: ln, .. } = it { self.defs.remove(ln).map(|d| (ln.clone(), d)) } else { None };
        for bi in 0..split.len() {
            for mi in 0..split[bi].marks.len() {
                let atom = split[bi].marks[mi].clone();
                let mut cands: Vec<(Option<MarkAtom>, String)> = vec![(None, "dropped".into())];
                match atom {
                    MarkAtom::Grpd(k) => cands.insert(0, (Some(MarkAtom::Grpd(k + 1)), format!("weakened to grpd {}", k + 1))),
                    MarkAtom::Trunc(n) => cands.insert(0, (Some(MarkAtom::Trunc(n + 1)), format!("weakened to trunc {}", n + 1))),
                    _ => {}
                }
                let mut verdict = None;
                for (rep, what) in cands {
                    let mut c2 = split.clone();
                    match rep {
                        Some(a) => c2[bi].marks[mi] = a,
                        None => {
                            c2[bi].marks.remove(mi);
                        }
                    }
                    let it2 = match it {
                        Item::Check { ty, body, line, label, .. } => Item::Check { ctx: c2, ty: ty.clone(), body: body.clone(), line: *line, expect_fail: false, label: label.clone() },
                        Item::Let { name, ty, body, line, .. } => Item::Let { name: name.clone(), ctx: c2, ty: ty.clone(), body: body.clone(), line: *line },
                        _ => unreachable!(),
                    };
                    let ok = self.item_inner(&it2).is_ok();
                    if let Item::Let { name: ln, .. } = it {
                        self.defs.remove(ln);
                    }
                    if ok {
                        verdict = Some(what);
                    } else {
                        break;
                    }
                }
                if let Some(what) = verdict {
                    self.lint_out.push(format!("{}:{} {}: mark {:?} on {} can be {}", self.file, line, name, atom, split[bi].names[0], what));
                }
            }
        }
        self.pending_check = None;
        if let Some((ln, d)) = saved_def {
            self.defs.insert(ln, d);
        }
    }

    /// Q3.3 option B, simulated: forget the written cell marks and the
    /// grpd/trunc marks of a passing check, start from the strongest
    /// assignment (every cell inv, every object grpd 1 and trunc -2), and
    /// lower one mark one step at a time while the check still passes. Each
    /// order of lowering ends at a minimal assignment; several orders are
    /// tried, and the distinct minimal assignments found are reported.
    fn infer_item(&mut self, it: &Item, name: &str, line: usize) {
        let (ctx, ty, body, label) = match it {
            Item::Check { ctx, ty, body, label, .. } => (ctx.clone(), ty.clone(), body.clone(), label.clone()),
            _ => return,
        };
        let mut vars: Vec<(String, Type, bool, Vec<MarkAtom>)> = vec![]; // name, type, implicit, kept (linv) marks
        for b in &ctx {
            for n in &b.names {
                let keep: Vec<MarkAtom> = b.marks.iter().filter(|a| matches!(a, MarkAtom::Linv(_))).cloned().collect();
                vars.push((n.clone(), b.ty.clone(), b.implicit, keep));
            }
        }
        // levels: cells 0 = inv, 1 = ps, 2 = none; objects grpd 1..3 then none (lv 0..2, 3), trunc -2..2 then none (5)
        let is_obj: Vec<bool> = vars.iter().map(|v| matches!(v.1, Type::Star)).collect();
        // atoms: (var, kind) with kind 0 = cell, 1 = grpd, 2 = trunc; 400 random descents
        let mut atoms: Vec<(usize, u8)> = vec![];
        for (i, o) in is_obj.iter().enumerate() {
            if *o {
                atoms.push((i, 1));
                atoms.push((i, 2));
            } else {
                atoms.push((i, 0));
            }
        }
        let bottom = |k: u8| -> u32 { match k { 0 => 2, 1 => 3, _ => 5 } };
        let render = |lv: &[u32]| -> Vec<Binder> {
            let mut out = vec![];
            for (i, v) in vars.iter().enumerate() {
                let mut ms = v.3.clone();
                for (j, &(vi, k)) in atoms.iter().enumerate() {
                    if vi != i || lv[j] == bottom(k) {
                        continue;
                    }
                    ms.push(match k {
                        0 => if lv[j] == 0 { MarkAtom::Inv } else { MarkAtom::Ps },
                        1 => MarkAtom::Grpd(lv[j] + 1),
                        _ => MarkAtom::Trunc(lv[j] as i32 - 2),
                    });
                }
                out.push(Binder { names: vec![v.0.clone()], ty: v.1.clone(), marks: ms, implicit: v.2 });
            }
            out
        };
        let show = |lv: &[u32]| -> String {
            let mut parts = vec![];
            for (j, &(vi, k)) in atoms.iter().enumerate() {
                if lv[j] == bottom(k) {
                    continue;
                }
                // a grpd entailed by the same object's trunc is not shown
                if k == 1 {
                    if let Some(jt) = atoms.iter().position(|&(w, kk)| w == vi && kk == 2) {
                        if lv[jt] != bottom(2) && (lv[jt] as i32 - 2 + 1).max(1) as u32 <= lv[j] + 1 {
                            continue;
                        }
                    }
                }
                let m = match k {
                    0 => if lv[j] == 0 { "inv".to_string() } else { "ps".to_string() },
                    1 => format!("grpd {}", lv[j] + 1),
                    _ => format!("trunc {}", lv[j] as i32 - 2),
                };
                parts.push(format!("{}^{}", vars[vi].0, m));
            }
            if parts.is_empty() { "no marks".into() } else { parts.join(" ") }
        };
        let closed_of = |lv: &[u32], var: usize| -> Marks {
            let mut ms = vec![];
            for (j, &(vi, k)) in atoms.iter().enumerate() {
                if vi != var || lv[j] == bottom(k) {
                    continue;
                }
                ms.push(match k {
                    0 => if lv[j] == 0 { MarkAtom::Inv } else { MarkAtom::Ps },
                    1 => MarkAtom::Grpd(lv[j] + 1),
                    _ => MarkAtom::Trunc(lv[j] as i32 - 2),
                });
            }
            marks_of(&ms).close_obj()
        };
        let try_lv = |el: &mut Elab, lv: &[u32]| -> bool {
            let it2 = Item::Check { ctx: render(lv), ty: ty.clone(), body: body.clone(), line, expect_fail: false, label: label.clone() };
            el.item_inner(&it2).is_ok()
        };
        let top: Vec<u32> = vec![0; atoms.len()];
        if !try_lv(self, &top) {
            self.lint_out.push(format!("{}:{} {}: infer: fails even with every mark", self.file, line, name));
            self.pending_check = None;
            return;
        }
        // random single-step descent: at each step, try the weakening moves
        // (one atom one step, changing the closed marking) in random order
        // and take the first that passes; stop when none does. By
        // monotonicity of the rules, the end point is a minimal element of
        // the entailment order. Different seeds find different minima.
        let n = atoms.len();
        let mut seed: u64 = 0x9e3779b97f4a7c15 ^ (line as u64);
        let mut rnd = move || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let mut found: Vec<Vec<u32>> = vec![];
        for _run in 0..400 {
            let mut lv = top.clone();
            loop {
                let mut moves: Vec<usize> = (0..n).filter(|&j| lv[j] < bottom(atoms[j].1)).collect();
                for i in (1..moves.len()).rev() {
                    let r = (rnd() % (i as u64 + 1)) as usize;
                    moves.swap(i, r);
                }
                let mut moved = false;
                for j in moves {
                    let before = closed_of(&lv, atoms[j].0);
                    lv[j] += 1;
                    if closed_of(&lv, atoms[j].0) != before && try_lv(self, &lv) {
                        moved = true;
                        break;
                    }
                    lv[j] -= 1;
                }
                if !moved {
                    break;
                }
            }
            if !found.contains(&lv) {
                found.push(lv);
            }
        }
        // keep the minimal ones in the entailment order (inv ⇒ ps; §3.2 for objects)
        let geq = |a: &Vec<u32>, b: &Vec<u32>| -> bool {
            (0..vars.len()).all(|v| {
                let (ma, mb) = (closed_of(a, v), closed_of(b, v));
                let cell = |m: &Marks| if m.inv { 2 } else if m.ps { 1 } else { 0 };
                cell(&ma) >= cell(&mb) && ma.entails_obj(&mb.obj_part())
            })
        };
        let all = found.clone();
        found.retain(|a| !all.iter().any(|b| b != a && geq(a, b) && !geq(b, a)));
        let written: Vec<String> = ctx
            .iter()
            .flat_map(|b| b.names.iter().map(move |n| (n, b)))
            .flat_map(|(n, b)| b.marks.iter().filter(|a| !matches!(a, MarkAtom::Linv(_))).map(move |a| format!("{}^{:?}", n, a)))
            .collect();
        let shown: Vec<String> = found.iter().map(|l| show(l)).collect();
        self.lint_out.push(format!(
            "{}:{} {}: infer: {} minimal assignment(s): [{}]; written: [{}]",
            self.file,
            line,
            name,
            found.len(),
            shown.join("] or ["),
            written.join(" ")
        ));
        self.pending_check = None;
    }

    fn item_inner(&mut self, it: &Item) -> R<(Option<TmId>, Option<TyId>)> {
        match it {
            Item::Con { name, ctx, ty, body, .. } => self.con(name, ctx, ty, body),
            Item::Symbol { name, ctx, ty, .. } => self.symbol(name, ctx, ty),
            Item::Coh { name, ctx, ty, disp, .. } => {
                // review D-1: grpd_k is data (entries of a check's or a let's
                // context), and a coherence's context is a pasting context,
                // so it has no place for them. (trunc n on a coherence's
                // context is still the old probe of the mark decision, used
                // in vignettes 04, 05, 06, 12, 22, 30: item 2, trunc n.)
                if let Some(b) = ctx.iter().find(|b| b.marks.iter().any(|m| matches!(m, MarkAtom::Grpd(_)))) {
                    return Err(format!("{} is labelled grpd in a coherence's context; grpd_k is data, which a pasting context has no entries for (put it in a check or a let)", b.names.join(" ")));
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
                self.defs.insert(name.clone(), Def::Head { head: h, explicit });
                self.head_order.push(name.clone());
                let lv: Vec<TmId> = (0..es.len() as u32).map(|i| self.ck.st.lvl(i)).collect();
                let ht = self.ck.st.tm(Tm::Coh(h, lv));
                Ok((Some(ht), Some(lty)))
            }
            Item::Let { name, ctx, ty, body, .. } => {
                // item 2 (review D-1): a let's `(C : *)^{grpd 1}` carries the
                // datum too, as implicit parameters filled at each use by the
                // datum of the argument
                if !self.ck.grpd_datum.is_empty() {
                    self.ck.grpd_datum.clear();
                    self.ck.clear_inv_memos();
                }
                self.datum_here = !self.no_grpd_datum;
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
                let res = (|| -> R<(TmId, TyId)> {
                    let want = match ty {
                        Some(ty) if needs_want(body) => Some(self.ty(ty)?),
                        _ => None,
                    };
                    let t = self.expr_want(body, want)?;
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
                    self.ck.grpd_datum.clear();
                    self.ck.clear_inv_memos();
                }
                let (t, tt) = res?;
                if let Expr::Mu(c) = body {
                    self.mu_names.insert(name.clone(), c.iter().flat_map(|x| x.names.clone()).collect());
                }
                if let Expr::Fam(fb, _, _) = body {
                    if let Ok(bt) = self.expr(fb) {
                        if let Tm::Obj(bb) = self.ck.st.tmd(bt).clone() {
                            let ns = self.op_names(fb, bb);
                            self.fam_names.insert(name.clone(), ns);
                        }
                    }
                }
                self.defs.insert(name.clone(), Def::Let { params: vs, explicit: imp.iter().map(|x| !x).collect(), body: t });
                Ok((Some(t), Some(tt)))
            }
            Item::Check { ctx, ty, body, .. } => {
                if !self.ck.grpd_datum.is_empty() {
                    self.ck.grpd_datum.clear();
                    self.ck.clear_inv_memos();
                }
                self.datum_here = !self.no_grpd_datum;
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
                    let tt = self.ck.infer(t)?;
                    let (t, tt) = self.close_gap(t, tt, exp)?;
                    if exp != tt {
                        return Err(format!("the term has type {}, expected {}", self.ck.pp_ty(tt), self.ck.pp_ty(exp)));
                    }
                    Ok((t, tt))
                })();
                self.scopes.pop();
                if !self.ck.grpd_datum.is_empty() {
                    self.ck.grpd_datum.clear();
                    self.ck.clear_inv_memos();
                }
                let (t, tt) = res?;
                self.pending_check = Some((vs, tt, t));
                Ok((Some(t), Some(tt)))
            }
            Item::Import(_) | Item::Section { .. } | Item::End { .. } | Item::Opaque { .. } => Ok((None, None)),
        }
    }

    // ---------------------------------------------------------------
    // Opaque definitions (notes/opaque-definitions.md). A producer step:
    // what it hands the kernel is the table entry (Δ_o, B_o, marks, body),
    // and the kernel's (opq) rule reads only Δ_o, B_o and the marks.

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
        // review C-1: y and c are plain entries (a mark's data entries
        // would come after them, so E would not be last)
        let mut tail: Vec<&Binder> = vec![];
        let mut cnt = 0;
        for b in ctx.iter().rev() {
            if cnt >= 2 {
                break;
            }
            cnt += b.names.len();
            tail.push(b);
        }
        if tail.iter().any(|b| !b.marks.is_empty()) {
            return Err("(con): y and c carry no marks".into());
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
            es.push(Entry { ty: t, marks: v.marks });
        }
        let c = self.ck.st.ctxs.intern(es);
        let ns: Vec<String> = xs.iter().map(|x| self.ck.st.vars[*x as usize].name.clone()).collect();
        self.ck.st.ctx_names.entry(c).or_insert(ns);
        let mut memo = HashMap::new();
        let tyl = self.ck.st.subst_ty(ty, &l, &mut memo);
        let o = self.ck.st.opqs.len() as OpqId;
        let dummy = self.ck.st.lvl(0);
        self.ck.st.opqs.push(OpqDef { name: nm.to_string(), ctx: c, ty: tyl, body: dummy, inv: false, ps: false, obj: None, explicit: ex.clone(), prim: true });
        let args: Vec<TmId> = xs.iter().map(|x| self.ck.st.var(*x)).collect();
        let stub = self.ck.st.tm(Tm::Opq(o, args));
        let st_ty = self.ck.infer(stub)?;
        if st_ty != ty {
            return Err("internal: (opq) at the parameters is not the type".into());
        }
        self.defs.insert(nm.to_string(), Def::Let { params: xs.to_vec(), explicit: ex, body: stub });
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
        self.register_prim(&format!("{}_beta", name), gam, ex0, bt)?;
        Ok((Some(g), Some(a)))
    }

    fn close_opaque(&mut self, blk: &str, _open_line: usize, end_line: usize, lets: Vec<(String, Item)>) {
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
    }

    fn opaque_one(&mut self, lname: &str, it: &Item) -> R<()> {
        let (ctx, ty) = match it {
            Item::Let { ctx, ty: Some(ty), .. } => (ctx.clone(), ty.clone()),
            _ => return Err("an opaque let needs a declared type (its interface)".into()),
        };
        let (vs0, t0) = match self.defs.get(lname) {
            Some(Def::Let { params, body, .. }) => (params.clone(), *body),
            _ => return Err("not a transparent definition".into()),
        };
        let tt0 = self.ck.infer(t0)?;
        // the interface, elaborated again now that the earlier lets of the
        // block are opaque: it names their heads, not their bodies
        let (vs1, imp1) = self.open_ctx(&ctx)?;
        let ty1 = self.ty(&ty);
        self.scopes.pop();
        let ty1 = ty1?;
        if vs1.len() != vs0.len() {
            return Err("the parameters changed when the block was closed".into());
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
            if ua != self.ck.st.vars[*b as usize].ty || self.ck.st.vars[*a as usize].marks != self.ck.st.vars[*b as usize].marks {
                return Err(format!("parameter {} does not unfold to the parameter the body was checked in", self.ck.st.vars[*a as usize].name));
            }
        }
        let mut memo = HashMap::new();
        let ty1s = self.ck.st.subst_ty(ty1, &m01, &mut memo);
        if self.ck.st.unfold_ty(ty1s) != tt0 {
            return Err(format!("the interface {} does not unfold to the body's type {}", self.ck.pp_ty(ty1), self.ck.pp_ty(tt0)));
        }
        // the marks the body has over its parameters, stored once
        let dim = self.ck.st.ty_dim(tt0);
        let (inv, ps) = if dim >= 1 && !matches!(&self.ck.st.tyv(tt0), Ty::Multi(..)) {
            (self.ck.has_mark(t0, MK::Inv)?, self.ck.has_mark(t0, MK::Ps)?)
        } else {
            (false, false)
        };
        let obj = if tt0 == self.ck.st.star { Some(self.ck.obj_marks(t0)?) } else { None };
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
            es.push(Entry { ty, marks: v.marks });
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
        self.ck.st.opqs.push(OpqDef { name: lname.to_string(), ctx: c, ty: ty_l, body: body_l, inv, ps, obj, explicit: explicit.clone(), prim: false });
        let args: Vec<TmId> = vs1.iter().map(|a| self.ck.st.var(*a)).collect();
        let stub = self.ck.st.tm(Tm::Opq(o, args));
        // the kernel's (opq) rule at the parameters gives the interface back
        let st_ty = self.ck.infer(stub)?;
        if st_ty != ty1 {
            return Err("internal: (opq) at the parameters is not the interface".into());
        }
        self.defs.insert(lname.to_string(), Def::Let { params: vs1, explicit, body: stub });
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
                let nv = self.ck.st.fresh_var(&info.name, t2, info.marks);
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
                let v = self.ck.st.fresh_var(&format!("u{}", i), t, e.marks);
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
