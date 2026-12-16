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

use crate::check::Checker;
use crate::parse::*;
use crate::stats;
use crate::syntax::*;
use std::collections::HashMap;
use std::time::Instant;

pub enum Def {
    Head { head: HeadId, explicit: Vec<u32> },
    Let { params: Vec<VarId>, explicit: Vec<bool>, body: TmId },
}

pub struct Elab {
    pub ck: Checker,
    pub defs: HashMap<String, Def>,
    scopes: Vec<HashMap<String, TmId>>,
    pub results: Vec<stats::ItemResult>,
    /// accepted checks: (label, context variables, type, term), for export
    pub checks: Vec<(String, Vec<VarId>, TyId, TmId)>,
    pending_check: Option<(Vec<VarId>, TyId, TmId)>,
    pub base_dir: std::path::PathBuf,
    pub imported: Vec<String>,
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
}

type R<T> = Result<T, String>;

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
    pub fn new(base_dir: std::path::PathBuf) -> Elab {
        Elab {
            ck: Checker::new(),
            defs: HashMap::new(),
            scopes: vec![],
            results: vec![],
            base_dir,
            imported: vec![],
            file: String::new(),
            canon: HashMap::new(),
            checks: vec![],
            pending_check: None,
            sizes: Default::default(),
            insert: false,
            pseudo_default: false,
            lint: false,
            lint_out: vec![],
            infer: false,
            defaulted: 0,
            sections: vec![],
            section_all: false,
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
            }
        }
        Ok((vs, imp))
    }

    /// Elaborate a closed context (coherence heads, diagrams): returns the
    /// context in level form and the names.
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

    fn brep_of(&mut self, e: &Expr) -> R<BrepId> {
        let t = self.expr(e)?;
        match self.ck.st.tmd(t) {
            Tm::Obj(b) => Ok(*b),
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

    fn exprs(&mut self, es: &[Expr]) -> R<Vec<TmId>> {
        es.iter().map(|e| self.expr(e)).collect()
    }

    pub fn expr(&mut self, e: &Expr) -> R<TmId> {
        match e {
            Expr::Id(n, line) => {
                if let Some(t) = self.lookup(n) {
                    return Ok(t);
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
                    None => Err(format!("line {}: unknown name '{}'", line, n)),
                }
            }
            Expr::Lim(ctx, args) => {
                let (es, names, _) = self.closed_ctx(ctx, true)?;
                let c = self.ck.st.ctxs.intern(es);
                self.ck.st.ctx_names.entry(c).or_insert(names);
                let th = self.exprs(args)?;
                let b = self.ck.st.breps.intern(Brep::Lim(c, th));
                Ok(self.ck.st.tm(Tm::Obj(b)))
            }
            Expr::Mu(ctx) => {
                self.scopes.push(HashMap::new());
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
                self.scopes.pop();
                let (es, names) = res?;
                let b = self.ck.st.breps.intern(Brep::Mu(es));
                self.ck.st.brep_names.entry(b).or_insert(names);
                Ok(self.ck.st.tm(Tm::Obj(b)))
            }
            Expr::Sub(n, args, line) => {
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
                        Ok(self.ck.st.subst_tm(body, &map, &mut memo))
                    }
                    None => Err(format!("line {}: unknown name '{}'", line, n)),
                }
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
                return Ok(self.ck.st.tm(Tm::Des(k, x)));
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
            "mcomp" => {
                one(g, 2)?;
                let mut a = vec![self.expr(&g[0][0])?];
                a.extend(self.exprs(&g[1])?);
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
            "cutc" | "cute" => {
                one(g, 2)?;
                let row = match &g[0][0] {
                    Expr::Id(r, _) => parse_row(r).ok_or(format!("unknown row '{}' (l, r, pairN, unitN)", r))?,
                    _ => return Err("cutc(ROW; b): ROW is l, r, pairN or unitN".into()),
                };
                let b = self.expr(&g[1][0])?;
                let k = if n == "cutc" { Mm::CutC(row) } else { Mm::CutE(row) };
                return Ok(self.ck.st.tm(Tm::MM(k, vec![b])));
            }
            "pi" => {
                one(g, 2)?;
                let b = self.brep_of(&g[0][0])?;
                let gname = match &g[1][0] {
                    Expr::Id(s, _) => s.clone(),
                    _ => return Err("pi(B; g) takes the name of a diagram entry".into()),
                };
                let c = match self.ck.st.breps.get(b) {
                    Brep::Lim(c, _) => *c,
                    _ => return Err("pi(B; g) is for limits; use rec(B; model) for initial models".into()),
                };
                let names = self.ck.st.ctx_names.get(&c).cloned().unwrap_or_default();
                let i = names.iter().position(|x| *x == gname).ok_or(format!("no diagram entry '{}'", gname))?;
                return Ok(self.ck.st.tm(Tm::Pi(b, vec![], i as u32)));
            }
            "rec" => {
                one(g, 2)?;
                let b = self.brep_of(&g[0][0])?;
                let m = self.exprs(&g[1])?;
                return Ok(self.ck.st.tm(Tm::Pi(b, m, 0)));
            }
            "Lam" => {
                one(g, 3)?;
                let b = self.brep_of(&g[0][0])?;
                let w = self.expr(&g[1][0])?;
                let c = if self.is_mu(b) { self.under(b, &g[2])? } else { self.exprs(&g[2])? };
                return Ok(self.ck.st.tm(Tm::Lam(b, w, c)));
            }
            "beta" | "beta'" => {
                let inv = n == "beta'";
                let b = self.brep_of(&g[0][0])?;
                if self.is_mu(b) {
                    one(g, 4)?;
                    let m = self.exprs(&g[1])?;
                    let w = self.expr(&g[2][0])?;
                    let c = self.under(b, &g[3])?;
                    return Ok(self.ck.st.tm(Tm::Beta(b, inv, m, w, c, 0)));
                } else {
                    one(g, 4)?;
                    let w = self.expr(&g[1][0])?;
                    let c = self.exprs(&g[2])?;
                    let gi = self.entry_index(b, &g[3][0])?;
                    return Ok(self.ck.st.tm(Tm::Beta(b, inv, vec![], w, c, gi)));
                }
            }
            "betaC" | "betaC'" => {
                one(g, 4)?;
                let inv = n == "betaC'";
                let b = self.brep_of(&g[0][0])?;
                let m = self.exprs(&g[1])?;
                let w = self.expr(&g[2][0])?;
                let c = self.under(b, &g[3])?;
                return Ok(self.ck.st.tm(Tm::BetaC(b, inv, m, w, c[0])));
            }
            "eta" | "eta'" => {
                one(g, 2)?;
                let b = self.brep_of(&g[0][0])?;
                let f = self.expr(&g[1][0])?;
                return Ok(self.ck.st.tm(Tm::Eta(b, n == "eta'", f)));
            }
            "cone" | "cone'" => {
                one(g, 5)?;
                let b = self.brep_of(&g[0][0])?;
                let s = self.exprs(&g[1])?;
                let t = self.exprs(&g[2])?;
                let h = self.expr(&g[3][0])?;
                let cs = self.exprs(&g[4])?;
                return Ok(self.ck.st.tm(Tm::Cone(b, n == "cone'", s, t, h, cs)));
            }
            "LamC" => {
                let b = self.brep_of(&g[0][0])?;
                if self.is_mu(b) {
                    one(g, 3)?;
                    let w = self.expr(&g[1][0])?;
                    let c = self.under(b, &g[2])?;
                    return Ok(self.ck.st.tm(Tm::LamC(b, w, c)));
                } else {
                    one(g, 5)?;
                    let w = self.expr(&g[1][0])?;
                    let mut c = self.exprs(&g[2])?;
                    c.extend(self.exprs(&g[3])?);
                    c.extend(self.exprs(&g[4])?);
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
                let mut sol: HashMap<VarId, TmId> = HashMap::new();
                for (i, p) in params.iter().enumerate() {
                    match qsol.get(&copy[i]) {
                        Some(&t) => {
                            sol.insert(*p, t);
                        }
                        None => return Err(format!("cannot infer parameter {} of {}", self.ck.st.vars[*p as usize].name, n)),
                    }
                }
                let r = if params.iter().all(|p| sol.get(p) == Some(&self.ck.st.var(*p))) {
                    body
                } else {
                    let mut memo = HashMap::new();
                    self.ck.st.subst_tm(body, &sol, &mut memo)
                };
                self.ck.fold.entry(r).or_insert((n.to_string(), args));
                Ok(r)
            }
            None => Err(format!("unknown name '{}'", n)),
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
        let names = self.ck.st.ctx_names.get(&c).cloned().unwrap_or_default();
        names.iter().position(|x| *x == name).map(|i| i as u32).ok_or(format!("no diagram entry '{}'", name))
    }

    /// Match a pasting-context type (variables only) against an actual type.
    fn match_lvl(&mut self, p: TyId, a: TyId, sig: &mut Vec<Option<TmId>>) -> R<()> {
        match (self.ck.st.tyd(p).clone(), self.ck.st.tyd(a).clone()) {
            (Ty::Star, Ty::Star) => Ok(()),
            (Ty::Arr(pa, ps, pt), Ty::Arr(aa, as_, at)) => {
                for (pp, x) in [(ps, as_), (pt, at)] {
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

    /// The type an argument should have for the levels already fixed: its
    /// own type with the top source/target replaced by the fixed ones, if
    /// everything below matches.
    fn want_ty(&mut self, p: TyId, a: TyId, sig: &[Option<TmId>]) -> Option<TyId> {
        match (self.ck.st.tyd(p).clone(), self.ck.st.tyd(a).clone()) {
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
        match (self.ck.st.tyd(p).clone(), self.ck.st.tyd(a).clone()) {
            (Ty::Star, Ty::Star) => Ok(()),
            (Ty::Arr(pa, ps, pt), Ty::Arr(aa, as_, at)) => {
                self.match_tm(ps, as_, metas, sol)?;
                self.match_tm(pt, at, metas, sol)?;
                self.match_ty(pa, aa, metas, sol)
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
                Some(&x) => Err(format!("cannot match: {} is both {} and {}", self.ck.st.vars[*v as usize].name, self.ck.pp(x), self.ck.pp(a))),
            },
            (Tm::Coh(h1, s1), Tm::Coh(h2, s2)) if h1 == h2 => {
                for (x, y) in s1.iter().zip(s2.iter()) {
                    self.match_tm(*x, *y, metas, sol)?;
                }
                Ok(())
            }
            (Tm::Des(k1, x), Tm::Des(k2, y)) if k1 == k2 => self.match_tm(*x, *y, metas, sol),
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
        let toks = lex(&src)?;
        let items = Parser::new(toks).items()?;
        let dir = path.parent().map(|p| p.to_path_buf()).unwrap_or_default();
        let fname = path.file_name().map(|s| s.to_string_lossy().to_string()).unwrap_or_default();
        let saved_insert = self.insert;
        self.insert = src.lines().any(|l| l.trim() == "-- kcheck: insert");
        for it in items {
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
                Item::Section { name, ctx, .. } => {
                    self.sections.push((name.clone(), ctx.clone()));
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
        }
        self.insert = saved_insert;
        if let Some((n, _)) = self.sections.last() {
            return Err(format!("section {} is not closed", n));
        }
        Ok(())
    }

    fn item(&mut self, it: &Item) {
        let t0 = Instant::now();
        let c0 = self.ck.cnt.clone();
        let (name, line, expect_fail) = match it {
            Item::Coh { name, line, expect_fail, .. } => (format!("{}coh {}", if *expect_fail { "fail " } else { "" }, name), *line, *expect_fail),
            Item::Let { name, line, .. } => (format!("let {}", name), *line, false),
            Item::Check { label, line, expect_fail, .. } => (
                format!("{} {}", if *expect_fail { "fail" } else { "check" }, label.clone().unwrap_or_default()),
                *line,
                *expect_fail,
            ),
            Item::Import(_) | Item::Section { .. } | Item::End { .. } => unreachable!(),
        };
        self.pending_check = None;
        self.defaulted = 0;
        let res = self.item_inner(it);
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
        if self.infer && res.is_ok() && !expect_fail {
            self.infer_item(it, &name, line);
        }
        let elapsed = t0.elapsed();
        let (ok, msg, term, ty) = match res {
            Ok((t, ty)) => (!expect_fail, if expect_fail { "accepted, but expected to fail".to_string() } else { String::new() }, t, ty),
            Err(e) => (expect_fail, e, None, None),
        };
        if std::env::var("KCHECK_TRACE").is_ok() {
            eprintln!("{} {} nodes={} tys={}", line, name, self.ck.st.tms.len(), self.ck.st.tys.len());
        }
        // the DAG size of a definition is O(size) to compute, so it is
        // reported for checks and heads only (a let shows 0)
        let with_dag = !matches!(it, Item::Let { .. });
        let r = stats::measure(&self.ck, &mut self.sizes, with_dag, &self.file, &name, line, ok, expect_fail, msg, term, ty, elapsed, &c0);
        self.results.push(r);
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
        let mut try_lv = |el: &mut Elab, lv: &[u32]| -> bool {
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
            Item::Coh { name, ctx, ty, .. } => {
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
                self.ck.st.ctx_names.entry(c).or_insert(names.clone());
                let h = self.ck.st.heads.intern(Head { ctx: c, ty: lty });
                self.ck.st.head_names.insert(h, name.clone());
                if let Err(e) = self.ck.check_head(h) {
                    if !e.starts_with("side condition fails") || self.ck.raw_print {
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
                    let mut a = e.ty;
                    while let Ty::Arr(b, s, t) = self.ck.st.tyd(a).clone() {
                        for x in [s, t] {
                            if let Tm::Lvl(i) = self.ck.st.tmd(x) {
                                used[*i as usize] = true;
                            }
                        }
                        a = b;
                    }
                }
                let explicit: Vec<u32> = (0..es.len() as u32).filter(|i| !used[*i as usize]).collect();
                self.ck.head_explicit.insert(h, explicit.clone());
                self.defs.insert(name.clone(), Def::Head { head: h, explicit });
                let lv: Vec<TmId> = (0..es.len() as u32).map(|i| self.ck.st.lvl(i)).collect();
                let ht = self.ck.st.tm(Tm::Coh(h, lv));
                Ok((Some(ht), Some(lty)))
            }
            Item::Let { name, ctx, ty, body, .. } => {
                let (vs, imp) = self.open_ctx(ctx)?;
                let res = (|| -> R<(TmId, TyId)> {
                    let t = self.expr(body)?;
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
                let (t, tt) = res?;
                self.defs.insert(name.clone(), Def::Let { params: vs, explicit: imp.iter().map(|x| !x).collect(), body: t });
                Ok((Some(t), Some(tt)))
            }
            Item::Check { ctx, ty, body, .. } => {
                let (vs, _) = self.open_ctx(ctx)?;
                let res = (|| -> R<(TmId, TyId)> {
                    let exp = self.ty(ty)?;
                    self.ck.check_ty(exp)?;
                    let t = self.expr(body)?;
                    let tt = self.ck.infer(t)?;
                    let (t, tt) = self.close_gap(t, tt, exp)?;
                    if exp != tt {
                        return Err(format!("the term has type {}, expected {}", self.ck.pp_ty(tt), self.ck.pp_ty(exp)));
                    }
                    Ok((t, tt))
                })();
                self.scopes.pop();
                let (t, tt) = res?;
                self.pending_check = Some((vs, tt, t));
                Ok((Some(t), Some(tt)))
            }
            Item::Import(_) | Item::Section { .. } | Item::End { .. } => Ok((None, None)),
        }
    }
}
