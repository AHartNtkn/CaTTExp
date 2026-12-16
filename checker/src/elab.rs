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
}

type R<T> = Result<T, String>;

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
                let m = marks_of(&b.marks);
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
    fn closed_ctx(&mut self, ctx: &[Binder]) -> R<(Vec<Entry>, Vec<String>, HashMap<VarId, TmId>)> {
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
                    let m = marks_of(&b.marks);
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
                    Some(Def::Let { params, body, .. }) if params.is_empty() => Ok(*body),
                    Some(Def::Head { head, .. }) if self.ck.st.ctxs.get(self.ck.st.heads.get(*head).ctx).len() == 0 => {
                        Err(format!("line {}: empty head", line))
                    }
                    Some(_) => Err(format!("line {}: '{}' needs arguments", line, n)),
                    None => Err(format!("line {}: unknown name '{}'", line, n)),
                }
            }
            Expr::Lim(ctx, args) => {
                let (es, names, _) = self.closed_ctx(ctx)?;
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
                if params.iter().all(|p| sol.get(p) == Some(&self.ck.st.var(*p))) {
                    return Ok(body);
                }
                let mut memo = HashMap::new();
                let r = self.ck.st.subst_tm(body, &sol, &mut memo);
                // printing only (K6): show r as the application the author wrote
                self.ck.show.fold.entry(r).or_insert((n.to_string(), args.clone()));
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
            self.item(&it);
        }
        self.insert = saved_insert;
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
            Item::Import(_) => unreachable!(),
        };
        self.pending_check = None;
        let res = self.item_inner(it);
        if let (Ok(_), Some(pc), false) = (&res, self.pending_check.take(), expect_fail) {
            self.checks.push((format!("{}:{}", self.file, line), pc.0, pc.1, pc.2));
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

    fn item_inner(&mut self, it: &Item) -> R<(Option<TmId>, Option<TyId>)> {
        match it {
            Item::Coh { name, ctx, ty, .. } => {
                let (es, names, map) = self.closed_ctx(ctx)?;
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
                self.ck.st.ctx_names.entry(c).or_insert(names);
                let h = self.ck.st.heads.intern(Head { ctx: c, ty: lty });
                self.ck.st.head_names.insert(h, name.clone());
                self.ck.show.head_src_ty.entry(h).or_insert(tyv);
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
                self.ck.show.head_explicit.entry(h).or_insert(explicit.clone());
                self.ck.check_head(h)?;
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
            Item::Import(_) => Ok((None, None)),
        }
    }
}
