//! Directed rewriting (`rw`), an UNTRUSTED producer beside T₁ (insert.rs)
//! and the hole filler (fill.rs). Everything it returns is an ordinary
//! kernel term, and the elaborator re-checks it with `infer` and the item's
//! type comparison (notes/trust-policy.md): a wrong rewrite is rejected by
//! the kernel, never accepted. Notes: `notes/directed-rewriting.md`.
//!
//! `rw(c₁, …, cₙ)` at a goal u → v applies each cell cᵢ : a → b (a lemma, a
//! cell variable, β, η, a cone, …) at an occurrence inside the current end
//! and closes what is left with the filler (one coherence head, β on
//! paths). For each cell, in order:
//!  1. source side, forward: a occurs in the current source u′, which
//!     becomes u′[b] (the step is a cell u′ → u′[b]);
//!  2. target side, forward: b occurs in the current target v′, which
//!     becomes v′[a] (the step v′[a] → v′ is used at the end of the chain);
//!  3. and 4. the same with the inverse inv_l(c), only when the mark
//!     judgment makes c invertible; otherwise the report says that the
//!     rewrite exists only backwards.
//! An occurrence is either a syntactic subterm (any dimension; the step is
//! one congruence head C[c] : C[a] → C[b], an operation-case coherence whose
//! side condition the kernel decides, which is where Gray direction is
//! checked), or, for 2-cells between maps, a subpath of the map's strict
//! normal form (a re-bracketing head, then c whiskered by the rest of the
//! path). A cell may be a `let` name without arguments: its parameters are
//! then pattern variables, solved by matching (first match wins).

use crate::check::Checker;
use crate::syntax::*;
use std::collections::HashMap;

type R<T> = Result<T, String>;

#[derive(Clone, Debug)]
pub struct Lemma {
    pub label: String,
    pub cell: TmId,
    /// pattern variables (the parameters of a `let` named without arguments)
    pub metas: Vec<VarId>,
    /// the explicit parameters of a `let` named without arguments: an
    /// instance prints as label(those parameters' values)
    pub shown: Vec<VarId>,
    /// `at(k; c)`: only the k-th candidate (1-based, in preference order)
    pub nth: Option<usize>,
    /// `rev(c)`: only backwards; otherwise forward only, or also backwards
    /// when the marks allow it if the checker's `rw_explicit` is off
    pub rev: bool,
}

#[derive(Clone, Debug)]
pub struct Step {
    pub cell: TmId,
    pub from: TmId,
    pub to: TmId,
    pub how: String,
    /// the instance of the cell used (before inversion)
    pub inst: TmId,
}

/// What a search at one side and direction found.
pub enum Try {
    Done(Step),
    /// an occurrence exists, but the cell is not invertible here
    NotInvertible(String),
    /// an occurrence exists, but no step could be built (e.g. the side
    /// condition refused the congruence head)
    Refused(String),
    Absent,
}

const SK: TmId = 0;

impl Checker {
    /// A node with its term children zeroed, and those children.
    pub(crate) fn tm_split(&self, t: TmId) -> (Tm, Vec<TmId>) {
        let z = |v: &Vec<TmId>| vec![SK; v.len()];
        match self.st.tmd(t).clone() {
            n @ (Tm::Var(_) | Tm::Lvl(_) | Tm::BVar(_, _) | Tm::Obj(_) | Tm::Cm(..)) => (n, vec![]),
            Tm::Coh(h, s) => (Tm::Coh(h, z(&s)), s),
            Tm::Des(k, x) => (Tm::Des(k, SK), vec![x]),
            Tm::Ev(x, k, a) => {
                let mut ch = vec![x];
                ch.extend(a.iter().copied());
                (Tm::Ev(SK, k, z(&a)), ch)
            }
            Tm::Pi(b, m, g) => (Tm::Pi(b, z(&m), g), m),
            Tm::Lam(b, w, c) => {
                let mut ch = vec![w];
                ch.extend(c.iter().copied());
                (Tm::Lam(b, SK, z(&c)), ch)
            }
            Tm::Beta(b, i, m, w, c, g) => {
                let mut ch = m.clone();
                ch.push(w);
                ch.extend(c.iter().copied());
                (Tm::Beta(b, i, z(&m), SK, z(&c), g), ch)
            }
            Tm::BetaC(b, i, m, w, g) => {
                let mut ch = m.clone();
                ch.extend([w, g]);
                (Tm::BetaC(b, i, z(&m), SK, SK), ch)
            }
            Tm::Eta(b, i, x) => (Tm::Eta(b, i, SK), vec![x]),
            Tm::Cone(b, i, s, tt, h, cs) => {
                let mut ch = s.clone();
                ch.extend(tt.iter().copied());
                ch.push(h);
                ch.extend(cs.iter().copied());
                (Tm::Cone(b, i, z(&s), z(&tt), SK, z(&cs)), ch)
            }
            Tm::LamCU(b, u, u2, m) => {
                let mut ch = vec![u, u2];
                ch.extend(m.iter().copied());
                (Tm::LamCU(b, SK, SK, z(&m)), ch)
            }
            Tm::BetaCU(b, u, u2, m, sg, g) => {
                let mut ch = vec![u, u2];
                ch.extend(m.iter().copied());
                ch.extend(sg.iter().copied());
                (Tm::BetaCU(b, SK, SK, z(&m), z(&sg), g), ch)
            }
            Tm::LamC(b, w, c) => {
                let mut ch = vec![w];
                ch.extend(c.iter().copied());
                (Tm::LamC(b, SK, z(&c)), ch)
            }
            Tm::BetaCL(b, i, w, c, g) => {
                let mut ch = vec![w];
                ch.extend(c.iter().copied());
                (Tm::BetaCL(b, i, SK, z(&c), g), ch)
            }
            Tm::MM(k, a) => (Tm::MM(k, z(&a)), a),
            Tm::Opq(o, a) => (Tm::Opq(o, z(&a)), a),
            Tm::Sg(k, b, a) => (Tm::Sg(k, b, z(&a)), a),
            Tm::Res(k, a) => (Tm::Res(k, z(&a)), a),
        }
    }

    /// First-order matching of a pattern (pattern variables `metas`) against
    /// a term. Sound only together with the final check in `pmatch_done`.
    pub fn pmatch(&mut self, p: TmId, a: TmId, metas: &[VarId], sol: &mut HashMap<VarId, TmId>) -> bool {
        if p == a && (metas.is_empty() || !self.st.mentions_var(p, metas)) {
            return true;
        }
        if let Tm::Var(v) = self.st.tmd(p).clone() {
            if metas.contains(&v) {
                return match sol.get(&v) {
                    Some(&x) => x == a,
                    None => {
                        sol.insert(v, a);
                        true
                    }
                };
            }
        }
        let (sp, cp) = self.tm_split(p);
        let (sa, ca) = self.tm_split(a);
        if sp != sa || cp.len() != ca.len() {
            return false;
        }
        cp.iter().zip(ca.iter()).all(|(x, y)| self.pmatch(*x, *y, metas, sol))
    }

    fn pmatch_ty(&mut self, p: TyId, a: TyId, metas: &[VarId], sol: &mut HashMap<VarId, TmId>) -> bool {
        match (self.st.tyv(p), self.st.tyv(a)) {
            (Ty::Star, Ty::Star) => true,
            (Ty::Arr(pb, ps, pt), Ty::Arr(ab, as_, at)) => {
                self.pmatch(ps, as_, metas, sol) && self.pmatch(pt, at, metas, sol) && self.pmatch_ty(pb, ab, metas, sol)
            }
            _ => false,
        }
    }

    /// The instance of a lemma at a solution, if every pattern variable is
    /// solved and the instance types.
    fn inst_lemma(&mut self, lem: &Lemma, sol: &HashMap<VarId, TmId>) -> Option<TmId> {
        if lem.metas.is_empty() {
            return Some(lem.cell);
        }
        // pattern variables the match did not reach: try their types (object
        // levels of matched atoms)
        let mut sol = sol.clone();
        for _ in 0..4 {
            let mut more = false;
            for &m in &lem.metas {
                if let Some(&a) = sol.get(&m) {
                    let pt = self.st.vars[m as usize].ty;
                    let at = match self.infer(a) {
                        Ok(t) => t,
                        Err(_) => return None,
                    };
                    let n0 = sol.len();
                    if !self.pmatch_ty(pt, at, &lem.metas, &mut sol) {
                        return None;
                    }
                    more |= sol.len() > n0;
                }
            }
            if !more {
                break;
            }
        }
        if lem.metas.iter().any(|m| !sol.contains_key(m)) {
            return None;
        }
        let mut memo = HashMap::new();
        let c = self.st.subst_tm(lem.cell, &sol, &mut memo);
        self.infer(c).ok()?;
        if !lem.shown.is_empty() {
            let args: Vec<TmId> = lem.shown.iter().map(|v| sol[v]).collect();
            self.fold.entry(c).or_insert((lem.label.clone(), args));
        }
        Some(c)
    }

    fn lemma_ends(&mut self, lem: &Lemma) -> R<(TyId, TmId, TmId)> {
        let t = self.infer(lem.cell)?;
        match self.st.tyv(t) {
            Ty::Arr(b, s, u) => Ok((b, s, u)),
            _ => Err(format!("{} is not a cell", lem.label)),
        }
    }

    /// Subterms of t (through coherence arguments, preorder, each node
    /// once) matching the pattern, with their solutions.
    fn find_subs(&mut self, t: TmId, p: TmId, dim: u32, metas: &[VarId], out: &mut Vec<(TmId, HashMap<VarId, TmId>)>, seen: &mut std::collections::HashSet<TmId>) {
        if !seen.insert(t) {
            return;
        }
        let mut sol = HashMap::new();
        if self.pmatch(p, t, metas, &mut sol) {
            if let Ok(tt) = self.infer(t) {
                if self.st.ty_dim(tt) == dim {
                    out.push((t, sol));
                }
            }
        }
        if let Tm::Coh(_, a) = self.st.tmd(t).clone() {
            for x in a {
                self.find_subs(x, p, dim, metas, out, seen);
            }
        }
    }

    /// The Λ nodes reachable through coherence arguments.
    fn lam_nodes(&self, t: TmId, out: &mut Vec<TmId>, seen: &mut std::collections::HashSet<TmId>) {
        if !seen.insert(t) {
            return;
        }
        match self.st.tmd(t) {
            Tm::Lam(..) => out.push(t),
            Tm::Sg(SgK::Lift(0), b, _) if matches!(self.st.breps.get(*b), Brep::Sig(true, _)) => out.push(t),
            Tm::Coh(_, a) => {
                for x in a.clone() {
                    self.lam_nodes(x, out, seen);
                }
            }
            _ => {}
        }
    }

    /// The models rec(B; σ) of initial models with a nonempty model σ, as
    /// subterms of t reached through coherence arguments.
    fn rec_nodes(&self, t: TmId, out: &mut Vec<TmId>, seen: &mut std::collections::HashSet<TmId>) {
        if !seen.insert(t) {
            return;
        }
        match self.st.tmd(t) {
            Tm::Pi(b, m, _) if !m.is_empty() && matches!(self.st.breps.get(*b), Brep::Mu(_)) => out.push(t),
            // a lift of a first structure (slice 5) at a structure other than υ
            Tm::Sg(SgK::Lift(0), b, m) if !m.is_empty() && matches!(self.st.breps.get(*b), Brep::Sig(false, _)) && !m[1..].iter().all(|x| matches!(self.st.tmd(*x), Tm::Sg(SgK::Up(_), _, _))) => out.push(t),
            Tm::Coh(_, a) => {
                for x in a.clone() {
                    self.rec_nodes(x, out, seen);
                }
            }
            _ => {}
        }
    }

    /// The step in entry k of the model m of a rec (m is the source model
    /// when `known_src`), with the cell variables at k moved along (S75(e″)):
    /// a cell variable l : x ⇒ k extends to l ; s (its component a
    /// coherence), one l : k ⇒ y to inv_r(s) ; l (its component from the
    /// inverse law inv_l(inv_ρ(s))); with the target known, the same for the
    /// inverse step, inverted. Returns the cell and the two models.
    fn rec_step(&mut self, b: BrepId, m: &[TmId], k: usize, st: &Step, known_src: bool) -> R<(TmId, Vec<TmId>, Vec<TmId>)> {
        let (_, delta, gt) = self.rs_delta(b)?;
        // the cell variables touching k, as (entry, k is its source)
        let mut touch = vec![];
        for j in 1..delta.len() {
            let opened = self.st.open_ty(delta[j], &gt);
            if let Ty::Arr(ba, ox, oy) = self.st.tyv(opened) {
                if ba != self.st.star {
                    let (xk, yk) = (gt.get(k) == Some(&ox), gt.get(k) == Some(&oy));
                    if xk && yk {
                        return Err("a cell variable of the model is a loop at that point, so it changes at both ends".into());
                    }
                    if xk || yk {
                        touch.push((j, xk));
                    }
                }
            }
        }
        if !known_src && !touch.is_empty() {
            let inv = self.des(DesKind::L, st.cell)?;
            self.infer(inv).map_err(|e| format!("cell variables depend on that point, and the step is not invertible: {}", e))?;
            let rs = Step { cell: inv, from: st.to, to: st.from, how: String::new(), inst: st.inst };
            let (c, a, b2) = self.rec_step(b, m, k, &rs, true)?;
            let d = self.des(DesKind::L, c)?;
            self.infer(d).map_err(|e| format!("the cell for the inverse step is not invertible: {}", e))?;
            return Ok((d, b2, a));
        }
        let mut sg = m.to_vec();
        let mut ta = m.to_vec();
        sg[k] = st.from;
        ta[k] = st.to;
        let mut extra = vec![];
        for (j, k_is_src) in touch {
            if k_is_src {
                let ir = self.des(DesKind::R, st.cell)?;
                self.infer(ir).map_err(|e| format!("a cell variable starts at that point, and the step is not invertible: {}", e))?;
                let rho = self.des(DesKind::Rho, st.cell)?;
                let e = self.des(DesKind::L, rho)?;
                self.infer(e)?;
                ta[j] = self.comp(ir, m[j])?;
                extra.push((j, e));
            } else {
                ta[j] = self.comp(m[j], st.cell)?;
            }
        }
        let c = self.rec_cone(b, &sg, &ta, k, st, &extra)?;
        Ok((c, sg, ta))
    }

    /// The cell rec(B; σ) → rec(B; τ) for a step `st` in the structure map k
    /// of the model σ (S75(e′)): the cone of the identity of the carrier,
    /// a strong model morphism σ → τ whose structure cells are coherences
    /// except at k, where the step is placed by rw; then the unit law. The
    /// cone rule asks every structure cell to be inv, so only invertible
    /// steps go through (the kernel decides).
    fn rec_cone(&mut self, b: BrepId, sg: &[TmId], ta: &[TmId], k: usize, st: &Step, extra: &[(usize, TmId)]) -> R<TmId> {
        let (first, delta, gt) = self.rs_delta(b)?;
        // a point moved under a cell variable changes that variable's type:
        // its entry would have to move too (not built yet, S75(e″))
        for (m, side) in [(sg, "source"), (ta, "target")] {
            let r = if first { self.sig_structure(b, m, side).map(|_| ()) } else { self.check_model(b, m).map(|_| ()) };
            if let Err(e) = r {
                return Err(format!(
                    "the {} model is not a model ({}): cell variables at that operation depend on it and would have to move too, which rw does not build",
                    side, e
                ));
            }
        }
        let a = sg[0];
        let h = self.id(a)?;
        let Tm::Var(xv) = self.st.tmd(gt[0]).clone() else { return Err("internal: carrier".into()) };
        let mut cells: Vec<TmId> = vec![];
        let mut src_x: Vec<Option<TmId>> = vec![None; delta.len()];
        for j in 1..delta.len() {
            let opened = self.st.open_ty(delta[j], &gt);
            let Ty::Arr(ba, ox, oy) = self.st.tyv(opened) else { return Err("unexpected entry of Δ".into()) };
            if ba != self.st.star {
                // a cell variable l : x ⇒ y between earlier operations: the
                // component (σ_l ▹ h) ; c_y ⇛ c_x ; τ_l (h ◃ τ_l when the
                // source mentions X), as in the cone rule
                let idx = |v: TmId| gt.iter().position(|g| *g == v);
                let (xi, yi) = match (idx(ox), idx(oy)) {
                    (Some(xi), Some(yi)) if xi >= 1 && yi >= 1 && xi < j && yi < j => (xi, yi),
                    _ => return Err("a cell variable of the model is not between earlier operations".into()),
                };
                let wr = self.whisk_r(sg[j], h)?;
                let l = self.comp(wr, cells[yi - 1])?;
                let tl = match src_x[xi] {
                    Some(sh) => self.whisk_l(sh, ta[j])?,
                    None => ta[j],
                };
                let r = self.comp(cells[xi - 1], tl)?;
                let base = self.infer(l)?;
                let want = self.st.arr(base, l, r);
                let mut lems = vec![];
                // σ_l ▹ id is σ_l up to a coherence over σ_l alone
                let tw = self.infer(wr)?;
                let gw = self.st.arr(tw, wr, sg[j]);
                if let Ok(cw) = self.fill(gw) {
                    lems.push(Lemma { label: "unit".into(), cell: cw, metas: vec![], shown: vec![], nth: None, rev: false });
                }
                if j == k {
                    lems.push(Lemma { label: "step".into(), cell: st.cell, metas: vec![], shown: vec![], nth: None, rev: false });
                }
                for &(je, e) in extra {
                    if je == j {
                        // unit ; step ⇛ the structure cell at the moved point
                        // (a coherence with the step as an atom), so that the
                        // inverse law finds the step next to inv_r(step)
                        if let Some(&ck) = cells.get(k - 1) {
                            if let Ok(ct) = self.infer(ck) {
                                if let Ty::Arr(_, cs, _) = self.st.tyv(ct) {
                                    let cst = self.infer(cs)?;
                                    let ub = self.st.arr(cst, cs, st.from);
                                    if let Ok(u0) = self.fill(ub) {
                                        let nf = self.comp(u0, st.cell)?;
                                        let nw = self.st.arr(ct, nf, ck);
                                        if let Ok(cn) = self.fill(nw) {
                                            lems.push(Lemma { label: "unit ; step".into(), cell: cn, metas: vec![], shown: vec![], nth: None, rev: false });
                                        }
                                    }
                                }
                            }
                        }
                        lems.push(Lemma { label: "inverse law".into(), cell: e, metas: vec![], shown: vec![], nth: None, rev: false });
                    }
                }
                let c = match self.fill(want) {
                    Ok(t) if j != k => t,
                    _ => self.rewrite(want, &lems).map_err(|e| format!("the structure cell at cell variable {} is not built: {}", j, e))?.0,
                };
                cells.push(c);
                continue;
            }
            let src = match self.st.tyv(opened) {
                Ty::Arr(_, s, _) => s,
                _ => return Err("unexpected entry of Δ".into()),
            };
            let l = self.comp(sg[j], h)?;
            let (base, r) = if self.st.mentions_var(src, &[xv]) {
                let mut ma = HashMap::new();
                ma.insert(xv, a);
                let sa = self.st.subst_tm(src, &ma, &mut HashMap::new());
                let sh = self.src_action(src, xv, a, a, h)?;
                src_x[j] = Some(sh);
                (self.map_ty(sa, a), self.comp(sh, ta[j])?)
            } else {
                (self.map_ty(src, a), ta[j])
            };
            let want = self.st.arr(base, l, r);
            let c = if j == k {
                let lem = Lemma { label: "step".into(), cell: st.cell, metas: vec![], shown: vec![], nth: None, rev: false };
                self.rewrite(want, &[lem]).map_err(|e| format!("the structure cell is not built: {}", e))?.0
            } else {
                self.fill(want).map_err(|e| format!("structure cell {} is not a coherence: {}", j, e))?
            };
            cells.push(c);
        }
        let (cone, p) = if first {
            (self.mf_cone(b, sg, ta, h, &cells, false)?, self.st.tm(Tm::Sg(SgK::Lift(0), b, sg.to_vec())))
        } else {
            (self.st.tm(Tm::Cone(b, false, sg.to_vec(), ta.to_vec(), h, cells)), self.st.tm(Tm::Pi(b, sg.to_vec(), 0)))
        };
        let ct = self.infer(cone)?;
        let Ty::Arr(cb, cl, _) = self.st.tyv(ct) else { return Err("cone is not a cell".into()) };
        let uw = self.st.arr(cb, p, cl);
        let unit = self.fill(uw)?;
        self.comp(unit, cone)
    }

    /// Δ's entry types and generic variables, for Mu and for first structures
    fn rs_delta(&mut self, b: BrepId) -> R<(bool, Vec<TyId>, Vec<TmId>)> {
        if let Brep::Mu(d) = self.st.breps.get(b).clone() {
            let gt = self.gens_tm(b)?;
            return Ok((false, d.iter().map(|e| e.ty).collect(), gt));
        }
        let (_, es) = self.sig_entries(b)?;
        let gens = self.mf_gens(b)?;
        let gt = gens.iter().map(|&v| self.st.var(v)).collect();
        Ok((true, es.iter().map(|e| e.ty).collect(), gt))
    }

    /// Replace every occurrence of `sub` in t (through coherence arguments).
    fn replace_all(&mut self, t: TmId, sub: TmId, by: TmId, memo: &mut HashMap<TmId, TmId>) -> TmId {
        if t == sub {
            return by;
        }
        if let Some(&r) = memo.get(&t) {
            return r;
        }
        let r = match self.st.tmd(t).clone() {
            Tm::Coh(h, a) => {
                let a2: Vec<TmId> = a.iter().map(|x| self.replace_all(*x, sub, by, memo)).collect();
                self.st.tm(Tm::Coh(h, a2))
            }
            _ => t,
        };
        memo.insert(t, r);
        r
    }

    /// Replace the k-th occurrence (tree order) of `sub` in t.
    fn replace_kth(&mut self, t: TmId, sub: TmId, by: TmId, k: &mut i64) -> TmId {
        if t == sub {
            *k -= 1;
            if *k == -1 {
                return by;
            }
            return t;
        }
        match self.st.tmd(t).clone() {
            Tm::Coh(h, a) => {
                let a2: Vec<TmId> = a.iter().map(|x| self.replace_kth(*x, sub, by, k)).collect();
                self.st.tm(Tm::Coh(h, a2))
            }
            _ => t,
        }
    }

    fn count_occ(&self, t: TmId, sub: TmId) -> usize {
        if t == sub {
            return 1;
        }
        match self.st.tmd(t) {
            Tm::Coh(_, a) => a.iter().map(|x| self.count_occ(*x, sub)).sum(),
            _ => 0,
        }
    }

    /// The congruence step at one occurrence (or all of them): C[a] → C[b]
    /// from c : a → b, where cur = C[a] (source side) or C[b] (target side).
    fn cong_step(&mut self, b: TyId, cur: TmId, sub: TmId, from: TmId, to: TmId, c: TmId) -> R<Vec<(TmId, TmId, TmId, String)>> {
        // cur's occurrences of `sub` are rewritten; c : from → to with
        // sub = from (source side) or sub = to (target side)
        let sty = self.infer(sub)?;
        let x = self.st.fresh_var("ξ", sty, Marks::default());
        let y = self.st.fresh_var("υ", sty, Marks::default());
        let (xt, yt) = (self.st.var(x), self.st.var(y));
        let n = self.count_occ(cur, sub);
        let mut errs = vec![];
        let mut out = vec![];
        // all occurrences at once, then each one alone (every one that works
        // is a candidate, so at(k; c) can pick it)
        let mut tries: Vec<Option<i64>> = vec![None];
        if n > 1 {
            tries.extend((0..n as i64).map(Some));
        }
        for which in tries {
            let (ux, uy) = match which {
                None => {
                    let mut m1 = HashMap::new();
                    let mut m2 = HashMap::new();
                    (self.replace_all(cur, sub, xt, &mut m1), self.replace_all(cur, sub, yt, &mut m2))
                }
                Some(k) => {
                    let (mut k1, mut k2) = (k, k);
                    (self.replace_kth(cur, sub, xt, &mut k1), self.replace_kth(cur, sub, yt, &mut k2))
                }
            };
            match self.cong_head(b, ux, uy, xt, yt, from, to, c) {
                Ok(h) => {
                    let ht = self.infer(h)?;
                    if let Ty::Arr(_, s, t) = self.st.tyv(ht) {
                        let what = match which {
                            None if n > 1 => format!("all {} occurrences", n),
                            None => "its occurrence".to_string(),
                            Some(k) => format!("occurrence {} of {}", k + 1, n),
                        };
                        out.push((h, s, t, format!("congruence head at {}", what)));
                    }
                }
                Err(e) => errs.push(e),
            }
        }
        if !out.is_empty() {
            return Ok(out);
        }
        // one head per layer, from the occurrence up (Theorem B's whiskering
        // recursion): needed when no single head covers the context, e.g. a
        // factor beside a cell across an object (directed interchange)
        let fwd = sub == from;
        let rep = if fwd { to } else { from };
        match self.cong_nested(cur, sub, rep, c, fwd, 0) {
            Ok((cell, _, layers)) => {
                let ct = self.infer(cell)?;
                if let Ty::Arr(_, s, t) = self.st.tyv(ct) {
                    return Ok(vec![(cell, s, t, format!("{} nested congruence heads (one per layer) at the first occurrence", layers))]);
                }
                Err("a nested congruence is not a cell".into())
            }
            Err(e) => {
                errs.push(format!("layer by layer: {}", e));
                Err(errs.join("; "))
            }
        }
    }

    /// The congruence at the first occurrence of `sub` in t, one coherence
    /// head per layer: (cell, t with sub replaced by rep, layers). The cell
    /// goes t → t′ when `fwd`, t′ → t otherwise.
    fn cong_nested(&mut self, t: TmId, sub: TmId, rep: TmId, c: TmId, fwd: bool, depth: u32) -> R<(TmId, TmId, u32)> {
        if t == sub {
            return Ok((c, rep, 0));
        }
        if depth > 64 {
            return Err("too deep".into());
        }
        let Tm::Coh(h, args) = self.st.tmd(t).clone() else {
            return Err(format!("{} does not contain the occurrence", self.pp(t)));
        };
        let tty = self.infer(t)?;
        let d = self.st.ty_dim(tty);
        for j in 0..args.len() {
            if self.count_occ(args[j], sub) == 0 {
                continue;
            }
            let aty = self.infer(args[j])?;
            if self.st.ty_dim(aty) != d {
                continue;
            }
            let (ic, a2, l) = self.cong_nested(args[j], sub, rep, c, fwd, depth + 1)?;
            let x = self.st.fresh_var("ξ", aty, Marks::default());
            let y = self.st.fresh_var("υ", aty, Marks::default());
            let (xt, yt) = (self.st.var(x), self.st.var(y));
            let mut ax = args.clone();
            ax[j] = xt;
            let mut ay = args.clone();
            ay[j] = yt;
            let ux = self.st.tm(Tm::Coh(h, ax));
            let uy = self.st.tm(Tm::Coh(h, ay));
            let (pa, pb) = if fwd { (args[j], a2) } else { (a2, args[j]) };
            let mut a2s = args.clone();
            a2s[j] = a2;
            let t2 = self.st.tm(Tm::Coh(h, a2s));
            let cell = match self.cong_head(tty, ux, uy, xt, yt, pa, pb, ic) {
                Ok(cell) => cell,
                Err(e1) => {
                    let coarse: std::collections::HashSet<TmId> = args.iter().copied().enumerate().filter(|(i, _)| *i != j).map(|(_, a)| a).collect();
                    self.cong_head_in(tty, ux, uy, xt, yt, pa, pb, ic, Some(coarse)).map_err(|e2| format!("at {}: {}; with its factors kept whole: {}", self.pp(t), e1, e2))?
                }
            };
            return Ok((cell, t2, l + 1));
        }
        Err(format!("no argument of {} of its dimension contains the occurrence", self.pp(t)))
    }

    /// One rewrite at one side and direction. `target_side`: cur is the
    /// current target end, and the step goes into it.
    pub fn rw_try(&mut self, b: TyId, cur: TmId, lem: &Lemma, target_side: bool, inverse: bool) -> R<Try> {
        let (mut found, note) = self.rw_cands(b, cur, lem, target_side, inverse, 1)?;
        Ok(match found.pop() {
            Some(s) => Try::Done(s),
            None => note.unwrap_or(Try::Absent),
        })
    }

    /// All steps (up to `limit`) of one lemma at one side and direction, in
    /// order: syntactic occurrences first, then subpaths left to right; and
    /// a note on why an occurrence gave no step.
    pub fn rw_cands(&mut self, b: TyId, cur: TmId, lem: &Lemma, target_side: bool, inverse: bool, limit: usize) -> R<(Vec<Step>, Option<Try>)> {
        let mut found: Vec<Step> = vec![];
        let (lb, ls, lt) = self.lemma_ends(lem)?;
        let dim = self.st.ty_dim(b);
        // a cell one dimension up can still occur in an arrow leg of a
        // limit's cone (a 2-cell inside a map); then only that search runs
        let only_lim = self.st.ty_dim(lb) == dim + 1 && dim == 1 && {
            let mut lams = vec![];
            self.lam_nodes(cur, &mut lams, &mut Default::default());
            lams.retain(|&l| match self.st.tmd(l).clone() {
                Tm::Sg(SgK::Lift(0), b, _) => self.cone_legs(b).is_some() || self.is_arrow_cone(b),
                _ => true,
            });
            let mut recs = vec![];
            self.rec_nodes(cur, &mut recs, &mut Default::default());
            lams.iter().any(|l| matches!(self.st.tmd(*l), Tm::Lam(bb, _, _) if matches!(self.st.breps.get(*bb), Brep::Lim(..))) || matches!(self.st.tmd(*l), Tm::Sg(..))) || !recs.is_empty()
        };
        if self.st.ty_dim(lb) != dim && !only_lim {
            return Err(format!(
                "{} is a cell between {}-cells; the goal is between {}-cells",
                lem.label,
                self.st.ty_dim(lb),
                dim
            ));
        }
        // the pattern found in cur, and what replaces it
        let (pat, _) = if target_side ^ inverse { (lt, ls) } else { (ls, lt) };
        if let Tm::Var(x) = self.st.tmd(pat) {
            if lem.metas.contains(x) && !only_lim {
                // a bare parameter matches every subterm: it is matched only
                // against the whole current side, with its type matched
                // (that solves the other parameters it depends on)
                let dir = if inverse { "backward (inverse)" } else { "forward" };
                let side = if target_side { "target side" } else { "source side" };
                let mut sol = HashMap::new();
                let (Ok(tp), Ok(tc)) = (self.infer(pat), self.infer(cur)) else { return Ok((found, None)) };
                if !self.pmatch(pat, cur, &lem.metas, &mut sol) || !self.pmatch_ty(tp, tc, &lem.metas, &mut sol) {
                    return Ok((found, None));
                }
                let Some(c) = self.inst_lemma(lem, &sol) else {
                    let open: Vec<String> = lem.metas.iter().filter(|v| !sol.contains_key(v)).map(|v| { let t = self.st.var(*v); self.pp(t) }).collect();
                    return Ok((found, Some(Try::Refused(format!(
                        "{} matches the whole {} at its bare parameter, but that does not determine {}: give the arguments",
                        lem.label, side, open.join(", ")
                    )))));
                };
                let ct = self.infer(c)?;
                let Ty::Arr(_, cs, ctg) = self.st.tyv(ct) else { return Ok((found, None)) };
                let (c2, from, to) = if inverse {
                    let d = self.des(DesKind::L, c)?;
                    if let Err(e) = self.infer(d) {
                        return Ok((found, Some(Try::NotInvertible(format!("{} matches the whole {}, but {} is not invertible here: {}", lem.label, side, self.pp(c), e)))));
                    }
                    (d, ctg, cs)
                } else {
                    (c, cs, ctg)
                };
                let here = if target_side { to } else { from };
                if here != cur {
                    return Ok((found, None));
                }
                found.push(Step { cell: c2, from, to, how: format!("{}, {}, the whole term (a bare parameter, matched only here)", side, dir), inst: c });
                return Ok((found, None));
            }
        }
        let dir = if inverse { "backward (inverse)" } else { "forward" };
        let side = if target_side { "target side" } else { "source side" };
        let mut note: Option<Try> = None;
        // (a) syntactic occurrences
        let mut subs = vec![];
        let mut seen = Default::default();
        if !only_lim {
            self.find_subs(cur, pat, dim, &lem.metas, &mut subs, &mut seen);
        }
        for (sub, sol) in subs {
            let Some(c) = self.inst_lemma(lem, &sol) else { continue };
            let ct = self.infer(c)?;
            let Ty::Arr(_, cs, ctg) = self.st.tyv(ct) else { continue };
            let (c2, from, to) = if inverse {
                let d = self.des(DesKind::L, c)?;
                if let Err(e) = self.infer(d) {
                    note.get_or_insert(Try::NotInvertible(format!("{} occurs at the {}, but {} is not invertible here: {}", self.pp(sub), side, self.pp(c), e)));
                    continue;
                }
                (d, ctg, cs)
            } else {
                (c, cs, ctg)
            };
            if sub == cur {
                let (f, t) = if target_side { (from, to) } else { (from, to) };
                { found.push(Step { cell: c2, from: f, to: t, how: format!("{}, {}, the whole term", side, dir), inst: c }); if found.len() >= limit { return Ok((found, note)); } continue; }
            }
            // source side: sub = from, step C[from] → C[to];
            // target side: sub = to, step C[from] → C[to] = cur
            match self.cong_step(b, cur, sub, from, to, c2) {
                Ok(v) => {
                    for (h, s, t, w) in v {
                        if found.iter().any(|f| f.cell == h || (f.from, f.to) == (s, t)) {
                            continue;
                        }
                        found.push(Step { cell: h, from: s, to: t, how: format!("{}, {}, {} {}", side, dir, w, self.pp(sub)), inst: c });
                        if found.len() >= limit {
                            return Ok((found, note));
                        }
                    }
                    continue;
                }
                Err(e) => {
                    note.get_or_insert(Try::Refused(format!("{} occurs at the {} ({}), but its congruence head is refused: {}", self.pp(sub), side, dir, e)));
                }
            }
        }
        // (c) under a binder (S75(e)): inside the body of an initial model's
        // Λ, by the rewrite of the opened body and Λ on cells (LamC); then
        // the congruence that puts LamC where the Λ was
        if dim == 1 && found.len() < limit {
            let mut lams = vec![];
            self.lam_nodes(cur, &mut lams, &mut Default::default());
            // lifts into cones, with or without arrows
            lams.retain(|&l| match self.st.tmd(l).clone() {
                Tm::Sg(SgK::Lift(0), b, _) => self.cone_legs(b).is_some() || self.is_arrow_cone(b),
                _ => true,
            });
            for lam in lams {
                if let Tm::Sg(SgK::Lift(0), bb, sg) = self.st.tmd(lam).clone() {
                    let (w, body) = (sg[0], sg[1..].to_vec());
                    if self.is_arrow_cone(bb) {
                        // a cone with arrows (item 4, slice 2): as over a
                        // limit, the arrow components at the changed leg move
                        let mut ends = vec![];
                        let mut th = vec![];
                        let mut bad = false;
                        for j in 0..body.len() {
                            if self.cone_legs_at(bb, j + 1).is_some() {
                                ends.push(None);
                                th.push(SK);
                            } else if let Ok((ix, iy, t)) = self.ac_arrow_ends(bb, j + 1) {
                                ends.push(Some((ix - 1, iy - 1)));
                                th.push(t);
                            } else {
                                bad = true;
                            }
                        }
                        if bad {
                            continue;
                        }
                        for k in 0..body.len() {
                            let Ok(lt) = self.infer(body[k]) else { continue };
                            let Ok((inner, _)) = self.rw_cands(lt, body[k], lem, target_side, inverse, limit) else { continue };
                            for st in inner {
                                let (lc, l1, l2) = match self.lim_lamc_core(bb, w, &th, &body, k, &st, !target_side, &ends) {
                                    Ok(x) => x,
                                    Err(e) => {
                                        note.get_or_insert(Try::Refused(format!("{} occurs in leg {} of {}, but {}", lem.label, k + 1, self.pp(lam), e)));
                                        continue;
                                    }
                                };
                                if (target_side && l2 != lam) || (!target_side && l1 != lam) {
                                    continue;
                                }
                                let note2 = match (self.st.tmd(l1).clone(), self.st.tmd(l2).clone()) {
                                    (Tm::Sg(SgK::Lift(0), _, a), Tm::Sg(SgK::Lift(0), _, b2)) => self.moved_note(&a[1..], &b2[1..], k, lc, "legs"),
                                    _ => String::new(),
                                };
                                let how = format!("{}, {}, in leg {} of the cone {} by Λ on cells{} ({})", side, dir, k + 1, self.pp(lam), note2, st.how);
                                if lam == cur {
                                    if !found.iter().any(|f| (f.from, f.to) == (l1, l2)) {
                                        found.push(Step { cell: lc, from: l1, to: l2, how, inst: st.inst });
                                    }
                                } else if let Ok(v) = self.cong_step(b, cur, lam, l1, l2, lc) {
                                    for (h, s2, t2, w2) in v {
                                        if found.iter().any(|f| (f.from, f.to) == (s2, t2)) {
                                            continue;
                                        }
                                        found.push(Step { cell: h, from: s2, to: t2, how: format!("{}; {}", how, w2), inst: st.inst.clone() });
                                    }
                                }
                                if found.len() >= limit {
                                    return Ok((found, note));
                                }
                            }
                        }
                        continue;
                    }
                    // a cone (item 4): an occurrence in one leg, by Λ on cells
                    // with identities on the other legs
                    for k in 0..body.len() {
                        let Ok(lt) = self.infer(body[k]) else { continue };
                        let Ok((inner, _)) = self.rw_cands(lt, body[k], lem, target_side, inverse, limit) else { continue };
                        for st in inner {
                            let mut c1 = body.clone();
                            let mut c2 = body.clone();
                            c1[k] = st.from;
                            c2[k] = st.to;
                            let mut m = vec![];
                            let mut ok = true;
                            for j in 0..body.len() {
                                if j == k {
                                    m.push(st.cell);
                                } else {
                                    match self.id(body[j]) {
                                        Ok(x) => m.push(x),
                                        Err(_) => ok = false,
                                    }
                                }
                            }
                            if !ok {
                                continue;
                            }
                            let lc = match self.cone_lamc(bb, w, &c1, &c2, &m) {
                                Ok(x) => x,
                                Err(e) => {
                                    note.get_or_insert(Try::Refused(format!("{} occurs in leg {} of {}, but {}", lem.label, k + 1, self.pp(lam), e)));
                                    continue;
                                }
                            };
                            let Ok(lct) = self.infer(lc) else { continue };
                            let Ty::Arr(_, l1, l2) = self.st.tyv(lct) else { continue };
                            if (target_side && l2 != lam) || (!target_side && l1 != lam) {
                                continue;
                            }
                            let how = format!("{}, {}, in leg {} of the cone {} by Λ on cells ({})", side, dir, k + 1, self.pp(lam), st.how);
                            if lam == cur {
                                if !found.iter().any(|f| (f.from, f.to) == (l1, l2)) {
                                    found.push(Step { cell: lc, from: l1, to: l2, how, inst: st.inst });
                                }
                            } else if let Ok(v) = self.cong_step(b, cur, lam, l1, l2, lc) {
                                for (h, s2, t2, w2) in v {
                                    if found.iter().any(|f| (f.from, f.to) == (s2, t2)) {
                                        continue;
                                    }
                                    found.push(Step { cell: h, from: s2, to: t2, how: format!("{}; {}", how, w2), inst: st.inst.clone() });
                                }
                            }
                            if found.len() >= limit {
                                return Ok((found, note));
                            }
                        }
                    }
                    continue;
                }
                let Tm::Lam(bb, w, body) = self.st.tmd(lam).clone() else { continue };
                if let Brep::Lim(ctx, th) = self.st.breps.get(bb).clone() {
                    // Λ over a limit (S75(e′)): an occurrence in one leg
                    let es = self.st.ctxs.get(ctx).clone();
                    if body.len() != es.len() {
                        continue;
                    }
                    for k in 0..body.len() {
                        let Ok(lt) = self.infer(body[k]) else { continue };
                        // legs of another dimension than the cell are skipped
                        let Ok((inner, _)) = self.rw_cands(lt, body[k], lem, target_side, inverse, limit) else { continue };
                        for st in inner {
                            let (lc, l1, l2) = match self.lim_lamc(bb, w, &es, &th, &body, k, &st, !target_side) {
                                Ok(x) => x,
                                Err(e) => {
                                    note.get_or_insert(Try::Refused(format!("{} occurs in leg {} of {}, but {}", lem.label, k + 1, self.pp(lam), e)));
                                    continue;
                                }
                            };
                            if (target_side && l2 != lam) || (!target_side && l1 != lam) {
                                continue;
                            }
                            let note2 = match (self.st.tmd(l1).clone(), self.st.tmd(l2).clone()) {
                                (Tm::Lam(_, _, a), Tm::Lam(_, _, b2)) => self.moved_note(&a, &b2, k, lc, "legs"),
                                _ => String::new(),
                            };
                            let how = format!("{}, {}, in leg {} of the cone of {} by Λ on cells{} ({})", side, dir, k + 1, self.pp(lam), note2, st.how);
                            if lam == cur {
                                if !found.iter().any(|f| (f.from, f.to) == (l1, l2)) {
                                    found.push(Step { cell: lc, from: l1, to: l2, how, inst: st.inst });
                                }
                            } else if let Ok(v) = self.cong_step(b, cur, lam, l1, l2, lc) {
                                for (h, s2, t2, w2) in v {
                                    if found.iter().any(|f| (f.from, f.to) == (s2, t2)) {
                                        continue;
                                    }
                                    found.push(Step { cell: h, from: s2, to: t2, how: format!("{}; {}", how, w2), inst: st.inst });
                                }
                            }
                            if found.len() >= limit {
                                return Ok((found, note));
                            }
                        }
                    }
                    continue;
                }
                if only_lim || body.len() != 1 || !matches!(self.st.breps.get(bb), Brep::Mu(_)) {
                    continue;
                }
                let Ok(gens) = self.gens_tm(bb) else { continue };
                let gv = self.brep_gens[&bb].clone();
                let o = self.st.open_tm(body[0], &gens);
                let Ok(ot) = self.infer(o) else { continue };
                let (inner, _) = self.rw_cands(ot, o, lem, target_side, inverse, limit)?;
                for st in inner {
                    let g = self.st.close_tm(st.cell, &gv);
                    let lc = self.st.tm(Tm::LamC(bb, w, vec![g]));
                    let Ok(lt) = self.infer(lc) else { continue };
                    let Ty::Arr(_, l1, l2) = self.st.tyv(lt) else { continue };
                    if (target_side && l2 != lam) || (!target_side && l1 != lam) {
                        continue;
                    }
                    let how = format!("{}, {}, under the binder of {} by Λ on cells ({})", side, dir, self.pp(lam), st.how);
                    if lam == cur {
                        if !found.iter().any(|f| (f.from, f.to) == (l1, l2)) {
                            found.push(Step { cell: lc, from: l1, to: l2, how, inst: st.inst });
                        }
                    } else if let Ok(v) = self.cong_step(b, cur, lam, l1, l2, lc) {
                        for (h, s2, t2, w2) in v {
                            if found.iter().any(|f| (f.from, f.to) == (s2, t2)) {
                                continue;
                            }
                            found.push(Step { cell: h, from: s2, to: t2, how: format!("{}; {}", how, w2), inst: st.inst });
                        }
                    }
                    if found.len() >= limit {
                        return Ok((found, note));
                    }
                }
            }
        }
        // (b) subpaths: of a map's strict normal form (2-cells between maps),
        // or of the vertical composite at the top (higher cells)
        if dim >= 1 && !only_lim {
            if let (Ok(pc), Ok(pp)) = (self.vpath(cur, dim), self.vpath(pat, dim)) {
                // an identity pattern (empty path) is inserted where the
                // path passes through its object (for higher cells: the
                // boundary between two vertical factors)
                let unit_obj = if pp.is_empty() {
                    match self.infer(pat).map(|t| self.st.tyv(t)) {
                        Ok(Ty::Arr(_, x, _)) => Some(x),
                        _ => None,
                    }
                } else {
                    None
                };
                if (!pp.is_empty() || unit_obj.is_some()) && pp.len() <= pc.len() {
                    for i in 0..=(pc.len() - pp.len()) {
                        let mut sol = HashMap::new();
                        let mut ok = true;
                        if let Some(xo) = unit_obj {
                            let at = if i < pc.len() {
                                match self.infer(pc[i]).map(|t| self.st.tyv(t)) {
                                    Ok(Ty::Arr(_, s0, _)) => s0,
                                    _ => continue,
                                }
                            } else if let Some(&l) = pc.last() {
                                match self.infer(l).map(|t| self.st.tyv(t)) {
                                    Ok(Ty::Arr(_, _, t0)) => t0,
                                    _ => continue,
                                }
                            } else {
                                match self.infer(cur).map(|t| self.st.tyv(t)) {
                                    Ok(Ty::Arr(_, s0, _)) => s0,
                                    _ => continue,
                                }
                            };
                            if !self.pmatch(xo, at, &lem.metas, &mut sol) {
                                continue;
                            }
                        }
                        for j in 0..pp.len() {
                            if !self.pmatch(pp[j], pc[i + j], &lem.metas, &mut sol) {
                                ok = false;
                                break;
                            }
                            let (tp, ta) = match (self.infer(pp[j]), self.infer(pc[i + j])) {
                                (Ok(x), Ok(y)) => (x, y),
                                _ => {
                                    ok = false;
                                    break;
                                }
                            };
                            if !self.pmatch_ty(tp, ta, &lem.metas, &mut sol) {
                                ok = false;
                                break;
                            }
                        }
                        if !ok {
                            continue;
                        }
                        let Some(c) = self.inst_lemma(lem, &sol) else { continue };
                        let c2 = if inverse {
                            let d = self.des(DesKind::L, c)?;
                            if let Err(e) = self.infer(d) {
                                note.get_or_insert(Try::NotInvertible(format!(
                                    "the subpath {} of {} matches at the {}, but {} is not invertible here: {}",
                                    i + 1,
                                    self.pp(cur),
                                    side,
                                    self.pp(c),
                                    e
                                )));
                                continue;
                            }
                            d
                        } else {
                            c
                        };
                        let pre = pc[..i].to_vec();
                        let suf = pc[i + pp.len()..].to_vec();
                        let w = if dim == 1 {
                            self.whisk_path(&pre, c2, &suf)?
                        } else if pre.is_empty() && suf.is_empty() {
                            c2
                        } else {
                            // whiskering in the hom: the congruence of c over
                            // the vertical composite pre ; x ; suf, with the
                            // factors and their boundaries kept whole
                            let ct = self.infer(c2)?;
                            let Ty::Arr(xty, cf, ctt) = self.st.tyv(ct) else { continue };
                            let x = self.st.fresh_var("ξ", xty, Marks::default());
                            let y = self.st.fresh_var("υ", xty, Marks::default());
                            let (xt, yt) = (self.st.var(x), self.st.var(y));
                            let mut px = pre.clone();
                            px.push(xt);
                            px.extend(suf.iter().copied());
                            let mut py = pre.clone();
                            py.push(yt);
                            py.extend(suf.iter().copied());
                            let ux = self.path_term(&px)?;
                            let uy = self.path_term(&py)?;
                            let mut coarse: std::collections::HashSet<TmId> = Default::default();
                            for &f in pre.iter().chain(suf.iter()).chain([cf, ctt].iter()) {
                                coarse.insert(f);
                                if let Ok(ft) = self.infer(f) {
                                    if let Ty::Arr(_, a, b2) = self.st.tyv(ft) {
                                        coarse.insert(a);
                                        coarse.insert(b2);
                                    }
                                }
                            }
                            let uty = self.infer(cur)?;
                            match self.cong_head_in(uty, ux, uy, xt, yt, cf, ctt, c2, Some(coarse)) {
                                Ok(h) => h,
                                Err(e) => {
                                    note.get_or_insert(Try::Refused(format!("whiskering {} in the composite is refused: {}", self.pp(c2), e)));
                                    continue;
                                }
                            }
                        };
                        let wt = self.infer(w)?;
                        let Ty::Arr(_, w1, w2) = self.st.tyv(wt) else { continue };
                        let pos = if pp.is_empty() {
                            format!("inserted at position {} of {}", i, pc.len())
                        } else {
                            format!("at {} {}–{} of {}", if dim == 1 { "atoms" } else { "factors" }, i + 1, i + pp.len(), pc.len())
                        };
                        let how = format!(
                            "{}, {}, {} ({}{})",
                            side,
                            dir,
                            pos,
                            if dim == 1 { "whiskered" } else { "composed" },
                            if pre.is_empty() && suf.is_empty() { "" } else { " with the rest of the path" }
                        );
                        if !target_side {
                            let cell = if w1 == cur {
                                w
                            } else {
                                match self.insert_head(b, cur, w1) {
                                    Ok(g) => self.comp(g, w)?,
                                    Err(e) => {
                                        note.get_or_insert(Try::Refused(format!("re-bracketing to {} failed: {}", self.pp(w1), e)));
                                        continue;
                                    }
                                }
                            };
                            { if found.iter().any(|f| f.cell == cell || (f.from, f.to) == (cur, w2)) { continue; } found.push(Step { cell, from: cur, to: w2, how, inst: c }); if found.len() >= limit { return Ok((found, note)); } continue; }
                        } else {
                            let cell = if w2 == cur {
                                w
                            } else {
                                match self.insert_head(b, w2, cur) {
                                    Ok(g) => self.comp(w, g)?,
                                    Err(e) => {
                                        note.get_or_insert(Try::Refused(format!("re-bracketing from {} failed: {}", self.pp(w2), e)));
                                        continue;
                                    }
                                }
                            };
                            { if found.iter().any(|f| f.cell == cell || (f.from, f.to) == (w1, cur)) { continue; } found.push(Step { cell, from: w1, to: cur, how, inst: c }); if found.len() >= limit { return Ok((found, note)); } continue; }
                        }
                    }
                }
            }
        }
        // (c′) inside the model of a rec (S75(e′)), through the cone rule
        if dim == 1 && found.len() < limit {
            let mut recs = vec![];
            self.rec_nodes(cur, &mut recs, &mut Default::default());
            for rn in recs {
                let (bb, m, first) = match self.st.tmd(rn).clone() {
                    Tm::Pi(bb, m, _) => (bb, m, false),
                    Tm::Sg(SgK::Lift(0), bb, m) => (bb, m, true),
                    _ => continue,
                };
                for k in 1..m.len() {
                    let Ok(mt) = self.infer(m[k]) else { continue };
                    let Ok((inner, _)) = self.rw_cands(mt, m[k], lem, target_side, inverse, limit) else { continue };
                    for st in inner {
                        let r = self.rec_step(bb, &m, k, &st, !target_side);
                        let (cell, sg, ta) = match r {
                            Ok(c) => c,
                            Err(e) => {
                                note.get_or_insert(Try::Refused(format!("{} occurs in the model of {}, but {}", lem.label, self.pp(rn), e)));
                                continue;
                            }
                        };
                        let (l1, l2) = if first {
                            (self.st.tm(Tm::Sg(SgK::Lift(0), bb, sg.clone())), self.st.tm(Tm::Sg(SgK::Lift(0), bb, ta.clone())))
                        } else {
                            (self.st.tm(Tm::Pi(bb, sg.clone(), 0)), self.st.tm(Tm::Pi(bb, ta.clone(), 0)))
                        };
                        let note2 = self.moved_note(&sg, &ta, k, cell, "entries");
                        let how = format!("{}, {}, in the model of {} by the cone of the identity{} ({})", side, dir, self.pp(rn), note2, st.how);
                        if rn == cur {
                            if !found.iter().any(|f| (f.from, f.to) == (l1, l2)) {
                                found.push(Step { cell, from: l1, to: l2, how, inst: st.inst });
                            }
                        } else if let Ok(v) = self.cong_step(b, cur, rn, l1, l2, cell) {
                            for (h, s2, t2, w2) in v {
                                if found.iter().any(|f| (f.from, f.to) == (s2, t2)) {
                                    continue;
                                }
                                found.push(Step { cell: h, from: s2, to: t2, how: format!("{}; {}", how, w2), inst: st.inst });
                            }
                        }
                        if found.len() >= limit {
                            return Ok((found, note));
                        }
                    }
                }
            }
        }
        Ok((found, note))
    }

    #[allow(clippy::too_many_arguments)]
    fn rw_search(
        &mut self,
        b: TyId,
        lemmas: &[Lemma],
        k: usize,
        left: TmId,
        right: TmId,
        ls: &mut Vec<Step>,
        rs: &mut Vec<Step>,
        budget: &mut usize,
        err: &mut Option<(usize, String)>,
    ) -> R<Option<(Vec<Step>, Vec<Step>, Option<TmId>)>> {
        if *budget == 0 {
            return Ok(None);
        }
        *budget -= 1;
        let note_err = |k: usize, m: String, err: &mut Option<(usize, String)>| {
            if err.as_ref().map_or(true, |(k0, _)| k >= *k0) {
                *err = Some((k, m));
            }
        };
        if k == lemmas.len() {
            if left == right {
                return Ok(Some((ls.clone(), rs.clone(), None)));
            }
            let w = self.st.arr(b, left, right);
            let r = match self.fill(w) {
                Ok(t) => Ok(t),
                Err(e) => match self.gap_coarse(b, left, right) {
                    Some(t) => Ok(t),
                    None => Err(e),
                },
            };
            return match r {
                Ok(t) => Ok(Some((ls.clone(), rs.clone(), Some(t)))),
                Err(e) => {
                    let m = format!("rw: after the rewrites the remaining gap {} -> {} is not filled: {}", self.pp(left), self.pp(right), e);
                    note_err(k, m, err);
                    Ok(None)
                }
            };
        }
        let lem = lemmas[k].clone();
        let mut notes: Vec<String> = vec![];
        let mut any = false;
        let modes: Vec<(bool, bool)> = [(false, false), (true, false), (false, true), (true, true)]
            .into_iter()
            .filter(|&(_, inv)| if lem.rev { inv } else { !inv || !self.rw_explicit })
            .collect();
        // all candidates in preference order, with their side
        let mut all: Vec<(bool, Step)> = vec![];
        let want = lem.nth.unwrap_or(8);
        for (target_side, inverse) in modes {
            let cur = if target_side { right } else { left };
            let (cands, note) = self.rw_cands(b, cur, &lem, target_side, inverse, want)?;
            if let Some(Try::NotInvertible(m) | Try::Refused(m)) = note {
                notes.push(m);
            }
            all.extend(cands.into_iter().map(|s| (target_side, s)));
        }
        if let Some(n) = lem.nth {
            all = if n >= 1 && n <= all.len() {
                vec![all.swap_remove(n - 1)]
            } else {
                notes.push(format!("at({}; …) asks for candidate {}, and there are {}", n, n, all.len()));
                vec![]
            };
        }
        {
            for (target_side, s) in all {
                any = true;
                let s = Step { how: format!("{}: {}", self.pp(s.inst), s.how), ..s };
                let r = if target_side {
                    let nr = s.from;
                    rs.push(s);
                    let r = self.rw_search(b, lemmas, k + 1, left, nr, ls, rs, budget, err)?;
                    rs.pop();
                    r
                } else {
                    let nl = s.to;
                    ls.push(s);
                    let r = self.rw_search(b, lemmas, k + 1, nl, right, ls, rs, budget, err)?;
                    ls.pop();
                    r
                };
                if r.is_some() {
                    return Ok(r);
                }
            }
        }
        if !any && self.rw_explicit && !lem.rev && lem.nth.is_none() {
            // would rev(c) apply? say so
            for ts in [false, true] {
                let cur = if ts { right } else { left };
                let (v, _) = self.rw_cands(b, cur, &lem, ts, true, 1)?;
                if !v.is_empty() {
                    notes.push(format!("{} applies backwards ({}), and the marks make it invertible: write rev({})", lem.label, if ts { "into the target" } else { "at the source" }, lem.label));
                    break;
                }
            }
        }
        if !any {
            let (_, lsrc0, ltgt0) = self.lemma_ends(&lem)?;
            // rev(c) is used as c⁻¹ : target → source
            let (lsrc, ltgt) = if lem.rev { (ltgt0, lsrc0) } else { (lsrc0, ltgt0) };
            let mut msg = format!(
                "rw: {} : {} -> {} applies nowhere: its source is not in the current source {} and its target is not in the current target {} (as a subterm, or for maps a subpath)",
                if lem.rev { format!("rev({})", lem.label) } else { lem.label.clone() },
                self.pp(lsrc),
                self.pp(ltgt),
                self.pp(left),
                self.pp(right)
            );
            for (side, e) in [("source", lsrc), ("target", ltgt)] {
                if let Tm::Var(x) = self.st.tmd(e) {
                    if lem.metas.contains(x) {
                        msg.push_str(&format!(" ({}'s {} is a bare parameter, which is matched only against the whole current side)", lem.label, side));
                    }
                }
            }
            // a step that moves a point of a cell variable, a structure map
            // of a model or a leg of a pseudo cone is placed only for an
            // invertible cell (strong morphisms, inverse laws): say so
            if lem.metas.is_empty() && lem.nth.is_none() && !self.has_mark(lem.cell, crate::check::MK::Inv).unwrap_or(true) {
                notes.push(format!("{} is not inv: steps inside a model, at a point of a cell variable or along a leg that needs an inverse are tried only for invertible cells", lem.label));
            }
            if !notes.is_empty() {
                msg.push_str(". ");
                msg.push_str(&notes.join(". "));
            }
            note_err(k, msg, err);
        }
        Ok(None)
    }

    /// `rw` with only its source known (an argument of a chain whose
    /// middle boundary is not fixed yet): each cell forward at the current
    /// source, first occurrence, inverse only under marks; the target is
    /// where the rewrites end.
    pub fn rewrite_from(&mut self, u: TmId, lemmas: &[Lemma]) -> R<(TmId, Vec<String>)> {
        let b = self.infer(u)?;
        let mut cur = u;
        let mut cells = vec![];
        let mut tr = vec![format!("  {}", self.pp(u))];
        for lem in lemmas {
            let mut done = false;
            let mut notes = vec![];
            let invs: Vec<bool> = if lem.rev { vec![true] } else if self.rw_explicit { vec![false] } else { vec![false, true] };
            for inverse in invs {
                match self.rw_try(b, cur, lem, false, inverse)? {
                    Try::Done(s) => {
                        tr.push(format!("⇒ {}    [{}: {}]", self.pp(s.to), self.pp(s.inst), s.how));
                        cells.push(s.cell);
                        cur = s.to;
                        done = true;
                        break;
                    }
                    Try::NotInvertible(m) | Try::Refused(m) => notes.push(m),
                    Try::Absent => {}
                }
            }
            if !done {
                let (_, ls, _) = self.lemma_ends(lem)?;
                return Err(format!(
                    "rw (source only, its target is not fixed here): {} : its source {} is not in the current source {}{}",
                    lem.label,
                    self.pp(ls),
                    self.pp(cur),
                    if notes.is_empty() { String::new() } else { format!(". {}", notes.join(". ")) }
                ));
            }
        }
        let mut acc = cells[0];
        for &c in &cells[1..] {
            acc = self.comp(acc, c)?;
        }
        Ok((acc, tr))
    }

    /// The region of a map's path that a step changed: (start, end before,
    /// end after).
    fn changed_region(&mut self, from: TmId, to: TmId) -> Option<(usize, usize, usize)> {
        let a = self.path_of(from).ok()?;
        let b = self.path_of(to).ok()?;
        let mut p = 0;
        while p < a.len() && p < b.len() && a[p] == b[p] {
            p += 1;
        }
        let mut s = 0;
        while s < a.len() - p && s < b.len() - p && a[a.len() - 1 - s] == b[b.len() - 1 - s] {
            s += 1;
        }
        Some((p, a.len() - s, b.len() - s))
    }

    /// The gap left → right between two cells (dim ≥ 2) by one head with
    /// their vertical factors and the factors' boundaries kept whole: the
    /// unit and associativity laws of the hom when the factors' boundaries
    /// are composites (so the fine support is not a pasting context).
    fn gap_coarse(&mut self, b: TyId, left: TmId, right: TmId) -> Option<TmId> {
        let dim = self.st.ty_dim(b);
        if dim < 1 {
            return None;
        }
        let mut fs = self.vpath(left, dim).ok()?;
        fs.extend(self.vpath(right, dim).ok()?);
        let mut coarse: std::collections::HashSet<TmId> = Default::default();
        for f in fs {
            coarse.insert(f);
            if let Ok(ft) = self.infer(f) {
                if let Ty::Arr(_, a, b2) = self.st.tyv(ft) {
                    coarse.insert(a);
                    coarse.insert(b2);
                }
            }
        }
        if let Ty::Arr(_, a, b2) = self.st.tyv(b) {
            coarse.insert(a);
            coarse.insert(b2);
        }
        // untrusted like every rw output: the kernel re-checks the term
        self.insert_head_coarse(b, left, right, coarse).ok()
    }

    /// Λ on cells over a limit (1-dimensional diagram) for a step `st` in
    /// leg k of the cone `c` (S75(e′)): the cell Λ(c₁) → Λ(c₂) and its ends.
    /// `c` is the known side (the source when `known_src`). A step in an
    /// object leg changes the arrow legs at that object: an arrow j : x → y
    /// has leg c_j : c_y ⇒ c_x ▹ θ_j, so a step at x extends c_j at its
    /// target when the source side is known, and a step at y extends it at
    /// its source when the target side is known; the components there are
    /// coherences. The other orientation is built for the inverse step and
    /// inverted (so only for invertible steps, and only if the kernel
    /// accepts LamC as invertible). An arrow at x and y at once is refused.
    fn lim_lamc(
        &mut self,
        bb: BrepId,
        w: TmId,
        es: &[Entry],
        th: &[TmId],
        c: &[TmId],
        k: usize,
        st: &Step,
        known_src: bool,
    ) -> R<(TmId, TmId, TmId)> {
        let mut ends = vec![];
        for e in es {
            ends.push(match self.st.tyv(e.ty) {
                Ty::Star => None,
                Ty::Arr(a, x, y) if a == self.st.star => {
                    match (self.st.tmd(x).clone(), self.st.tmd(y).clone()) {
                        (Tm::Lvl(x), Tm::Lvl(y)) => Some((x as usize, y as usize)),
                        _ => return Err("a diagram boundary is not a variable".into()),
                    }
                }
                _ => return Err("the diagram is not 1-dimensional (not in this slice)".into()),
            });
        }
        self.lim_lamc_core(bb, w, th, c, k, st, known_src, &ends)
    }

    /// lim_lamc over the arrows' ends (x, y) (None at an object entry); also
    /// for a cone with arrows, where the result is built by ac_lamc
    #[allow(clippy::too_many_arguments)]
    fn lim_lamc_core(
        &mut self,
        bb: BrepId,
        w: TmId,
        th: &[TmId],
        c: &[TmId],
        k: usize,
        st: &Step,
        known_src: bool,
        ends: &[Option<(usize, usize)>],
    ) -> R<(TmId, TmId, TmId)> {
        let n = c.len();
        let obj_k = ends[k].is_none();
        if obj_k {
            // which arrows touch k, and whether the known side makes them easy
            let mut easy = 0;
            let mut hard = 0;
            for j in 0..n {
                if let Some((x, y)) = ends[j] {
                    if x == k && y == k {
                        return Err("an arrow of the diagram is a loop at that object, so its leg changes at both ends".into());
                    }
                    if x == k {
                        if known_src { easy += 1 } else { hard += 1 }
                    } else if y == k {
                        if known_src { hard += 1 } else { easy += 1 }
                    }
                }
            }
            if easy > 0 && hard > 0 {
                // arrows both ways (S75(e″)): with the source known, an arrow
                // into the object gets the leg inv_r(s) ; c_j and the
                // component from inv_l(inv_ρ(s)) : id ⇛ s · inv_r(s); with the
                // target known, the same for the inverse step, inverted
                let lax = "the object is the source of one arrow and the target of another, so a step that is not invertible extends the cone in neither direction";
                if known_src {
                    let ir = self.des(DesKind::R, st.cell)?;
                    self.infer(ir).map_err(|e| format!("{}: {}", lax, e))?;
                    let rho = self.des(DesKind::Rho, st.cell)?;
                    let e = self.des(DesKind::L, rho)?;
                    self.infer(e).map_err(|e| format!("{}: {}", lax, e))?;
                    return self.lim_lamc_easy(bb, w, th, c, k, st, true, ends, Some((ir, e)));
                }
                let inv = self.des(DesKind::L, st.cell)?;
                self.infer(inv).map_err(|e| format!("{}: {}", lax, e))?;
                let rs = Step { cell: inv, from: st.to, to: st.from, how: String::new(), inst: st.inst };
                let (lc, a, b2) = self.lim_lamc_core(bb, w, th, c, k, &rs, true, ends)?;
                let d = self.des(DesKind::L, lc)?;
                self.infer(d).map_err(|e| format!("Λ on cells of the inverse step is not invertible: {}", e))?;
                return Ok((d, b2, a));
            }
            if hard > 0 {
                // build the reverse for the inverse step, then invert it
                let inv = self.des(DesKind::L, st.cell)?;
                self.infer(inv).map_err(|e| format!("the cone extends only the other way, and the step is not invertible: {}", e))?;
                let rs = Step { cell: inv, from: st.to, to: st.from, how: String::new(), inst: st.inst };
                let (lc, a, b2) = self.lim_lamc_easy(bb, w, th, c, k, &rs, !known_src, ends, None)?;
                let d = self.des(DesKind::L, lc)?;
                self.infer(d).map_err(|e| format!("Λ on cells of the inverse step is not invertible: {}", e))?;
                return Ok((d, b2, a));
            }
        }
        self.lim_lamc_easy(bb, w, th, c, k, st, known_src, ends, None)
    }

    fn lim_lamc_easy(
        &mut self,
        bb: BrepId,
        w: TmId,
        th: &[TmId],
        c: &[TmId],
        k: usize,
        st: &Step,
        known_src: bool,
        ends: &[Option<(usize, usize)>],
        back: Option<(TmId, TmId)>,
    ) -> R<(TmId, TmId, TmId)> {
        let n = c.len();
        let mut c1 = c.to_vec();
        let mut c2 = c.to_vec();
        c1[k] = st.from;
        c2[k] = st.to;
        let mut m = vec![SK; n];
        for j in 0..n {
            if ends[j].is_none() {
                m[j] = if j == k { st.cell } else { self.id(c[j])? };
            }
        }
        if ends[k].is_none() {
            for j in 0..n {
                if let Some((x, y)) = ends[j] {
                    if known_src && x == k {
                        let wr = self.whisk_r(st.cell, th[j])?;
                        c2[j] = self.comp(c[j], wr)?;
                    } else if !known_src && y == k {
                        c1[j] = self.comp(st.cell, c[j])?;
                    } else if known_src && y == k {
                        if let Some((ir, _)) = back {
                            c2[j] = self.comp(ir, c[j])?;
                        }
                    }
                }
            }
        }
        for j in 0..n {
            if let Some((x, y)) = ends[j] {
                let wr = self.whisk_r(m[x], th[j])?;
                let l = self.comp(c1[j], wr)?;
                let r = self.comp(m[y], c2[j])?;
                let tl = self.infer(l)?;
                let want = self.st.arr(tl, l, r);
                // whiskering an identity component is an identity: that
                // coherence (over m_x's boundary and θ_j alone) first
                let mut lems = vec![];
                if Some(m[x]) == self.id(c1[x]).ok() && m[x] == self.id(c2[x])? {
                    let idc = self.comp(c1[x], th[j])?;
                    let idw = self.id(idc)?;
                    let tw = self.infer(wr)?;
                    let gw = self.st.arr(tw, wr, idw);
                    if let Ok(cw) = self.fill(gw) {
                        lems.push(Lemma { label: "whisker-unit".into(), cell: cw, metas: vec![], shown: vec![], nth: None, rev: false });
                    }
                }
                let into_k = ends[k].is_none() && known_src && y == k && x != k;
                m[j] = if let (true, Some((_, e))) = (into_k, back) {
                    lems.push(Lemma { label: "inverse law".into(), cell: e, metas: vec![], shown: vec![], nth: None, rev: false });
                    self.rewrite(want, &lems).map_err(|e| format!("the component at arrow leg {} (inverse law) is not built: {}", j + 1, e))?.0
                } else if j == k {
                    lems.push(Lemma { label: "step".into(), cell: st.cell, metas: vec![], shown: vec![], nth: None, rev: false });
                    self.rewrite(want, &lems).map_err(|e| format!("the component at the arrow leg is not built: {}", e))?.0
                } else {
                    match self.fill(want).or_else(|e| if lems.is_empty() { Err(e) } else { self.rewrite(want, &lems).map(|x| x.0) }) {
                        Ok(t) => t,
                        Err(e) => {
                            // the legs, the step and their boundaries kept whole
                            let mut coarse: std::collections::HashSet<TmId> = Default::default();
                            for &f in c.iter().chain([st.cell, c1[j], c2[j]].iter()) {
                                coarse.insert(f);
                                if let Ok(ft) = self.infer(f) {
                                    if let Ty::Arr(_, a, b2) = self.st.tyv(ft) {
                                        coarse.insert(a);
                                        coarse.insert(b2);
                                    }
                                }
                            }
                            self.insert_head_coarse(tl, l, r, coarse)
                                .map_err(|e2| format!("the component at arrow leg {} is not a coherence: {} (kept whole: {})", j + 1, e, e2))?
                        }
                    }
                };
            }
        }
        let lc = if self.is_arrow_cone(bb) {
            self.ac_lamc(bb, w, &c1, &c2, &m)?
        } else {
            let mut args = c1.clone();
            args.extend(c2.iter().copied());
            args.extend(m);
            self.st.tm(Tm::LamC(bb, w, args))
        };
        let lt = self.infer(lc)?;
        let Ty::Arr(_, l1, l2) = self.st.tyv(lt) else { return Err("LamC is not a cell".into()) };
        Ok((lc, l1, l2))
    }

    /// For the trace of a step in leg (or model entry) k: the other legs it
    /// moved, and whether it went through the inverse step.
    fn moved_note(&self, a: &[TmId], b: &[TmId], k: usize, cell: TmId, what: &str) -> String {
        let moved: Vec<String> = (0..a.len().min(b.len())).filter(|&j| j != k && a[j] != b[j]).map(|j| (j + 1).to_string()).collect();
        let mut v = vec![];
        if !moved.is_empty() {
            let w = if moved.len() == 1 { what.trim_end_matches('s').replace("entrie", "entry") } else { what.to_string() };
            v.push(format!("also moving {} {}", w, moved.join(", ")));
        }
        if matches!(self.st.tmd(cell), Tm::Des(DesKind::L, _)) {
            v.push("built for the inverse step and inverted".to_string());
        }
        if v.is_empty() { String::new() } else { format!("; {}", v.join("; ")) }
    }

    /// The distinct heads made by insertion that occur in t and are not in
    /// `before` (the heads inserted before this producer call).
    pub fn inserted_in(&self, t: TmId, before: &std::collections::HashSet<HeadId>) -> u64 {
        let mut seen = std::collections::HashSet::new();
        let mut hs = std::collections::HashSet::new();
        let mut st = vec![t];
        while let Some(x) = st.pop() {
            if !seen.insert(x) {
                continue;
            }
            let (n, ch) = self.tm_split(x);
            if let Tm::Coh(h, _) = n {
                if self.inserted_heads.contains(&h) && !before.contains(&h) {
                    hs.insert(h);
                }
            }
            st.extend(ch);
        }
        hs.len() as u64
    }

    /// The factors of a cell along its top: a map's atoms (its strict normal
    /// form), or for higher cells the flattened canonical vertical
    /// composites (identities dropped).
    pub fn vpath(&mut self, t: TmId, dim: u32) -> R<Vec<TmId>> {
        if dim == 1 {
            return self.path_of(t);
        }
        let k = dim - 1;
        let names2 = ["comp0", "comp1", "comp2", "comp3"];
        let names3 = ["comp3_0", "comp3_1", "comp3_2", "comp3_3"];
        let ids = ["id0", "id1", "id2", "id3"];
        let (c2, c3) = match (names2.get(k as usize), names3.get(k as usize)) {
            (Some(a), Some(b)) => (self.canon[a], self.canon[b]),
            _ => return Err("dimension too high".into()),
        };
        let idh = ids.get(k as usize).map(|n| self.canon[n]);
        let mut out = vec![];
        let mut stack = vec![t];
        while let Some(x) = stack.pop() {
            match self.st.tmd(x).clone() {
                Tm::Coh(h, a) if h == c2 => {
                    let n = a.len();
                    stack.push(a[n - 1]);
                    stack.push(a[n - 3]);
                }
                Tm::Coh(h, a) if h == c3 => {
                    let n = a.len();
                    stack.push(a[n - 1]);
                    stack.push(a[n - 3]);
                    stack.push(a[n - 5]);
                }
                Tm::Coh(h, _) if Some(h) == idh => {}
                _ => out.push(x),
            }
        }
        Ok(out)
    }

    /// `rw(c₁, …, cₙ)` at the goal `want`: the term, and the trace (one
    /// line per step, as a calc block).
    pub fn rewrite(&mut self, want: TyId, lemmas: &[Lemma]) -> R<(TmId, Vec<String>)> {
        let (b, u, v) = match self.st.tyv(want) {
            Ty::Arr(b, u, v) => (b, u, v),
            _ => return Err("rw needs a goal of an arrow type".into()),
        };
        // depth-first over the choices (side, direction, occurrence), in
        // the order of preference; the first complete chain wins
        let mut budget = 400usize;
        let mut err: Option<(usize, String)> = None;
        let found = self.rw_search(b, lemmas, 0, u, v, &mut vec![], &mut vec![], &mut budget, &mut err)?;
        let Some((lsteps, rsteps, mid)) = found else {
            let mut m = err.map(|x| x.1).unwrap_or_else(|| "rw: no rewrite found".into());
            if budget == 0 {
                m.push_str(" (the search stopped at its budget of 400 nodes)");
            }
            return Err(m);
        };
        let right = rsteps.last().map(|s| s.from).unwrap_or(v);
        let mut cells: Vec<TmId> = lsteps.iter().map(|s| s.cell).collect();
        if let Some(m) = mid {
            cells.push(m);
        }
        cells.extend(rsteps.iter().rev().map(|s| s.cell));
        let mut acc = cells[0];
        for &c in &cells[1..] {
            acc = self.comp(acc, c)?;
        }
        // the trace, as a calc block
        let mut tr = vec![format!("  {}", self.pp(u))];
        // changed regions of the source-side steps on their paths: (start,
        // end in the input, end in the output)
        let lax = self.st.ty_dim(b) == 1;
        let mut regions: Vec<Option<(usize, usize, usize)>> = vec![];
        for st in &lsteps {
            regions.push(if lax { self.changed_region(st.from, st.to) } else { None });
        }
        for (k, s) in lsteps.iter().enumerate() {
            tr.push(format!("⇒ {}    [{}]", self.pp(s.to), s.how));
            // two consecutive steps on disjoint factors of a map: their
            // order chose a layering, and the two layerings are related by
            // the interchanger in one direction only (directed I₀)
            if let (Some(Some((p0, _, o0))), Some(Some((p1, i1, _)))) = (regions.get(k), regions.get(k + 1)) {
                let (p0, o0, p1, i1) = (*p0, *o0, *p1, *i1);
                if i1 <= p0 || p1 >= o0 {
                    let left_first = p1 >= o0;
                    tr.push(format!(
                        "   note: the next step rewrites factors disjoint from this one, so the order of the two chose a layering ({}). The interchanger goes from the right-first layering to the left-first one and not back unless a factor is marked inv or ps{}",
                        if left_first { "left factor first" } else { "right factor first" },
                        if left_first { ": the other order maps to this one, this one does not map back" } else { ": this order maps to the left-first one by the interchanger" }
                    ));
                }
            }
        }
        if mid.is_some() {
            tr.push(format!("⇒ {}    [gap filled by the filler]", self.pp(right)));
        }
        for s in rsteps.iter().rev() {
            tr.push(format!("⇒ {}    [{}]", self.pp(s.to), s.how));
        }
        Ok((acc, tr))
    }
}
