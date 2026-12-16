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
    fn tm_split(&self, t: TmId) -> (Tm, Vec<TmId>) {
        let z = |v: &Vec<TmId>| vec![SK; v.len()];
        match self.st.tmd(t).clone() {
            n @ (Tm::Var(_) | Tm::Lvl(_) | Tm::BVar(_, _) | Tm::Obj(_) | Tm::Cm(..)) => (n, vec![]),
            Tm::Coh(h, s) => (Tm::Coh(h, z(&s)), s),
            Tm::Des(k, x) => (Tm::Des(k, SK), vec![x]),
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
        match (self.st.tyd(p).clone(), self.st.tyd(a).clone()) {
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
        match self.st.tyd(t).clone() {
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
            Tm::Coh(_, a) => {
                for x in a.clone() {
                    self.lam_nodes(x, out, seen);
                }
            }
            _ => {}
        }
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
                    if let Ty::Arr(_, s, t) = self.st.tyd(ht).clone() {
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
                if let Ty::Arr(_, s, t) = self.st.tyd(ct).clone() {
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
        if self.st.ty_dim(lb) != dim {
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
            if lem.metas.contains(x) {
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
                let Ty::Arr(_, cs, ctg) = self.st.tyd(ct).clone() else { return Ok((found, None)) };
                let (c2, from, to) = if inverse {
                    let d = self.st.tm(Tm::Des(DesKind::L, c));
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
        self.find_subs(cur, pat, dim, &lem.metas, &mut subs, &mut seen);
        for (sub, sol) in subs {
            let Some(c) = self.inst_lemma(lem, &sol) else { continue };
            let ct = self.infer(c)?;
            let Ty::Arr(_, cs, ctg) = self.st.tyd(ct).clone() else { continue };
            let (c2, from, to) = if inverse {
                let d = self.st.tm(Tm::Des(DesKind::L, c));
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
            for lam in lams {
                let Tm::Lam(bb, w, body) = self.st.tmd(lam).clone() else { continue };
                if body.len() != 1 || !matches!(self.st.breps.get(bb), Brep::Mu(_)) {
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
                    let Ty::Arr(_, l1, l2) = self.st.tyd(lt).clone() else { continue };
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
        if dim >= 1 {
            if let (Ok(pc), Ok(pp)) = (self.vpath(cur, dim), self.vpath(pat, dim)) {
                // an identity pattern (empty path) is inserted where the
                // path passes through its object (for higher cells: the
                // boundary between two vertical factors)
                let unit_obj = if pp.is_empty() {
                    match self.infer(pat).map(|t| self.st.tyd(t).clone()) {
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
                                match self.infer(pc[i]).map(|t| self.st.tyd(t).clone()) {
                                    Ok(Ty::Arr(_, s0, _)) => s0,
                                    _ => continue,
                                }
                            } else if let Some(&l) = pc.last() {
                                match self.infer(l).map(|t| self.st.tyd(t).clone()) {
                                    Ok(Ty::Arr(_, _, t0)) => t0,
                                    _ => continue,
                                }
                            } else {
                                match self.infer(cur).map(|t| self.st.tyd(t).clone()) {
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
                            let d = self.st.tm(Tm::Des(DesKind::L, c));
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
                            let Ty::Arr(xty, cf, ctt) = self.st.tyd(ct).clone() else { continue };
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
                                    if let Ty::Arr(_, a, b2) = self.st.tyd(ft).clone() {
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
                        let Ty::Arr(_, w1, w2) = self.st.tyd(wt).clone() else { continue };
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
            let (_, lsrc, ltgt) = self.lemma_ends(&lem)?;
            let mut msg = format!(
                "rw: {} : {} -> {} applies nowhere: its source is not in the current source {} and its target is not in the current target {} (as a subterm, or for maps a subpath)",
                lem.label,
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
                if let Ty::Arr(_, a, b2) = self.st.tyd(ft).clone() {
                    coarse.insert(a);
                    coarse.insert(b2);
                }
            }
        }
        if let Ty::Arr(_, a, b2) = self.st.tyd(b).clone() {
            coarse.insert(a);
            coarse.insert(b2);
        }
        // untrusted like every rw output: the kernel re-checks the term
        self.insert_head_coarse(b, left, right, coarse).ok()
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
        let (b, u, v) = match self.st.tyd(want).clone() {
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
