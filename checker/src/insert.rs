//! Automatic coherence insertion (T₁, spec Q0.3, notes/surface-conservativity.md
//! §5.5): an UNTRUSTED producer of kernel terms. Everything it returns is
//! an ordinary kernel term, and the caller re-checks it with `infer` and the
//! item's type comparison (notes/trust-policy.md): a wrong insertion is
//! rejected by the kernel checker, never accepted.
//!
//! The one-head step closes a gap u ⇝ u′ (parallel terms of type A) with a
//! single coherence head coh_Δ(ũ → ũ′)[σ]: Δ is the generalisation of
//! (A, u, u′) whose variables are the maximal non-coherence subterms
//! (variables, destructors, BREP terms, …), listed in Finster–Mimram order;
//! σ sends them back. This is the generator gen_Var of Proposition 5.2,
//! extended to opaque subterms (anti-unification over atoms). The kernel's
//! own side condition decides the head, in either case: coherence case
//! (associators, unitors, any equal-image step) or operation case
//! (e.g. an interchanger in its allowed direction).
//!
//! `coerce` closes a gap at the top boundary of a term's type by vertical
//! composition with inserted heads: t : s → u wanted at s′ → u′ becomes
//! p ; t ; q with p : s′ → s and q : u → u′. A gap one level below the
//! top boundary (Theorem B's whiskering recursion, one step) is closed by
//! whiskering t with inserted heads α : p′ → p and β : q → q′ first
//! (`whisk_low`); gaps two or more levels down are reported.

use crate::check::Checker;
use crate::syntax::*;
use std::collections::HashMap;

type R<T> = Result<T, String>;

/// Anti-unification state: every leaf occurrence (a maximal non-coherence
/// subterm) gets its own variable; typing constraints of the coherence
/// heads and the matching of locally maximal leaves between the two sides
/// then identify variables only where they must be identified. So σ may
/// send two variables of Δ to the same term (loops such as N → N are fine).
struct AU {
    orig: HashMap<VarId, TmId>,
    vty: HashMap<VarId, TyId>,
    bind: HashMap<VarId, TmId>,
    eqs: Vec<(TyId, TyId)>,
    lm: [Vec<(TmId, VarId)>; 2],
    leaves: usize,
    /// subterms kept whole as leaves (the coarse retry)
    opaque: std::collections::HashSet<TmId>,
}

const MAX_LEAVES: usize = 4096;

impl Checker {
    /// positions of a head's context that are locally maximal (used in no
    /// other entry's type)
    fn lm_positions(&self, h: HeadId) -> Vec<bool> {
        let es = self.st.ctxs.get(self.st.heads.get(h).ctx).clone();
        let mut used = vec![false; es.len()];
        for e in &es {
            let mut a = e.ty;
            while let Ty::Arr(b, s, t) = self.st.tyv(a) {
                for x in [s, t] {
                    if let Tm::Lvl(i) = self.st.tmd(x) {
                        used[*i as usize] = true;
                    }
                }
                a = b;
            }
        }
        used.iter().map(|u| !u).collect()
    }

    fn au_leaf(&mut self, au: &mut AU, t: TmId) -> R<TmId> {
        au.leaves += 1;
        if au.leaves > MAX_LEAVES {
            return Err("the gap is too large for the one-head search".into());
        }
        if matches!(self.st.tmd(t), Tm::Lvl(_) | Tm::BVar(_, _)) {
            return Err("gaps under a binder are not supported".into());
        }
        let ty = self.infer(t)?;
        let gty = self.au_ty(au, ty)?;
        let v = self.st.fresh_var("ι", gty, Marks::default());
        au.orig.insert(v, t);
        au.vty.insert(v, gty);
        Ok(self.st.var(v))
    }

    fn au_tm(&mut self, au: &mut AU, t: TmId, lm: Option<usize>) -> R<TmId> {
        match self.st.tmd(t).clone() {
            // a coherence over ≡ entries (|c|, c⁻¹, λ, ρ) is a leaf
            Tm::Coh(h, args) if !au.opaque.contains(&t) && !self.is_mixed_head(h) => {
                let lmp = self.lm_positions(h);
                let mut ga = vec![];
                for (j, a) in args.iter().enumerate() {
                    ga.push(self.au_tm(au, *a, if lmp[j] { lm } else { None })?);
                }
                let es = self.st.ctxs.get(self.st.heads.get(h).ctx).clone();
                for (j, e) in es.iter().enumerate() {
                    let want = self.st.inst_ty(e.ty, &ga);
                    let have = self.au_type_of(au, ga[j]);
                    au.eqs.push((have, want));
                }
                Ok(self.st.tm(Tm::Coh(h, ga)))
            }
            _ => {
                let v = self.au_leaf(au, t)?;
                if let (Some(side), Tm::Var(x)) = (lm, self.st.tmd(v).clone()) {
                    au.lm[side].push((t, x));
                }
                Ok(v)
            }
        }
    }

    fn au_ty(&mut self, au: &mut AU, a: TyId) -> R<TyId> {
        match self.st.tyv(a) {
            Ty::Multi(..) | Ty::Eqv(..) | Ty::Gap(..) => Err("multimap types: no insertion".into()),
            Ty::Star => Ok(self.st.star),
            Ty::Arr(b, s, u) => {
                let b2 = self.au_ty(au, b)?;
                let s2 = self.au_tm(au, s, None)?;
                let u2 = self.au_tm(au, u, None)?;
                let ts = self.au_type_of(au, s2);
                let tu = self.au_type_of(au, u2);
                au.eqs.push((ts, b2));
                au.eqs.push((tu, b2));
                Ok(self.st.arr(b2, s2, u2))
            }
        }
    }

    fn au_type_of(&mut self, au: &AU, t: TmId) -> TyId {
        match self.st.tmd(t).clone() {
            Tm::Var(v) => au.vty[&v],
            Tm::Coh(h, a) => {
                let hty = self.st.heads.get(h).ty;
                self.st.inst_ty(hty, &a)
            }
            _ => unreachable!("generalised terms are variables and coherences"),
        }
    }

    fn au_walk(&self, au: &AU, mut t: TmId) -> TmId {
        while let Tm::Var(v) = self.st.tmd(t) {
            match au.bind.get(v) {
                Some(&u) => t = u,
                None => break,
            }
        }
        t
    }

    fn au_occurs(&self, au: &AU, v: VarId, t: TmId) -> bool {
        let t = self.au_walk(au, t);
        match self.st.tmd(t) {
            Tm::Var(w) => *w == v,
            Tm::Coh(_, a) => a.iter().any(|x| self.au_occurs(au, v, *x)),
            _ => false,
        }
    }

    fn au_unify_tm(&mut self, au: &mut AU, a: TmId, b: TmId) -> R<()> {
        let a = self.au_walk(au, a);
        let b = self.au_walk(au, b);
        if a == b {
            return Ok(());
        }
        match (self.st.tmd(a).clone(), self.st.tmd(b).clone()) {
            (Tm::Var(x), _) if au.orig.contains_key(&x) => {
                if self.au_occurs(au, x, b) {
                    return Err("cyclic constraint".into());
                }
                au.bind.insert(x, b);
                // identified terms have identified types
                let tx = au.vty[&x];
                let tb = self.au_type_of(au, b);
                self.au_unify_ty(au, tx, tb)
            }
            (_, Tm::Var(y)) if au.orig.contains_key(&y) => self.au_unify_tm(au, b, a),
            (Tm::Coh(h1, s1), Tm::Coh(h2, s2)) if h1 == h2 => {
                for (x, y) in s1.iter().zip(s2.iter()) {
                    self.au_unify_tm(au, *x, *y)?;
                }
                Ok(())
            }
            _ => Err("the two sides do not generalise to a common shape".into()),
        }
    }

    fn au_unify_ty(&mut self, au: &mut AU, a: TyId, b: TyId) -> R<()> {
        match (self.st.tyv(a), self.st.tyv(b)) {
            (Ty::Star, Ty::Star) => Ok(()),
            (Ty::Arr(a1, s1, t1), Ty::Arr(a2, s2, t2)) => {
                self.au_unify_tm(au, s1, s2)?;
                self.au_unify_tm(au, t1, t2)?;
                self.au_unify_ty(au, a1, a2)
            }
            _ => Err("dimension clash in the generalisation".into()),
        }
    }

    fn au_resolve_tm(&mut self, au: &AU, t: TmId) -> TmId {
        let t = self.au_walk(au, t);
        match self.st.tmd(t).clone() {
            Tm::Coh(h, a) => {
                let a2: Vec<TmId> = a.iter().map(|x| self.au_resolve_tm(au, *x)).collect();
                self.st.tm(Tm::Coh(h, a2))
            }
            _ => t,
        }
    }

    fn au_resolve_ty(&mut self, au: &AU, a: TyId) -> TyId {
        match self.st.tyv(a) {
            Ty::Multi(..) | Ty::Eqv(..) | Ty::Gap(..) => a,
            Ty::Star => self.st.star,
            Ty::Arr(b, s, u) => {
                let b2 = self.au_resolve_ty(au, b);
                let s2 = self.au_resolve_tm(au, s);
                let u2 = self.au_resolve_tm(au, u);
                self.st.arr(b2, s2, u2)
            }
        }
    }

    fn au_vars(&self, t: TmId, out: &mut Vec<VarId>) {
        match self.st.tmd(t) {
            Tm::Var(v) => {
                if !out.contains(v) {
                    out.push(*v)
                }
            }
            Tm::Coh(_, a) => {
                for x in a {
                    self.au_vars(*x, out)
                }
            }
            _ => {}
        }
    }
    fn au_vars_ty(&self, a: TyId, out: &mut Vec<VarId>) {
        if let Ty::Arr(b, s, u) = self.st.tyd(a) {
            self.au_vars_ty(*b, out);
            self.au_vars(*s, out);
            self.au_vars(*u, out);
        }
    }

    /// Finster–Mimram listing of atoms (variable i has type gty[i]).
    fn fm_order(&self, vars: &[VarId], gty: &[TyId]) -> R<Vec<usize>> {
        let n = vars.len();
        let idx: HashMap<VarId, usize> = vars.iter().enumerate().map(|(i, v)| (*v, i)).collect();
        let mut dim = vec![0u32; n];
        let mut src = vec![usize::MAX; n];
        let mut tgt = vec![usize::MAX; n];
        for i in 0..n {
            dim[i] = self.st.ty_dim(gty[i]);
            if let Ty::Arr(_, s, u) = self.st.tyd(gty[i]) {
                for (x, out) in [(*s, &mut src[i]), (*u, &mut tgt[i])] {
                    match self.st.tmd(x) {
                        Tm::Var(v) if idx.contains_key(v) => *out = idx[v],
                        _ => return Err("a boundary in its support is a composite, so the support is not a pasting context".into()),
                    }
                }
            }
        }
        let down = |mut i: usize, d: u32| {
            while dim[i] > d {
                i = src[i];
            }
            i
        };
        fn go(cells: &[usize], d: u32, dim: &[u32], src: &[usize], tgt: &[usize], down: &dyn Fn(usize, u32) -> usize, out: &mut Vec<usize>) -> R<()> {
            let bad = || Err("its support is not a pasting context".to_string());
            let objs: Vec<usize> = cells.iter().copied().filter(|&i| dim[i] == d).collect();
            let ups: Vec<usize> = cells.iter().copied().filter(|&i| dim[i] == d + 1).collect();
            let start: Vec<usize> = objs.iter().copied().filter(|o| !ups.iter().any(|&f| tgt[f] == *o)).collect();
            if start.len() != 1 {
                return bad();
            }
            let mut cur = start[0];
            out.push(cur);
            let mut seen = 1;
            loop {
                let outs: Vec<usize> = ups.iter().copied().filter(|&f| src[f] == cur).collect();
                if outs.is_empty() {
                    break;
                }
                let next = tgt[outs[0]];
                if outs.iter().any(|&f| tgt[f] != next) || seen > objs.len() {
                    return bad();
                }
                out.push(next);
                seen += 1;
                let sub: Vec<usize> = cells.iter().copied().filter(|&i| dim[i] > d && down(i, d) == cur).collect();
                go(&sub, d + 1, dim, src, tgt, down, out)?;
                cur = next;
            }
            if seen != objs.len() {
                return bad();
            }
            Ok(())
        }
        let all: Vec<usize> = (0..n).collect();
        let mut out = vec![];
        go(&all, 0, &dim, &src, &tgt, &down, &mut out)?;
        if out.len() != n {
            return Err("its support is not a pasting context".into());
        }
        Ok(out)
    }

    /// One-head insertion: a kernel term of type u → u′ (over the type a of
    /// u and u′), or the reason there is none of this shape.
    pub fn insert_head(&mut self, a: TyId, u: TmId, u2: TmId) -> R<TmId> {
        if self.surface {
            let (nu, nu2) = (self.ax_nf(u)?, self.ax_nf(u2)?);
            if nu != nu2 {
                self.ax.refused += 1;
                return Err(format!(
                    "not ≈ (surface): {} has normal form {} and {} has {}; the gap is not associativity, units or whisker distribution",
                    self.pp(u), self.ax_show(&nu), self.pp(u2), self.ax_show(&nu2)
                ));
            }
            self.ax.closed += 1;
        }
        // a change of a body (row (b)): Λ(W; c) ⇝ Λ(W; c′) over an initial
        // model is Λ on cells of the cell c ⇝ c′ at the generic model
        if let (Tm::Lam(b, w, c1), Tm::Lam(b2, w2, c2)) = (self.st.tmd(u).clone(), self.st.tmd(u2).clone()) {
            if b == b2 && w == w2 && c1.len() == 1 && c2.len() == 1 && matches!(self.st.breps.get(b), Brep::Mu(_)) {
                let gens = self.brep_gens.get(&b).cloned().unwrap_or_default();
                let gt = self.gens_tm(b)?;
                let e1 = self.st.open_tm(c1[0], &gt);
                let e2 = self.st.open_tm(c2[0], &gt);
                let te = self.infer(e1)?;
                if let Ty::Arr(..) | Ty::Star = self.st.tyv(te) {
                    let cell = self.insert_head(te, e1, e2)?;
                    let body = self.st.close_tm(cell, &gens);
                    let r = self.st.tm(Tm::LamC(b, w, vec![body]));
                    self.infer(r)?;
                    return Ok(r);
                }
            }
        }
        // fine generalisation first (every maximal non-coherence subterm a
        // variable); if that fails (support not pasting, or too many leaf
        // occurrences), retry with the maximal subterms common to both sides
        // kept whole, e.g. a composite argument of an interchanger
        // A second axis: locally maximal leaves with equal terms are paired
        // in order of occurrence (needed for loops such as N → N), or, in the
        // retry, only those that typing has not already tied to a boundary.
        // A third axis (review blind spot 4): when a locally maximal leaf
        // occurs several times on both sides (an interchanger of a cell with
        // itself), pairing by order of occurrence can swap the two roles;
        // the other pairings are tried too, at most PERM_CAP per mode.
        // A fourth axis: the leaves' composite boundaries kept whole as well
        // (S73, T₁ beside atoms with composite boundaries: a leaf
        // a : f ; 1 ⇒ g next to ru′(f) generalises to a : F ⇒ g, r : f ⇒ F)
        let common = self.common_maximal(u, u2);
        let closed = self.boundary_closure(u, u2, &common);
        let mut r = Err(String::new());
        let mut first_err: Option<String> = None;
        'modes: for (op, all_lm) in [(0u8, true), (0, false), (1, true), (1, false), (2, true), (2, false)] {
            if op == 1 && common.is_empty() {
                continue;
            }
            if op == 2 && (closed.len() == common.len()) {
                continue;
            }
            let o = match op { 0 => Default::default(), 1 => common.clone(), _ => closed.clone() };
            let perms = self.lm_pairings(a, u, u2, &o);
            for pm in perms {
                match self.insert_head_in(a, u, u2, o.clone(), all_lm, None, &pm) {
                    Ok(t) => {
                        r = Ok(t);
                        break 'modes;
                    }
                    Err(e) => {
                        // prefer a reason from an attempt whose support was a
                        // pasting context (e.g. the side condition refused it)
                        let shape = |m: &str| m.contains("pasting") || m.contains("common shape");
                        match &first_err {
                            Some(f) if shape(f) && !shape(&e) => first_err = Some(e),
                            None => first_err = Some(e),
                            _ => {}
                        }
                    }
                }
            }
        }
        if r.is_err() {
            r = Err(first_err.unwrap_or_default());
        }
        r.map_err(|e| {
            if e.starts_with("no one-head") { e } else { format!("no one-head insertion for {} ⇝ {}: {}", self.pp(u), self.pp(u2), e) }
        })
    }

    /// One-head insertion with the given subterms kept whole (for a gap
    /// between vertical composites whose boundaries are composites: the
    /// factors and their boundaries become variables of the context).
    pub fn insert_head_coarse(&mut self, a: TyId, u: TmId, u2: TmId, coarse: std::collections::HashSet<TmId>) -> R<TmId> {
        let mut first_err: Option<String> = None;
        for all_lm in [true, false] {
            match self.insert_head_in(a, u, u2, coarse.clone(), all_lm, None, &HashMap::new()) {
                Ok(t) => return Ok(t),
                Err(e) => {
                    first_err.get_or_insert(e);
                }
            }
        }
        Err(first_err.unwrap_or_default())
    }

    /// `common` together with the maximal coherence subterms of the
    /// boundaries of the leaves (non-coherence subterms and the terms of
    /// `common`), closed under the same step for the new terms.
    fn boundary_closure(&mut self, u: TmId, u2: TmId, common: &std::collections::HashSet<TmId>) -> std::collections::HashSet<TmId> {
        let mut out = common.clone();
        let mut leaves = vec![];
        let mut seen = std::collections::HashSet::new();
        let mut st = vec![u, u2];
        while let Some(t) = st.pop() {
            if !seen.insert(t) {
                continue;
            }
            match self.st.tmd(t).clone() {
                Tm::Coh(h, a) if !common.contains(&t) && !self.is_mixed_head(h) => st.extend(a),
                _ => leaves.push(t),
            }
        }
        let mut todo = leaves;
        // terminates: a term enters `todo` only when it first enters `out`
        while let Some(t) = todo.pop() {
            let Ok(ty) = self.infer(t) else { continue };
            for b in self.bnd(ty) {
                let mut st = vec![b];
                while let Some(x) = st.pop() {
                    match self.st.tmd(x).clone() {
                        Tm::Coh(..) => {
                            if out.insert(x) {
                                todo.push(x);
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        // a coherence subterm of either side whose boundary is now kept
        // whole is kept whole too (its own type would rebuild the composite)
        if out.len() > common.len() {
            let mut subs = vec![];
            let mut seen = std::collections::HashSet::new();
            let mut st = vec![u, u2];
            while let Some(t) = st.pop() {
                if !seen.insert(t) {
                    continue;
                }
                if let Tm::Coh(_, a) = self.st.tmd(t).clone() {
                    if t != u && t != u2 {
                        subs.push(t);
                    }
                    st.extend(a);
                }
            }
            for t in subs {
                if out.contains(&t) {
                    continue;
                }
                let Ok(ty) = self.infer(t) else { continue };
                let bs = self.bnd(ty);
                if bs.iter().any(|b| out.contains(b)) {
                    out.insert(t);
                }
            }
        }
        out
    }

    /// the maximal coherence subterms of u that also occur in u′ (neither
    /// side itself)
    fn common_maximal(&mut self, u: TmId, u2: TmId) -> std::collections::HashSet<TmId> {
        // coherences over ≡ entries (|c|, c⁻¹, λ, ρ) are atoms here, as the
        // (DES) nodes they define were: neither kept whole nor entered
        let mut atoms = std::collections::HashSet::new();
        {
            let mut seen = std::collections::HashSet::new();
            let mut st = vec![u, u2];
            while let Some(t) = st.pop() {
                if !seen.insert(t) {
                    continue;
                }
                if let Tm::Coh(h, a) = self.st.tmd(t).clone() {
                    if self.is_mixed_head(h) {
                        atoms.insert(t);
                    } else {
                        st.extend(a);
                    }
                }
            }
        }
        fn subs(ck: &Checker, t: TmId, atoms: &std::collections::HashSet<TmId>, out: &mut std::collections::HashSet<TmId>) {
            if out.insert(t) && !atoms.contains(&t) {
                if let Tm::Coh(_, a) = ck.st.tmd(t) {
                    for x in a {
                        subs(ck, *x, atoms, out);
                    }
                }
            }
        }
        let mut s2 = std::collections::HashSet::new();
        subs(self, u2, &atoms, &mut s2);
        let mut out = std::collections::HashSet::new();
        fn walk(ck: &Checker, t: TmId, top: bool, s2: &std::collections::HashSet<TmId>, atoms: &std::collections::HashSet<TmId>, out: &mut std::collections::HashSet<TmId>) {
            if atoms.contains(&t) {
                return;
            }
            if let Tm::Coh(_, a) = ck.st.tmd(t) {
                if !top && s2.contains(&t) {
                    out.insert(t);
                    return;
                }
                for x in a {
                    walk(ck, *x, false, s2, atoms, out);
                }
            }
        }
        walk(self, u, true, &s2, &atoms, &mut out);
        out.remove(&u2);
        out
    }

    /// The pairings of repeated locally maximal leaves to try: the identity
    /// first, then every permutation per repeated term (product capped).
    fn lm_pairings(&mut self, a: TyId, u: TmId, u2: TmId, opaque: &std::collections::HashSet<TmId>) -> Vec<HashMap<TmId, Vec<usize>>> {
        const PERM_CAP: usize = 64;
        let id = vec![HashMap::new()];
        let mut au = AU { orig: HashMap::new(), vty: HashMap::new(), bind: HashMap::new(), eqs: vec![], lm: [vec![], vec![]], leaves: 0, opaque: opaque.clone() };
        if self.au_ty(&mut au, a).is_err() || self.au_tm(&mut au, u, Some(0)).is_err() || self.au_tm(&mut au, u2, Some(1)).is_err() {
            return id;
        }
        let count = |side: &Vec<(TmId, VarId)>| {
            let mut c: HashMap<TmId, usize> = HashMap::new();
            for (t, _) in side {
                *c.entry(*t).or_insert(0) += 1;
            }
            c
        };
        let (c0, c1) = (count(&au.lm[0]), count(&au.lm[1]));
        // a term occurring on both sides, at least twice on one of them:
        // which of its occurrences pair up is open (unequal counts arise
        // when two names of one cell meet, e.g. inv_l(t) and inv_r(t), both
        // |c_t⁻¹|). (t, m, n1): permutations of max(n0, n1) indices, the
        // first n1 used; an index ≥ n0 leaves that occurrence unpaired.
        let mut reps: Vec<(TmId, usize, usize)> = c0.iter().filter_map(|(t, k)| {
            let n1 = c1.get(t).copied().unwrap_or(0);
            if n1 >= 1 && (*k).max(n1) >= 2 { Some((*t, (*k).max(n1), n1)) } else { None }
        }).collect();
        reps.sort();
        fn perms(k: usize) -> Vec<Vec<usize>> {
            if k == 0 {
                return vec![vec![]];
            }
            let mut out = vec![];
            for p in perms(k - 1) {
                for i in 0..=p.len() {
                    let mut q = p.clone();
                    q.insert(i, k - 1);
                    out.push(q);
                }
            }
            out
        }
        let mut acc: Vec<HashMap<TmId, Vec<usize>>> = id;
        for (t, m, n1) in reps {
            let mut ps: Vec<Vec<usize>> = perms(m.min(5)).into_iter().map(|p| p[..n1.min(p.len())].to_vec()).collect();
            ps.sort(); // the identity first
            ps.dedup();
            let mut next = vec![];
            for mm in &acc {
                for p in &ps {
                    if next.len() >= PERM_CAP {
                        break;
                    }
                    let mut m2 = mm.clone();
                    m2.insert(t, p.clone());
                    next.push(m2);
                }
            }
            acc = next;
        }
        acc
    }

    /// The congruence cell C[c] : C[a] → C[b] of a cell c : a → b at the
    /// occurrences of the variable x in ux = C[x] (uy = C[y]): one head
    /// coh_Δ(C̃[x̃] → C̃[ỹ]) with Δ the generalisation of C plus x̃, ỹ and a
    /// cell variable μ : x̃ → ỹ, applied to σ, a, b, c. An operation-case
    /// head (dim of its type = dim Δ); the kernel's side condition decides
    /// it, which is where Gray direction is checked (rewrite.rs).
    pub fn cong_head(&mut self, ty: TyId, ux: TmId, uy: TmId, x: TmId, y: TmId, a: TmId, b: TmId, c: TmId) -> R<TmId> {
        self.cong_head_in(ty, ux, uy, x, y, a, b, c, None)
    }

    /// As `cong_head`; with `coarse`, those subterms are kept whole (a
    /// vertical composite's arguments, so that its factors and their
    /// boundaries are variables of Δ: the hom-level whiskering).
    pub fn cong_head_in(&mut self, ty: TyId, ux: TmId, uy: TmId, x: TmId, y: TmId, a: TmId, b: TmId, c: TmId, coarse: Option<std::collections::HashSet<TmId>>) -> R<TmId> {
        let common = match &coarse {
            Some(cs) => cs.clone(),
            None => self.common_maximal(ux, uy),
        };
        let mut first_err: Option<String> = None;
        let modes: &[(bool, bool)] = if coarse.is_some() { &[(true, true), (true, false)] } else { &[(false, true), (false, false), (true, true), (true, false)] };
        for &(op, all_lm) in modes {
            if op && common.is_empty() {
                continue;
            }
            let o = if op { common.clone() } else { Default::default() };
            match self.insert_head_in(ty, ux, uy, o, all_lm, Some((x, y, a, b, c)), &HashMap::new()) {
                Ok(t) => return Ok(t),
                Err(e) => {
                    first_err.get_or_insert(e);
                }
            }
        }
        Err(first_err.unwrap_or_default())
    }

    fn insert_head_in(
        &mut self,
        a: TyId,
        u: TmId,
        u2: TmId,
        opaque: std::collections::HashSet<TmId>,
        all_lm: bool,
        extra: Option<(TmId, TmId, TmId, TmId, TmId)>,
        pm: &HashMap<TmId, Vec<usize>>,
    ) -> R<TmId> {
        let mut au = AU { orig: HashMap::new(), vty: HashMap::new(), bind: HashMap::new(), eqs: vec![], lm: [vec![], vec![]], leaves: 0, opaque };
        let ga = self.au_ty(&mut au, a)?;
        let gu = self.au_tm(&mut au, u, Some(0))?;
        let gu2 = self.au_tm(&mut au, u2, Some(1))?;
        let t1 = self.au_type_of(&au, gu);
        let t2 = self.au_type_of(&au, gu2);
        au.eqs.push((t1, ga));
        au.eqs.push((t2, ga));
        // typing constraints first
        let eqs = std::mem::take(&mut au.eqs);
        for (x, y) in eqs.clone() {
            self.au_unify_ty(&mut au, x, y)?;
        }
        // boundary variables: those occurring in a leaf's (resolved) type
        let mut bvars: Vec<VarId> = vec![];
        if !all_lm {
            let vs: Vec<VarId> = au.vty.keys().copied().collect();
            for v in vs {
                let t = self.au_resolve_ty(&au, au.vty[&v]);
                self.au_vars_ty(t, &mut bvars);
            }
        }
        // locally maximal leaves correspond by term and order of occurrence
        let mut seen: HashMap<TmId, Vec<VarId>> = HashMap::new();
        for (t, v) in au.lm[0].clone() {
            seen.entry(t).or_default().push(v);
        }
        let mut k: HashMap<TmId, usize> = HashMap::new();
        for (t, v) in au.lm[1].clone() {
            let i = k.entry(t).or_insert(0);
            let pi = pm.get(&t).and_then(|p| p.get(*i).copied()).unwrap_or(*i);
            if let Some(w) = seen.get(&t).and_then(|ws| ws.get(pi)) {
                let (wt, vt) = (self.st.var(*w), self.st.var(v));
                if !all_lm {
                    let (rw, rv) = (self.au_walk(&au, wt), self.au_walk(&au, vt));
                    let isb = |x: TmId| matches!(self.st.tmd(x), Tm::Var(y) if bvars.contains(y));
                    if isb(rw) || isb(rv) {
                        *i += 1;
                        continue;
                    }
                }
                self.au_unify_tm(&mut au, wt, vt)?;
            }
            *i += 1;
        }
        // congruence: all occurrences of x are one variable, of y another
        let mut xy: Option<(TmId, TmId)> = None;
        if let Some((x, y, _, _, _)) = extra {
            let mut rep = [None, None];
            for (k, z) in [x, y].into_iter().enumerate() {
                let ls: Vec<VarId> = au.orig.iter().filter(|(_, t)| **t == z).map(|(v, _)| *v).collect();
                if ls.is_empty() {
                    return Err("the rewritten position does not occur".into());
                }
                let l0 = self.st.var(ls[0]);
                for v in &ls[1..] {
                    let lv = self.st.var(*v);
                    self.au_unify_tm(&mut au, l0, lv)?;
                }
                rep[k] = Some(l0);
            }
            xy = Some((rep[0].unwrap(), rep[1].unwrap()));
        }
        let ga = self.au_resolve_ty(&au, ga);
        let gu = self.au_resolve_tm(&au, gu);
        let gu2 = self.au_resolve_tm(&au, gu2);
        // the variables of Δ: those of the head's type, closed under types
        let mut vars = vec![];
        self.au_vars_ty(ga, &mut vars);
        self.au_vars(gu, &mut vars);
        self.au_vars(gu2, &mut vars);
        if let Some((rx, ry)) = xy {
            let rx = self.au_resolve_tm(&au, rx);
            let ry = self.au_resolve_tm(&au, ry);
            let (Tm::Var(vx), Tm::Var(_)) = (self.st.tmd(rx).clone(), self.st.tmd(ry).clone()) else {
                return Err("the rewritten position was identified with a composite".into());
            };
            let bt = self.au_resolve_ty(&au, au.vty[&vx]);
            let mty = self.st.arr(bt, rx, ry);
            let m = self.st.fresh_var("μ", mty, Marks::default());
            au.orig.insert(m, extra.unwrap().4);
            au.vty.insert(m, mty);
            vars.push(m);
        }
        let mut gty = vec![];
        let mut i = 0;
        while i < vars.len() {
            let t = au.vty[&vars[i]];
            let t = self.au_resolve_ty(&au, t);
            self.au_vars_ty(t, &mut vars);
            gty.push(t);
            i += 1;
        }
        let order = self.fm_order(&vars, &gty)?;
        let mut map: HashMap<VarId, TmId> = HashMap::new();
        let mut es = vec![];
        for (k, &i) in order.iter().enumerate() {
            let mut memo = HashMap::new();
            let lty = self.st.subst_ty(gty[i], &map, &mut memo);
            es.push(Entry { ty: lty, marks: Marks::default() });
            let l = self.st.lvl(k as u32);
            map.insert(vars[i], l);
        }
        let mut memo = HashMap::new();
        let hty0 = self.st.arr(ga, gu, gu2);
        let hty = self.st.subst_ty(hty0, &map, &mut memo);
        let h = self.mk_head(es, hty, if extra.is_some() { "cong" } else { "ins" });
        self.check_head(h)?;
        self.cnt.inserted += 1;
        self.inserted_heads.insert(h);
        let args: Vec<TmId> = order
            .iter()
            .map(|&i| {
                let o = au.orig[&vars[i]];
                match extra {
                    Some((x, _, a, _, _)) if o == x => a,
                    Some((_, y, _, b, _)) if o == y => b,
                    _ => o,
                }
            })
            .collect();
        Ok(self.st.tm(Tm::Coh(h, args)))
    }

    /// The boundary of a type as a substitution into a sphere: B = (x₀ → y₀ → …).
    fn bnd(&mut self, b: TyId) -> Vec<TmId> {
        match self.st.tyv(b) {
            Ty::Multi(..) | Ty::Eqv(..) | Ty::Gap(..) => vec![],
            Ty::Star => vec![],
            Ty::Arr(c, x, y) => {
                let mut v = self.bnd(c);
                v.push(x);
                v.push(y);
                v
            }
        }
    }

    /// The binary composite of (k+1)-cells f : a → b, g : b → c in the k-cell type b0.
    fn compose(&mut self, b0: TyId, a: TmId, b: TmId, f: TmId, c: TmId, gg: TmId) -> TmId {
        let k = self.st.ty_dim(b0);
        let h = self.comp_head(k);
        let mut args = self.bnd(b0);
        args.extend([a, b, f, c, gg]);
        self.st.tm(Tm::Coh(h, args))
    }

    /// The whisker head of height i ≥ 1 along the k-boundary: by w : p′ → p
    /// on the left or w : q → q′ on the right, of a cell x at height i over
    /// p → q (height 1: x : p → q itself, the composite comp_k). Its context
    /// is the sphere of the k-cell type, p′ p w q (left) or p q (right), the
    /// tower s₁ u₁ … s_{i−1} u_{i−1}, x, and then q′ w (right).
    pub(crate) fn whisk_head(&mut self, k: u32, i: u32, left: bool) -> HeadId {
        if i == 1 {
            return self.comp_head(k);
        }
        let tk = self.kcell_ty_pub(k);
        let e = |ty: TyId| Entry { ty, marks: Marks::default() };
        let l = |me: &mut Checker, j: u32| me.st.lvl(j);
        let mut es = self.sphere_pub(k);
        let sph: Vec<TmId> = (0..2 * k).map(|j| self.st.lvl(j)).collect();
        let b0 = 2 * k;
        // the fixed part and the tower
        let (pre, tower0, p_, q_) = if left {
            let (pp, p_, a, q_) = (l(self, b0), l(self, b0 + 1), l(self, b0 + 2), l(self, b0 + 3));
            let aty = self.st.arr(tk, pp, p_);
            for ty in [tk, tk, aty, tk] {
                es.push(e(ty));
            }
            (vec![pp, p_, a, q_], b0 + 4, p_, q_)
        } else {
            let (p_, q_) = (l(self, b0), l(self, b0 + 1));
            es.push(e(tk));
            es.push(e(tk));
            (vec![p_, q_], b0 + 2, p_, q_)
        };
        // s_j, u_j at tower0 + 2(j−1), j < i; x at tower0 + 2(i−1)
        let mut below = tk;
        let (mut bs, mut bu) = (p_, q_);
        let mut tow = vec![];
        for j in 1..i {
            let (sj, uj) = (l(self, tower0 + 2 * (j - 1)), l(self, tower0 + 2 * (j - 1) + 1));
            let ty = self.st.arr(below, bs, bu);
            es.push(e(ty));
            es.push(e(ty));
            tow.push((sj, uj));
            below = ty;
            bs = sj;
            bu = uj;
        }
        let xl = tower0 + 2 * (i - 1);
        let xty = self.st.arr(below, bs, bu);
        es.push(e(xty));
        let post = if left {
            vec![]
        } else {
            let (qq, bb) = (l(self, xl + 1), l(self, xl + 2));
            let bty = self.st.arr(tk, q_, qq);
            es.push(e(tk));
            es.push(e(bty));
            vec![qq, bb]
        };
        // W_j(y) for y at height j: the head of height j applied to the
        // prefix of the tower below y
        let mut wty = if left { self.st.arr(tk, pre[0], q_) } else { self.st.arr(tk, p_, post[0]) };
        let mut wpair = (TmId::MAX, TmId::MAX);
        for j in 1..i {
            let hj = self.whisk_head(k, j, left);
            let mut base = sph.clone();
            base.extend(pre.iter().copied());
            for (a, b) in &tow[..(j - 1) as usize] {
                base.push(*a);
                base.push(*b);
            }
            let (sj, uj) = tow[(j - 1) as usize];
            let mk = |me: &mut Checker, y: TmId| {
                let mut a = base.clone();
                a.push(y);
                a.extend(post.iter().copied());
                me.st.tm(Tm::Coh(hj, a))
            };
            let ws = mk(self, sj);
            let wu = mk(self, uj);
            if j > 1 {
                wty = self.st.arr(wty, wpair.0, wpair.1);
            }
            wpair = (ws, wu);
        }
        let ty = self.st.arr(wty, wpair.0, wpair.1);
        self.mk_head(es, ty, if left { "whiskLk" } else { "whiskRk" })
    }

    /// Whisker a cell t at height ≥ 2 over p → q (p, q of the k-cell type
    /// c) by a (k+1)-cell w along the k-boundary: on the left (w : p′ → p)
    /// or on the right (w : q → q′). The head is the whisker over its
    /// pasting context (operation case), checked by the kernel like any head.
    pub(crate) fn whisk_low(&mut self, c: TyId, w: TmId, t: TmId, left: bool) -> R<TmId> {
        let k = self.st.ty_dim(c);
        // t's tower down to p → q
        let mut tow = vec![];
        let mut a = self.infer(t)?;
        let (p, q) = loop {
            match self.st.tyv(a) {
                Ty::Arr(b, s0, u0) if b == c => break (s0, u0),
                Ty::Arr(b, s0, u0) | Ty::Gap(_, b, s0, u0) => {
                    tow.push((s0, u0));
                    a = b;
                }
                _ => return Err("internal: whiskering a cell not over the given type".into()),
            }
        };
        tow.reverse();
        let i = tow.len() as u32 + 1;
        let tw = self.infer(w)?;
        let (w0, w1) = match self.st.tyv(tw) {
            Ty::Arr(_, x, y) => (x, y),
            _ => return Err("internal: whiskering by a non-cell".into()),
        };
        let h = self.whisk_head(k, i, left);
        let mut args = self.bnd(c);
        if left {
            args.extend([w0, p, w, q]);
        } else {
            args.extend([p, q]);
        }
        for (s0, u0) in tow {
            args.push(s0);
            args.push(u0);
        }
        args.push(t);
        if !left {
            args.extend([w1, w]);
        }
        let r = self.st.tm(Tm::Coh(h, args));
        self.infer(r)?;
        Ok(r)
    }

    /// T₁ under a binder: Λ on cells, Λ(W; γ) : Λ(W; c₁) → Λ(W; c₂), wanted
    /// at Λ(W; d₁) → Λ(W; d₂). The ends Λ(W; d) are opaque to insertion
    /// outside, so the gap is closed inside: for an initial model, γ is
    /// coerced to d₁ → d₂ under the binder (over the generic model); for a
    /// limit, each component is coerced to the type it has over the wanted
    /// cones, the object entries first, then the arrow entries, whose types
    /// mention the new object components. None when t is not Λ on cells or
    /// the wanted ends are not Λ terms of the same former and apex.
    fn coerce_under(&mut self, t: TmId, have: TyId, want: TyId) -> R<Option<TmId>> {
        if let Some((b, w, _, _, m)) = self.cone_lamc_of.get(&t).cloned() {
            // Λ on cells into a cone: each leg coerced to the wanted ends
            let (Ty::Arr(base, _, _), Ty::Arr(base2, l1, l2)) = (self.st.tyv(have), self.st.tyv(want)) else { return Ok(None) };
            if base != base2 {
                return Ok(None);
            }
            let ends = |me: &Checker, l: TmId| match me.st.tmd(l).clone() {
                Tm::Sg(SgK::Lift(0), b2, sg) if b2 == b && sg.first() == Some(&w) => Some(sg[1..].to_vec()),
                _ => None,
            };
            let (Some(d1), Some(d2)) = (ends(self, l1), ends(self, l2)) else { return Ok(None) };
            if d1.len() != m.len() || d2.len() != m.len() {
                return Ok(None);
            }
            // the legs first; an arrow component's type (into a cone with
            // arrows) mentions the new components at its ends
            let k = m.len();
            let mut m2: Vec<Option<TmId>> = vec![None; k];
            let mut order: Vec<usize> = (0..k).filter(|&j| self.cone_legs_at(b, j + 1).is_some()).collect();
            let arrows = order.len() < k;
            order.extend((0..k).filter(|&j| self.cone_legs_at(b, j + 1).is_none()));
            for j in order {
                let got = self.infer(m[j])?;
                let Some(exp) = self.ac_lamc_entry_ty(b, &d1, &d2, &m2, j)? else { return Ok(None) };
                m2[j] = Some(self.coerce(m[j], got, exp)?);
            }
            let m2: Vec<TmId> = m2.into_iter().map(|x| x.unwrap()).collect();
            if arrows {
                return Ok(Some(self.ac_lamc(b, w, &d1, &d2, &m2)?));
            }
            return Ok(Some(self.cone_lamc(b, w, &d1, &d2, &m2)?));
        }
        let Tm::LamC(b, w, c) = self.st.tmd(t).clone() else { return Ok(None) };
        let (Ty::Arr(base, _, _), Ty::Arr(base2, l1, l2)) = (self.st.tyv(have), self.st.tyv(want)) else {
            return Ok(None);
        };
        if base != base2 {
            return Ok(None);
        }
        let ends = |me: &Checker, l: TmId| match me.st.tmd(l).clone() {
            Tm::Lam(b2, w2, d) if b2 == b && w2 == w => Some(d),
            _ => None,
        };
        let (Some(d1), Some(d2)) = (ends(self, l1), ends(self, l2)) else { return Ok(None) };
        match self.st.breps.get(b).clone() {
            Brep::Sig(..) => return Ok(None),
            Brep::Mu(_) => {
                if c.len() != 1 || d1.len() != 1 || d2.len() != 1 {
                    return Ok(None);
                }
                let gens = self.brep_gens[&b].clone();
                let gt = self.gens_tm(b)?;
                let g = self.st.open_tm(c[0], &gt);
                let tg = self.infer(g)?;
                let (gb, _, _) = match self.st.tyv(tg) {
                    Ty::Arr(x, y, z) => (x, y, z),
                    _ => return Ok(None),
                };
                let e1 = self.st.open_tm(d1[0], &gt);
                let e2 = self.st.open_tm(d2[0], &gt);
                let wt = self.st.arr(gb, e1, e2);
                let g2 = self.coerce(g, tg, wt)?;
                let body = self.st.close_tm(g2, &gens);
                let r = self.st.tm(Tm::LamC(b, w, vec![body]));
                Ok(Some(r))
            }
            Brep::Lim(ctx, _th) => {
                let es = self.st.ctxs.get(ctx).clone();
                let n = es.len();
                if c.len() != 3 * n || d1.len() != n || d2.len() != n {
                    return Ok(None);
                }
                let mut m: Vec<TmId> = c[2 * n..].to_vec();
                for j in self.lamc_order(b) {
                    let Some(exp) = self.lamc_entry_ty(b, w, &d1, &d2, &m, j)? else { return Ok(None) };
                    let got = self.infer(m[j])?;
                    m[j] = self.coerce(m[j], got, exp)?;
                }
                let mut args = d1.clone();
                args.extend(d2.iter().copied());
                args.extend(m);
                let r = self.st.tm(Tm::LamC(b, w, args));
                Ok(Some(r))
            }

        }
    }

    /// The entries of a limit's diagram, objects first, then arrows: the
    /// order in which Λ on cells' components get their types (an arrow
    /// entry's type mentions the components at its ends).
    pub fn lamc_order(&mut self, b: BrepId) -> Vec<usize> {
        let Brep::Lim(ctx, _) = self.st.breps.get(b).clone() else { return vec![] };
        let es = self.st.ctxs.get(ctx).clone();
        let mut o: Vec<usize> = (0..es.len()).filter(|&j| matches!(self.st.tyv(es[j].ty), Ty::Star)).collect();
        o.extend((0..es.len()).filter(|&j| !matches!(self.st.tyv(es[j].ty), Ty::Star)));
        o
    }

    /// The type of component j of Λ on cells over a limit with cones c₁, c₂
    /// and components m (those of the entries at j's ends already set), as
    /// the kernel's (Λ on cells) rule states it. None at an entry the rule
    /// has no case for (a cell or multimap entry).
    pub fn lamc_entry_ty(&mut self, b: BrepId, w: TmId, c1: &[TmId], c2: &[TmId], m: &[TmId], j: usize) -> R<Option<TyId>> {
        let Brep::Lim(ctx, th) = self.st.breps.get(b).clone() else { return Ok(None) };
        let es = self.st.ctxs.get(ctx).clone();
        Ok(match self.st.tyv(es[j].ty) {
            Ty::Star => {
                let bt = self.map_ty(w, th[j]);
                Some(self.st.arr(bt, c1[j], c2[j]))
            }
            Ty::Arr(a, x, y) if a == self.st.star => {
                let (xi, yi) = (self.lvl_idx(x)? as usize, self.lvl_idx(y)? as usize);
                if xi >= m.len() || yi >= m.len() {
                    return Ok(None);
                }
                let wr = self.whisk_r(m[xi], th[j])?;
                let l = self.comp(c1[j], wr)?;
                let r = self.comp(m[yi], c2[j])?;
                let tl = self.infer(l)?;
                Some(self.st.arr(tl, l, r))
            }
            _ => None,
        })
    }

    /// A cell type's boundary from the bottom: (type, source, target) of
    /// the 1-cells, then of the 2-cells, …, up to the top.
    fn tower(&mut self, a: TyId) -> Vec<(TyId, TmId, TmId)> {
        let mut out = vec![];
        let mut a = a;
        while let Ty::Arr(b, s0, u0) = self.st.tyv(a) {
            out.push((b, s0, u0));
            a = b;
        }
        out.reverse();
        out
    }

    /// Close a gap at the top boundary of t's type: t : have, wanted at `want`.
    pub fn coerce(&mut self, t: TmId, have: TyId, want: TyId) -> R<TmId> {
        if have == want {
            return Ok(t);
        }
        if let Some(r) = self.coerce_under(t, have, want)? {
            return Ok(r);
        }
        match (self.st.tyv(have), self.st.tyv(want)) {
            (Ty::Arr(b, s, u), Ty::Arr(b2, s2, u2)) if b == b2 => {
                let mut r = t;
                if s != s2 {
                    let p = self.insert_head(b, s2, s)?;
                    r = self.compose(b, s2, s, p, u, r);
                }
                if u != u2 {
                    let q = self.insert_head(b, u, u2)?;
                    r = self.compose(b, s2, u, r, u2, q);
                }
                Ok(r)
            }
            (Ty::Arr(_, _, _), Ty::Arr(_, _, _)) => {
                // Theorem B's whiskering recursion: at the lowest level where
                // the boundaries differ (cells p, q of a type c wanted at p′,
                // q′), whisker t by inserted α : p′ → p and β : q → q′ along
                // c's boundary, then recurse on the new type
                let (ch, cw) = (self.tower(have), self.tower(want));
                if ch.len() != cw.len() {
                    return Err(format!("dimension mismatch: {} against {}", self.pp_ty(have), self.pp_ty(want)));
                }
                let Some(lv) = (0..ch.len()).find(|&j| ch[j] != cw[j]) else {
                    return Err("internal: equal towers of different types".into());
                };
                let (c, p, q) = ch[lv];
                let (c2, p2, q2) = cw[lv];
                if c != c2 {
                    return Err("internal: a lower difference was missed".into());
                }
                let mut r = t;
                if p != p2 {
                    let al = self.insert_head(c, p2, p)?;
                    r = self.whisk_low(c, al, r, true)?;
                }
                if q != q2 {
                    let be = self.insert_head(c, q, q2)?;
                    r = self.whisk_low(c, be, r, false)?;
                }
                let have2 = self.infer(r)?;
                if have2 == have {
                    return Err("internal: whiskering did not change the type".into());
                }
                self.coerce(r, have2, want)
            }
            _ => Err(format!("dimension mismatch: {} against {}", self.pp_ty(have), self.pp_ty(want))),
        }
    }
}
