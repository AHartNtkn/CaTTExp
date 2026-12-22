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
            Tm::Coh(h, args) if !au.opaque.contains(&t) => {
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
            Ty::Multi(..) => Err("multimap types: no insertion".into()),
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
            Ty::Multi(..) => a,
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
                Tm::Coh(_, a) if !common.contains(&t) => st.extend(a),
                _ => leaves.push(t),
            }
        }
        let mut todo = leaves;
        let mut rounds = 0;
        while let Some(t) = todo.pop() {
            rounds += 1;
            if rounds > 10_000 {
                break;
            }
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
    fn common_maximal(&self, u: TmId, u2: TmId) -> std::collections::HashSet<TmId> {
        fn subs(ck: &Checker, t: TmId, out: &mut std::collections::HashSet<TmId>) {
            if out.insert(t) {
                if let Tm::Coh(_, a) = ck.st.tmd(t) {
                    for x in a {
                        subs(ck, *x, out);
                    }
                }
            }
        }
        let mut s2 = std::collections::HashSet::new();
        subs(self, u2, &mut s2);
        let mut out = std::collections::HashSet::new();
        fn walk(ck: &Checker, t: TmId, top: bool, s2: &std::collections::HashSet<TmId>, out: &mut std::collections::HashSet<TmId>) {
            if let Tm::Coh(_, a) = ck.st.tmd(t) {
                if !top && s2.contains(&t) {
                    out.insert(t);
                    return;
                }
                for x in a {
                    walk(ck, *x, false, s2, out);
                }
            }
        }
        walk(self, u, true, &s2, &mut out);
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
        let mut reps: Vec<(TmId, usize)> = c0.iter().filter_map(|(t, k)| {
            let k = (*k).min(c1.get(t).copied().unwrap_or(0));
            if k >= 2 { Some((*t, k)) } else { None }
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
        for (t, k) in reps {
            let mut ps = perms(k.min(5));
            ps.sort(); // the identity first
            let mut next = vec![];
            for m in &acc {
                for p in &ps {
                    if next.len() >= PERM_CAP {
                        break;
                    }
                    let mut m2 = m.clone();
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
            Ty::Multi(..) => vec![],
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

    /// Whisker a (k+2)-cell t : s → u (s, u : p → q of the k-cell type c) by
    /// a (k+1)-cell w along the k-boundary: on the left (w : p′ → p) to
    /// w ; s → w ; u, or on the right (w : q → q′) to s ; w → u ; w. The
    /// head is the whisker over its pasting context (operation case),
    /// checked by the kernel like any head.
    fn whisk_low(&mut self, c: TyId, w: TmId, t: TmId, left: bool) -> R<TmId> {
        let k = self.st.ty_dim(c);
        let tk = self.kcell_ty_pub(k);
        let ch = self.comp_head(k);
        let sph: Vec<TmId> = (0..2 * k).map(|i| self.st.lvl(i)).collect();
        let l = |me: &mut Checker, i: u32| me.st.lvl(2 * k + i);
        let e = |ty: TyId| Entry { ty, marks: Marks::default() };
        let mut es = self.sphere_pub(k);
        let tt = self.infer(t)?;
        let (sty, s0, u0) = match self.st.tyv(tt) {
            Ty::Arr(b, s0, u0) => (b, s0, u0),
            _ => return Err("internal: whiskering a non-cell".into()),
        };
        let (_, p, q) = match self.st.tyv(sty) {
            Ty::Arr(_, p, q) => ((), p, q),
            _ => return Err("internal: whiskering below dimension 2".into()),
        };
        let tw = self.infer(w)?;
        let (_, w0, w1) = match self.st.tyv(tw) {
            Ty::Arr(b, x, y) => (b, x, y),
            _ => return Err("internal: whiskering by a non-cell".into()),
        };
        let args;
        let ty;
        if left {
            // p′ p α q s u t
            let (pp, p_, a, q_, s_, u_) = (l(self, 0), l(self, 1), l(self, 2), l(self, 3), l(self, 4), l(self, 5));
            let aty = self.st.arr(tk, pp, p_);
            let sty2 = self.st.arr(tk, p_, q_);
            let tty = self.st.arr(sty2, s_, u_);
            for ty in [tk, tk, aty, tk, sty2, sty2, tty] {
                es.push(e(ty));
            }
            let mut ca = sph.clone();
            ca.extend([pp, p_, a, q_, s_]);
            let as_ = self.st.tm(Tm::Coh(ch, ca.clone()));
            ca.pop();
            ca.push(u_);
            let au = self.st.tm(Tm::Coh(ch, ca));
            let b = self.st.arr(tk, pp, q_);
            ty = self.st.arr(b, as_, au);
            let mut a2 = self.bnd(c);
            a2.extend([w0, p, w, q, s0, u0, t]);
            args = a2;
        } else {
            // p q s u t q′ β
            let (p_, q_, s_, u_, qq, bb) = (l(self, 0), l(self, 1), l(self, 2), l(self, 3), l(self, 5), l(self, 6));
            let sty2 = self.st.arr(tk, p_, q_);
            let tty = self.st.arr(sty2, s_, u_);
            let bty = self.st.arr(tk, q_, qq);
            for ty in [tk, tk, sty2, sty2, tty, tk, bty] {
                es.push(e(ty));
            }
            let mut ca = sph.clone();
            ca.extend([p_, q_, s_, qq, bb]);
            let sb = self.st.tm(Tm::Coh(ch, ca.clone()));
            ca[2 * k as usize + 2] = u_;
            let ub = self.st.tm(Tm::Coh(ch, ca));
            let b = self.st.arr(tk, p_, qq);
            ty = self.st.arr(b, sb, ub);
            let mut a2 = self.bnd(c);
            a2.extend([p, q, s0, u0, t, w1, w]);
            args = a2;
        }
        let h = self.mk_head(es, ty, if left { "whiskLk" } else { "whiskRk" });
        let r = self.st.tm(Tm::Coh(h, args));
        self.infer(r)?;
        Ok(r)
    }

    /// Close a gap at the top boundary of t's type: t : have, wanted at `want`.
    pub fn coerce(&mut self, t: TmId, have: TyId, want: TyId) -> R<TmId> {
        if have == want {
            return Ok(t);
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
            (Ty::Arr(b, _, _), Ty::Arr(b2, _, _)) => {
                // Theorem B's whiskering recursion, one level: t's boundary
                // cells s, u : p → q and the wanted ones over p′ → q′ (same
                // type below); whisker t by inserted α : p′ → p and
                // β : q → q′, then close the remaining top-boundary gap
                match (self.st.tyv(b), self.st.tyv(b2)) {
                    (Ty::Arr(c, p, q), Ty::Arr(c2, p2, q2)) if c == c2 => {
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
                        self.coerce(r, have2, want)
                    }
                    _ => Err(format!(
                        "the types differ two or more levels below the top boundary ({} against {}); insertion whiskers one level down only",
                        self.pp_ty(have),
                        self.pp_ty(want)
                    )),
                }
            }
            _ => Err(format!("dimension mismatch: {} against {}", self.pp_ty(have), self.pp_ty(want))),
        }
    }
}
