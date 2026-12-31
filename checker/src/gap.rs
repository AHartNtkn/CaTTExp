//! One coherence for a gap, over any context that (coh) accepts: an
//! UNTRUSTED producer, beside insert.rs (S73, notes/surface-producers.md §6).
//! `insert.rs` generalises a gap between cells of type → over a globular
//! context. Here the goal may be of type ≡, → or →[g], and the
//! generalisation keeps every operation that a coherence may contain:
//! coherences over ≡ entries (|c|, c⁻¹, composites of ≡), coherences over
//! planar contexts, planar substitution and lists. What is left as a leaf
//! (variables, names, formers) is a variable of the context.
//!
//! A gap may be closed with the help of given cells (`hints`): they are
//! entries of the context too. With hints c : a ≡ b the head is the
//! congruence C[a] ≡ C[b], or the composite of c with coherences on both
//! sides: after the contraction of c there is only a coherence left.
//!
//! The order of the entries and the displayed contraction are chosen here
//! and verified by the kernel (`contract_head`, `check_head`), and the
//! result is inferred again and compared with the goal. A wrong choice is
//! refused, never accepted.

use crate::check::Checker;
use crate::fxmap::{HashMap, HashSet, New};
use crate::syntax::*;

type R<T> = Result<T, String>;

/// The kind of the wanted cell
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Goal {
    Eqv,
    /// → or, with a number, →[g] between multimaps
    Arr(Option<u32>),
}

/// How occurrences of one leaf are identified before the types are solved.
/// Without identification the context is the most general one (needed for
/// loops f : x → x); a cell c with its inverse c⁻¹ needs one variable.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Merge {
    None,
    Eqv,
    Cells,
}

struct G {
    orig: HashMap<VarId, TmId>,
    vty: HashMap<VarId, TyId>,
    bind: HashMap<VarId, TmId>,
    eq_ty: Vec<(TyId, TyId)>,
    eq_tm: Vec<(TmId, TmId)>,
    /// leaves at locally maximal places: left, right
    lm: [Vec<(TmId, VarId)>; 2],
    /// subterms kept whole
    opaque: HashSet<TmId>,
    /// planar substitution is taken apart, and lists and gaps are kept. If
    /// not, a list is one object and the instance is of a globular coherence
    open: bool,
    leaves: usize,
}

const MAX_LEAVES: usize = 1024;
/// attempts for one gap; each is one generalisation and one kernel check
const MAX_TRIES: usize = 96;

impl Checker {
    /// places of a head's context that no other entry's type mentions
    fn gap_lm(&mut self, h: HeadId) -> Vec<bool> {
        let es = self.st.ctxs.get(self.st.heads.get(h).ctx).clone();
        let mut used = vec![false; es.len()];
        for e in &es {
            let mut memo = HashMap::new();
            self.st.map_ty(e.ty, 0, &mut |_, n, _| {
                if let Tm::Lvl(i) = n {
                    used[*i as usize] = true;
                }
                None
            }, &mut memo);
        }
        used.iter().map(|u| !u).collect()
    }

    fn gap_leaf(&mut self, g: &mut G, t: TmId) -> R<TmId> {
        g.leaves += 1;
        if g.leaves > MAX_LEAVES {
            return Err("the gap is too large for the one-head search".into());
        }
        if matches!(self.st.tmd(t), Tm::Lvl(_) | Tm::BVar(..)) {
            return Err("gaps under a binder are not supported".into());
        }
        let ty = self.infer(t)?;
        let gty = self.gap_ty(g, ty)?;
        let v = self.st.fresh_var("ι", gty);
        g.orig.insert(v, t);
        g.vty.insert(v, gty);
        Ok(self.st.var(v))
    }

    fn gap_tm(&mut self, g: &mut G, t: TmId, lm: Option<usize>) -> R<TmId> {
        if !g.opaque.contains(&t) {
            match self.st.tmd(t).clone() {
                Tm::Coh(h, args) => {
                    let lmp = self.gap_lm(h);
                    let mut ga = vec![];
                    for (j, a) in args.iter().enumerate() {
                        ga.push(self.gap_tm(g, *a, if lmp[j] { lm } else { None })?);
                    }
                    let es = self.st.ctxs.get(self.st.heads.get(h).ctx).clone();
                    let gp = self.gap_of_args(g, h, &ga);
                    for (j, e) in es.iter().enumerate() {
                        let mut want = self.st.inst_ty(e.ty, &ga);
                        if let Some(n) = gp {
                            want = self.regap(want, n);
                        }
                        let have = self.gap_type_of(g, ga[j])?;
                        g.eq_ty.push((have, want));
                    }
                    return Ok(self.st.tm(Tm::Coh(h, ga)));
                }
                Tm::MM(Mm::Comp, args) if g.open => {
                    let mut ga = vec![];
                    for a in &args {
                        ga.push(self.gap_tm(g, *a, lm)?);
                    }
                    let mut outs = vec![];
                    for a in &ga {
                        let ta = self.gap_type_of(g, *a)?;
                        outs.push(self.gap_word(ta).ok_or("not an operation or a cell of one")?);
                    }
                    if outs[0].0.len() != ga.len() - 1 {
                        return Err("a planar substitution with a wrong number of arguments".into());
                    }
                    for j in 1..ga.len() {
                        g.eq_tm.push((outs[j].1, outs[0].0[j - 1]));
                    }
                    return Ok(self.st.tm(Tm::MM(Mm::Comp, ga)));
                }
                Tm::MM(k @ (Mm::Slot | Mm::Lst), args) if g.open => {
                    let ga = args.iter().map(|a| self.gap_tm(g, *a, None)).collect::<R<Vec<_>>>()?;
                    return Ok(self.st.tm(Tm::MM(k, ga)));
                }
                _ => {}
            }
        }
        let v = self.gap_leaf(g, t)?;
        if let (Some(side), Tm::Var(x)) = (lm, self.st.tmd(v).clone()) {
            g.lm[side].push((t, x));
        }
        Ok(v)
    }

    fn gap_ty(&mut self, g: &mut G, a: TyId) -> R<TyId> {
        let (b, s, u) = match self.st.tyd(a).clone() {
            Ty::Star => return Ok(a),
            Ty::Multi(..) => return Err("internal: a multimap type is an arrow out of a list".into()),
            Ty::Arr(b, s, u) | Ty::Eqv(b, s, u) | Ty::Gap(_, b, s, u) => (b, s, u),
        };
        let b2 = self.gap_ty(g, b)?;
        let s2 = self.gap_tm(g, s, None)?;
        let u2 = self.gap_tm(g, u, None)?;
        let ts = self.gap_type_of(g, s2)?;
        let tu = self.gap_type_of(g, u2)?;
        g.eq_ty.push((ts, b2));
        g.eq_ty.push((tu, b2));
        Ok(match self.st.tyd(a).clone() {
            Ty::Eqv(..) => self.st.ty(Ty::Eqv(b2, s2, u2)),
            Ty::Gap(n, ..) if g.open => self.st.ty(Ty::Gap(n, b2, s2, u2)),
            _ => self.st.arr(b2, s2, u2),
        })
    }

    /// inputs and output of the operation type under a cell type
    fn gap_word(&self, mut t: TyId) -> Option<(Vec<TmId>, TmId)> {
        loop {
            if let Some(w) = self.op_parts(t) {
                return Some(w);
            }
            match self.st.tyd(t) {
                Ty::Arr(b, ..) | Ty::Gap(_, b, ..) | Ty::Eqv(b, ..) => t = *b,
                _ => return None,
            }
        }
    }

    /// the inner gap that an instance of a globular head stands in (`sub_gap`)
    fn gap_of_args(&mut self, g: &G, h: HeadId, ga: &[TmId]) -> Option<u32> {
        if !g.open {
            return None;
        }
        let es = self.st.ctxs.get(self.st.heads.get(h).ctx).clone();
        if !es.iter().all(|e| self.ty_globular(e.ty)) {
            return None;
        }
        for &x in ga {
            let t = self.gap_type_of(g, x).ok()?;
            if self.ty_has_gap(t) {
                return self.cell_gap(t).ok();
            }
        }
        None
    }

    fn gap_type_of(&mut self, g: &G, t: TmId) -> R<TyId> {
        match self.st.tmd(t).clone() {
            Tm::Var(v) => g.vty.get(&v).copied().ok_or_else(|| "internal: a variable outside the generalisation".into()),
            Tm::Coh(h, a) => {
                let hty = self.st.heads.get(h).ty;
                let r = self.st.inst_ty(hty, &a);
                Ok(match self.gap_of_args(g, h, &a) {
                    Some(n) => self.regap(r, n),
                    None => r,
                })
            }
            Tm::MM(Mm::Slot, a) => Ok(self.st.arr(self.st.star, a[0], a[0])),
            Tm::MM(Mm::Lst, _) => Ok(self.st.star),
            Tm::MM(Mm::Comp, a) => {
                let tys = a.iter().map(|x| self.gap_type_of(g, *x)).collect::<R<Vec<_>>>()?;
                let ws = tys.iter().map(|t| self.gap_word(*t).ok_or_else(|| "not an operation".to_string())).collect::<R<Vec<_>>>()?;
                let ins: Vec<TmId> = ws[1..].iter().flat_map(|w| w.0.clone()).collect();
                let op = self.st.multi(ins.clone(), ws[0].1);
                let Some(p) = (0..a.len()).find(|&i| self.op_parts(tys[i]).is_none()) else { return Ok(op) };
                let gi = self.cell_gap(tys[p])? as usize;
                let before = |k: usize| ws[1..k].iter().map(|w| w.0.len()).sum::<usize>();
                let go = if p == 0 { before(1 + gi) } else { before(p) + gi };
                self.gap_comp_ty(g, tys[p], &a, p, op, go as u32, ins.len() as u32)
            }
            _ => Err("internal: a generalised term is a variable or an operation".into()),
        }
    }

    fn gap_comp_ty(&mut self, g: &G, t: TyId, a: &[TmId], p: usize, op: TyId, gp: u32, n: u32) -> R<TyId> {
        if self.op_parts(t).is_some() {
            return Ok(op);
        }
        let (Ty::Arr(b, s, u) | Ty::Gap(_, b, s, u)) = self.st.tyd(t).clone() else {
            return Err("a planar substitution at a cell of type ≡".into());
        };
        let b2 = self.gap_comp_ty(g, b, a, p, op, gp, n)?;
        let at = |me: &mut Checker, x: TmId| {
            let mut c = a.to_vec();
            c[p] = x;
            me.gap_canon(c)
        };
        let (s2, u2) = (at(self, s), at(self, u));
        if b2 == op && gp < n {
            return Ok(self.st.ty(Ty::Gap(gp, b2, s2, u2)));
        }
        Ok(self.st.arr(b2, s2, u2))
    }

    /// a planar substitution with every place empty is its operation
    fn gap_canon(&mut self, a: Vec<TmId>) -> TmId {
        if a.len() > 1 && a[1..].iter().all(|&x| self.is_slot(x)) {
            return a[0];
        }
        self.st.tm(Tm::MM(Mm::Comp, a))
    }

    // ---- first-order unification of the generalised terms

    fn gap_walk(&self, g: &G, mut t: TmId) -> TmId {
        while let Tm::Var(v) = self.st.tmd(t) {
            match g.bind.get(v) {
                Some(&s) => t = s,
                None => break,
            }
        }
        t
    }

    fn gap_occurs(&self, g: &G, v: VarId, t: TmId) -> bool {
        match self.st.tmd(self.gap_walk(g, t)) {
            Tm::Var(w) => *w == v,
            Tm::Coh(_, a) | Tm::MM(_, a) => a.iter().any(|x| self.gap_occurs(g, v, *x)),
            _ => false,
        }
    }

    fn gap_unify_tm(&mut self, g: &mut G, a: TmId, b: TmId) -> R<()> {
        let (a, b) = (self.gap_walk(g, a), self.gap_walk(g, b));
        if a == b {
            return Ok(());
        }
        match (self.st.tmd(a).clone(), self.st.tmd(b).clone()) {
            (Tm::Var(x), _) => {
                if self.gap_occurs(g, x, b) {
                    return Err("cyclic constraint".into());
                }
                g.bind.insert(x, b);
                let tx = g.vty[&x];
                let tb = self.gap_type_of(g, b)?;
                self.gap_unify_ty(g, tx, tb)
            }
            (_, Tm::Var(_)) => self.gap_unify_tm(g, b, a),
            (Tm::Coh(h1, s1), Tm::Coh(h2, s2)) if h1 == h2 => s1.iter().zip(&s2).try_for_each(|(x, y)| self.gap_unify_tm(g, *x, *y)),
            (Tm::MM(k1, s1), Tm::MM(k2, s2)) if k1 == k2 && s1.len() == s2.len() => s1.iter().zip(&s2).try_for_each(|(x, y)| self.gap_unify_tm(g, *x, *y)),
            _ => Err("the two sides do not generalise to a common shape".into()),
        }
    }

    fn gap_unify_ty(&mut self, g: &mut G, a: TyId, b: TyId) -> R<()> {
        if a == b {
            return Ok(());
        }
        match (self.st.tyd(a).clone(), self.st.tyd(b).clone()) {
            (Ty::Arr(a1, s1, t1), Ty::Arr(a2, s2, t2)) | (Ty::Eqv(a1, s1, t1), Ty::Eqv(a2, s2, t2)) => {
                self.gap_unify_ty(g, a1, a2)?;
                self.gap_unify_tm(g, s1, s2)?;
                self.gap_unify_tm(g, t1, t2)
            }
            (Ty::Gap(n, a1, s1, t1), Ty::Gap(m, a2, s2, t2)) if n == m => {
                self.gap_unify_ty(g, a1, a2)?;
                self.gap_unify_tm(g, s1, s2)?;
                self.gap_unify_tm(g, t1, t2)
            }
            _ => Err("dimension clash in the generalisation".into()),
        }
    }

    fn gap_resolve(&mut self, g: &G, t: TmId, memo: &mut HashMap<TmId, TmId>) -> TmId {
        let t = self.gap_walk(g, t);
        if let Some(&r) = memo.get(&t) {
            return r;
        }
        let r = match self.st.tmd(t).clone() {
            Tm::Coh(h, a) => {
                let a = a.iter().map(|x| self.gap_resolve(g, *x, memo)).collect();
                self.st.tm(Tm::Coh(h, a))
            }
            Tm::MM(k, a) => {
                let a = a.iter().map(|x| self.gap_resolve(g, *x, memo)).collect();
                self.st.tm(Tm::MM(k, a))
            }
            _ => t,
        };
        memo.insert(t, r);
        r
    }

    fn gap_resolve_ty(&mut self, g: &G, a: TyId, memo: &mut HashMap<TmId, TmId>) -> TyId {
        match self.st.tyd(a).clone() {
            Ty::Star | Ty::Multi(..) => a,
            Ty::Arr(b, s, u) => {
                let (b, s, u) = (self.gap_resolve_ty(g, b, memo), self.gap_resolve(g, s, memo), self.gap_resolve(g, u, memo));
                self.st.arr(b, s, u)
            }
            Ty::Eqv(b, s, u) => {
                let (b, s, u) = (self.gap_resolve_ty(g, b, memo), self.gap_resolve(g, s, memo), self.gap_resolve(g, u, memo));
                self.st.ty(Ty::Eqv(b, s, u))
            }
            Ty::Gap(n, b, s, u) => {
                let (b, s, u) = (self.gap_resolve_ty(g, b, memo), self.gap_resolve(g, s, memo), self.gap_resolve(g, u, memo));
                self.st.ty(Ty::Gap(n, b, s, u))
            }
        }
    }

    // ---- the order of the entries

    /// An order of the entries (types over variables or levels, `me[i]` the
    /// term that stands for entry i) in which a context without ≡ is a
    /// pasting context, if there is one: Finster and Mimram's listing, at
    /// each vertex of the tree if there are maps with several inputs.
    pub(crate) fn pasting_order(&self, me: &[TmId], ty: &[TyId]) -> Option<Vec<usize>> {
        let n = me.len();
        let ix: HashMap<TmId, usize> = me.iter().enumerate().map(|(i, t)| (*t, i)).collect();
        let dim: Vec<u32> = ty.iter().map(|t| self.st.ty_dim(*t)).collect();
        let mut src = vec![usize::MAX; n];
        let mut tgt = vec![usize::MAX; n];
        let mut planar = false;
        for i in 0..n {
            match self.st.tyd(ty[i]).clone() {
                Ty::Star => {}
                Ty::Arr(_, s, u) | Ty::Gap(_, _, s, u) => {
                    if let Tm::MM(Mm::Lst, xs) = self.st.tmd(s) {
                        planar = true;
                        if !xs.iter().all(|x| ix.contains_key(x)) {
                            return None;
                        }
                    } else {
                        src[i] = *ix.get(&s)?;
                    }
                    tgt[i] = *ix.get(&u)?;
                }
                _ => return None,
            }
        }
        struct C<'a> {
            dim: &'a [u32],
            src: &'a [usize],
            tgt: &'a [usize],
        }
        fn go(c: &C, cells: &[usize], d: u32, out: &mut Vec<usize>) -> Option<()> {
            let objs: Vec<usize> = cells.iter().copied().filter(|&i| c.dim[i] == d).collect();
            let ups: Vec<usize> = cells.iter().copied().filter(|&i| c.dim[i] == d + 1).collect();
            let mut st = objs.iter().copied().filter(|o| !ups.iter().any(|&f| c.tgt[f] == *o));
            let (Some(mut cur), None) = (st.next(), st.next()) else { return None };
            out.push(cur);
            let mut seen = 1;
            loop {
                let outs: Vec<usize> = ups.iter().copied().filter(|&f| c.src[f] == cur).collect();
                let Some(&f0) = outs.first() else { break };
                let next = c.tgt[f0];
                if outs.iter().any(|&f| c.tgt[f] != next) || seen > objs.len() {
                    return None;
                }
                out.push(next);
                seen += 1;
                let sub: Vec<usize> = cells.iter().copied().filter(|&i| {
                    let mut i = i;
                    while c.dim[i] > d + 1 {
                        i = c.src[i];
                    }
                    c.dim[i] == d + 1 && c.src[i] == cur
                }).collect();
                go(c, &sub, d + 1, out)?;
                cur = next;
            }
            (seen == objs.len()).then_some(())
        }
        let c = C { dim: &dim, src: &src, tgt: &tgt };
        let mut out = vec![];
        if !planar {
            go(&c, &(0..n).collect::<Vec<_>>(), 0, &mut out)?;
        } else {
            // the objects, then each vertex: the maps joined by cells
            out.extend((0..n).filter(|&i| dim[i] == 0));
            let node = |mut i: usize| {
                while dim[i] > 1 {
                    i = src[i];
                }
                i
            };
            let mut rep: Vec<usize> = (0..n).collect();
            for i in (0..n).filter(|&i| dim[i] == 2) {
                let (a, b) = (rep[src[i]], rep[tgt[i]]);
                for r in rep.iter_mut() {
                    if *r == b {
                        *r = a;
                    }
                }
            }
            let mut done = vec![];
            for i in (0..n).filter(|&i| dim[i] == 1) {
                if done.contains(&rep[i]) {
                    continue;
                }
                done.push(rep[i]);
                let own: Vec<usize> = (0..n).filter(|&k| dim[k] >= 1 && rep[node(k)] == rep[i]).collect();
                go(&c, &own, 1, &mut out)?;
            }
        }
        (out.len() == n).then_some(out)
    }

    /// an order in which every entry stands after those that its type mentions
    fn dependency_order(&mut self, vars: &[VarId], ty: &[TyId]) -> R<Vec<usize>> {
        let deps: Vec<Vec<usize>> = ty.iter().map(|t| {
            let mut ws = vec![];
            self.st.vars_in_ty(*t, &mut ws);
            ws.iter().filter_map(|w| vars.iter().position(|v| v == w)).collect()
        }).collect();
        let mut out: Vec<usize> = vec![];
        while out.len() < vars.len() {
            let Some(i) = (0..vars.len()).find(|i| !out.contains(i) && deps[*i].iter().all(|d| out.contains(d))) else {
                return Err("the generalisation is not a context".into());
            };
            out.push(i);
        }
        Ok(out)
    }

    /// Check a head, with a contraction chosen here if it has ≡ entries: the
    /// elaborator's steps, and the entries left in a pasting order.
    pub(crate) fn check_gap_head(&mut self, h: HeadId) -> R<HeadId> {
        let h = self.displayed(h);
        let e = match self.check_head(h) {
            Ok(_) => return Ok(h),
            Err(e) => e,
        };
        if !self.is_mixed_head(h) {
            return Err(e);
        }
        let Ok(c) = self.contract_head(h) else { return Err(e) };
        let es = self.st.ctxs.get(self.st.heads.get(c.h0).ctx).clone();
        let me: Vec<TmId> = (0..es.len()).map(|i| self.st.lvl(i as u32)).collect();
        let ty: Vec<TyId> = es.iter().map(|e| e.ty).collect();
        let Some(o) = self.pasting_order(&me, &ty) else { return Err(e) };
        if o.iter().enumerate().all(|(i, j)| i == *j) {
            return Err(e);
        }
        let hd = self.st.heads.get(h).clone();
        let mut d = self.st.disps.get(hd.disp).clone();
        d.order = o.iter().map(|&i| c.keep[i] as u32).collect();
        let disp = self.st.disps.intern(d);
        let h2 = self.st.heads.intern(Head { ctx: hd.ctx, ty: hd.ty, disp });
        self.st.head_names.entry(h2).or_insert("ins".into());
        self.check_head(h2).map(|_| h2)
    }

    // ---- the search

    /// The cell of one goal type, by one coherence
    pub(crate) fn gap_at(&mut self, want: TyId, hints: &[TmId]) -> R<TmId> {
        let (goal, a, u, v) = match self.st.tyv(want) {
            Ty::Eqv(a, u, v) => (Goal::Eqv, a, u, v),
            Ty::Arr(a, u, v) => (Goal::Arr(None), a, u, v),
            Ty::Gap(n, a, u, v) => (Goal::Arr(Some(n)), a, u, v),
            _ => return Err("a coherence is a cell".into()),
        };
        self.gap_head(goal, a, u, v, hints)
    }

    /// One coherence of type u ≡ v (or u → v) over the type `a` of u and v,
    /// with the given cells among the entries of its context.
    pub(crate) fn gap_head(&mut self, goal: Goal, a: TyId, u: TmId, v: TmId, hints: &[TmId]) -> R<TmId> {
        self.gap_head_in(goal, a, u, v, hints, None)
    }

    /// The same, with the subterms to keep whole given
    fn gap_head_in(&mut self, goal: Goal, a: TyId, u: TmId, v: TmId, hints: &[TmId], keep: Option<HashSet<TmId>>) -> R<TmId> {
        if a == self.st.star {
            return Err("no coherence goes between two objects".into());
        }
        // subterms kept whole: none, those common to both sides (and to the
        // hints' ends), then also the composite ends of the leaves
        let mut ends = vec![];
        for &c in hints {
            let tc = self.infer(c)?;
            if let Ty::Eqv(_, s, t) | Ty::Arr(_, s, t) | Ty::Gap(_, _, s, t) = self.st.tyd(tc).clone() {
                ends.extend([s, t]);
            }
        }
        let mut sets: Vec<HashSet<TmId>> = vec![];
        let mut add = |s: HashSet<TmId>| if !sets.contains(&s) { sets.push(s) };
        if !ends.is_empty() {
            for k in 0..ends.len() {
                add(ends[k..=k].iter().copied().collect());
            }
            add(ends.iter().copied().collect());
        }
        add(HashSet::default());
        let common = self.gap_common(u, v);
        add(common.clone());
        for base in [HashSet::default(), common] {
            let mut s = self.gap_closure(&[u, v], hints, &base);
            add(s.clone());
            s.extend(ends.iter().copied());
            add(s);
        }
        if let Some(k) = keep {
            let s = self.gap_closure(&[u, v], hints, &k);
            sets.clear();
            sets.push(s);
        }
        if self.surface {
            // the gate of approx.rs: only what the surface identifies
            let (nu, nv) = (self.ax_nf(u)?, self.ax_nf(v)?);
            if hints.is_empty() && nu != nv {
                self.ax.refused += 1;
                return Err(format!("not ≈ (surface): {} has normal form {} and {} has {}", self.pp(u), self.ax_show(&nu), self.pp(v), self.ax_show(&nv)));
            }
            self.ax.closed += 1;
        }
        let mut first: Option<String> = None;
        let mut tries = 0;
        for set in sets {
            for open in [false, true] {
                for merge in [Merge::None, Merge::Eqv, Merge::Cells] {
                    for all_lm in [true, false] {
                        tries += 1;
                        if tries > MAX_TRIES {
                            break;
                        }
                        match self.gap_try(goal, a, u, v, hints, &set, open, merge, all_lm) {
                            Ok(t) => {
                                self.cnt.inserted += 1;
                                return Ok(t);
                            }
                            // a refusal by the side condition says more than one by the shape
                            Err(e) => match &first {
                                Some(f) if f.contains("side condition") || !e.contains("side condition") => {}
                                _ => first = Some(e),
                            },
                        }
                    }
                }
            }
        }
        Err(format!("no single coherence from {} to {}: {}", self.pp(u), self.pp(v), first.unwrap_or_default()))
    }

    fn gap_try(&mut self, goal: Goal, a: TyId, u: TmId, v: TmId, hints: &[TmId], opaque: &HashSet<TmId>, open: bool, merge: Merge, all_lm: bool) -> R<TmId> {
        let mut g = G { orig: HashMap::new(), vty: HashMap::new(), bind: HashMap::new(), eq_ty: vec![], eq_tm: vec![], lm: [vec![], vec![]], opaque: opaque.clone(), open, leaves: 0 };
        let ga = self.gap_ty(&mut g, a)?;
        let gu = self.gap_tm(&mut g, u, Some(0))?;
        let gv = self.gap_tm(&mut g, v, Some(1))?;
        for t in [gu, gv] {
            let tt = self.gap_type_of(&g, t)?;
            g.eq_ty.push((tt, ga));
        }
        let mut hv = vec![];
        for &c in hints {
            hv.push(self.gap_leaf(&mut g, c)?);
        }
        for (x, y) in std::mem::take(&mut g.eq_ty) {
            self.gap_unify_ty(&mut g, x, y)?;
        }
        for (x, y) in std::mem::take(&mut g.eq_tm) {
            self.gap_unify_tm(&mut g, x, y)?;
        }
        // the ends of a hint are the same variables in the goal
        let mut same: Vec<TmId> = vec![];
        if !hints.is_empty() {
            same.extend(opaque.iter().copied());
            same.sort();
        }
        let mut vs: Vec<VarId> = g.orig.keys().copied().collect();
        vs.sort();
        let mut first: HashMap<TmId, VarId> = HashMap::new();
        for &x in &vs {
            let o = g.orig[&x];
            let one = match merge {
                Merge::None => same.contains(&o),
                Merge::Eqv => same.contains(&o) || matches!(self.st.tyd(g.vty[&x]), Ty::Eqv(..)),
                Merge::Cells => g.vty[&x] != self.st.star,
            };
            if !one {
                continue;
            }
            match first.get(&o) {
                None => {
                    first.insert(o, x);
                }
                Some(&y) => {
                    let (s, t) = (self.st.var(y), self.st.var(x));
                    self.gap_unify_tm(&mut g, s, t)?;
                }
            }
        }
        // locally maximal leaves of the two sides, by term and occurrence
        let mut bvars: Vec<VarId> = vec![];
        if !all_lm {
            for &x in &vs {
                let t = self.gap_resolve_ty(&g, g.vty[&x], &mut HashMap::new());
                self.st.vars_in_ty(t, &mut bvars);
            }
        }
        let mut left: HashMap<TmId, Vec<VarId>> = HashMap::new();
        for (t, x) in g.lm[0].clone() {
            left.entry(t).or_default().push(x);
        }
        let mut k: HashMap<TmId, usize> = HashMap::new();
        for (t0, y) in g.lm[1].clone() {
            let i = k.entry(t0).or_insert(0);
            if let Some(&x) = left.get(&t0).and_then(|xs| xs.get(*i)) {
                let (s, t) = (self.st.var(x), self.st.var(y));
                let (rs, rt) = (self.gap_walk(&g, s), self.gap_walk(&g, t));
                // already one leaf with another occurrence, by the ends
                if rs != rt && left[&t0].iter().any(|&x| { let x = self.st.var(x); self.gap_walk(&g, x) == rt }) {
                    *i += 1;
                    continue;
                }
                let is_end = |t: TmId| matches!(self.st.tmd(t), Tm::Var(y) if bvars.contains(y));
                if all_lm || !(is_end(rs) || is_end(rt)) {
                    self.gap_unify_tm(&mut g, s, t)?;
                }
            }
            *i += 1;
        }
        // two cells of type ≡ that are one cell and now have the same ends are
        // one entry, unless another entry goes between them
        if merge == Merge::None && hints.is_empty() {
            let mut used: Vec<VarId> = vec![];
            for &x in &vs {
                let t = self.gap_resolve_ty(&g, g.vty[&x], &mut HashMap::new());
                self.st.vars_in_ty(t, &mut used);
            }
            let mut have: HashMap<(TmId, TyId), VarId> = HashMap::new();
            for &x in &vs {
                let xt = self.st.var(x);
                if g.bind.contains_key(&x) || used.contains(&x) || !matches!(self.st.tyd(g.vty[&x]), Ty::Eqv(..)) {
                    continue;
                }
                let t = self.gap_resolve_ty(&g, g.vty[&x], &mut HashMap::new());
                match have.get(&(g.orig[&x], t)) {
                    Some(&y) => {
                        let y = self.st.var(y);
                        self.gap_unify_tm(&mut g, xt, y)?;
                    }
                    None => {
                        have.insert((g.orig[&x], t), x);
                    }
                }
            }
        }
        // the context: what the type and the hints mention, closed under types
        let mut memo = HashMap::new();
        let ga = self.gap_resolve_ty(&g, ga, &mut memo);
        let gu = self.gap_resolve(&g, gu, &mut memo);
        let gv = self.gap_resolve(&g, gv, &mut memo);
        let ty = match goal {
            Goal::Eqv => self.st.ty(Ty::Eqv(ga, gu, gv)),
            // over a planar context the head names the gap of the goal
            Goal::Arr(Some(n)) if open => self.st.ty(Ty::Gap(n, ga, gu, gv)),
            Goal::Arr(_) => self.st.arr(ga, gu, gv),
        };
        let mut vars: Vec<VarId> = vec![];
        let push = |ck: &mut Checker, t: TyId, vars: &mut Vec<VarId>| {
            let mut ws = vec![];
            ck.st.vars_in_ty(t, &mut ws);
            for w in ws {
                if !vars.contains(&w) {
                    vars.push(w);
                }
            }
        };
        push(self, ty, &mut vars);
        for x in hv {
            let Tm::Var(w) = *self.st.tmd(self.gap_walk(&g, x)) else { return Err("a given cell became a composite".into()) };
            if !vars.contains(&w) {
                vars.push(w);
            }
        }
        let mut tys = vec![];
        let mut i = 0;
        while i < vars.len() {
            let t = self.gap_resolve_ty(&g, g.vty[&vars[i]], &mut memo);
            push(self, t, &mut vars);
            tys.push(t);
            i += 1;
        }
        let me: Vec<TmId> = vars.iter().map(|x| self.st.var(*x)).collect();
        let order = match self.pasting_order(&me, &tys) {
            Some(o) => o,
            None if tys.iter().any(|t| matches!(self.st.tyd(*t), Ty::Eqv(..))) => self.dependency_order(&vars, &tys)?,
            None => return Err("its support is not a pasting context".into()),
        };
        let mut map: HashMap<VarId, TmId> = HashMap::new();
        let mut es = vec![];
        for (k, &i) in order.iter().enumerate() {
            let t = self.st.subst_ty(tys[i], &map, &mut HashMap::new());
            es.push(Entry { ty: t });
            let l = self.st.lvl(k as u32);
            map.insert(vars[i], l);
        }
        let hty = self.st.subst_ty(ty, &map, &mut HashMap::new());
        let h = self.mk_head(es, hty, "ins");
        let h = self.check_gap_head(h)?;
        let args: Vec<TmId> = order.iter().map(|&i| g.orig[&vars[i]]).collect();
        // With given cells the test does not apply: it reads the ends of every
        // entry, and an end of a given cell may well be an identity. There the
        // callers have compared the normal forms first (`move_cell`), or they
        // move a cell along the given ones, inside a congruence whose two ends
        // have been compared (`eqv_node`, `eqv_units`).
        if hints.is_empty() {
            self.gap_one_choice(h, &args)?;
        }
        let t = self.st.tm(Tm::Coh(h, args));
        let tt = self.infer(t)?;
        let ok = match (goal, self.st.tyd(tt).clone()) {
            (Goal::Eqv, Ty::Eqv(b, s, w)) | (Goal::Arr(None), Ty::Arr(b, s, w)) => (b, s, w) == (a, u, v),
            (Goal::Arr(Some(n)), Ty::Gap(m, b, s, w)) => n == m && (b, s, w) == (a, u, v),
            _ => false,
        };
        if !ok {
            return Err("the coherence found has another type".into());
        }
        self.inserted_heads.insert(h);
        Ok(t)
    }

    /// A coherence that the surface reads as an identity hides no choice. An
    /// interchanger can: at cells whose ends are identities, α ; β and β ; α
    /// are joined by two different cells (the braiding and its inverse), and
    /// which one comes out depends on how the gap is generalised. So that
    /// gap is left to the user.
    fn gap_one_choice(&mut self, h: HeadId, args: &[TmId]) -> R<()> {
        if self.ax_trivial(h) == Some(true) {
            return Ok(());
        }
        let es = self.st.ctxs.get(self.st.heads.get(h).ctx).clone();
        for e in &es {
            let (Ty::Arr(_, s, u) | Ty::Eqv(_, s, u) | Ty::Gap(_, _, s, u)) = self.st.tyd(e.ty).clone() else { continue };
            for x in [s, u] {
                let Tm::Lvl(i) = *self.st.tmd(x) else { continue };
                let a = args[i as usize];
                if matches!(self.ax_nf(a), Ok(crate::approx::Val::Unit(_))) {
                    return Err(format!("side condition holds, but the coherence moves cells past each other whose end {} is an identity, where two different cells fit; write the one that is meant", self.pp(a)));
                }
            }
        }
        Ok(())
    }

    /// The maximal composite subterms that both sides have
    fn gap_common(&self, u: TmId, v: TmId) -> HashSet<TmId> {
        fn all(ck: &Checker, t: TmId, out: &mut HashSet<TmId>) {
            if out.insert(t) {
                if let Tm::Coh(_, a) | Tm::MM(Mm::Comp, a) = ck.st.tmd(t) {
                    a.iter().for_each(|x| all(ck, *x, out));
                }
            }
        }
        fn walk(ck: &Checker, t: TmId, other: &HashSet<TmId>, seen: &mut HashSet<TmId>, out: &mut HashSet<TmId>) {
            if !seen.insert(t) {
                return;
            }
            if let Tm::Coh(_, a) | Tm::MM(Mm::Comp, a) = ck.st.tmd(t) {
                if other.contains(&t) {
                    out.insert(t);
                } else {
                    a.iter().for_each(|x| walk(ck, *x, other, seen, out));
                }
            }
        }
        let mut sv = HashSet::default();
        all(self, v, &mut sv);
        sv.remove(&u);
        let mut out = HashSet::default();
        walk(self, u, &sv, &mut HashSet::default(), &mut out);
        out.remove(&v);
        out
    }

    /// `base` and the composite ends of all leaves, closed under this step
    fn gap_closure(&mut self, tops: &[TmId], hints: &[TmId], base: &HashSet<TmId>) -> HashSet<TmId> {
        let mut out = base.clone();
        let mut seen: HashSet<TmId> = HashSet::default();
        let mut todo: Vec<TmId> = tops.to_vec();
        let mut leaves: Vec<TmId> = hints.to_vec();
        loop {
            while let Some(t) = todo.pop() {
                if !seen.insert(t) {
                    continue;
                }
                match self.st.tmd(t).clone() {
                    Tm::Coh(_, a) | Tm::MM(Mm::Comp, a) if !out.contains(&t) => todo.extend(a),
                    _ => leaves.push(t),
                }
            }
            let Some(l) = leaves.pop() else { return out };
            let Ok(mut ty) = self.infer(l) else { continue };
            while let Ty::Arr(b, s, u) | Ty::Eqv(b, s, u) | Ty::Gap(_, b, s, u) = self.st.tyd(ty).clone() {
                for x in [s, u] {
                    if matches!(self.st.tmd(x), Tm::Coh(..) | Tm::MM(Mm::Comp, _)) && !tops.contains(&x) && out.insert(x) {
                        leaves.push(x);
                    }
                }
                ty = b;
            }
        }
    }

    // ---- congruence, for gaps that no single coherence closes

    /// x ≡ z from a : x ≡ y and b : y ≡ z, as one coherence
    /// The boundary of a type as a context, a type over it, and the arguments:
    /// `sphere`, where some levels can be of type ≡
    fn eqv_sphere(&mut self, t: TyId) -> R<(Vec<Entry>, TyId, Vec<TmId>)> {
        let (mut lv, mut b) = (vec![], t);
        while let Ty::Arr(c, x, y) | Ty::Eqv(c, x, y) = self.st.tyd(b).clone() {
            lv.push((matches!(self.st.tyd(b), Ty::Eqv(..)), x, y));
            b = c;
        }
        if b != self.st.star {
            let k = self.st.ty_dim(t);
            return Ok((self.sphere(k), self.kcell_ty(k), self.sphere_args(t)));
        }
        let (mut es, mut cur, mut args) = (vec![], b, vec![]);
        for (eqv, x, y) in lv.into_iter().rev() {
            let l = es.len() as u32;
            es.extend([Entry { ty: cur }, Entry { ty: cur }]);
            let (p, q) = (self.st.lvl(l), self.st.lvl(l + 1));
            cur = if eqv { self.st.ty(Ty::Eqv(cur, p, q)) } else { self.st.arr(cur, p, q) };
            args.extend([x, y]);
        }
        Ok((es, cur, args))
    }

    fn eqv_then(&mut self, a: TmId, b: TmId) -> R<TmId> {
        let (ta, tb) = (self.infer(a)?, self.infer(b)?);
        let (Ty::Eqv(t, x, y), Ty::Eqv(t2, y2, z)) = (self.st.tyd(ta).clone(), self.st.tyd(tb).clone()) else {
            return Err("a composite of cells that are not of type ≡".into());
        };
        if (t, y) != (t2, y2) {
            return Err("the steps do not meet".into());
        }
        if x == y {
            return Ok(b);
        }
        if y == z {
            return Ok(a);
        }
        let (mut es, tk, mut sig) = self.eqv_sphere(t)?;
        let n = es.len() as u32;
        let l: Vec<TmId> = (0..3).map(|i| self.st.lvl(n + i)).collect();
        es.extend((0..3).map(|_| Entry { ty: tk }));
        for (p, q) in [(0, 1), (1, 2)] {
            let e = self.st.ty(Ty::Eqv(tk, l[p], l[q]));
            es.push(Entry { ty: e });
        }
        let ty = self.st.ty(Ty::Eqv(tk, l[0], l[2]));
        let h = self.mk_head(es, ty, "ins");
        let h = self.check_gap_head(h)?;
        sig.extend([x, y, z, a, b]);
        let r = self.st.tm(Tm::Coh(h, sig));
        self.infer(r)?;
        Ok(r)
    }

    /// y ≡ x from a : x ≡ y
    fn eqv_back(&mut self, a: TmId) -> R<TmId> {
        let ta = self.infer(a)?;
        let Ty::Eqv(t, x, y) = self.st.tyd(ta).clone() else {
            return Err("the inverse of a cell that is not of type ≡".into());
        };
        let (mut es, tk, mut sig) = self.eqv_sphere(t)?;
        let n = es.len() as u32;
        let (l0, l1) = (self.st.lvl(n), self.st.lvl(n + 1));
        let e = self.st.ty(Ty::Eqv(tk, l0, l1));
        es.extend([Entry { ty: tk }, Entry { ty: tk }, Entry { ty: e }]);
        let ty = self.st.ty(Ty::Eqv(tk, l1, l0));
        let h = self.mk_head(es, ty, "ins");
        let h = self.check_gap_head(h)?;
        sig.extend([x, y, a]);
        let r = self.st.tm(Tm::Coh(h, sig));
        self.infer(r)?;
        Ok(r)
    }

    /// u ≡ v for ≈ cells u and v: one coherence if there is one, and else
    /// one for each place where they differ, from the inside out. An argument
    /// of a name or a former is changed by (con). The normal forms say which
    /// places these are, so nothing is searched for.
    pub(crate) fn eqv_gap(&mut self, a: TyId, u: TmId, v: TmId) -> R<TmId> {
        if u == v {
            return self.refl(u);
        }
        let e0 = match self.gap_head(Goal::Eqv, a, u, v, &[]) {
            Ok(t) => return Ok(t),
            Err(e) => e,
        };
        if !self.gap_inner && self.ax_nf(u)? != self.ax_nf(v)? {
            return Err(e0);
        }
        // the largest parts of u and v that are the same up to ≈ and have one type
        if let (Tm::Coh(h, s), Tm::Coh(h2, s2)) = (self.st.tmd(u).clone(), self.st.tmd(v).clone()) {
            if h == h2 {
                if let Ok(t) = self.eqv_args(h, &s, &s2) {
                    return Ok(t);
                }
            }
        }
        if let Some(t) = self.eqv_node(u, v)? {
            return Ok(t);
        }
        if let Ok(t) = self.eqv_units(a, u, v) {
            return Ok(t);
        }
        if let Ok(t) = self.eqv_factors(a, u, v) {
            return Ok(t);
        }
        // the leaves: a leaf of u is replaced by the one of v that it equals
        let (mut lu, mut lv) = (vec![], vec![]);
        self.gap_leaves(u, &mut lu);
        self.gap_leaves(v, &mut lv);
        let mut hints = vec![];
        let mut sub: HashMap<TmId, TmId> = HashMap::new();
        for x in lu {
            if lv.contains(&x) {
                continue;
            }
            let (nx, tx) = (self.ax_nf(x)?, self.infer(x)?);
            for &y in &lv {
                if self.infer(y)? == tx && self.ax_nf(y)? == nx {
                    if let Some(e) = self.eqv_node(x, y)? {
                        hints.push(e);
                        sub.insert(x, y);
                    }
                    break;
                }
            }
        }
        if hints.is_empty() {
            return Err(e0);
        }
        let u2 = self.gap_replace(u, &sub);
        let t2 = self.infer(u2)?;
        if t2 != a || u2 == u {
            return Err(e0);
        }
        let first = self.gap_head(Goal::Eqv, a, u, u2, &hints)?;
        let rest = self.eqv_gap(a, u2, v)?;
        self.eqv_then(first, rest)
    }

    /// u ≡ v when a given cell in them has a composite F for an end, and
    /// coherences rebracket F: no single context has both F as a variable and
    /// the parts of F. Each such coherence F′ → F is first replaced by the
    /// arrow of one chosen s : F′ ≡ F (a congruence); then F, F′ and s are
    /// variables, and one coherence does the rest.
    fn eqv_units(&mut self, a: TyId, u: TmId, v: TmId) -> R<TmId> {
        let ends = self.leaf_ends(&[u, v])?;
        if ends.is_empty() {
            return Err("no given cell has a composite end".into());
        }
        let mut reps: HashMap<TmId, Option<(TmId, TmId)>> = HashMap::new();
        let mut keep: HashSet<TmId> = ends.iter().copied().collect();
        let gate = std::mem::replace(&mut self.surface, false);
        let r = self.eqv_units_at(a, u, v, &ends, &mut reps, &mut keep);
        self.surface = gate;
        r
    }

    /// the composites that are ends of the given cells in ts
    fn leaf_ends(&mut self, ts: &[TmId]) -> R<Vec<TmId>> {
        let mut leaves = vec![];
        for &t in ts {
            self.gap_leaves(t, &mut leaves);
        }
        let mut ends: Vec<TmId> = vec![];
        for l in leaves {
            let mut t = self.infer(l)?;
            while let Ty::Arr(b, s, w) | Ty::Eqv(b, s, w) | Ty::Gap(_, b, s, w) = self.st.tyd(t).clone() {
                for x in [s, w] {
                    if matches!(self.st.tmd(x), Tm::Coh(..)) && !ends.contains(&x) {
                        ends.push(x);
                    }
                }
                t = b;
            }
        }
        Ok(ends)
    }

    /// the factors of t : X → Y along its top boundary, from left to right
    fn gap_factors(&mut self, t: TmId, n: u32, out: &mut Vec<TmId>) -> R<()> {
        if let Tm::Coh(h, args) = self.st.tmd(t).clone() {
            let lm = self.gap_lm(h);
            let top: Vec<TmId> = args.iter().zip(&lm).filter(|(_, l)| **l).map(|(x, _)| *x).collect();
            let mut all = top.len() > 1 && self.ax_word(h);
            for &x in &top {
                let tx = self.infer(x)?;
                all &= self.st.ty_dim(tx) == n;
            }
            if all {
                for x in top {
                    self.gap_factors(x, n, out)?;
                }
                return Ok(());
            }
        }
        out.push(t);
        Ok(())
    }

    /// u ≡ v for composites whose factors are the same up to ≈, with other
    /// brackets inside. The parts of an end can matter in one factor (v₂ at w
    /// in w ; w′) where the whole end is that of another (v₁ : s → w ; w′), so
    /// no single context has both. Each factor R′ of v becomes a ; R ; a′, for
    /// the factor R of u with its value and coherences a, a′. Then the factors
    /// and their ends are variables, and the rest is as in `eqv_units`.
    fn eqv_factors(&mut self, a: TyId, u: TmId, v: TmId) -> R<TmId> {
        let Ty::Arr(b, ..) = self.st.tyd(a).clone() else { return Err("not a composite of arrows".into()) };
        let n = self.st.ty_dim(a);
        if b == self.st.star {
            return Err("a word of maps".into());
        }
        let (mut fu, mut fv) = (vec![], vec![]);
        self.gap_factors(u, n, &mut fu)?;
        self.gap_factors(v, n, &mut fv)?;
        if fu.len() < 2 && fv.len() < 2 {
            return Err("one factor".into());
        }
        let gate = std::mem::replace(&mut self.surface, false);
        let r = self.eqv_factors_at(a, b, u, v, &fu, &fv);
        self.surface = gate;
        r
    }

    fn eqv_factors_at(&mut self, a: TyId, b: TyId, u: TmId, v: TmId, fu: &[TmId], fv: &[TmId]) -> R<TmId> {
        let mut by: Vec<(crate::approx::Val, TmId)> = vec![];
        let mut ends: Vec<TmId> = vec![];
        let mut reps: HashMap<TmId, Option<(TmId, TmId)>> = HashMap::new();
        let mut keep: HashSet<TmId> = HashSet::new();
        for &x in fu.iter().chain(fv) {
            let nx = self.ax_nf(x)?;
            if matches!(nx, crate::approx::Val::Unit(_)) || reps.contains_key(&x) {
                continue;
            }
            let tx = self.infer(x)?;
            let Ty::Arr(bx, s, t) = self.st.tyd(tx).clone() else { return Err("a factor that is no arrow".into()) };
            if bx != b {
                return Err("a factor between other ends".into());
            }
            let Some(&(_, r)) = by.iter().find(|(m, _)| *m == nx) else {
                by.push((nx, x));
                reps.insert(x, None);
                keep.extend([x, s, t]);
                for e in [s, t] {
                    if !ends.contains(&e) {
                        ends.push(e);
                    }
                }
                continue;
            };
            let tr = self.infer(r)?;
            let Ty::Arr(_, s2, t2) = self.st.tyd(tr).clone() else { unreachable!() };
            let mut y = r;
            // a, a′ keep the composite ends of the cells in the factor whole
            let whole: HashSet<TmId> = self.leaf_ends(&[x])?.into_iter().collect();
            if s != s2 {
                let c = self.gap_head_in(Goal::Eqv, b, s, s2, &[], Some(whole.clone())).or_else(|_| self.eqv_gap(b, s, s2))?;
                let c = self.coh_abs(c)?;
                y = self.compose(b, s, s2, c, t2, y);
            }
            if t != t2 {
                let c = self.gap_head_in(Goal::Eqv, b, t2, t, &[], Some(whole)).or_else(|_| self.eqv_gap(b, t2, t))?;
                let c = self.coh_abs(c)?;
                y = self.compose(b, s, t2, y, t, c);
            }
            let e = self.gap_head(Goal::Eqv, tx, x, y, &[]).or_else(|_| self.eqv_units(tx, x, y))?;
            reps.insert(x, Some((y, e)));
        }
        let (u2, p) = self.eqv_replace(u, &reps)?;
        let (v2, q) = self.eqv_replace(v, &reps)?;
        reps.retain(|_, r| r.is_none());
        let mut r = self.eqv_units_at(a, u2, v2, &ends, &mut reps, &mut keep)?;
        if let Some(p) = p {
            r = self.eqv_then(p, r)?;
        }
        if let Some(q) = q {
            let q = self.eqv_back(q)?;
            r = self.eqv_then(r, q)?;
        }
        Ok(r)
    }

    fn eqv_units_at(&mut self, a: TyId, u: TmId, v: TmId, ends: &[TmId], reps: &mut HashMap<TmId, Option<(TmId, TmId)>>, keep: &mut HashSet<TmId>) -> R<TmId> {
        for t in [u, v] {
            self.unit_reps(t, ends, reps, keep)?;
        }
        let (u2, p) = self.eqv_replace(u, reps)?;
        let (v2, q) = self.eqv_replace(v, reps)?;
        if p.is_none() && q.is_none() {
            return Err("no coherence to replace".into());
        }
        keep.remove(&u2);
        keep.remove(&v2);
        let mut r = if u2 == v2 { self.refl(u2)? } else { self.gap_head_in(Goal::Eqv, a, u2, v2, &[], Some(keep.clone()))? };
        if let Some(p) = p {
            r = self.eqv_then(p, r)?;
        }
        if let Some(q) = q {
            let q = self.eqv_back(q)?;
            r = self.eqv_then(r, q)?;
        }
        Ok(r)
    }

    /// For the maximal subterms p : X → Y (or X ≡ Y) of t that the surface
    /// reads as identities, with X and Y the same as one of `ends`: a cell q
    /// made of X ≡ F and Y ≡ F, and p ≡ q.
    fn unit_reps(&mut self, t: TmId, ends: &[TmId], reps: &mut HashMap<TmId, Option<(TmId, TmId)>>, keep: &mut HashSet<TmId>) -> R<()> {
        if reps.contains_key(&t) {
            return Ok(());
        }
        reps.insert(t, None);
        let Tm::Coh(_, args) = self.st.tmd(t).clone() else { return Ok(()) };
        let ty = self.infer(t)?;
        if let Ty::Arr(b, x, y) | Ty::Eqv(b, x, y) = self.st.tyd(ty).clone() {
            if b != self.st.star && (matches!(self.ax_nf(t)?, crate::approx::Val::Unit(_)) || self.only_lower_leaves(t)?) {
                let nx = self.ax_nf(x)?;
                for &f in ends {
                    if self.infer(f)? != b || self.ax_nf(f)? != nx {
                        continue;
                    }
                    let mut to = vec![];
                    for w in [x, y] {
                        if w != f && x != y {
                            let s = self.eqv_gap(b, w, f)?;
                            keep.extend([s, w]);
                            to.push(s);
                        }
                    }
                    let q = if x == y {
                        let r = self.refl(x)?;
                        if matches!(self.st.tyd(ty), Ty::Arr(..)) { self.coh_abs(r)? } else { r }
                    } else {
                        let goal = if matches!(self.st.tyd(ty), Ty::Arr(..)) { Goal::Arr(None) } else { Goal::Eqv };
                        self.gap_head_in(goal, b, x, y, &to, Some([x, y, f].into_iter().collect()))?
                    };
                    if q != t {
                        let e = self.gap_head(Goal::Eqv, ty, t, q, &[])?;
                        reps.insert(t, Some((q, e)));
                    }
                    return Ok(());
                }
            }
        }
        for x in args {
            self.unit_reps(x, ends, reps, keep)?;
        }
        Ok(())
    }

    /// a cell of dimension n made of coherences and cells of dimension < n
    /// only, such as the inverse of an associator
    fn only_lower_leaves(&mut self, t: TmId) -> R<bool> {
        let ty = self.infer(t)?;
        let n = self.st.ty_dim(ty);
        let mut ls = vec![];
        self.gap_leaves(t, &mut ls);
        for l in ls {
            let tl = self.infer(l)?;
            if self.st.ty_dim(tl) >= n {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// t with the subterms of `reps` replaced, and t ≡ the result: at each
    /// coherence h[σ] the congruence over the context of h, with a second
    /// variable for each argument that changes
    fn eqv_replace(&mut self, t: TmId, reps: &HashMap<TmId, Option<(TmId, TmId)>>) -> R<(TmId, Option<TmId>)> {
        if let Some(Some((q, e))) = reps.get(&t) {
            return Ok((*q, Some(*e)));
        }
        let Tm::Coh(h, args) = self.st.tmd(t).clone() else { return Ok((t, None)) };
        let to = args.iter().map(|&x| Ok(match self.eqv_replace(x, reps)? {
            (y, Some(e)) => Some((y, e)),
            _ => None,
        })).collect::<R<Vec<_>>>()?;
        self.eqv_cong(h, &args, &to)
    }

    /// h[σ′] and h[σ] ≡ h[σ′], where σ′ has y for σᵢ at toᵢ = (y, σᵢ ≡ y)
    fn eqv_cong(&mut self, h: HeadId, args: &[TmId], to: &[Option<(TmId, TmId)>]) -> R<(TmId, Option<TmId>)> {
        let lm = self.gap_lm(h);
        let mut es = self.st.ctxs.get(self.st.heads.get(h).ctx).clone();
        let mut at: Vec<TmId> = (0..args.len()).map(|i| self.st.lvl(i as u32)).collect();
        let l0 = self.st.tm(Tm::Coh(h, at.clone()));
        let (mut args2, mut sig) = (args.to_vec(), args.to_vec());
        for (i, z) in to.iter().enumerate() {
            let &Some((y, e)) = z else { continue };
            if !lm[i] {
                return Err("a coherence at the end of a given cell".into());
            }
            let ty = es[i].ty;
            let n = es.len() as u32;
            let (li, ln) = (self.st.lvl(i as u32), self.st.lvl(n));
            es.push(Entry { ty });
            let c = self.st.ty(Ty::Eqv(ty, li, ln));
            es.push(Entry { ty: c });
            at[i] = ln;
            args2[i] = y;
            sig.extend([y, e]);
        }
        let t2 = self.st.tm(Tm::Coh(h, args2));
        if sig.len() == args.len() {
            return Ok((t2, None));
        }
        let l1 = self.st.tm(Tm::Coh(h, at));
        let hty = self.st.heads.get(h).ty;
        let ty = self.st.ty(Ty::Eqv(hty, l0, l1));
        let c = self.mk_head(es, ty, "ins");
        let c = self.check_gap_head(c)?;
        let e = self.st.tm(Tm::Coh(c, sig));
        self.infer(e)?;
        Ok((t2, Some(e)))
    }

    /// h[σ] ≡ h[σ′] from σᵢ ≡ σ′ᵢ at the places where they differ
    fn eqv_args(&mut self, h: HeadId, s: &[TmId], s2: &[TmId]) -> R<TmId> {
        let mut to = vec![];
        for (&x, &y) in s.iter().zip(s2) {
            if x == y {
                to.push(None);
                continue;
            }
            let (tx, ty) = (self.infer(x)?, self.infer(y)?);
            if tx != ty || tx == self.st.star {
                return Err("arguments of different types".into());
            }
            to.push(Some((y, self.eqv_gap(tx, x, y)?)));
        }
        self.eqv_cong(h, s, &to)?.1.ok_or_else(|| "nothing to change".into())
    }

    /// The non-coherence subterms, as `gap_tm` finds them
    fn gap_leaves(&self, t: TmId, out: &mut Vec<TmId>) {
        match self.st.tmd(t) {
            Tm::Coh(_, a) | Tm::MM(Mm::Comp, a) => a.iter().for_each(|x| self.gap_leaves(*x, out)),
            _ => {
                if !out.contains(&t) {
                    out.push(t)
                }
            }
        }
    }

    fn gap_replace(&mut self, t: TmId, sub: &HashMap<TmId, TmId>) -> TmId {
        if let Some(&r) = sub.get(&t) {
            return r;
        }
        match self.st.tmd(t).clone() {
            Tm::Coh(h, a) => {
                let a = a.iter().map(|x| self.gap_replace(*x, sub)).collect();
                self.st.tm(Tm::Coh(h, a))
            }
            Tm::MM(Mm::Comp, a) => {
                let a = a.iter().map(|x| self.gap_replace(*x, sub)).collect();
                self.st.tm(Tm::MM(Mm::Comp, a))
            }
            _ => t,
        }
    }

    /// The arguments of a name or a former, and the same node at others
    fn node_args(&self, t: TmId) -> Option<Vec<TmId>> {
        match self.st.tmd(t) {
            Tm::Opq(_, a) | Tm::Sg(_, _, a) | Tm::Res(_, a) => Some(a.clone()),
            _ => None,
        }
    }
    fn node_at(&mut self, t: TmId, a: Vec<TmId>) -> TmId {
        let n = match self.st.tmd(t).clone() {
            Tm::Opq(o, _) => Tm::Opq(o, a),
            Tm::Sg(k, b, _) => Tm::Sg(k, b, a),
            Tm::Res(k, _) => Tm::Res(k, a),
            n => n,
        };
        self.st.tm(n)
    }

    /// N(σ) ≡ N(τ) for a name or a former N, σ and τ the same up to ≈; None
    /// if u and v are not one node. The first argument that differs is
    /// changed by (con) at (≡), and the later arguments whose types mention
    /// it are moved along with it by a coherence. Then the next one.
    ///
    /// Callers have compared the normal forms of u and v. The steps in between
    /// have cells moved along identities and inverses, which approx.rs does
    /// not read, so its gate is not asked again.
    fn eqv_node(&mut self, u: TmId, v: TmId) -> R<Option<TmId>> {
        let gate = std::mem::replace(&mut self.surface, false);
        let inner = std::mem::replace(&mut self.gap_inner, true);
        let r = self.eqv_node_at(u, v);
        (self.surface, self.gap_inner) = (gate, inner);
        r
    }
    fn eqv_node_at(&mut self, u: TmId, v: TmId) -> R<Option<TmId>> {
        let (Some(s), Some(t)) = (self.node_args(u), self.node_args(v)) else { return Ok(None) };
        if self.node_at(u, t.clone()) != v || s.len() != t.len() {
            return Ok(None);
        }
        let Some(i) = (0..s.len()).find(|&i| s[i] != t[i]) else { return Ok(Some(self.refl(u)?)) };
        let tu = self.infer(u)?;
        let ti = self.infer(s[i])?;
        if ti == self.st.star || self.infer(t[i])? != ti {
            return Err(format!("the argument {} of {} changes its type", i + 1, self.pp(u)));
        }
        let e = self.eqv_gap(ti, s[i], t[i])?;
        // over y and c : σᵢ ≡ y
        let y = self.st.fresh_var("y", ti);
        let yt = self.st.var(y);
        let tc = self.st.ty(Ty::Eqv(ti, s[i], yt));
        let c = self.st.fresh_var("c", tc);
        let ct = self.st.var(c);
        let mut at = s.clone();
        at[i] = yt;
        let mut moved = vec![ct];
        let mut nt = self.node_at(u, at.clone());
        while self.infer(nt).is_err() {
            // the first later argument that does not have its new type
            let Some((k, want)) = self.node_misfit(nt, &at, i)? else {
                return Err(format!("the argument {} of {} cannot be changed alone", i + 1, self.pp(u)));
            };
            let mut hints = moved.clone();
            hints.push(at[k]);
            let m = match self.gap_at(want, &hints) {
                Ok(m) => m,
                Err(_) => self.move_along(at[k], want, &moved)?,
            };
            at[k] = m;
            nt = self.node_at(u, at.clone());
        }
        if self.infer(nt)? != tu {
            return Err(format!("the type of {} changes with its argument {}", self.pp(u), i + 1));
        }
        let r = self.refl(s[i])?;
        let mut sub: HashMap<VarId, TmId> = HashMap::new();
        sub.insert(y, s[i]);
        sub.insert(c, r);
        let n0 = self.st.subst_tm(nt, &sub, &mut HashMap::new());
        let Some(p) = self.eqv_node_at(u, n0)? else { return Ok(None) };
        let goal = self.st.ty(Ty::Eqv(tu, u, nt));
        let cl = self.st.close_ty(goal, &[y, c]);
        let step = self.con_pt(false, s[i], cl, p, t[i], e)?;
        let ts = self.infer(step)?;
        let Ty::Eqv(_, _, next) = self.st.tyd(ts).clone() else { return Err("internal: (con) gave another type".into()) };
        let Some(rest) = self.eqv_node_at(next, v)? else { return Ok(None) };
        Ok(Some(self.eqv_then(step, rest)?))
    }

    /// t : a → b (or a ≡ b) as a cell a′ → b′ (or a′ ≡ b′), where a ≡ a′ and
    /// b ≡ b′ follow from the cells `along`. The two ends are moved
    /// separately, so t may be a loop.
    fn move_along(&mut self, t: TmId, want: TyId, along: &[TmId]) -> R<TmId> {
        let have = self.infer(t)?;
        let (eq, b, s, u, s2, u2) = match (self.st.tyd(have).clone(), self.st.tyd(want).clone()) {
            (Ty::Arr(b, s, u), Ty::Arr(b2, s2, u2)) if b == b2 && b != self.st.star => (false, b, s, u, s2, u2),
            (Ty::Eqv(b, s, u), Ty::Eqv(b2, s2, u2)) if b == b2 => (true, b, s, u, s2, u2),
            _ => return Err(format!("{} cannot be moved to {}", self.pp(t), self.pp_ty(want))),
        };
        let mut ends = vec![];
        // s2 ≡ s, t, u ≡ u2 in this order is a word, which approx.rs reads
        for (x, y) in [(s2, s), (u, u2)] {
            let g = self.st.ty(Ty::Eqv(b, x, y));
            ends.push(if x == y { self.refl(x)? } else { self.gap_at(g, along)? });
        }
        let k = self.st.ty_dim(b);
        let mut es = self.sphere(k);
        let tk = self.kcell_ty(k);
        let l: Vec<TmId> = (0..4).map(|i| self.st.lvl(2 * k + i)).collect();
        es.extend((0..4).map(|_| Entry { ty: tk }));
        let cell = |ck: &mut Checker, x, y| if eq { ck.st.ty(Ty::Eqv(tk, x, y)) } else { ck.st.arr(tk, x, y) };
        let c0 = self.st.ty(Ty::Eqv(tk, l[0], l[1]));
        let c1 = self.st.ty(Ty::Eqv(tk, l[2], l[3]));
        let ct = cell(self, l[1], l[2]);
        let r = cell(self, l[0], l[3]);
        es.extend([Entry { ty: c0 }, Entry { ty: ct }, Entry { ty: c1 }]);
        let h = self.mk_head(es, r, "ins");
        let h = self.check_gap_head(h)?;
        let mut sig = self.sphere_args(b);
        sig.extend([s2, s, u, u2, ends[0], t, ends[1]]);
        let r = self.st.tm(Tm::Coh(h, sig));
        self.infer(r)?;
        Ok(r)
    }

    /// The first argument after i whose type is not the one that the node
    /// asks for, and that type
    fn node_misfit(&mut self, t: TmId, a: &[TmId], i: usize) -> R<Option<(usize, TyId)>> {
        let tys: Vec<TyId> = match self.st.tmd(t).clone() {
            Tm::Opq(o, _) => {
                let c = self.st.opqs[o as usize].ctx;
                self.st.ctxs.get(c).clone().iter().map(|e| self.st.inst_ty(e.ty, a)).collect()
            }
            Tm::Sg(SgK::Lift(_), b, _) => {
                let es = self.sig_entries(b)?.1;
                es.iter().map(|e| if e.ty == self.st.star { e.ty } else { self.st.open_ty(e.ty, a) }).collect()
            }
            _ => return Ok(None),
        };
        for k in i + 1..a.len().min(tys.len()) {
            if self.infer(a[k])? != tys[k] {
                return Ok(Some((k, tys[k])));
            }
        }
        Ok(None)
    }

    /// u → v or u ≡ v for ≈ cells, when no single coherence does it
    pub(crate) fn cong_at(&mut self, want: TyId) -> R<TmId> {
        match self.st.tyd(want).clone() {
            Ty::Eqv(a, u, v) => self.eqv_gap(a, u, v),
            Ty::Arr(a, u, v) if a != self.st.star => {
                if self.ax_nf(u)? != self.ax_nf(v)? {
                    return Err("the two ends are not the same up to associativity, units and whisker distribution".into());
                }
                let e = self.eqv_gap(a, u, v)?;
                self.coh_abs(e)
            }
            _ => Err("not a cell between two cells".into()),
        }
    }

    /// Are two cell types the same up to ≈, level by level?
    fn ty_approx(&mut self, a: TyId, b: TyId) -> R<bool> {
        if a == b {
            return Ok(true);
        }
        match (self.st.tyd(a).clone(), self.st.tyd(b).clone()) {
            (Ty::Arr(a1, s, t), Ty::Arr(b1, s2, t2)) | (Ty::Eqv(a1, s, t), Ty::Eqv(b1, s2, t2)) => {
                Ok(self.ax_nf(s)? == self.ax_nf(s2)? && self.ax_nf(t)? == self.ax_nf(t2)? && self.ty_approx(a1, b1)?)
            }
            (Ty::Gap(n, a1, s, t), Ty::Gap(m, b1, s2, t2)) => {
                Ok(n == m && self.ax_nf(s)? == self.ax_nf(s2)? && self.ax_nf(t)? == self.ax_nf(t2)? && self.ty_approx(a1, b1)?)
            }
            _ => Ok(false),
        }
    }

    /// u ≡ v by one coherence, whether or not the surface reads it as an identity
    fn gap_open(&mut self, a: TyId, u: TmId, v: TmId) -> R<TmId> {
        let gate = std::mem::replace(&mut self.surface, false);
        let r = self.gap_head(Goal::Eqv, a, u, v, &[]);
        self.surface = gate;
        r
    }

    /// t with the factors of `gap_factors` at new variables: the term, its
    /// ends, and the shape for the name of the coherence
    fn relink_side(&mut self, t: TmId, ms: &[(TmId, TmId, TmId)], next: &mut usize, ab: (TmId, TmId), shape: &mut String) -> R<(TmId, TmId, TmId)> {
        if let Tm::Coh(h, args) = self.st.tmd(t).clone() {
            let lm = self.gap_lm(h);
            let mut all = lm.iter().filter(|l| **l).count() > 1 && self.ax_word(h);
            for (&x, _) in args.iter().zip(&lm).filter(|(_, l)| **l) {
                let tx = self.infer(x)?;
                all &= self.st.ty_dim(tx) == 2;
            }
            if all {
                let es = self.st.ctxs.get(self.st.heads.get(h).ctx).clone();
                let mut to: Vec<Option<TmId>> = vec![None; args.len()];
                let mut ends = None;
                shape.push_str(&format!("{}(", h));
                for i in (0..args.len()).filter(|&i| lm[i]) {
                    let (x, p, q) = self.relink_side(args[i], ms, next, ab, shape)?;
                    let no = "a head whose cells have composite ends";
                    let Ty::Arr(b, s, u) = self.st.tyd(es[i].ty).clone() else { return Err(no.into()) };
                    let Ty::Arr(_, a0, b0) = self.st.tyd(b).clone() else { return Err(no.into()) };
                    to[i] = Some(x);
                    for (l, v) in [(s, p), (u, q), (a0, ab.0), (b0, ab.1)] {
                        let Tm::Lvl(j) = self.st.tmd(l).clone() else { return Err(no.into()) };
                        to[j as usize] = Some(v);
                    }
                    ends = Some(match ends { None => (p, q), Some((p0, _)) => (p0, q) });
                }
                shape.push(')');
                let to = to.into_iter().collect::<Option<Vec<_>>>().ok_or("an entry that is no end")?;
                let (p, q) = ends.unwrap();
                return Ok((self.st.tm(Tm::Coh(h, to)), p, q));
            }
        }
        shape.push('.');
        *next += 1;
        ms.get(*next - 1).copied().ok_or_else(|| "too many factors".into())
    }

    /// f₁ ; f₂ ; … from the left, and 1 at p for no factor
    fn cells_word(&mut self, b: TyId, p: TmId, fs: &[(TmId, TmId, TmId)]) -> R<TmId> {
        let Some(&(mut r, s, mut e)) = fs.first() else {
            let r = self.refl(p)?;
            return self.coh_abs(r);
        };
        for &(f, _, q) in &fs[1..] {
            r = self.compose(b, s, e, r, q, f);
            e = q;
        }
        Ok(r)
    }

    /// u ≡ g₁ ; g₂ ; …, for the factors of u in groups gᵢ, where an empty group
    /// is an identity. The factors and all their ends are variables.
    fn relink(&mut self, b: TyId, u: TmId, groups: &[usize]) -> R<TmId> {
        let star = self.st.star;
        let Ty::Arr(b0, x, y) = self.st.tyd(b).clone() else { return Err("not between maps".into()) };
        if b0 != star {
            return Err("not between maps".into());
        }
        let mut fs = vec![];
        self.gap_factors(u, 2, &mut fs)?;
        let mut g = crate::star::Gen::default();
        let (a0, a1) = (self.gv(&mut g, star, x), self.gv(&mut g, star, y));
        let gb = self.st.arr(star, a0, a1);
        let mut ms = vec![];
        let mut last: Option<TmId> = None;
        for &f in &fs {
            let tf = self.infer(f)?;
            let Ty::Arr(_, s, t) = self.st.tyd(tf).clone() else { return Err("a factor that is no arrow".into()) };
            let p = match last { Some(p) => p, None => self.gv(&mut g, gb, s) };
            let q = self.gv(&mut g, gb, t);
            let tm = self.st.arr(gb, p, q);
            ms.push((self.gv(&mut g, tm, f), p, q));
            last = Some(q);
        }
        let mut shape = String::new();
        let (l, p, q) = self.relink_side(u, &ms, &mut 0, (a0, a1), &mut shape)?;
        let (mut at, mut i) = (p, 0);
        let mut parts = vec![];
        for &n in groups {
            let w = self.cells_word(gb, at, &ms[i..i + n])?;
            i += n;
            let to = if n == 0 { at } else { ms[i - 1].2 };
            parts.push((w, at, to));
            at = to;
        }
        let r = self.cells_word(gb, p, &parts)?;
        let tu = self.st.arr(gb, p, q);
        let ty = self.eqt(tu, l, r);
        self.gen_coh("ins", format!("relink {} {:?}", shape, groups), g, ty)
    }

    /// u ≡ v by what is left of both when neighbours that cancel are taken away
    fn gap_folded(&mut self, a: TyId, b: TyId, u: TmId, v: TmId) -> R<TmId> {
        let ((u2, p), (v2, q)) = (self.fold_cells(b, u)?, self.fold_cells(b, v)?);
        if p.is_none() && q.is_none() {
            return Err("no neighbours that cancel".into());
        }
        let mut r = if u2 == v2 { self.refl(u2)? } else { self.gap_head(Goal::Eqv, a, u2, v2, &[])? };
        if let Some(p) = p {
            r = self.eqv_then(p, r)?;
        }
        if let Some(q) = q {
            let q = self.eqv_back(q)?;
            r = self.eqv_then(r, q)?;
        }
        Ok(r)
    }

    /// u with two or three neighbouring factors replaced by one coherence
    /// between their ends, as long as there are such: c⁻¹ ; c, also with a
    /// coherence in between. In one step for all of them the gap has as many
    /// leaves as all of them together.
    fn fold_cells(&mut self, b: TyId, u: TmId) -> R<(TmId, Option<TmId>)> {
        let (mut u, mut cell) = (u, None);
        let mut failed: HashSet<Vec<TmId>> = HashSet::new();
        'next: loop {
            let mut fs = vec![];
            self.gap_factors(u, 2, &mut fs)?;
            let mut ms = vec![];
            for &f in &fs {
                let tf = self.infer(f)?;
                let Ty::Arr(_, s, t) = self.st.tyd(tf).clone() else { return Err("a factor that is no arrow".into()) };
                // the given cells in f
                let mut ls = vec![];
                self.gap_leaves(f, &mut ls);
                let mut gs = vec![];
                for l in ls {
                    let tl = self.infer(l)?;
                    if self.st.ty_dim(tl) > 1 {
                        gs.push(l);
                    }
                }
                ms.push(((f, s, t), gs));
            }
            for k in [2, 3] {
                for i in 0..(ms.len() + 1).saturating_sub(k) {
                    let w = &ms[i..i + k];
                    let (g0, g1) = (&w[0].1, &w[k - 1].1);
                    // coherences, or the same cells on both sides
                    if !(g0.iter().all(|x| g1.contains(x)) && g1.iter().all(|x| g0.contains(x)) && w[1..k - 1].iter().all(|m| m.1.is_empty())) {
                        continue;
                    }
                    let part: Vec<TmId> = fs[i..i + k].to_vec();
                    if failed.contains(&part) {
                        continue;
                    }
                    let word: Vec<_> = w.iter().map(|m| m.0).collect();
                    let (s, t) = (word[0].1, word[k - 1].2);
                    let x = self.cells_word(b, s, &word)?;
                    let tx = self.infer(x)?;
                    let made = (|| {
                        // the ends of the given cells stay whole
                        let whole: HashSet<TmId> = self.leaf_ends(&[x])?.into_iter().collect();
                        let c = if s == t { self.cells_word(b, s, &[])? } else {
                            let c = self.gap_head_in(Goal::Eqv, b, s, t, &[], Some(whole)).or_else(|_| self.gap_head(Goal::Eqv, b, s, t, &[]))?;
                            self.coh_abs(c)?
                        };
                        let z = self.gap_head(Goal::Eqv, tx, x, c, &[]).or_else(|_| self.eqv_units(tx, x, c))?;
                        Ok::<_, String>((c, z))
                    })();
                    let Ok((c, z)) = made else {
                        failed.insert(part);
                        continue;
                    };
                    let mut groups = vec![1; ms.len() - k + 1];
                    groups[i] = k;
                    let l = self.relink(b, u, &groups)?;
                    let tl = self.infer(l)?;
                    let Ty::Eqv(_, _, u1) = self.st.tyd(tl).clone() else { unreachable!() };
                    let reps: HashMap<TmId, Option<(TmId, TmId)>> = [(x, Some((c, z)))].into_iter().collect();
                    let (u2, e) = self.eqv_replace(u1, &reps)?;
                    let e = self.eqv_then(l, e.ok_or("nothing to replace")?)?;
                    cell = Some(match cell { None => e, Some(d) => self.eqv_then(d, e)? });
                    u = u2;
                    continue 'next;
                }
            }
            return Ok((u, cell));
        }
    }

    /// u ≡ v for composites of cells between maps that have some factors in
    /// common, up to ≈. What stands between two of them on the one side and on
    /// the other is related by a coherence of its own, in which these factors
    /// do not occur: there an end of such a factor can be the variable that a
    /// cell of type ≡ contracts.
    fn gap_between(&mut self, a: TyId, u: TmId, v: TmId) -> R<TmId> {
        if u == v {
            return self.refl(u);
        }
        let e0 = match self.gap_open(a, u, v) {
            Ok(r) => return Ok(r),
            Err(e) => e,
        };
        let gate = std::mem::replace(&mut self.surface, false);
        let r = self.gap_between_in(a, u, v);
        self.surface = gate;
        r.map_err(|e| format!("{}; {}", e0, e))
    }

    fn gap_between_in(&mut self, a: TyId, u: TmId, v: TmId) -> R<TmId> {
        let Ty::Arr(b, ..) = self.st.tyd(a).clone() else { return Err("not a composite of arrows".into()) };
        if self.st.ty_dim(a) != 2 {
            return Err("not cells between maps".into());
        }
        let (mut fu, mut fv) = (vec![], vec![]);
        self.gap_factors(u, 2, &mut fu)?;
        self.gap_factors(v, 2, &mut fv)?;
        let nu = fu.iter().map(|&x| self.ax_nf(x)).collect::<R<Vec<_>>>()?;
        let nv = fv.iter().map(|&x| self.ax_nf(x)).collect::<R<Vec<_>>>()?;
        // the longest common part
        let (n, m) = (fu.len(), fv.len());
        let same = |i: usize, j: usize| nu[i] == nv[j] && !matches!(nu[i], crate::approx::Val::Unit(_));
        let mut best = vec![vec![0; m + 1]; n + 1];
        for i in (0..n).rev() {
            for j in (0..m).rev() {
                best[i][j] = if same(i, j) { best[i + 1][j + 1] + 1 } else { best[i + 1][j].max(best[i][j + 1]) };
            }
        }
        let (mut i, mut j, mut pairs) = (0, 0, vec![]);
        while i < n && j < m {
            if same(i, j) {
                pairs.push((i, j));
                i += 1;
                j += 1;
            } else if best[i + 1][j] >= best[i][j + 1] { i += 1 } else { j += 1 }
        }
        if pairs.is_empty() {
            return self.gap_folded(a, b, u, v);
        }
        // in v each common factor is c ; r ; d for the r of u
        let mut reps: HashMap<TmId, Option<(TmId, TmId)>> = HashMap::new();
        let (mut gu, mut gv) = (vec![], vec![]);
        let (mut iu, mut run) = (0, 0);
        let mut at = 0;
        for &(i, j) in &pairs {
            let (x, r) = (fv[j], fu[i]);
            run += j - at;
            at = j + 1;
            let (mut before, mut after) = (0, 0);
            if x != r {
                let (tx, tr) = (self.infer(x)?, self.infer(r)?);
                let (Ty::Arr(_, s, t), Ty::Arr(_, s2, t2)) = (self.st.tyd(tx).clone(), self.st.tyd(tr).clone()) else { return Err("a factor that is no arrow".into()) };
                let whole: HashSet<TmId> = self.leaf_ends(&[x])?.into_iter().collect();
                let mut y = r;
                if s != s2 {
                    let c = self.gap_head_in(Goal::Eqv, b, s, s2, &[], Some(whole.clone())).or_else(|_| self.gap_head(Goal::Eqv, b, s, s2, &[]))?;
                    let c = self.coh_abs(c)?;
                    y = self.compose(b, s, s2, c, t2, y);
                    before = 1;
                }
                if t != t2 {
                    let c = self.gap_head_in(Goal::Eqv, b, t2, t, &[], Some(whole)).or_else(|_| self.gap_head(Goal::Eqv, b, t2, t, &[]))?;
                    let c = self.coh_abs(c)?;
                    y = self.compose(b, s, t2, y, t, c);
                    after = 1;
                }
                let e = self.gap_head(Goal::Eqv, tx, x, y, &[]).or_else(|_| self.eqv_units(tx, x, y))?;
                reps.insert(x, Some((y, e)));
            }
            gv.extend([run + before, 1]);
            run = after;
            gu.extend([i - iu, 1]);
            iu = i + 1;
        }
        gv.push(run + m - at);
        gu.push(n - iu);
        let (v1, q) = self.eqv_replace(v, &reps)?;
        // the groups on both sides
        let (lu, lv) = (self.relink(b, u, &gu)?, self.relink(b, v1, &gv)?);
        let mut split = |me: &mut Self, t: TmId, g: &[usize]| -> R<(TmId, Vec<(TmId, TyId)>)> {
            let tt = me.infer(t)?;
            let Ty::Eqv(_, x, w) = me.st.tyd(tt).clone() else { unreachable!() };
            let mut fs = vec![];
            me.gap_factors(x, 2, &mut fs)?;
            let mut ms = vec![];
            for f in fs {
                let tf = me.infer(f)?;
                let Ty::Arr(_, s, t) = me.st.tyd(tf).clone() else { unreachable!() };
                ms.push((f, s, t));
            }
            let (mut at, mut i, mut out) = (ms[0].1, 0, vec![]);
            for &n in g {
                let w = me.cells_word(b, at, &ms[i..i + n])?;
                out.push((w, me.infer(w)?));
                i += n;
                if n > 0 { at = ms[i - 1].2; }
            }
            Ok((w, out))
        };
        let ((wu, pu), (wv, pv)) = (split(self, lu, &gu)?, split(self, lv, &gv)?);
        let mut reps: HashMap<TmId, Option<(TmId, TmId)>> = HashMap::new();
        for (&(x, tx), &(y, ty)) in pu.iter().zip(&pv) {
            if x == y {
                continue;
            }
            if tx != ty {
                return Err("parts between other ends".into());
            }
            let z = self.gap_head(Goal::Eqv, tx, x, y, &[]).or_else(|_| self.gap_folded(tx, b, x, y))?;
            reps.insert(x, Some((y, z)));
        }
        let (w, z) = self.eqv_replace(wu, &reps)?;
        if w != wv {
            return Err("the parts do not fit".into());
        }
        let mut r = lu;
        if let Some(z) = z {
            r = self.eqv_then(r, z)?;
        }
        let lv = self.eqv_back(lv)?;
        r = self.eqv_then(r, lv)?;
        if let Some(q) = q {
            let q = self.eqv_back(q)?;
            r = self.eqv_then(r, q)?;
        }
        Ok(r)
    }

    /// For t = p⟨h⟩, (nat) at a type of multimaps with target T: the term
    /// p ; T(h) and the cell p⟨h⟩ ≡ p ; T(h) (determination, sheet §11). It is
    /// (nat) at the type of that cell, which at 1_σ is given by (nat-β). T is a
    /// carrier or fixed, and then p⟨h⟩ ≡ p.
    fn nat_plain(&mut self, t: TmId) -> R<(TmId, TmId)> {
        let (to, d) = self.nat_plain_in(t, true)?;
        Ok((to, d.ok_or("no cell")?))
    }

    /// p ; T(h) alone, also where h is not a morphism yet (its cells are put in
    /// their types later)
    pub(crate) fn nat_word(&mut self, t: TmId) -> Option<TmId> {
        self.nat_plain_in(t, false).ok().map(|(to, _)| to)
    }

    fn nat_plain_in(&mut self, t: TmId, cell: bool) -> R<(TmId, Option<TmId>)> {
        let no = || Err("not (nat) at a multimap into a carrier or a fixed object".to_string());
        let Tm::Sg(SgK::Nat(c), b, a) = self.st.tmd(t).clone() else { return no() };
        let n = self.sig_entries(b)?.1.len();
        let m = a.len() - 2 * n - 1;
        let (sg, p) = (a[..n].to_vec(), a[2 * n + m]);
        // t at the generic τ and h, and the cell's type there
        let (blk, tt) = self.generic_for(b, &sg, n, c, None)?;
        let bt: Vec<TmId> = blk.iter().map(|&v| self.st.var(v)).collect();
        let cg = self.st.open_ty(c, &bt);
        let Some((_, out)) = self.op_parts(cg) else { return no() };
        let map = if self.st.mentions_var(out, &blk) {
            let Some(k) = tt.iter().position(|&x| x == out) else { return no() };
            Some(k)
        } else { None };
        // the kernel's p is S(1) ; r. For several inputs that is a composite in
        // the slots, and r is what the user writes
        let r0 = match self.st.tmd(p).clone() {
            Tm::MM(Mm::Comp, xs) if xs.len() > 1 => {
                let mut units = true;
                for &x in &xs[1..] {
                    units &= matches!(self.st.tmd(x), Tm::MM(Mm::Slot, _)) || matches!(self.ax_nf(x)?, crate::approx::Val::Unit(_));
                }
                if units { xs[0] } else { p }
            }
            // 1 ; r
            Tm::Coh(_, xs) if xs.len() == 5 => {
                let (r, one) = (xs[4], xs[2]);
                let (tr, tp) = (self.infer(r)?, self.infer(p)?);
                if tr == tp && matches!(self.ax_nf(one)?, crate::approx::Val::Unit(_)) { r } else { p }
            }
            _ => p,
        };
        let plain = |me: &mut Self, h: &[TmId]| -> R<TmId> {
            match map {
                None => Ok(r0),
                Some(k) => {
                    let f = me.sig_maps(b, h)[k].ok_or("no map at a carrier")?;
                    me.comp(r0, f)
                }
            }
        };
        let to = plain(self, &a[2 * n..2 * n + m])?;
        if !cell {
            return Ok((to, None));
        }
        let mut ag = sg.clone();
        ag.extend(bt.iter().copied());
        ag.push(p);
        let l = self.st.tm(Tm::Sg(SgK::Nat(c), b, ag));
        let r = plain(self, &bt[n..])?;
        let ty = self.st.ty(Ty::Eqv(cg, l, r));
        let (kn, _) = self.nat_heads(b, n, ty, &blk);
        // at 1_σ: p⟨1⟩ ≡ p ≡ p ; 1
        let mut ab = sg.clone();
        ab.push(p);
        let mut at = self.st.tm(Tm::Sg(SgK::NatB(c), b, ab));
        let one = self.sig_id(b, &sg)?;
        let p1 = plain(self, &one)?;
        if p1 != p {
            let tp = self.infer(p)?;
            let u = self.gap_open(tp, p, p1)?;
            at = self.eqv_then(at, u)?;
        }
        let mut d = a[..2 * n + m].to_vec();
        d.push(at);
        let d = self.st.tm(Tm::Sg(kn, b, d));
        self.infer(d)?;
        Ok((to, Some(d)))
    }

    /// t with p ; T(h) for each p⟨h⟩ that stands in it as a map, and the cell
    fn nat_all(&mut self, t: TmId) -> R<(TmId, Option<TmId>)> {
        let (mut t, mut c) = (t, None);
        // p can have the same form again. Each step takes one such node off
        for _ in 0..16 {
            let mut ls = vec![];
            self.gap_leaves(t, &mut ls);
            let mut reps: HashMap<TmId, Option<(TmId, TmId)>> = HashMap::new();
            for l in ls {
                if let Ok(r) = self.nat_plain(l) {
                    reps.insert(l, Some(r));
                }
            }
            if reps.is_empty() {
                break;
            }
            let (t2, e) = self.eqv_replace(t, &reps)?;
            let Some(e) = e else { break };
            c = Some(match c {
                None => e,
                Some(c) => self.eqv_then(c, e)?,
            });
            t = t2;
        }
        Ok((t, c))
    }

    /// Are x and y the same up to ≈ and p⟨h⟩ ≡ p ; T(h)?
    pub(crate) fn nat_same(&mut self, x: TmId, y: TmId) -> bool {
        match (self.nat_all(x), self.nat_all(y)) {
            (Ok((x, cx)), Ok((y, cy))) => (cx.is_some() || cy.is_some()) && self.ax_eq(x, y).unwrap_or(false),
            _ => false,
        }
    }

    /// x⁻¹ ; c ; y for a cell c : u → v (or u ≡ v) and x : u ≡ u′, y : v ≡ v′
    fn cell_between(&mut self, c: TmId, x: &[TmId], y: &[TmId]) -> R<TmId> {
        let mut r = c;
        for (z, left) in x.iter().map(|&z| (z, true)).chain(y.iter().map(|&z| (z, false))) {
            let mut z = if left { self.eqv_back(z)? } else { z };
            let tr = self.infer(r)?;
            // the cell can stand at another writing of the end, such as 1 ; p
            if let (Ty::Arr(b, u, v) | Ty::Eqv(b, u, v), Ty::Eqv(_, w, w2)) = (self.st.tyd(tr).clone(), { let tz = self.infer(z)?; self.st.tyd(tz).clone() }) {
                if left && w2 != u {
                    let g = self.gap_open(b, w2, u)?;
                    z = self.eqv_then(z, g)?;
                } else if !left && w != v {
                    let g = self.gap_open(b, v, w)?;
                    z = self.eqv_then(g, z)?;
                }
            }
            r = match self.st.tyd(tr).clone() {
                Ty::Eqv(..) => if left { self.eqv_then(z, r)? } else { self.eqv_then(r, z)? },
                Ty::Arr(b, u, v) => {
                    let tz = self.infer(z)?;
                    let Ty::Eqv(_, w, w2) = self.st.tyd(tz).clone() else { return Err("a cell of type ≡ is wanted".into()) };
                    let z = self.coh_abs(z)?;
                    if left { self.compose(b, w, u, z, v, r) } else { self.compose(b, u, v, r, w2, z) }
                }
                _ => return Err("a cell in an inner gap".into()),
            };
        }
        Ok(r)
    }

    /// the letters of a map: the factors that are no composites, without 1
    fn map_letters(&mut self, t: TmId, out: &mut Vec<TmId>) -> R<()> {
        if let Tm::Coh(_, a) = self.st.tmd(t).clone() {
            for x in a {
                if self.infer(x)? != self.st.star && !matches!(self.ax_nf(x)?, crate::approx::Val::Unit(_)) {
                    self.map_letters(x, out)?;
                }
            }
        } else {
            out.push(t);
        }
        Ok(())
    }

    fn map_word(&mut self, ls: &[TmId]) -> R<Option<TmId>> {
        let mut r = None;
        for &x in ls {
            r = Some(match r { None => x, Some(y) => self.comp(y, x)? });
        }
        Ok(r)
    }

    /// The naturality of a word: w ; T(h) ≡ e, for w over σ and e the same word
    /// over τ after S(h). The letters are passed from right to left, each with
    /// the component `hs[i]` of h : l ; T′(h) ≡ S′(h) ; l′. The steps are returned,
    /// and the
    /// cells l⟨h⟩ ≡ l ; T′(h) that were used, each with its component
    fn nat_end(&mut self, w: TmId, f: Option<TmId>, e: TmId, hs: &[TmId]) -> R<(Vec<TmId>, Vec<(TmId, TmId)>)> {
        let (mut ls, mut goal) = (vec![], vec![]);
        self.map_letters(w, &mut ls)?;
        self.map_letters(e, &mut goal)?;
        // (l ; T′(h) by letters, S′(h) ; l′ by letters, the component)
        let mut comps = vec![];
        for &h in hs {
            let th = self.infer(h)?;
            let Ty::Eqv(_, l, r) = self.st.tyd(th).clone() else { continue };
            let Some(x) = self.nat_word(l) else { continue };
            let (mut lx, mut lr) = (vec![], vec![]);
            self.map_letters(x, &mut lx)?;
            self.map_letters(r, &mut lr)?;
            comps.push((lx, lr, h));
        }
        // which component each letter takes, or none. `done` is what stands to
        // the right of the map that is still to be passed
        fn find(n: usize, ls: &[TmId], pend: Option<TmId>, done: Vec<TmId>, comps: &[(Vec<TmId>, Vec<TmId>, TmId)], goal: &[TmId], maps: &dyn Fn(TmId) -> bool, path: &mut Vec<(usize, usize)>) -> bool {
            if n == 0 {
                let mut all: Vec<TmId> = pend.into_iter().collect();
                all.extend(done);
                return all == goal;
            }
            let l = ls[n - 1];
            for (i, (x, r, _)) in comps.iter().enumerate() {
                let mut here = vec![l];
                here.extend(pend);
                if *x != here {
                    continue;
                }
                let (p2, rest) = if r.len() > 1 && maps(r[0]) { (Some(r[0]), &r[1..]) } else { (None, &r[..]) };
                let mut d2 = rest.to_vec();
                d2.extend(done.iter().copied());
                path.push((n - 1, i));
                if find(n - 1, ls, p2, d2, comps, goal, maps, path) {
                    return true;
                }
                path.pop();
            }
            if pend.is_none() {
                let mut d2 = vec![l];
                d2.extend(done);
                return find(n - 1, ls, None, d2, comps, goal, maps, path);
            }
            false
        }
        let mut path = vec![];
        let maps = |x: TmId| hs.contains(&x);
        if !find(ls.len(), &ls, f, vec![], &comps, &goal, &maps, &mut path) {
            return Err("the end is not a word of entries".into());
        }
        let mut cur = match f { Some(f) => self.comp(w, f)?, None => w };
        let base = self.infer(cur)?;
        let (mut steps, mut used) = (vec![], vec![]);
        let mut right: Vec<TmId> = ls.clone();
        right.extend(f);
        for (q, i) in path {
            let (lx, lr, h) = comps[i].clone();
            let th = self.infer(h)?;
            let Ty::Eqv(_, l, r) = self.st.tyd(th).clone() else { unreachable!() };
            let (x, d) = self.nat_plain(l)?;
            used.push((d, h));
            let d = self.eqv_back(d)?;
            let d = self.eqv_then(d, h)?;
            let tail = right[q + lx.len()..].to_vec();
            let pre = self.map_word(&ls[..q])?;
            let mut mid = match pre { Some(p) => self.comp(p, x)?, None => x };
            for &y in &tail {
                mid = self.comp(mid, y)?;
            }
            if cur != mid {
                steps.push(self.gap_open(base, cur, mid)?);
            }
            let reps: HashMap<TmId, Option<(TmId, TmId)>> = [(x, Some((r, d)))].into_iter().collect();
            let (to, z) = self.eqv_replace(mid, &reps)?;
            steps.push(z.ok_or("nothing to replace")?);
            cur = to;
            right = right[..q].to_vec();
            right.extend(lr);
            right.extend(tail);
        }
        if cur != e {
            steps.push(self.gap_open(base, cur, e)?);
        }
        Ok((steps, used))
    }

    /// For t = p⟨h⟩ with p : a → b (or a ≡ b) a cell between maps with target
    /// T: p⟨h⟩ ≡ x⁻¹ ; (p ▹ T(h)) ; y, where x : a ; T(h) ≡ a′ and
    /// y : b ; T(h) ≡ b′ are the pastings of the cells of h. Returned: this
    /// cell, x and y. It is (nat) at its own type, given at 1_σ by (nat-β) and
    /// coherences.
    fn nat_square(&mut self, t: TmId) -> R<(TmId, Vec<TmId>, Vec<TmId>)> {
        let no = || Err("not (nat) at a cell between words of entries".to_string());
        let Tm::Sg(SgK::Nat(c), b, a) = self.st.tmd(t).clone() else { return no() };
        let n = self.sig_entries(b)?.1.len();
        let m = a.len() - 2 * n - 1;
        let (sg, p, end) = (a[..n].to_vec(), a[2 * n + m], a[n..2 * n + m].to_vec());
        let (blk, tt) = self.generic_for(b, &sg, n, c, None)?;
        let bt: Vec<TmId> = blk.iter().map(|&v| self.st.var(v)).collect();
        let cg = self.st.open_ty(c, &bt);
        let (Ty::Arr(base, s, u) | Ty::Eqv(base, s, u)) = self.st.tyd(cg).clone() else { return no() };
        let Some((_, out)) = self.op_parts(base) else { return no() };
        let f = if self.st.mentions_var(out, &blk) {
            let Some(k) = tt.iter().position(|&x| x == out) else { return no() };
            Some(self.sig_maps(b, &bt[n..])[k].ok_or("no map at a carrier")?)
        } else { None };
        let tp = self.infer(p)?;
        let (Ty::Arr(_, ps, pu) | Ty::Eqv(_, ps, pu)) = self.st.tyd(tp).clone() else { return no() };
        // everything at the generic h first
        let (x, mut used) = self.nat_end(ps, f, s, &bt[n..])?;
        let (y, used2) = self.nat_end(pu, f, u, &bt[n..])?;
        used.extend(used2);
        let w = match f { Some(f) => self.whisk1(p, f, false)?, None => p };
        let r = self.cell_between(w, &x, &y)?;
        let mut one = sg.clone();
        one.extend(self.sig_id(b, &sg)?);
        let mut put = |me: &mut Self, x: TmId, to: &[TmId]| -> R<TmId> {
            let sol: HashMap<VarId, TmId> = blk.iter().copied().zip(to.iter().copied()).collect();
            let r = me.st.subst_tm_kept(x, &sol);
            me.renorm(r)
        };
        // at 1_σ: the cells l⟨1⟩ ≡ l ; 1 are (nat) there, so they are ≡ what
        // they were made from, and p⟨1⟩ ≡ p
        let r1 = put(self, r, &one)?;
        let mut reps: HashMap<TmId, Option<(TmId, TmId)>> = HashMap::new();
        for &(d, _) in &used {
            let d1 = put(self, d, &one)?;
            let Tm::Sg(SgK::Nat(kc), kb, ka) = self.st.tmd(d1).clone() else { return no() };
            let kn = self.sig_entries(kb)?.1.len();
            let at = *ka.last().unwrap();
            let mut ba = ka[..kn].to_vec();
            ba.push(at);
            let beta = self.st.tm(Tm::Sg(SgK::NatB(kc), kb, ba));
            reps.insert(d1, Some((at, beta)));
        }
        let (r2, q) = self.eqv_replace(r1, &reps)?;
        let mut pb = sg.clone();
        pb.push(p);
        let pb = self.st.tm(Tm::Sg(SgK::NatB(c), b, pb));
        let z = self.gap_between(tp, p, r2)?;
        let mut at = self.eqv_then(pb, z)?;
        if let Some(q) = q {
            let q = self.eqv_back(q)?;
            at = self.eqv_then(at, q)?;
        }
        let mut ag = sg.clone();
        ag.extend_from_slice(&bt);
        ag.push(p);
        let l = self.st.tm(Tm::Sg(SgK::Nat(c), b, ag));
        let ty = self.st.ty(Ty::Eqv(cg, l, r));
        let (kn, _) = self.nat_heads(b, n, ty, &blk);
        let mut d = a[..2 * n + m].to_vec();
        d.push(at);
        let d = self.st.tm(Tm::Sg(kn, b, d));
        self.infer(d)?;
        let mut d = d;
        let mut x = x.into_iter().map(|z| put(self, z, &end)).collect::<R<Vec<_>>>()?;
        let mut y = y.into_iter().map(|z| put(self, z, &end)).collect::<R<Vec<_>>>()?;
        // a component is often itself (l⟨h⟩ ≡ l ; T′(h)) ; h₀, for the user's
        // h₀. Then the first cell is cancelled in x and y
        let mut reps: HashMap<TmId, Option<(TmId, TmId)>> = HashMap::new();
        for (c, h) in used {
            let (c, h) = (put(self, c, &end)?, put(self, h, &end)?);
            let Tm::Coh(k, ka) = self.st.tmd(h).clone() else { continue };
            let Some(&[first, h0]) = ka.last_chunk::<2>() else { continue };
            if first != c {
                continue;
            }
            let back = self.eqv_back(c)?;
            let long = self.eqv_then(back, h)?;
            if self.eqv_then(c, h0)? != h || !matches!(self.st.tmd(long), Tm::Coh(k2, _) if *k2 == k) {
                continue;
            }
            let tl = self.infer(long)?;
            if self.infer(h0)? == tl {
                reps.insert(long, Some((h0, self.gap_open(tl, long, h0)?)));
            }
        }
        if !reps.is_empty() {
            let td = self.infer(d)?;
            let Ty::Eqv(_, _, r) = self.st.tyd(td).clone() else { return no() };
            if let (_, Some(c)) = self.eqv_replace(r, &reps)? {
                d = self.eqv_then(d, c)?;
                for z in x.iter_mut().chain(y.iter_mut()) {
                    *z = self.eqv_replace(*z, &reps)?.0;
                }
            }
        }
        Ok((d, x, y))
    }

    fn eqv_backs(&mut self, xs: &[TmId]) -> R<Vec<TmId>> {
        xs.iter().rev().map(|&x| self.eqv_back(x)).collect()
    }

    /// Between the user's square (r ▹ h) ; y ≡ x ; r′ and r⟨h⟩ ≡ r′, both ways
    fn move_square(&mut self, t: TmId, have: TyId, want: TyId) -> R<TmId> {
        let no = || Err("not the same square".to_string());
        let (Ty::Eqv(a, p, _), Ty::Eqv(b, s2, u2)) = (self.st.tyd(have).clone(), self.st.tyd(want).clone()) else { return no() };
        let is_nat = |me: &Self, x: TmId| matches!(me.st.tmd(x), Tm::Sg(SgK::Nat(_), ..));
        let (nat, to_nat) = if is_nat(self, s2) { (s2, true) } else if is_nat(self, p) { (p, false) } else { return no() };
        let (d, x, y) = self.nat_square(nat)?;
        // t between w and w′, and then whiskered to the ends that are wanted
        let (t, x, y) = if to_nat { (t, x, y) } else {
            let d = self.eqv_back(d)?;
            (self.eqv_then(d, t)?, self.eqv_backs(&x)?, self.eqv_backs(&y)?)
        };
        let tt = self.infer(t)?;
        let Ty::Eqv(_, w, w2) = self.st.tyd(tt).clone() else { return no() };
        let (Ty::Arr(_, l, r) | Ty::Eqv(_, l, r), Ty::Arr(_, l2, r2) | Ty::Eqv(_, l2, r2)) = (self.st.tyd(a).clone(), self.st.tyd(b).clone()) else { return no() };
        let (cx, cy) = (if l == l2 { vec![] } else { x }, if r == r2 { vec![] } else { y });
        let (p1, q1) = (self.cell_between(w, &cx, &cy)?, self.cell_between(w2, &cx, &cy)?);
        if self.infer(p1)? != b {
            return no();
        }
        let mut e = if p1 == w { t } else {
            let reps: HashMap<TmId, Option<(TmId, TmId)>> = [(w, Some((w2, t)))].into_iter().collect();
            match self.eqv_replace(p1, &reps)? {
                (to, Some(c)) if to == q1 => c,
                _ => return no(),
            }
        };
        let mut from = s2;
        if to_nat {
            let td = self.infer(d)?;
            let Ty::Eqv(_, _, w) = self.st.tyd(td).clone() else { return no() };
            from = w;
        }
        if from != p1 {
            let z = self.gap_between(b, from, p1)?;
            e = self.eqv_then(z, e)?;
        }
        if to_nat {
            e = self.eqv_then(d, e)?;
        }
        if q1 != u2 {
            let z = self.gap_between(b, q1, u2)?;
            e = self.eqv_then(e, z)?;
        }
        if self.infer(e)? == want { Ok(e) } else { no() }
    }

    /// y ≡ x for maps that are the same up to ≈ and p⟨h⟩ ≡ p ; T(h)
    pub(crate) fn nat_gap(&mut self, a: TyId, y: TmId, x: TmId) -> R<TmId> {
        if self.op_parts(a).is_none() {
            return Err("not between maps".into());
        }
        // y ≡ y₁ ≡ x₁ ≡ x
        let ((x1, cx), (y1, cy)) = (self.nat_all(x)?, self.nat_all(y)?);
        if (cx.is_none() && cy.is_none()) || !self.ax_eq(x1, y1)? {
            return Err("not the same map".into());
        }
        let mut e = self.eqv_gap(a, y1, x1)?;
        if let Some(c) = cy {
            e = self.eqv_then(c, e)?;
        }
        if let Some(c) = cx {
            let c = self.eqv_back(c)?;
            e = self.eqv_then(e, c)?;
        }
        Ok(e)
    }

    /// A cell between maps moved to a type whose ends differ by p⟨h⟩ ≡ p ; T(h).
    /// The user who proves that h preserves an entry writes r ; h ≡ h ; r′, and
    /// the type of the component of h there has r⟨h⟩.
    fn move_nat(&mut self, t: TmId, have: TyId, want: TyId) -> R<TmId> {
        let no = || Err("not the same cell".to_string());
        let (Ty::Eqv(a, s, u), Ty::Eqv(b, s2, u2)) = (self.st.tyd(have).clone(), self.st.tyd(want).clone()) else { return no() };
        if a != b || self.op_parts(a).is_none() {
            return no();
        }
        let mut r = t;
        for (x, y, left) in [(s, s2, true), (u, u2, false)] {
            if x == y {
                continue;
            }
            let e = if self.ax_eq(x, y)? { self.eqv_gap(a, y, x)? } else { self.nat_gap(a, y, x)? };
            r = if left { self.eqv_then(e, r)? } else { let e = self.eqv_back(e)?; self.eqv_then(r, e)? };
        }
        if self.infer(r)? == want { Ok(r) } else { no() }
    }

    /// A cell of an inner gap moved to ends that are ≡ to its own: one
    /// coherence over the cell and s₂ ≡ s, u ≡ u₂. The cells of that gap do not
    /// compose with those of the last gap, so the ends are changed by ≡
    fn move_gap(&mut self, t: TmId, have: TyId, want: TyId) -> R<TmId> {
        let (Ty::Gap(n, a, s, u), Ty::Gap(n2, b, s2, u2)) = (self.st.tyd(have).clone(), self.st.tyd(want).clone()) else {
            return Err("no cell of an inner gap".into());
        };
        if (n, a) != (n2, b) || self.op_parts(a).is_none() || !matches!(self.st.tyd(a), Ty::Arr(..)) {
            return Err("cells of different gaps".into());
        }
        let (mut es, tk, mut sig) = self.eqv_sphere(a)?;
        let mut put = |me: &mut Self, ty: TyId, x: TmId| {
            es.push(Entry { ty });
            sig.push(x);
            me.st.lvl(es.len() as u32 - 1)
        };
        let (ls, lu) = (put(self, tk, s), put(self, tk, u));
        let tc = self.st.ty(Ty::Gap(n, tk, ls, lu));
        put(self, tc, t);
        let mut end = |me: &mut Self, x: TmId, lx: TmId, y: TmId| -> R<TmId> {
            if x == y {
                return Ok(lx);
            }
            let e = me.eqv_gap(a, x, y)?;
            let ly = put(me, tk, y);
            let te = me.st.ty(Ty::Eqv(tk, lx, ly));
            put(me, te, e);
            Ok(ly)
        };
        let (ls2, lu2) = (end(self, s, ls, s2)?, end(self, u, lu, u2)?);
        let ty = self.st.ty(Ty::Gap(n, tk, ls2, lu2));
        let h = self.mk_head(es, ty, "ins");
        let h = self.check_gap_head(h)?;
        let r = self.st.tm(Tm::Coh(h, sig));
        if self.infer(r)? == want { Ok(r) } else { Err("the coherence found has another type".into()) }
    }

    /// A cell t moved to a type that is the same up to ≈: one coherence over
    /// t and the gap, or for a cell of type ≡ a coherence at each end
    pub(crate) fn move_cell(&mut self, t: TmId, want: TyId) -> R<TmId> {
        let have = self.infer(t)?;
        if have == want {
            return Ok(t);
        }
        if !self.ty_approx(have, want)? {
            if let Ok(r) = self.move_nat(t, have, want) {
                return Ok(r);
            }
            let q = self.move_square(t, have, want);
            if let Ok(r) = q {
                return Ok(r);
            }
            return Err(format!("{} and {} are not the same up to associativity, units and whisker distribution", self.pp_ty(have), self.pp_ty(want)));
        }
        // the two-step form first: approx.rs reads it as the word p ; t ; q
        if let (Ty::Eqv(a, s, u), Ty::Eqv(b, s2, u2)) = (self.st.tyd(have).clone(), self.st.tyd(want).clone()) {
            if a == b {
                let r = (|| {
                    let p = self.eqv_gap(a, s2, s)?;
                    let q = self.eqv_gap(a, u, u2)?;
                    let r = if s2 == s { t } else { self.eqv_then(p, t)? };
                    if u == u2 { Ok(r) } else { self.eqv_then(r, q) }
                })();
                if r.is_ok() {
                    return r;
                }
            }
        }
        self.gap_at(want, &[t]).or_else(|e| self.move_gap(t, have, want).map_err(|_| e))
    }
}
