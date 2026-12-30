//! A cell of the free Gray structure 𝔉 written as a term (its value is that
//! cell), for composites of any dimension with interchangers.
//!
//! A generator over the maps x₀ → x_n is a chain c = u₁ ⊗ … ⊗ u_r, one entry
//! for each step, some of them maps. Its dimension is that of the u_i together,
//! where a map has 0. A cell of dimension k is given by its set of
//! k-generators and by its *frame*: for each level j < k the two sets of
//! j-generators that are its ends.
//!
//! `real` writes such a cell. The ends of the term are again `real` of the
//! ends, so cells that meet have equal terms there.
//!
//! - One generator alone is a coherence between its ends, over the entries that
//!   it uses. There are no other cells of its dimension over them.
//! - For a cell with more generators, one is done after the other. Each stands
//!   in a larger cell, so it is whiskered at each level by the generators
//!   before and after it (`lift`).
//!
//! The whiskers are written out. As one coherence over the whole context a part
//! would not do: there can be a second cell with the same ends.

use crate::check::Checker;
use crate::grpd::Gen;
use crate::syntax::*;

type R<T> = Result<T, String>;
type Chain = Vec<TmId>;
type Set = Vec<Chain>;
type Frame = Vec<(Set, Set)>;

fn minus(a: &Set, b: &Set) -> Set {
    a.iter().filter(|c| !b.contains(c)).cloned().collect()
}

fn plus(a: &Set, b: &Set) -> Set {
    let mut r = a.clone();
    r.extend(b.iter().cloned());
    r.sort();
    r.dedup();
    r
}

fn within(a: &Set, b: &Set) -> bool {
    a.iter().all(|c| b.contains(c))
}

fn meet(a: &Set, b: &Set) -> bool {
    a.iter().any(|c| b.contains(c))
}

impl Checker {
    /// ∂ of a set of generators: the part with sign − and the part with sign +
    fn bd(&mut self, w: &Set) -> R<(Set, Set)> {
        let (mut neg, mut pos): (Set, Set) = (vec![], vec![]);
        for c in w {
            let mut odd = false;
            for i in 0..c.len() {
                let d = self.sph(c[i])?.1.len();
                if d > 0 {
                    let (_, s, t) = self.cell_of(c[i])?;
                    for (e, sign) in [(s, odd), (t, !odd)] {
                        let mut v = c.clone();
                        v[i] = e;
                        let (to, from) = if sign { (&mut pos, &mut neg) } else { (&mut neg, &mut pos) };
                        match from.iter().position(|x| *x == v) {
                            Some(p) => {
                                from.remove(p);
                            }
                            None => to.push(v),
                        }
                    }
                }
                odd ^= d % 2 == 1;
            }
        }
        neg.sort();
        pos.sort();
        Ok((neg, pos))
    }

    /// the frame of one generator
    pub(crate) fn frame_of(&mut self, c: &Chain) -> R<Frame> {
        let (mut s, mut t) = (vec![c.clone()], vec![c.clone()]);
        let mut k = 0;
        for &u in c {
            k += self.sph(u)?.1.len();
        }
        let mut f = vec![];
        for _ in 0..k {
            (s, t) = (self.bd(&s)?.0, self.bd(&t)?.1);
            f.push((s.clone(), t.clone()));
        }
        f.reverse();
        Ok(f)
    }

    /// the coherence e → e₂ over the entries that it and c use
    pub(crate) fn over(&mut self, e: TmId, e2: TmId, c: &[TmId], gens: &[TmId]) -> R<TmId> {
        let ty = self.infer(e)?;
        if self.infer(e2)? != ty {
            return Err("internal: a cell as a term: ends of different types".into());
        }
        let ty = self.st.arr(ty, e, e2);
        let mut fv = vec![];
        self.au_vars_ty(ty, &mut fv);
        for &x in c {
            self.au_vars(x, &mut fv);
        }
        let mut i = 0;
        while i < fv.len() {
            let t = self.st.vars[fv[i] as usize].ty;
            self.au_vars_ty(t, &mut fv);
            i += 1;
        }
        let g = Gen { vs: self.gen_of(gens).vs.into_iter().filter(|v| fv.contains(v)).collect() };
        let h = self.gen_head(&g, ty, "part")?;
        let args = g.vs.iter().map(|&v| self.st.var(v)).collect();
        self.coh_at(h, args)
    }

    /// one generator alone
    pub(crate) fn atom(&mut self, c: &Chain, gens: &[TmId]) -> R<TmId> {
        if let [x] = c[..] {
            return Ok(x);
        }
        let f = self.frame_of(c)?;
        let Some((s, t)) = f.last() else { return self.chain_comp(c)?.ok_or_else(|| "internal: an empty chain".into()) };
        let (s, t) = (self.real(s, &f[..f.len() - 1], gens)?, self.real(t, &f[..f.len() - 1], gens)?);
        self.over(s, t, c, gens)
    }

    /// the cell with the generators w and the frame f
    pub(crate) fn real(&mut self, w: &Set, f: &[(Set, Set)], gens: &[TmId]) -> R<TmId> {
        if f.is_empty() {
            let [c] = &w[..] else { return Err("internal: a cell as a term: a composite of maps expected".into()) };
            return self.atom(c, gens);
        }
        let mut acc = None;
        for v in self.parts(w, f, gens)? {
            acc = Some(match acc {
                Some(u) => self.comp_any(u, v)?,
                None => v,
            });
        }
        match acc {
            Some(v) => Ok(v),
            None => {
                let (s, below) = (&f[f.len() - 1].0, &f[..f.len() - 1]);
                let s = self.real(s, below, gens)?;
                self.over(s, s, &[], gens)
            }
        }
    }

    /// the same cell as a row of cells with one generator each
    pub(crate) fn parts(&mut self, w: &Set, f: &[(Set, Set)], gens: &[TmId]) -> R<Vec<TmId>> {
        let (mut left, mut at) = (w.clone(), f[f.len() - 1].0.clone());
        let mut out = vec![];
        while !left.is_empty() {
            let mut next = None;
            for (i, c) in left.iter().enumerate() {
                let (s, t) = self.bd(&vec![c.clone()])?;
                if within(&s, &at) {
                    next = Some((i, s, t));
                    break;
                }
            }
            let (i, s, t) = next.ok_or("ps: the cells of a composite are not in a row")?;
            let c = left.remove(i);
            let to = plus(&minus(&at, &s), &t);
            let mut fr = f[..f.len() - 1].to_vec();
            fr.push((at, to.clone()));
            let own = self.frame_of(&c)?;
            out.push(self.lift(&c, &own, &fr, gens)?);
            at = to;
        }
        if at != f[f.len() - 1].1 {
            return Err("internal: a cell as a term: a row with another end".into());
        }
        Ok(out)
    }

    /// the generator c, with its frame own, whiskered so that its ends at the
    /// levels of f are those of f
    fn lift(&mut self, c: &Chain, own: &Frame, f: &[(Set, Set)], gens: &[TmId]) -> R<TmId> {
        let l = f.len() - 1;
        let (s, t) = &f[l];
        if l == 0 {
            if f[0] != own[0] {
                return Err("internal: a cell as a term: a generator between other maps".into());
            }
            return self.atom(c, gens);
        }
        let rest = minus(s, &own[l].0);
        if rest.len() + own[l].0.len() != s.len() || rest != minus(t, &own[l].1) {
            return Err("internal: a cell as a term: a generator that does not fit its ends".into());
        }
        // the generators before c's own at this level, and the others after it
        let mut before: Set = vec![];
        let mut goal = own[l].0.clone();
        while let Some(g) = goal.pop() {
            let s = self.bd(&vec![g])?.0;
            for r in &rest {
                if !before.contains(r) && meet(&self.bd(&vec![r.clone()])?.1, &s) {
                    before.push(r.clone());
                    goal.push(r.clone());
                }
            }
        }
        before.sort();
        let after = minus(&rest, &before);
        let (b, a) = (self.bd(&before)?, self.bd(&after)?);
        let (lo, hi) = (&f[l - 1].0, &f[l - 1].1);
        let mid = (plus(&minus(lo, &b.0), &b.1), plus(&minus(hi, &a.1), &a.0));
        let mut fr = f[..l - 1].to_vec();
        fr.push(mid.clone());
        let mut x = self.lift(c, own, &fr, gens)?;
        for (cells, ends, left) in [(before, (lo.clone(), mid.0), true), (after, (mid.1, hi.clone()), false)] {
            if !cells.is_empty() {
                fr[l - 1] = ends;
                let z = self.real(&cells, &fr, gens)?;
                x = self.wh(x, z, l - 1, left)?;
            }
        }
        // the ends at level l as `real` writes them
        for (side, w) in [s, t].into_iter().enumerate() {
            let e = self.real(w, &f[..l], gens)?;
            let (_, px) = self.sph(x)?;
            let (from, to) = if side == 0 { (e, px[l].0) } else { (px[l].1, e) };
            if from != to {
                let k = self.over(from, to, &[], gens)?;
                x = self.wh(x, k, l, side == 0)?;
            }
        }
        Ok(x)
    }

    /// the value of a coherence and its frame, over its entries gens
    pub(crate) fn value_of(&mut self, h: HeadId, gens: &[TmId]) -> R<(Set, Frame)> {
        let ty = self.st.heads.get(h).ty;
        let set = |w: &crate::gray::TSet| -> Set {
            let mut s: Set = w.iter().map(|c| c.iter().map(|&l| gens[l as usize]).collect()).collect();
            s.sort();
            s
        };
        let w = self.gray.side_one(&self.st, h)?.ok_or("internal: ps")?;
        let (mut f, mut ty) = (vec![], ty);
        while let Ty::Arr(b, s, t) = *self.st.tyd(ty) {
            if matches!(self.st.tyd(b), Ty::Star) {
                break;
            }
            let (s, t) = (self.gray.top_s(&self.st, s)?, self.gray.top_s(&self.st, t)?);
            f.push((set(&s), set(&t)));
            ty = b;
        }
        f.reverse();
        Ok((set(&w), f))
    }

    /// `value_of` for a coherence whose context starts with maps into the
    /// object b, with a chain of maps with one input after it. With several
    /// inputs before b the value is that of the planar reading
    /// (slotcell.rs), which leaves out the maps without a cell; they are put
    /// back here. None for a context of another form
    pub(crate) fn value_after(&mut self, h: HeadId, gens: &[TmId], b: TmId) -> R<Option<(Set, Frame)>> {
        let (Some(w), Some(f)) = (self.slot_w.get(&h).cloned(), self.slot_f.get(&h).cloned()) else {
            return if self.pure_head(h) { self.value_of(h, gens).map(Some) } else { Ok(None) };
        };
        // for each step after b: its map, if it is the only one
        let (mut only, mut at) = (vec![], b);
        loop {
            let mut maps = vec![];
            for &x in gens {
                let t = self.infer(x)?;
                if let Some((ins, out)) = self.op_parts(t) {
                    if ins.contains(&at) {
                        if ins.len() > 1 {
                            return Ok(None);
                        }
                        maps.push((x, out));
                    }
                }
            }
            let Some(&(x, out)) = maps.first() else { break };
            only.push(if maps.len() == 1 { Some(x) } else { None });
            at = out;
        }
        let with = only.iter().filter(|x| x.is_none()).count();
        let set = |w: &Vec<Vec<usize>>| -> Option<Set> {
            let mut s: Set = vec![];
            for c in w {
                if c.len() != with + 1 {
                    return None;
                }
                let mut it = c.iter().map(|&l| gens[l]);
                let mut v = vec![it.next()?];
                for x in &only {
                    v.push(match x { Some(x) => *x, None => it.next()? });
                }
                s.push(v);
            }
            s.sort();
            Some(s)
        };
        let Some(w) = set(&w) else { return Ok(None) };
        let mut fr = vec![];
        for (s, t) in f.iter() {
            let (Some(s), Some(t)) = (set(s), set(t)) else { return Ok(None) };
            fr.push((s, t));
        }
        Ok(Some((w, fr)))
    }
}
