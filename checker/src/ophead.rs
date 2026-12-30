//! The 1-dual of a globular coherence (S127, sheet §§2, 5 "Gaps"). Cells
//! in gap 0 of unary maps, (⟦D¹⟧, B ▸ C), are oplax: they compose across
//! objects as the lax cells of the category with its 1-cells reversed. So a
//! globular coherence over three or more objects, instantiated with cells
//! in gap 0, is the instance of its 1-dual, which the rule has to accept on
//! its own. The interchanger's dual is the reverse interchanger, which it
//! refuses: in the first gap interchange points the other way.
//!
//! The head is also checked as itself, since it is a term of the theory in
//! its own right; soundness needs only the dual (review N-1). A coherence
//! meant for the first gap is written with gap-0 entries, as ichfirst is.
//!
//! The dual of a globular pasting context x₀, (x₁, f₁, Θ₁), …, (xₙ, fₙ, Θₙ)
//! is xₙ, (xₙ₋₁, fₙ, Θₙ), …, (x₀, f₁, Θ₁): the 1-cells reversed, each
//! branch Θᵢ above fᵢ kept as it is.

use crate::check::Checker;
use crate::syntax::*;
use crate::fxmap::{HashMap, New};

type R<T> = Result<T, String>;

impl Checker {
    /// the number of object entries of a head's context
    pub(crate) fn head_objects(&self, h: HeadId) -> usize {
        let hd = self.st.heads.get(h).clone();
        self.st.ctxs.get(hd.ctx).iter().filter(|e| e.ty == self.st.star).count()
    }

    /// The 1-dual of a pure globular head, checked by the rule, and the
    /// order of its arguments: argument i of the dual is argument perm[i].
    pub(crate) fn op_head(&mut self, h: HeadId) -> R<(HeadId, Vec<usize>)> {
        if let Some(r) = self.op_head_memo.get(&h) {
            return r.clone();
        }
        let r = self.op_head_raw(h);
        self.op_head_memo.insert(h, r.clone());
        r
    }

    fn op_head_raw(&mut self, h: HeadId) -> R<(HeadId, Vec<usize>)> {
        if !self.pure_head(h) {
            return Err("the 1-dual is built for globular coherences only".into());
        }
        let hd = self.st.heads.get(h).clone();
        let es = self.st.ctxs.get(hd.ctx).clone();
        let star = self.st.star;
        // the spine: objects x₀ … xₙ, 1-cells f₁ … fₙ, branches Θᵢ
        let mut x0 = None;
        let mut blocks: Vec<(usize, usize, Vec<usize>)> = vec![];
        let mut i = 0;
        while i < es.len() {
            if es[i].ty == star {
                if x0.is_none() {
                    x0 = Some(i);
                    i += 1;
                    continue;
                }
                if i + 1 >= es.len() || !matches!(self.st.tyd(es[i + 1].ty), Ty::Arr(b, _, _) if *b == star) {
                    return Err("the 1-dual: not a globular pasting context".into());
                }
                let mut br = vec![];
                let mut k = i + 2;
                while k < es.len() && es[k].ty != star {
                    br.push(k);
                    k += 1;
                }
                blocks.push((i, i + 1, br));
                i = k;
            } else {
                return Err("the 1-dual: not a globular pasting context".into());
            }
        }
        let x0 = x0.ok_or("the 1-dual: an empty context")?;
        // new order
        let mut perm: Vec<usize> = vec![];
        perm.push(blocks.last().map_or(x0, |b| b.0));
        for j in (0..blocks.len()).rev() {
            let prev = if j == 0 { x0 } else { blocks[j - 1].0 };
            perm.push(prev);
            perm.push(blocks[j].1);
            perm.extend(blocks[j].2.iter().copied());
        }
        let mut inv: HashMap<u32, u32> = HashMap::new();
        for (new, &old) in perm.iter().enumerate() {
            inv.insert(old as u32, new as u32);
        }
        let mut nes = vec![];
        for &old in &perm {
            let t = self.op_ty(es[old].ty, &inv)?;
            nes.push(Entry { ty: t, marks: es[old].marks });
        }
        let nty = self.op_ty(hd.ty, &inv)?;
        let c = self.st.ctxs.intern(nes);
        if let Some(ns) = self.st.ctx_names.get(&hd.ctx).cloned() {
            let nn: Vec<String> = perm.iter().map(|&o| ns.get(o).cloned().unwrap_or_default()).collect();
            self.st.ctx_names.entry(c).or_insert(nn);
        }
        let h2 = self.st.heads.intern(Head { ctx: c, ty: nty, disp: 0 });
        if let Some(n) = self.st.head_names.get(&h).cloned() {
            self.st.head_names.entry(h2).or_insert(format!("{}ᵒᵖ", n));
        }
        self.check_head(h2).map_err(|e| format!("in the first gap this coherence is its 1-dual, which the rule refuses: {}", e))?;
        Ok((h2, perm))
    }

    fn op_ty(&mut self, a: TyId, inv: &HashMap<u32, u32>) -> R<TyId> {
        let star = self.st.star;
        match self.st.tyd(a).clone() {
            Ty::Star => Ok(star),
            Ty::Arr(b, s, u) if b == star => {
                let (s2, u2) = (self.op_tm(s, inv)?, self.op_tm(u, inv)?);
                Ok(self.st.arr(star, u2, s2))
            }
            Ty::Arr(b, s, u) => {
                let b2 = self.op_ty(b, inv)?;
                let (s2, u2) = (self.op_tm(s, inv)?, self.op_tm(u, inv)?);
                Ok(self.st.arr(b2, s2, u2))
            }
            // ≡ between objects reverses like an arrow between objects (N-2)
            Ty::Eqv(b, s, u) if b == star => {
                let (s2, u2) = (self.op_tm(s, inv)?, self.op_tm(u, inv)?);
                Ok(self.st.ty(Ty::Eqv(star, u2, s2)))
            }
            Ty::Eqv(b, s, u) => {
                let b2 = self.op_ty(b, inv)?;
                let (s2, u2) = (self.op_tm(s, inv)?, self.op_tm(u, inv)?);
                Ok(self.st.ty(Ty::Eqv(b2, s2, u2)))
            }
            _ => Err("the 1-dual: a multimap or gap type in a globular coherence".into()),
        }
    }

    fn op_tm(&mut self, t: TmId, inv: &HashMap<u32, u32>) -> R<TmId> {
        match self.st.tmd(t).clone() {
            Tm::Lvl(i) => Ok(self.st.lvl(*inv.get(&i).ok_or("the 1-dual: a level out of range")?)),
            Tm::Coh(h2, args) => {
                let (o, p) = self.op_head(h2)?;
                let a2: Vec<TmId> = p.iter().map(|&k| self.op_tm(args[k], inv)).collect::<R<_>>()?;
                Ok(self.st.tm(Tm::Coh(o, a2)))
            }
            _ => Err("the 1-dual: a term that is not a coherence".into()),
        }
    }
}
