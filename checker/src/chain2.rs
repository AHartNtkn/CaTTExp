//! Rewriting inside a vertical composite of 2-cells (slice 2, step 2):
//! composites are spelled left-nested, lnest(a₁, …, aₙ) := ((a₁ ; a₂) ; …) ; aₙ,
//! and a segment is replaced by another along an ≡ through three families
//! of generic heads over a chain of 2-cells with variable ends (pure
//! associativity, and congruence at one factor), each checked by the rule.

use crate::check::Checker;
use crate::syntax::*;

type R<T> = Result<T, String>;

impl Checker {
    /// lnest(a₁, …, aₙ)
    pub(crate) fn lnest(&mut self, xs: &[TmId]) -> R<TmId> {
        let mut cur = *xs.first().ok_or("internal: lnest of nothing")?;
        for &x in &xs[1..] {
            cur = self.comp(cur, x)?;
        }
        self.infer(cur)?;
        Ok(cur)
    }

    /// lnest(xs) ≡ lnest(xs[..i], lnest(xs[i..j]), xs[j..])
    pub(crate) fn ch_group(&mut self, xs: &[TmId], i: usize, j: usize) -> R<TmId> {
        let n = xs.len();
        let hd = self.mf_head(&format!("ch_group_{}_{}_{}", n, i, j), &mut |ck, gn| {
            let (_, v) = Self::ac_2cells(ck, gn, n);
            let a: Vec<TmId> = (0..n).map(|q| v[2 * q + 1]).collect();
            let l = ck.lnest(&a)?;
            let mid = ck.lnest(&a[i..j])?;
            let mut b = a[..i].to_vec();
            b.push(mid);
            b.extend_from_slice(&a[j..]);
            let r = ck.lnest(&b)?;
            let t = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(t, l, r)))
        })?;
        let args = self.ac_2args(xs)?;
        self.coh_at(hd, args)
    }

    /// lnest(xs) ≡ lnest(xs with xs[i] := y) from e : xs[i] ≡ y
    pub(crate) fn ch_cong(&mut self, xs: &[TmId], i: usize, e: TmId) -> R<TmId> {
        let n = xs.len();
        let hd = self.mf_head(&format!("ch_cong_{}_{}", n, i), &mut |ck, gn| {
            let (_, v) = Self::ac_2cells(ck, gn, n);
            let a: Vec<TmId> = (0..n).map(|q| v[2 * q + 1]).collect();
            let at = ck.infer(a[i])?;
            let y = gn.v(ck, "y", at);
            let et = ck.st.ty(Ty::Eqv(at, a[i], y));
            gn.v(ck, "e", et);
            let l = ck.lnest(&a)?;
            let mut b = a.clone();
            b[i] = y;
            let r = ck.lnest(&b)?;
            let t = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(t, l, r)))
        })?;
        let mut args = self.ac_2args(xs)?;
        let y = self.eq_rhs_of(e)?;
        args.extend([y, e]);
        self.coh_at(hd, args)
    }

    /// replace xs[i..j] by ys along e : lnest(xs[i..j]) ≡ lnest(ys):
    /// lnest(xs) ≡ lnest(xs[..i], ys, xs[j..]), and the new list
    pub(crate) fn ch_rw(&mut self, xs: &[TmId], i: usize, j: usize, ys: &[TmId], e: TmId) -> R<(TmId, Vec<TmId>)> {
        let n = xs.len();
        let mut steps = vec![];
        let grouped: Vec<TmId> = if j - i == 1 {
            xs.to_vec()
        } else {
            if !(i == 0 && j == n) {
                steps.push(self.ch_group(xs, i, j)?);
            }
            let mid = self.lnest(&xs[i..j])?;
            let mut b = xs[..i].to_vec();
            b.push(mid);
            b.extend_from_slice(&xs[j..]);
            b
        };
        let c = if grouped.len() == 1 { e } else { self.ch_cong(&grouped, i, e)? };
        steps.push(c);
        let mut out = xs[..i].to_vec();
        out.extend_from_slice(ys);
        out.extend_from_slice(&xs[j..]);
        if ys.len() > 1 && out.len() > ys.len() {
            let g = self.ch_group(&out, i, i + ys.len())?;
            steps.push(self.mf_esym(g)?);
        }
        Ok((self.mf_chain(steps)?, out))
    }

    fn is_trivial_group(&mut self, s: TmId) -> bool {
        match self.infer(s) {
            Ok(t) => matches!(self.st.tyd(t).clone(), Ty::Eqv(_, l, r) if l == r),
            Err(_) => false,
        }
    }
}
