//! (T-lim), produced from the kernel's rules: a cone L whose legs A_j have
//! truncation data (s_j, ε_j) has one, sheet §9.
//!
//! ```text
//! n = −2   s := [s_j]_L : ⊤ → L              ε : ! ; s ≡ 1_L
//! n = −1   s := [q_j ; s_j]_L : P₁(L) → L    ε : s ; δ ≡ 1_{P₁(L)}
//!          q_j := [u ; π_j, v ; π_j] : P₁(L) → P₁(A_j)
//! ```
//!
//! ε at n = −1: s ≡ u and s ≡ v by uniqueness into L, since at each leg
//! q_j ; s_j ≡ q_j ; s_j ; δ ; u_j ≡ q_j ; u_j ≡ u ; π_j. So s ; δ and 1 have
//! the legs u, v of P₁(L).

use crate::check::Checker;
use crate::syntax::*;

type R<T> = Result<T, String>;

impl Checker {
    pub(crate) fn tl_structure(&self, p: TmId) -> R<StructureId> {
        match self.st.tmd(p) {
            Tm::Sg(SgK::Car(0), b, a) if a.is_empty() => Ok(*b),
            _ => Err("internal: (T-lim), a cone expected".into()),
        }
    }

    pub(crate) fn tl_lift(&mut self, b: StructureId, sg: &[TmId]) -> R<TmId> {
        let t = self.st.tm(Tm::Sg(SgK::Lift(0), b, sg.to_vec()));
        self.infer(t)?;
        Ok(t)
    }

    /// (s, ε) of the cone `c` from those of its legs, n ≤ 0
    pub(crate) fn tl_datum(&mut self, c: TmId, n: i32, parts: &[(TmId, TmId)]) -> R<(TmId, TmId)> {
        let b = self.tl_structure(c)?;
        let legs = self.cone_legs(b).ok_or("internal: (T-lim), a cone of legs expected")?;
        if parts.len() != legs.len() {
            return Err("internal: (T-lim), one datum for each leg".into());
        }
        match n {
            -2 => self.tl_contr(b, c, parts),
            -1 => self.tl_prop(b, c, &legs, parts),
            0 => self.tl_zero(c, parts),
            _ => Err(format!("the datum of trunc {} at a limit is not built (S94)", n)),
        }
    }

    fn tl_pi(&mut self, b: StructureId, j: usize) -> TmId {
        self.st.tm(Tm::Sg(SgK::Up(j as u32 + 1), b, vec![]))
    }

    /// ! ; s_j ≡ (π ; !) ; s_j ≡ π ; (! ; s_j) ≡ π ; 1 ≡ π for π : C → A
    pub(crate) fn tl_bang_leg(&mut self, bt: StructureId, c: TmId, pi: TmId, a: TmId, s: TmId, e: TmId) -> R<TmId> {
        let bangj = self.bang(a)?;
        let pb = self.comp(pi, bangj)?;
        let un = self.cone_uniq(bt, &[c], pb, &[])?;
        let a3 = self.mf_wr(un, s)?;
        let a4 = self.mf_as(pi, bangj, s)?;
        let a5 = self.mf_wl(pi, e)?;
        let a6 = self.mf_ru(pi)?;
        self.mf_chain(vec![a3, a4, a5, a6])
    }

    fn tl_contr(&mut self, b: StructureId, c: TmId, parts: &[(TmId, TmId)]) -> R<(TmId, TmId)> {
        let top = self.top_obj();
        let bt = self.tl_structure(top)?;
        let mut sg = vec![top];
        sg.extend(parts.iter().map(|p| p.0));
        let s = self.tl_lift(b, &sg)?;
        let bang = self.bang(c)?;
        let k = self.comp(bang, s)?;
        let i = self.id(c)?;
        // both sides against [π⃗], at each leg
        let mut pis = vec![c];
        let (mut e1, mut e2) = (vec![], vec![]);
        for (j, &(sj, ej)) in parts.iter().enumerate() {
            let pj = self.tl_pi(b, j);
            let (_, aj) = self.ends3(pj)?;
            // (! ; s) ; π_j ≡ ! ; s_j ≡ π_j
            let a1 = self.mf_as(bang, s, pj)?;
            let bj = self.cone_beta_eq(b, &sg, j + 1)?;
            let a2 = self.mf_wl(bang, bj)?;
            let a3 = self.tl_bang_leg(bt, c, pj, aj, sj, ej)?;
            e1.push(self.mf_chain(vec![a1, a2, a3])?);
            e2.push(self.cone_lueq(pj)?);
            pis.push(pj);
        }
        let u1 = self.cone_uniq(b, &pis, k, &e1)?;
        let u2 = self.cone_uniq(b, &pis, i, &e2)?;
        let u1s = self.mf_esym(u1)?;
        let e = self.mf_etr(u1s, u2)?;
        Ok((s, e))
    }

    /// s ≡ s ; 1 ≡ s ; (δ ; w) ≡ (s ; δ) ; w ≡ 1 ; w ≡ w for the projection w
    /// (leg i, from 0) of P₁(A), from (s, ε) of A at n = −1
    pub(crate) fn tl_sw(&mut self, a: TmId, s: TmId, eps: TmId, i: usize, w: TmId) -> R<TmId> {
        let (pa, _, _) = self.pn(a, 1)?;
        let ba = self.tl_structure(pa)?;
        let dl = self.delta(a, -1)?;
        let id = self.id(a)?;
        let r = self.mf_ru(s)?;
        let r = self.mf_esym(r)?;
        let bd = self.cone_beta_eq(ba, &[a, id, id], i + 1)?;
        let bd = self.mf_wl(s, bd)?;
        let bd = self.mf_esym(bd)?;
        let x = self.mf_as(s, dl, w)?;
        let x = self.mf_esym(x)?;
        let e = self.mf_wr(eps, w)?;
        let l = self.cone_lueq(w)?;
        self.mf_chain(vec![r, bd, x, e, l])
    }

    fn tl_prop(&mut self, b: StructureId, c: TmId, legs: &[TmId], parts: &[(TmId, TmId)]) -> R<(TmId, TmId)> {
        let (p, u, v) = self.pn(c, 1)?;
        let mut sg = vec![p];
        // e[0], e[1] : u ; π_j, v ; π_j ≡ q_j ; s_j
        let mut es: [Vec<TmId>; 2] = [vec![], vec![]];
        for (j, &(sj, ej)) in parts.iter().enumerate() {
            let aj = legs[j];
            let pj = self.tl_pi(b, j);
            let (pa, uj, vj) = self.pn(aj, 1)?;
            let ba = self.tl_structure(pa)?;
            let (x, y) = (self.comp(u, pj)?, self.comp(v, pj)?);
            let qsg = [p, x, y];
            let q = self.tl_lift(ba, &qsg)?;
            let cj = self.comp(q, sj)?;
            sg.push(cj);
            for (i, &w) in [uj, vj].iter().enumerate() {
                let sw = self.tl_sw(aj, sj, ej, i, w)?;
                // q ; s_j ≡ q ; w ≡ the leg
                let qw = self.mf_wl(q, sw)?;
                let bq = self.cone_beta_eq(ba, &qsg, i + 1)?;
                let t = self.mf_etr(qw, bq)?;
                es[i].push(self.mf_esym(t)?);
            }
        }
        let s = self.tl_lift(b, &sg)?;
        let us = [self.cone_uniq(b, &sg, u, &es[0])?, self.cone_uniq(b, &sg, v, &es[1])?];
        let e = self.tl_eps(c, s, us)?;
        Ok((s, e))
    }

    /// ε : s ; δ ≡ 1 at n = −1 from s ≡ u and s ≡ v, the legs of P₁(C)
    pub(crate) fn tl_eps(&mut self, c: TmId, s: TmId, us: [TmId; 2]) -> R<TmId> {
        let (p, u, v) = self.pn(c, 1)?;
        let bp = self.tl_structure(p)?;
        let dl = self.delta(c, -1)?;
        let k = self.comp(s, dl)?;
        let ic = self.id(c)?;
        let (mut e1, mut e2) = (vec![], vec![]);
        for (i, &w) in [u, v].iter().enumerate() {
            // (s ; δ) ; w ≡ s ; (δ ; w) ≡ s ; 1 ≡ s ≡ w
            let a = self.mf_as(s, dl, w)?;
            let bd = self.cone_beta_eq(bp, &[c, ic, ic], i + 1)?;
            let bd = self.mf_wl(s, bd)?;
            let r = self.mf_ru(s)?;
            e1.push(self.mf_chain(vec![a, bd, r, us[i]])?);
            e2.push(self.cone_lueq(w)?);
        }
        let ip = self.id(p)?;
        let u1 = self.cone_uniq(bp, &[p, u, v], k, &e1)?;
        let u2 = self.cone_uniq(bp, &[p, u, v], ip, &e2)?;
        let u1s = self.mf_esym(u1)?;
        self.mf_etr(u1s, u2)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// a cone on k variables with variable data at level n, its (s, ε)
    /// and the type that ε should have
    fn cone_datum(n: i32, k: usize) -> R<()> {
        let mut ck = Checker::new();
        let star = ck.st.star;
        let (mut legs, mut parts, mut names) = (vec![], vec![], vec![]);
        for i in 0..k {
            let a = ck.st.fresh_var(&format!("A{}", i), star);
            let a = ck.st.var(a);
            let t = ck.trunc_s_ty(a, n)?;
            let s = ck.st.fresh_var("s", t);
            let s = ck.st.var(s);
            let et = ck.trunc_e_ty(a, n, s)?;
            let e = ck.st.fresh_var("e", et);
            let e = ck.st.var(e);
            legs.push(a);
            parts.push((s, e));
            names.push(format!("a{}", i));
        }
        let b = ck.cone_structure(&legs, &names)?;
        let l = ck.st.tm(Tm::Sg(SgK::Car(0), b, vec![]));
        let (s, e) = ck.tl_datum(l, n, &parts)?;
        let t = ck.trunc_s_ty(l, n)?;
        assert_eq!(ck.infer(s)?, t);
        let et = ck.trunc_e_ty(l, n, s)?;
        assert_eq!(ck.infer(e)?, et);
        Ok(())
    }

    #[test]
    fn limits_of_legs() {
        for n in [-2, -1, 0] {
            for k in 0..4 {
                cone_datum(n, k).unwrap_or_else(|e| panic!("n = {}, {} legs: {}", n, k, e));
            }
        }
    }
}
