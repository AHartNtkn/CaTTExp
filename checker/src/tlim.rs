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
    fn tl_brep(&self, p: TmId) -> R<BrepId> {
        match self.st.tmd(p) {
            Tm::Sg(SgK::Car(0), b, a) if a.is_empty() => Ok(*b),
            _ => Err("internal: (T-lim), a cone expected".into()),
        }
    }

    fn tl_lift(&mut self, b: BrepId, sg: &[TmId]) -> R<TmId> {
        let t = self.st.tm(Tm::Sg(SgK::Lift(0), b, sg.to_vec()));
        self.infer(t)?;
        Ok(t)
    }

    /// δ₋₁ : C → P₁(C), the diagonal
    pub(crate) fn tl_diag(&mut self, c: TmId) -> R<TmId> {
        let (p, _, _) = self.pn(c, 1)?;
        let b = self.tl_brep(p)?;
        let i = self.id(c)?;
        self.tl_lift(b, &[c, i, i])
    }

    /// the map ! : C → ⊤
    pub(crate) fn tl_bang(&mut self, c: TmId) -> R<TmId> {
        let t = self.top_obj();
        let b = self.tl_brep(t)?;
        self.tl_lift(b, &[c])
    }

    /// (s, ε) of the cone `c` at n = −2, −1 from those of its legs
    pub(crate) fn tl_low(&mut self, c: TmId, n: i32, parts: &[(TmId, TmId)]) -> R<(TmId, TmId)> {
        let b = self.tl_brep(c)?;
        let legs = self.cone_legs(b).ok_or("internal: (T-lim), a cone of legs expected")?;
        if parts.len() != legs.len() {
            return Err("internal: (T-lim), one datum for each leg".into());
        }
        match n {
            -2 => self.tl_contr(b, c, parts),
            -1 => self.tl_prop(b, c, &legs, parts),
            _ => Err(format!("(T-lim) at {} is not built", n)),
        }
    }

    fn tl_pi(&mut self, b: BrepId, j: usize) -> TmId {
        self.st.tm(Tm::Sg(SgK::Up(j as u32 + 1), b, vec![]))
    }

    fn tl_contr(&mut self, b: BrepId, c: TmId, parts: &[(TmId, TmId)]) -> R<(TmId, TmId)> {
        let top = self.top_obj();
        let bt = self.tl_brep(top)?;
        let mut sg = vec![top];
        sg.extend(parts.iter().map(|p| p.0));
        let s = self.tl_lift(b, &sg)?;
        let bang = self.tl_bang(c)?;
        let k = self.comp(bang, s)?;
        let i = self.id(c)?;
        // both sides against [π⃗], at each leg
        let mut pis = vec![c];
        let (mut e1, mut e2) = (vec![], vec![]);
        for (j, &(sj, ej)) in parts.iter().enumerate() {
            let pj = self.tl_pi(b, j);
            let (_, aj) = self.ends3(pj)?;
            // (! ; s) ; π_j ≡ ! ; s_j ≡ (π_j ; !) ; s_j ≡ π_j ; (! ; s_j) ≡ π_j
            let a1 = self.mf_as(bang, s, pj)?;
            let bj = self.cone_beta_eq(b, &sg, j + 1)?;
            let a2 = self.mf_wl(bang, bj)?;
            let bangj = self.tl_bang(aj)?;
            let pb = self.comp(pj, bangj)?;
            let un = self.cone_uniq(bt, &[c], pb, &[])?;
            let a3 = self.mf_wr(un, sj)?;
            let a4 = self.mf_as(pj, bangj, sj)?;
            let a5 = self.mf_wl(pj, ej)?;
            let a6 = self.mf_ru(pj)?;
            e1.push(self.mf_chain(vec![a1, a2, a3, a4, a5, a6])?);
            e2.push(self.cone_lueq(pj)?);
            pis.push(pj);
        }
        let u1 = self.cone_uniq(b, &pis, k, &e1)?;
        let u2 = self.cone_uniq(b, &pis, i, &e2)?;
        let u1s = self.mf_esym(u1)?;
        let e = self.mf_etr(u1s, u2)?;
        Ok((s, e))
    }

    fn tl_prop(&mut self, b: BrepId, c: TmId, legs: &[TmId], parts: &[(TmId, TmId)]) -> R<(TmId, TmId)> {
        let (p, u, v) = self.pn(c, 1)?;
        let bp = self.tl_brep(p)?;
        let mut sg = vec![p];
        // e[0], e[1] : u ; π_j, v ; π_j ≡ q_j ; s_j
        let mut es: [Vec<TmId>; 2] = [vec![], vec![]];
        for (j, &(sj, ej)) in parts.iter().enumerate() {
            let aj = legs[j];
            let pj = self.tl_pi(b, j);
            let (pa, uj, vj) = self.pn(aj, 1)?;
            let ba = self.tl_brep(pa)?;
            let (x, y) = (self.comp(u, pj)?, self.comp(v, pj)?);
            let qsg = [p, x, y];
            let q = self.tl_lift(ba, &qsg)?;
            let cj = self.comp(q, sj)?;
            sg.push(cj);
            let dl = self.tl_diag(aj)?;
            let idj = self.id(aj)?;
            for (i, &w) in [uj, vj].iter().enumerate() {
                // s_j ≡ s_j ; 1 ≡ s_j ; (δ ; w) ≡ (s_j ; δ) ; w ≡ 1 ; w ≡ w
                let r = self.mf_ru(sj)?;
                let r = self.mf_esym(r)?;
                let bd = self.cone_beta_eq(ba, &[aj, idj, idj], i + 1)?;
                let bd = self.mf_wl(sj, bd)?;
                let bd = self.mf_esym(bd)?;
                let a = self.mf_as(sj, dl, w)?;
                let a = self.mf_esym(a)?;
                let e = self.mf_wr(ej, w)?;
                let l = self.cone_lueq(w)?;
                let sw = self.mf_chain(vec![r, bd, a, e, l])?;
                // q ; s_j ≡ q ; w ≡ the leg
                let qw = self.mf_wl(q, sw)?;
                let bq = self.cone_beta_eq(ba, &qsg, i + 1)?;
                let t = self.mf_etr(qw, bq)?;
                es[i].push(self.mf_esym(t)?);
            }
        }
        let s = self.tl_lift(b, &sg)?;
        let dl = self.tl_diag(c)?;
        let k = self.comp(s, dl)?;
        let ic = self.id(c)?;
        let (mut e1, mut e2) = (vec![], vec![]);
        for (i, &w) in [u, v].iter().enumerate() {
            // (s ; δ) ; w ≡ s ; (δ ; w) ≡ s ; 1 ≡ s ≡ w
            let a = self.mf_as(s, dl, w)?;
            let bd = self.cone_beta_eq(bp, &[c, ic, ic], i + 1)?;
            let bd = self.mf_wl(s, bd)?;
            let r = self.mf_ru(s)?;
            let un = self.cone_uniq(b, &sg, w, &es[i])?;
            e1.push(self.mf_chain(vec![a, bd, r, un])?);
            e2.push(self.cone_lueq(w)?);
        }
        let ip = self.id(p)?;
        let u1 = self.cone_uniq(bp, &[p, u, v], k, &e1)?;
        let u2 = self.cone_uniq(bp, &[p, u, v], ip, &e2)?;
        let u1s = self.mf_esym(u1)?;
        let e = self.mf_etr(u1s, u2)?;
        Ok((s, e))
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
            let (t, e) = datum_ty(&mut ck, a, n)?;
            let s = ck.st.fresh_var("s", t);
            let s = ck.st.var(s);
            let et = e(&mut ck, s)?;
            let e = ck.st.fresh_var("e", et);
            let e = ck.st.var(e);
            legs.push(a);
            parts.push((s, e));
            names.push(format!("a{}", i));
        }
        let b = ck.cone_brep(&legs, &names)?;
        let l = ck.st.tm(Tm::Sg(SgK::Car(0), b, vec![]));
        let (s, e) = ck.tl_low(l, n, &parts)?;
        let (t, et) = datum_ty(&mut ck, l, n)?;
        assert_eq!(ck.infer(s)?, t);
        let et = et(&mut ck, s)?;
        assert_eq!(ck.infer(e)?, et);
        Ok(())
    }

    type EpsTy = Box<dyn Fn(&mut Checker, TmId) -> R<TyId>>;

    fn datum_ty(ck: &mut Checker, c: TmId, n: i32) -> R<(TyId, EpsTy)> {
        if n == -2 {
            let top = ck.top_obj();
            let t = ck.map_ty(top, c);
            return Ok((t, Box::new(move |ck, s| {
                let bang = ck.tl_bang(c)?;
                let l = ck.comp(bang, s)?;
                let i = ck.id(c)?;
                ck.eqv_of(l, i)
            })));
        }
        let (p, _, _) = ck.pn(c, 1)?;
        let t = ck.map_ty(p, c);
        Ok((t, Box::new(move |ck, s| {
            let d = ck.tl_diag(c)?;
            let l = ck.comp(s, d)?;
            let i = ck.id(p)?;
            ck.eqv_of(l, i)
        })))
    }

    #[test]
    fn low_levels() {
        for n in [-2, -1] {
            for k in 0..4 {
                cone_datum(n, k).unwrap_or_else(|e| panic!("n = {}, {} legs: {}", n, k, e));
            }
        }
    }
}
