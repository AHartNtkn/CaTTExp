//! (T-cum), as data: (s, ε) of C at level n + 1 from (s, ε) at level n.
//!
//! ```text
//! −2 → −1   s′ := x : P₁(C) → C      y ≡ x since both are ! ; s
//! −1 → 0    s′ := x : P₂(C) → C      y ≡ x by the datum, and f ≡ |y ≡ x ; 1|
//! ```
//!
//! In a (−1)-truncated C any two maps are ≡ (`tc_eq`). So
//! an arrow φ : a → b into C, as a map out of the free object on W, I, is ≡ to the constant one,
//! which makes φ ≡ |d| for some d : a ≡ b (`li_z`). Any two such d agree
//! (`tc_loop`): by (con) on d, d ≡ can(a, a)⁻¹ ; can(a, b).

use crate::check::Checker;
use crate::syntax::*;

type R<T> = Result<T, String>;

impl Checker {
    /// u ≡ v for maps into C, from C's datum at −1
    pub(crate) fn tc_eq(&mut self, c: TmId, s: TmId, eps: TmId, u: TmId, v: TmId) -> R<TmId> {
        let (p, x, y) = self.pn(c, 1)?;
        let b = self.tl_structure(p)?;
        let (w, _) = self.ends3(u)?;
        let sg = [w, u, v];
        let r = self.tl_lift(b, &sg)?;
        let mut h = vec![];
        for (i, w) in [x, y].into_iter().enumerate() {
            // r ; s ≡ r ; w ≡ the leg
            let sw = self.tl_sw(c, s, eps, i, w)?;
            let a = self.eqv_whisk_pub(sw, &[r])?;
            let be = self.cone_beta_eq(b, &sg, i + 1)?;
            h.push(self.mf_etr(a, be)?);
        }
        let a = self.mf_esym(h[0])?;
        self.mf_etr(a, h[1])
    }

    /// d ≡ d′ for d, d′ : a ≡ b between maps into a (−1)-truncated C
    fn tc_loop(&mut self, c: TmId, s: TmId, eps: TmId, d: TmId, d2: TmId) -> R<TmId> {
        let (_, a, b) = self.eq_ends(d)?;
        let can = |ck: &mut Checker, y: TmId| -> R<TmId> {
            let e0 = ck.tc_eq(c, s, eps, a, a)?;
            let e0 = ck.esym1(e0)?;
            let e = ck.tc_eq(c, s, eps, a, y)?;
            ck.etr_any(e0, e)
        };
        let fam = self.over_pt(false, a, &mut |ck, y, q| {
            let r = can(ck, y)?;
            ck.eqv_of(q, r)
        })?;
        // refl ≡ e⁻¹ ; e
        let e = self.tc_eq(c, s, eps, a, a)?;
        let base = self.tc_canc(e)?;
        let x = self.con_pt(false, a, fam, base, b, d)?;
        let y = self.con_pt(false, a, fam, base, b, d2)?;
        let y = self.mf_esym(y)?;
        self.mf_etr(x, y)
    }

    /// refl ≡ e⁻¹ ; e for e : u ≡ v
    pub(crate) fn tc_canc(&mut self, e: TmId) -> R<TmId> {
        let (mt, u, v) = self.eq_ends(e)?;
        let (ins, out) = self.io(mt)?;
        let n = ins.len();
        let h = self.mf_head(&format!("tc_canc{}", n), &mut |ck, g| {
            let (_, _, mt) = ck.gmaps(g, n);
            let u = g.v(ck, "u", mt);
            let v = g.v(ck, "v", mt);
            let t = ck.st.ty(Ty::Eqv(mt, u, v));
            let e = g.v(ck, "e", t);
            let rf = ck.refl_any(v)?;
            let es = ck.esym1(e)?;
            let r = ck.etr_any(es, e)?;
            ck.eqv_of(rf, r)
        })?;
        self.coh_at(h, [ins, vec![out, u, v, e]].concat())
    }

    /// mv(|refl_b|; a₀, a₁) ≡ |a₀⁻¹ ; a₁|
    pub(crate) fn tc_refl(&mut self, a0: TmId, a1: TmId) -> R<TmId> {
        let (mt, b, a) = self.eq_ends(a0)?;
        let (_, _, a2) = self.eq_ends(a1)?;
        let (ins, out) = self.io(mt)?;
        let n = ins.len();
        let h = self.mf_head(&format!("tc_refl{}", n), &mut |ck, g| {
            let (_, _, mt) = ck.gmaps(g, n);
            let b = g.v(ck, "b", mt);
            let mut e = vec![];
            for i in 0..2 {
                let a = g.v(ck, &format!("a{}", i), mt);
                let t = ck.st.ty(Ty::Eqv(mt, b, a));
                e.push(g.v(ck, &format!("e{}", i), t));
            }
            let rf = ck.refl_any(b)?;
            let q = ck.coh_abs(rf)?;
            let l = ck.mv(q, e[0], e[1])?;
            let s = ck.esym1(e[0])?;
            let r = ck.etr_any(s, e[1])?;
            let r = ck.coh_abs(r)?;
            ck.eqv_of(l, r)
        })?;
        self.coh_at(h, [ins, vec![out, b, a, a0, a2, a1]].concat())
    }

    /// φ ≡ |d| for an arrow φ : a → b and any d : a ≡ b, into a (−1)-truncated C
    pub(crate) fn tc_cell(&mut self, c: TmId, s: TmId, eps: TmId, phi: TmId, d: TmId) -> R<TmId> {
        let (mt, a, b) = self.eq_ends(d)?;
        let (ws, _) = self.io(mt)?;
        let bi = self.interval()?;
        let xs: Vec<TmId> = (1..=3).map(|x| self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]))).collect();
        let arr = |ck: &mut Checker, f: Vec<TmId>| -> R<(TmId, [TmId; 3])> {
            Ok((ck.acs_sg_pub(SgK::ArrL, f.clone())?, [
                ck.acs_sg_pub(SgK::ArrK0, f.clone())?,
                ck.acs_sg_pub(SgK::ArrK1, f.clone())?,
                ck.acs_sg_pub(SgK::ArrKi, f)?,
            ]))
        };
        let (x, kx) = arr(self, vec![a, b, phi])?;
        let rf = self.refl_any(b)?;
        let q = self.coh_abs(rf)?;
        let (p, kp) = arr(self, vec![b, b, q])?;
        // x ≡ p, as maps T → C out of the free object on (W⃗, I)
        let icar = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        let (tb, _, um) = self.ac_tsig(&[ws.clone(), vec![icar]].concat())?;
        let (xh, bx) = self.acs_tlift(tb, x)?;
        let (ph, bp) = self.acs_tlift(tb, p)?;
        let k = self.tc_eq(c, s, eps, xh, ph)?;
        let k = self.eqv_whisk_pub(k, &[um])?;
        let bx = self.mf_esym(bx)?;
        let k = self.mf_chain(vec![bx, k, bp])?;
        let (lhs, z) = self.li_z(&ws, [xs[0], xs[1], xs[2]], kp, k, [kx[0], kx[1]])?;
        let z = self.mf_etr(z, kx[2])?; // mv(|refl|; a₀, a₁) ≡ φ
        let Tm::Coh(_, m) = self.st.tmd(lhs).clone() else { return Err("internal: (T-cum)".into()) };
        let n = m.len();
        let (a0, a1) = (m[n - 5], m[n - 2]);
        let r = self.tc_refl(a0, a1)?;
        let (_, _, r1) = self.eq_ends(r)?;
        let d1 = self.abs_arg(r1)?;
        let l = self.tc_loop(c, s, eps, d1, d)?;
        let l = self.cone_c15(l)?;
        let z = self.mf_esym(z)?;
        self.mf_chain(vec![z, r, l])
    }

    /// (s, ε) at level n + 1 from (s, ε) at level n
    pub(crate) fn tc_up(&mut self, c: TmId, n: i32, s: TmId, eps: TmId) -> R<(TmId, TmId)> {
        match n {
            -2 => self.tc_up2(c, s, eps),
            -1 => self.tc_up1(c, s, eps),
            _ => Err(format!("(T-cum) from trunc {} to trunc {} is not built (S94)", n, n + 1)),
        }
    }

    fn tc_up2(&mut self, c: TmId, s: TmId, eps: TmId) -> R<(TmId, TmId)> {
        let (p, x, y) = self.pn(c, 1)?;
        let b = self.tl_structure(p)?;
        let top = self.top_obj();
        let bt = self.tl_structure(top)?;
        let bang = self.bang(c)?;
        // w ≡ w ; 1 ≡ w ; (! ; s) ≡ (w ; !) ; s ≡ ! ; s
        let mut h = vec![];
        for w in [x, y] {
            let r = self.mf_ru(w)?;
            let r = self.mf_esym(r)?;
            let e = self.mf_wl(w, eps)?;
            let e = self.mf_esym(e)?;
            let a = self.mf_as(w, bang, s)?;
            let a = self.mf_esym(a)?;
            let wb = self.comp(w, bang)?;
            let u = self.cone_uniq(bt, &[p], wb, &[])?;
            let u = self.mf_esym(u)?;
            let u = self.mf_wr(u, s)?;
            h.push(self.mf_chain(vec![r, e, a, u])?);
        }
        let hy = self.mf_esym(h[1])?;
        let xy = self.mf_etr(h[0], hy)?;
        let dl = self.delta(c, -1)?;
        let k = self.comp(x, dl)?;
        let ic = self.id(c)?;
        let (mut e1, mut e2) = (vec![], vec![]);
        for (i, w) in [x, y].into_iter().enumerate() {
            let a = self.mf_as(x, dl, w)?;
            let bd = self.cone_beta_eq(b, &[c, ic, ic], i + 1)?;
            let bd = self.mf_wl(x, bd)?;
            let r = self.mf_ru(x)?;
            let mut st = vec![a, bd, r];
            if i == 1 {
                st.push(xy);
            }
            e1.push(self.mf_chain(st)?);
            e2.push(self.cone_lueq(w)?);
        }
        let ip = self.id(p)?;
        let u1 = self.cone_uniq(b, &[p, x, y], k, &e1)?;
        let u2 = self.cone_uniq(b, &[p, x, y], ip, &e2)?;
        let u1 = self.mf_esym(u1)?;
        Ok((x, self.mf_etr(u1, u2)?))
    }

    fn tc_up1(&mut self, c: TmId, s: TmId, eps: TmId) -> R<(TmId, TmId)> {
        let (p, _, _) = self.pn(c, 2)?;
        let b = self.tl_structure(p)?;
        let ups = self.sig_upsilon(b)?;
        let us = [self.refl_any(ups[1])?, self.tc_eq(c, s, eps, ups[1], ups[2])?];
        let mut ff = vec![];
        for a in [3, 4] {
            let (ix, iy, _) = self.ac_arrow_ends(b, a)?;
            let (uxs, uys) = (self.esym1(us[ix - 1])?, self.esym1(us[iy - 1])?);
            let e = self.tz_e(uxs, uys)?;
            ff.push(self.tc_cell(c, s, eps, ups[a], e)?);
        }
        let e = self.tz_eps(c, ups[1], &us, &ff)?;
        Ok((ups[1], e))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn up(n: i32) -> R<()> {
        let mut ck = Checker::new();
        let star = ck.st.star;
        let c = ck.st.fresh_var("C", star);
        let c = ck.st.var(c);
        let t = ck.trunc_s_ty(c, n)?;
        let s = ck.st.fresh_var("s", t);
        let s = ck.st.var(s);
        let t = ck.trunc_e_ty(c, n, s)?;
        let e = ck.st.fresh_var("e", t);
        let e = ck.st.var(e);
        let (s2, e2) = ck.tc_up(c, n, s, e)?;
        let t = ck.trunc_s_ty(c, n + 1)?;
        assert_eq!(ck.infer(s2)?, t);
        let t = ck.trunc_e_ty(c, n + 1, s2)?;
        assert_eq!(ck.infer(e2)?, t);
        Ok(())
    }

    #[test]
    fn cumulative() {
        for n in [-2, -1] {
            up(n).unwrap_or_else(|e| panic!("from {}: {}", n, e));
        }
    }
}
