//! Equalities out of the free arrow. An ≡ out of [p, q, r] : (W⃗, I ▸ C) is
//! determined by its values at the ends and at i.
//!
//! ```text
//! uq_l(X, l₀, l₁)      mv(c[i]; k₀, k₁) ≡ r   for X : [p, q, r] ≡ c and
//!                      l_ε : X[x_ε]⁻¹ ; κ_ε ≡ k_ε : κᵢ moved along X
//! arr_ai(…)            uq_l(U, Ak₀, Ak₁) ≡ kᵢ  for U := arr_uniq0(c, k₀, k₁, kᵢ)
//! arr_uq(X, l₀, l₁, l) U ≡ X                  from l : uq_l(X, l₀, l₁) ≡ kᵢ
//! ```
//!
//! `arr_uq` is (con) on l, l₁, l₀ and X in turn, down to U at [p, q, r] with
//! its own cells, which is refl by (unit-β).

use crate::check::Checker;
use crate::syntax::*;

type R<T> = Result<T, String>;

/// the data (p, q, r, c, k₀, k₁, kᵢ) of `arr_uniq0`
pub(crate) type Arr = [TmId; 7];

impl Checker {
    pub(crate) fn uq_pts(&mut self) -> R<[TmId; 3]> {
        let bi = self.interval()?;
        let p: Vec<TmId> = (1..=3).map(|x| self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]))).collect();
        Ok([p[0], p[1], p[2]])
    }

    pub(crate) fn uq_cells(&mut self, f: &[TmId]) -> R<[TmId; 4]> {
        Ok([
            self.acs_sg_pub(SgK::ArrL, f.to_vec())?,
            self.acs_sg_pub(SgK::ArrK0, f.to_vec())?,
            self.acs_sg_pub(SgK::ArrK1, f.to_vec())?,
            self.acs_sg_pub(SgK::ArrKi, f.to_vec())?,
        ])
    }

    pub(crate) fn uq_u(&mut self, a: &Arr) -> R<TmId> {
        self.arr_uniq0(a[0], a[1], a[2], a[3], a[4], a[5], a[6])
    }

    /// X[z]⁻¹ ; κ for X : s ≡ c and κ : s[z] ≡ a
    pub(crate) fn uq_k(&mut self, ws: &[TmId], x: TmId, z: TmId, k: TmId) -> R<TmId> {
        let w = self.acs_wz_pub(x, ws, z)?;
        let w = self.esym1(w)?;
        self.etr_any(w, k)
    }

    /// W⃗, K, C, s : (W⃗, K ▸ C), z₀, z₁, e, and κ₀, κ₁, κᵢ : mv(s[e]; κ₀, κ₁) ≡ r;
    /// returned: s, z₀, z₁, e, κ₀, κ₁, κᵢ, a₀, a₁
    pub(crate) fn uq_ctx(&mut self, g: &mut crate::grpd::Gen, n: usize) -> R<(Vec<TmId>, TmId, TyId, TyId, [TmId; 9])> {
        let st = self.st.star;
        let ws = self.objs_n(g, n, "W");
        let kk = g.v(self, "K", st);
        let c = g.v(self, "C", st);
        let mk = self.st.multi([ws.clone(), vec![kk]].concat(), c);
        let mt = self.st.multi(ws.clone(), c);
        let s = g.v(self, "s", mk);
        let (z0, z1, e) = self.points(g, kk, "z");
        let mut o = vec![];
        for (q, z) in [z0, z1].into_iter().enumerate() {
            let sz = self.plug(s, &ws, &[z])?;
            let a = g.v(self, &format!("a{}", q), mt);
            let t = self.eqv_of(sz, a)?;
            o.push((a, g.v(self, &format!("K{}", q), t)));
        }
        let rt = self.st.arr(mt, o[0].0, o[1].0);
        let r = g.v(self, "r", rt);
        let se = self.plug(s, &ws, &[e])?;
        let m = self.mv(se, o[0].1, o[1].1)?;
        let t = self.eqv_of(m, r)?;
        let ki = g.v(self, "Ki", t);
        Ok((ws, kk, mk, mt, [s, z0, z1, e, o[0].1, o[1].1, ki, o[0].0, o[1].0]))
    }

    /// uq_ctx with X : s ≡ c and k_ε, l_ε : X[z_ε]⁻¹ ; κ_ε ≡ k_ε
    #[allow(clippy::type_complexity)]
    fn uq_ctx2(&mut self, g: &mut crate::grpd::Gen, n: usize) -> R<(Vec<TmId>, [TmId; 9], [TmId; 6])> {
        let (ws, _, mk, _, v) = self.uq_ctx(g, n)?;
        let c = g.v(self, "c", mk);
        let t = self.eqv_of(v[0], c)?;
        let x = g.v(self, "X", t);
        let mut o = vec![];
        for q in 0..2 {
            let r = self.uq_k(&ws, x, v[1 + q], v[4 + q])?;
            let t = self.infer(r)?;
            let k = g.v(self, &format!("k{}", q), t);
            let t = self.eqv_of(r, k)?;
            o.push((k, g.v(self, &format!("l{}", q), t)));
        }
        Ok((ws, v, [c, x, o[0].0, o[0].1, o[1].0, o[1].1]))
    }

    /// mv(c[e]; k₀, k₁) ≡ r from κᵢ, X : s ≡ c and l_ε : X[z_ε]⁻¹ ; κ_ε ≡ k_ε
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn uq_l(&mut self, n: usize, e: TmId, ks: [TmId; 3], x: TmId, l0: TmId, l1: TmId) -> R<TmId> {
        let h = self.rt_head(&format!("uq_l{}", n), &mut |ck, g| {
            let (ws, v, w) = ck.uq_ctx2(g, n)?;
            let ce = ck.plug(w[0], &ws, &[v[3]])?;
            let m = ck.mv(ce, w[2], w[4])?;
            let t = ck.infer(v[6])?;
            let (_, _, r) = ck.eqv_parts(t)?;
            ck.eqv_of(m, r)
        })?;
        self.rt_inst(h, &[("ze", e), ("K0", ks[0]), ("K1", ks[1]), ("Ki", ks[2]), ("X", x), ("l0", l0), ("l1", l1)])
    }

    fn eqv_parts(&mut self, t: TyId) -> R<(TyId, TmId, TmId)> {
        match self.st.tyd(t).clone() {
            Ty::Eqv(b, x, y) => Ok((b, x, y)),
            _ => Err("internal: an ≡ expected".into()),
        }
    }

    /// uq_l(U, Ak₀, Ak₁) ≡ kᵢ for U := arr_uniq0(…)
    pub(crate) fn arr_ai(&mut self, a: &Arr) -> R<TmId> {
        let l = self.rt_ai_at(a[0], a[1], a[2], a[3], a[4], a[5], a[6])?;
        let u = self.uq_u(a)?;
        let l0 = self.arr_ak_at(a[0], a[1], a[2], a[3], a[4], a[5], a[6], 0)?;
        let l1 = self.arr_ak_at(a[0], a[1], a[2], a[3], a[4], a[5], a[6], 1)?;
        let [_, k0, k1, ki] = self.uq_cells(&a[..3])?;
        let pt = self.infer(a[0])?;
        let n = self.io(pt)?.0.len();
        let h = self.rt_head(&format!("uq_ai{}", n), &mut |ck, g| {
            let (ws, v, w) = ck.uq_ctx2(g, n)?;
            let l = ck.uq_l(n, v[3], [v[4], v[5], v[6]], w[1], w[3], w[5])?;
            let r = ck.rt_ai_l0(v[0], v[6], &ws, &v[1..4], w[2], w[4], w[1], w[3], w[5])?;
            ck.eqv_of(l, r)
        })?;
        let x = self.uq_pts()?;
        let s = self.rt_inst(h, &[("ze", x[2]), ("K0", k0), ("K1", k1), ("Ki", ki), ("X", u), ("l0", l0), ("l1", l1)])?;
        self.mf_etr(s, l)
    }

    /// arr_uniq0(p, q, r; c, k₀, k₁, kᵢ) ≡ X from l_ε : X[x_ε]⁻¹ ; κ_ε ≡ k_ε and
    /// l : uq_l(X, l₀, l₁) ≡ kᵢ
    pub(crate) fn arr_uq(&mut self, a: &Arr, x: TmId, l0: TmId, l1: TmId, l: TmId) -> R<TmId> {
        let f = [a[0], a[1], a[2]];
        let pt = self.infer(a[0])?;
        let (ws, _) = self.io(pt)?;
        let n = ws.len();
        let z = self.uq_pts()?;
        let [s, k0, k1, ki] = self.uq_cells(&f)?;
        let ks = [k0, k1, ki];
        let u = |ck: &mut Checker, c: TmId, d0: TmId, d1: TmId, di: TmId| ck.arr_uniq0(f[0], f[1], f[2], c, d0, d1, di);
        // U at c, y₀, y₁ and uq_l(X, m₀, m₁)
        let ul = |ck: &mut Checker, x: TmId, m0: TmId, m1: TmId| -> R<TmId> {
            let (_, _, c) = ck.eq_ends(x)?;
            let (_, _, y0) = ck.eq_ends(m0)?;
            let (_, _, y1) = ck.eq_ends(m1)?;
            let di = ck.uq_l(n, z[2], ks, x, m0, m1)?;
            u(ck, c, y0, y1, di)
        };
        let kk = |ck: &mut Checker, x: TmId| -> R<[TmId; 2]> { Ok([ck.uq_k(&ws, x, z[0], k0)?, ck.uq_k(&ws, x, z[1], k1)?]) };
        let rfs = |ck: &mut Checker, x: TmId| -> R<[TmId; 2]> {
            let k = kk(ck, x)?;
            Ok([ck.refl_any(k[0])?, ck.refl_any(k[1])?])
        };
        let c = a[3];
        let di = self.uq_l(n, z[2], ks, x, l0, l1)?;
        let s1 = self.cong1(true, a[6], di, l, &mut |ck, y| u(ck, c, a[4], a[5], y))?;
        // at [p, q, r] with its own cells
        let r = self.refl_any(s)?;
        let kr = kk(self, r)?;
        let rr = rfs(self, r)?;
        let h = self.rt_head(&format!("uq_a{}", n), &mut |ck, g| {
            let (ws, kt, mk, mt, _) = {
                let st = ck.st.star;
                let ws = ck.objs_n(g, n, "W");
                let kk = g.v(ck, "K", st);
                let c = g.v(ck, "C", st);
                let mk = ck.st.multi([ws.clone(), vec![kk]].concat(), c);
                let mt = ck.st.multi(ws.clone(), c);
                (ws, kk, mk, mt, c)
            };
            let s = g.v(ck, "s", mk);
            let pt = ck.st.multi(vec![], kt);
            let z = g.v(ck, "z", pt);
            let sz = ck.plug(s, &ws, &[z])?;
            let a = g.v(ck, "a", mt);
            let t = ck.eqv_of(sz, a)?;
            let k = g.v(ck, "k", t);
            let r = ck.refl_any(s)?;
            let l = ck.uq_k(&ws, r, z, k)?;
            ck.eqv_of(l, k)
        })?;
        let a0 = self.rt_inst(h, &[("s", s), ("z", z[0]), ("k", k0)])?;
        let a1 = self.rt_inst(h, &[("s", s), ("z", z[1]), ("k", k1)])?;
        let h = self.rt_head(&format!("uq_b{}", n), &mut |ck, g| {
            let (ws, _, _, _, v) = ck.uq_ctx(g, n)?;
            let r = ck.refl_any(v[0])?;
            let mut m = vec![];
            for q in 0..2 {
                let rh = ck.cone_heads.get(&format!("uq_a{}", n)).copied().ok_or("internal: uq_a")?;
                m.push(ck.rt_inst(rh, &[("s", v[0]), ("z", v[1 + q]), ("k", v[4 + q])])?);
            }
            let _ = ws;
            let l = ck.uq_l(n, v[3], [v[4], v[5], v[6]], r, m[0], m[1])?;
            ck.eqv_of(l, v[6])
        })?;
        let li = self.rt_inst(h, &[("ze", z[2]), ("K0", k0), ("K1", k1), ("Ki", ki)])?;
        let u0 = ul(self, r, rr[0], rr[1])?;
        let rf = self.refl_any(u0)?;
        let fam = self.over_pt(false, kr[0], &mut |ck, _, m| {
            let y = ul(ck, r, m, rr[1])?;
            ck.eqv_of(u0, y)
        })?;
        let t0 = self.con_pt(false, kr[0], fam, rf, k0, a0)?;
        let u1 = ul(self, r, a0, rr[1])?;
        let rf = self.refl_any(u1)?;
        let fam = self.over_pt(false, kr[1], &mut |ck, _, m| {
            let y = ul(ck, r, a0, m)?;
            ck.eqv_of(u1, y)
        })?;
        let t1 = self.con_pt(false, kr[1], fam, rf, k1, a1)?;
        let (_, di0, _) = self.eq_ends(li)?;
        let t2 = self.cong1(false, di0, ki, li, &mut |ck, y| u(ck, s, k0, k1, y))?;
        let body = {
            let g = u(self, s, k0, k1, ki)?;
            let Tm::Sg(SgK::ArrU(cc), _, _) = self.st.tmd(g).clone() else { return Err("internal: arr_uq".into()) };
            self.acs_sg_pub(SgK::ArrUB(cc), [f.to_vec(), vec![r]].concat())?
        };
        let base = self.mf_chain(vec![t0, t1, t2, body])?;
        // X, then l₀, then l₁
        let fam = self.over_pt(false, s, &mut |ck, _, x| {
            let rr = rfs(ck, x)?;
            let y = ul(ck, x, rr[0], rr[1])?;
            ck.eqv_of(y, x)
        })?;
        let base = self.con_pt(false, s, fam, base, c, x)?;
        let kx = kk(self, x)?;
        let rx = rfs(self, x)?;
        let fam = self.over_pt(false, kx[0], &mut |ck, _, m| {
            let y = ul(ck, x, m, rx[1])?;
            ck.eqv_of(y, x)
        })?;
        let base = self.con_pt(false, kx[0], fam, base, a[4], l0)?;
        let fam = self.over_pt(false, kx[1], &mut |ck, _, m| {
            let y = ul(ck, x, l0, m)?;
            ck.eqv_of(y, x)
        })?;
        let base = self.con_pt(false, kx[1], fam, base, a[5], l1)?;
        self.mf_etr(s1, base)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// U ≡ X, and the law of U at i
    fn uq(n: usize) -> R<()> {
        let mut ck = Checker::new();
        let star = ck.st.star;
        let var = |ck: &mut Checker, n: &str, t: TyId| {
            let v = ck.st.fresh_var(n, t);
            ck.st.var(v)
        };
        let ws: Vec<TmId> = (0..n).map(|i| var(&mut ck, &format!("W{}", i), star)).collect();
        let c = var(&mut ck, "C", star);
        let mt = ck.st.multi(ws.clone(), c);
        let (p, q) = (var(&mut ck, "p", mt), var(&mut ck, "q", mt));
        let ct = ck.st.arr(mt, p, q);
        let r = var(&mut ck, "r", ct);
        let [s, k0, k1, ki] = ck.uq_cells(&[p, q, r])?;
        let z = ck.uq_pts()?;
        let st = ck.infer(s)?;
        let c = var(&mut ck, "c", st);
        let t = ck.eqv_of(s, c)?;
        let x = var(&mut ck, "X", t);
        let mut l = vec![];
        for (z, k) in [(z[0], k0), (z[1], k1)] {
            let e = ck.uq_k(&ws, x, z, k)?;
            let t = ck.infer(e)?;
            let k = var(&mut ck, "k", t);
            let t = ck.eqv_of(e, k)?;
            l.push((k, var(&mut ck, "l", t)));
        }
        let e = ck.uq_l(n, z[2], [k0, k1, ki], x, l[0].1, l[1].1)?;
        let t = ck.infer(e)?;
        let d = var(&mut ck, "d", t);
        let t = ck.eqv_of(e, d)?;
        let li = var(&mut ck, "li", t);
        let a = [p, q, r, c, l[0].0, l[1].0, d];
        let e = ck.arr_uq(&a, x, l[0].1, l[1].1, li)?;
        let u = ck.uq_u(&a)?;
        let want = ck.eqv_of(u, x)?;
        assert_eq!(ck.infer(e)?, want);
        let e = ck.arr_ai(&a)?;
        let (_, _, y) = ck.eq_ends(e)?;
        assert_eq!(y, d);
        Ok(())
    }

    #[test]
    fn equalities_out_of_an_arrow() {
        for n in 1..3 {
            uq(n).unwrap_or_else(|e| panic!("{} inputs: {}", n, e));
        }
    }
}
