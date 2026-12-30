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

    /// x[z] with z at the input after W⃗ and identities at Y⃗ after it
    pub(crate) fn uq_plug(&mut self, x: TmId, ws: &[TmId], z: TmId, ys: &[TmId]) -> R<TmId> {
        let mut a = vec![z];
        for &y in ys {
            a.push(self.slot(y)?);
        }
        self.plug(x, ws, &a)
    }

    /// X[z] : f[z] ≡ g[z] for X : f ≡ g : (W⃗, K, Y⃗ ▸ C)
    pub(crate) fn uq_wz(&mut self, x: TmId, n: usize, z: TmId) -> R<TmId> {
        let (mk, _, _) = self.eq_ends(x)?;
        let (ins, _) = self.io(mk)?;
        if ins.len() == n + 1 {
            return self.acs_wz_pub(x, &ins[..n], z);
        }
        let t = ins.len() - n - 1;
        let h = self.rt_head(&format!("uq_wz{}_{}", n, t), &mut |ck, g| {
            let (ws, kk, ys, _, mk, _) = ck.uq_objs(g, n, t);
            let f = g.v(ck, "f", mk);
            let f2 = g.v(ck, "g", mk);
            let ty = ck.eqv_of(f, f2)?;
            g.v(ck, "X", ty);
            let pt = ck.st.multi(vec![], kk);
            let z = g.v(ck, "z", pt);
            let l = ck.uq_plug(f, &ws, z, &ys)?;
            let r = ck.uq_plug(f2, &ws, z, &ys)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(h, &[("X", x), ("z", z)])
    }

    /// X[z]⁻¹ ; κ for X : s ≡ c and κ : s[z] ≡ a
    pub(crate) fn uq_k(&mut self, n: usize, x: TmId, z: TmId, k: TmId) -> R<TmId> {
        let w = self.uq_wz(x, n, z)?;
        let w = self.esym1(w)?;
        self.etr_any(w, k)
    }

    /// X[z] ; k for X : s ≡ c and k : c[z] ≡ a
    pub(crate) fn uq_kb(&mut self, n: usize, x: TmId, z: TmId, k: TmId) -> R<TmId> {
        let w = self.uq_wz(x, n, z)?;
        self.etr_any(w, k)
    }

    /// W⃗, K, Y⃗, C and the types (W⃗, K, Y⃗ ▸ C), (W⃗, Y⃗ ▸ C)
    #[allow(clippy::type_complexity)]
    pub(crate) fn uq_objs(&mut self, g: &mut crate::grpd::Gen, n: usize, t: usize) -> (Vec<TmId>, TmId, Vec<TmId>, TmId, TyId, TyId) {
        let st = self.st.star;
        let ws = self.objs_n(g, n, "W");
        let kk = g.v(self, "K", st);
        let ys = self.objs_n(g, t, "Y");
        let c = g.v(self, "C", st);
        let mk = self.st.multi([ws.clone(), vec![kk], ys.clone()].concat(), c);
        let mt = self.st.multi([ws.clone(), ys.clone()].concat(), c);
        (ws, kk, ys, c, mk, mt)
    }

    /// cells in the gap after W⃗ between maps of type mt with t inputs after it
    pub(crate) fn uq_cell_ty(&mut self, mt: TyId, n: usize, t: usize, a: TmId, b: TmId) -> TyId {
        if t == 0 { self.st.arr(mt, a, b) } else { self.st.ty(Ty::Gap(n as u32, mt, a, b)) }
    }

    /// s : (W⃗, K, Y⃗ ▸ C), z₀, z₁, e, and κ₀, κ₁, κᵢ : mv(s[e]; κ₀, κ₁) ≡ r;
    /// returned: W⃗, Y⃗, the type of s, and s, z₀, z₁, e, κ₀, κ₁, κᵢ, a₀, a₁
    pub(crate) fn uq_ctx(&mut self, g: &mut crate::grpd::Gen, n: usize, t: usize) -> R<(Vec<TmId>, Vec<TmId>, TyId, [TmId; 9])> {
        let (ws, kk, ys, _, mk, mt) = self.uq_objs(g, n, t);
        let s = g.v(self, "s", mk);
        let (z0, z1, e) = self.points(g, kk, "z");
        let mut o = vec![];
        for (q, z) in [z0, z1].into_iter().enumerate() {
            let sz = self.uq_plug(s, &ws, z, &ys)?;
            let a = g.v(self, &format!("a{}", q), mt);
            let ty = self.eqv_of(sz, a)?;
            o.push((a, g.v(self, &format!("K{}", q), ty)));
        }
        let rt = self.uq_cell_ty(mt, n, t, o[0].0, o[1].0);
        let r = g.v(self, "r", rt);
        let se = self.uq_plug(s, &ws, e, &ys)?;
        let m = self.mv(se, o[0].1, o[1].1)?;
        let ty = self.eqv_of(m, r)?;
        let ki = g.v(self, "Ki", ty);
        Ok((ws, ys, mk, [s, z0, z1, e, o[0].1, o[1].1, ki, o[0].0, o[1].0]))
    }

    /// uq_ctx with c, X : s ≡ c, k_ε, l_ε : X[z_ε]⁻¹ ; κ_ε ≡ k_ε, and mv(c[e]; k₀, k₁) ≡ r
    #[allow(clippy::type_complexity)]
    fn uq_ctx2(&mut self, g: &mut crate::grpd::Gen, n: usize, t: usize) -> R<([TmId; 9], [TmId; 6], TyId)> {
        let (ws, ys, mk, v) = self.uq_ctx(g, n, t)?;
        let c = g.v(self, "c", mk);
        let ty = self.eqv_of(v[0], c)?;
        let x = g.v(self, "X", ty);
        let mut o = vec![];
        for q in 0..2 {
            let r = self.uq_k(n, x, v[1 + q], v[4 + q])?;
            let ty = self.infer(r)?;
            let k = g.v(self, &format!("k{}", q), ty);
            let ty = self.eqv_of(r, k)?;
            o.push((k, g.v(self, &format!("l{}", q), ty)));
        }
        let ce = self.uq_plug(c, &ws, v[3], &ys)?;
        let m = self.mv(ce, o[0].0, o[1].0)?;
        let (_, _, r) = self.eq_ends(v[6])?;
        let ty = self.eqv_of(m, r)?;
        Ok((v, [c, x, o[0].0, o[0].1, o[1].0, o[1].1], ty))
    }

    /// the number of inputs after K for X : s ≡ c : (W⃗, K, Y⃗ ▸ C)
    fn uq_t(&mut self, x: TmId, n: usize) -> R<usize> {
        let (mk, _, _) = self.eq_ends(x)?;
        Ok(self.io(mk)?.0.len() - n - 1)
    }

    /// mv(c[e]; k₀, k₁) ≡ r from κᵢ, X : s ≡ c and l_ε : X[z_ε]⁻¹ ; κ_ε ≡ k_ε;
    /// n inputs before K
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn uq_l(&mut self, n: usize, e: TmId, ks: [TmId; 3], x: TmId, l0: TmId, l1: TmId) -> R<TmId> {
        let t = self.uq_t(x, n)?;
        let h = self.rt_head(&format!("uq_l{}_{}", n, t), &mut |ck, g| Ok(ck.uq_ctx2(g, n, t)?.2))?;
        self.rt_inst(h, &[("ze", e), ("K0", ks[0]), ("K1", ks[1]), ("Ki", ks[2]), ("X", x), ("l0", l0), ("l1", l1)])
    }

    /// κᵢ back from kᵢ : mv(c[e]; k₀, k₁) ≡ r, X : s ≡ c and b_ε : κ_ε ≡ X[z_ε] ; k_ε
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn uq_li(&mut self, n: usize, e: TmId, ks: [TmId; 3], x: TmId, b0: TmId, b1: TmId) -> R<TmId> {
        let t = self.uq_t(x, n)?;
        let h = self.rt_head(&format!("uq_li{}_{}", n, t), &mut |ck, g| {
            let (ws, ys, mk, v) = ck.uq_ctx(g, n, t)?;
            let s = g.v(ck, "s'", mk);
            let ty = ck.eqv_of(s, v[0])?;
            let x = g.v(ck, "X", ty);
            let mut o = vec![];
            for q in 0..2 {
                let r = ck.uq_kb(n, x, v[1 + q], v[4 + q])?;
                let ty = ck.infer(r)?;
                let k = g.v(ck, &format!("k{}", q), ty);
                let ty = ck.eqv_of(k, r)?;
                g.v(ck, &format!("b{}", q), ty);
                o.push(k);
            }
            let se = ck.uq_plug(s, &ws, v[3], &ys)?;
            let m = ck.mv(se, o[0], o[1])?;
            let (_, _, r) = ck.eq_ends(v[6])?;
            ck.eqv_of(m, r)
        })?;
        self.rt_inst(h, &[("ze", e), ("K0", ks[0]), ("K1", ks[1]), ("Ki", ks[2]), ("X", x), ("b0", b0), ("b1", b1)])
    }

    /// κᵢ ≡ uq_li(kᵢ) from l : uq_l(X, l₀, l₁) ≡ kᵢ
    pub(crate) fn uq_lb(&mut self, n: usize, e: TmId, ks: [TmId; 3], x: TmId, l0: TmId, l1: TmId, l: TmId) -> R<TmId> {
        let t = self.uq_t(x, n)?;
        let h = self.rt_head(&format!("uq_lb{}_{}", n, t), &mut |ck, g| {
            let (v, w, ty) = ck.uq_ctx2(g, n, t)?;
            let d = g.v(ck, "d", ty);
            let ul = ck.uq_l(n, v[3], [v[4], v[5], v[6]], w[1], w[3], w[5])?;
            let ty = ck.eqv_of(ul, d)?;
            g.v(ck, "l", ty);
            let b0 = ck.cu_bare(w[3])?;
            let b1 = ck.cu_bare(w[5])?;
            let r = ck.uq_li(n, v[3], [w[2], w[4], d], w[1], b0, b1)?;
            ck.eqv_of(v[6], r)
        })?;
        self.rt_inst(h, &[("ze", e), ("K0", ks[0]), ("K1", ks[1]), ("Ki", ks[2]), ("X", x), ("l0", l0), ("l1", l1), ("l", l)])
    }

    /// (d, d₀, d₁, dᵢ) over [p, q, r], and the body of a family over them closed
    fn uq_fam(&mut self, f: &[TmId], body: &mut dyn FnMut(&mut Checker, [TmId; 4]) -> R<TyId>) -> R<TyId> {
        let nm: Vec<String> = ["d", "d0", "d1", "di"].iter().map(|x| x.to_string()).collect();
        let vs = self.arrow_generic(f[0], f[1], f[2], &nm)?;
        let v: Vec<TmId> = vs.iter().map(|&x| self.st.var(x)).collect();
        let b = body(self, [v[0], v[1], v[2], v[3]])?;
        Ok(self.st.close_ty(b, &vs))
    }

    /// n inputs before the slot of [p, q, r] and t after it
    fn uq_slot(&mut self, f: &[TmId]) -> R<(usize, usize)> {
        let (ins, _, g, _, _) = self.arrow_parts(f[0], f[1], f[2])?;
        Ok((g as usize, ins.len() - g as usize))
    }

    /// X[z]⁻¹ ; κ ≡ κ from u : X ≡ refl
    fn uq_l1(&mut self, n: usize, t: usize, z: TmId, k: TmId, u: TmId) -> R<TmId> {
        let h = self.rt_head(&format!("uq_l1_{}_{}", n, t), &mut |ck, g| {
            let (ws, kk, ys, _, mk, mt) = ck.uq_objs(g, n, t);
            let s = g.v(ck, "s", mk);
            let pt = ck.st.multi(vec![], kk);
            let z = g.v(ck, "z", pt);
            let sz = ck.uq_plug(s, &ws, z, &ys)?;
            let a = g.v(ck, "a", mt);
            let ty = ck.eqv_of(sz, a)?;
            let k = g.v(ck, "k", ty);
            let ty = ck.eqv_of(s, s)?;
            let x = g.v(ck, "X", ty);
            let r = ck.refl_any(s)?;
            let ty = ck.eqv_of(x, r)?;
            g.v(ck, "u", ty);
            let l = ck.uq_k(n, x, z, k)?;
            ck.eqv_of(l, k)
        })?;
        self.rt_inst(h, &[("z", z), ("k", k), ("u", u)])
    }

    /// U([p, q, r]; its own cells) ≡ refl
    fn uq_ub(&mut self, f: &[TmId]) -> R<TmId> {
        let [s, k0, k1, ki] = self.uq_cells(f)?;
        let u = self.arr_uniq0(f[0], f[1], f[2], s, k0, k1, ki)?;
        let Tm::Sg(SgK::ArrU(cc), _, _) = self.st.tmd(u).clone() else { return Err("internal: arr_uq".into()) };
        let r = self.refl_any(s)?;
        self.acs_sg_pub(SgK::ArrUB(cc), [f.to_vec(), vec![r]].concat())
    }

    /// U[x_ε]⁻¹ ; κ_ε ≡ k_ε for U := arr_uniq0(a), I at any slot
    pub(crate) fn uq_ak(&mut self, a: &Arr, eps: usize) -> R<TmId> {
        let f = [a[0], a[1], a[2]];
        let (n, t) = self.uq_slot(&f)?;
        let x = self.uq_pts()?;
        let c = self.uq_cells(&f)?;
        let fam = self.uq_fam(&f, &mut |ck, d| {
            let u = ck.arr_uniq0(f[0], f[1], f[2], d[0], d[1], d[2], d[3])?;
            let l = ck.uq_k(n, u, x[eps], c[1 + eps])?;
            ck.eqv_of(l, d[1 + eps])
        })?;
        let ub = self.uq_ub(&f)?;
        let base = self.uq_l1(n, t, x[eps], c[1 + eps], ub)?;
        self.acs_sg_pub(SgK::ArrU(fam), [a.to_vec(), vec![base]].concat())
    }

    /// κ_ε ≡ U[x_ε] ; k_ε
    pub(crate) fn uq_akb(&mut self, a: &Arr, eps: usize) -> R<TmId> {
        let l = self.uq_ak(a, eps)?;
        self.cu_bare(l)
    }

    /// uq_l(U, Ak₀, Ak₁) ≡ kᵢ for U := arr_uniq0(a)
    pub(crate) fn arr_ai(&mut self, a: &Arr) -> R<TmId> {
        let f = [a[0], a[1], a[2]];
        let (n, t) = self.uq_slot(&f)?;
        let x = self.uq_pts()?;
        let c = self.uq_cells(&f)?;
        let ks = [c[1], c[2], c[3]];
        let fam = self.uq_fam(&f, &mut |ck, d| {
            let a = [f[0], f[1], f[2], d[0], d[1], d[2], d[3]];
            let u = ck.uq_u(&a)?;
            let l0 = ck.uq_ak(&a, 0)?;
            let l1 = ck.uq_ak(&a, 1)?;
            let l = ck.uq_l(n, x[2], ks, u, l0, l1)?;
            ck.eqv_of(l, d[3])
        })?;
        // at [p, q, r]: U ≡ refl and Ak_ε ≡ uq_l1 by (unit-β)
        let ub = self.uq_ub(&f)?;
        let al = [f[0], f[1], f[2], c[0], c[1], c[2], c[3]];
        let u = self.uq_u(&al)?;
        let mut m = vec![];
        for e in 0..2 {
            let ak = self.uq_ak(&al, e)?;
            let Tm::Sg(SgK::ArrU(c1), _, v) = self.st.tmd(ak).clone() else { return Err("internal: arr_ai".into()) };
            m.push((ak, self.acs_sg_pub(SgK::ArrUB(c1), [f.to_vec(), vec![v[7]]].concat())?));
        }
        let h = self.rt_head(&format!("uq_aib{}_{}", n, t), &mut |ck, g| {
            let (_, _, _, v) = ck.uq_ctx(g, n, t)?;
            let ty = ck.eqv_of(v[0], v[0])?;
            let x = g.v(ck, "X", ty);
            let r = ck.refl_any(v[0])?;
            let ty = ck.eqv_of(x, r)?;
            let ub = g.v(ck, "u", ty);
            let mut m = vec![];
            for q in 0..2 {
                let l = ck.uq_l1(n, t, v[1 + q], v[4 + q], ub)?;
                let ty = ck.infer(l)?;
                let k = g.v(ck, &format!("A{}", q), ty);
                let ty = ck.eqv_of(k, l)?;
                g.v(ck, &format!("B{}", q), ty);
                m.push(k);
            }
            let l = ck.uq_l(n, v[3], [v[4], v[5], v[6]], x, m[0], m[1])?;
            ck.eqv_of(l, v[6])
        })?;
        let base = self.rt_inst(h, &[
            ("ze", x[2]), ("K0", c[1]), ("K1", c[2]), ("Ki", c[3]), ("X", u), ("u", ub), ("A0", m[0].0), ("B0", m[0].1), ("A1", m[1].0), ("B1", m[1].1),
        ])?;
        self.acs_sg_pub(SgK::ArrU(fam), [a.to_vec(), vec![base]].concat())
    }

    /// κᵢ ≡ uq_li(U; kᵢ) for U := arr_uniq0(a)
    pub(crate) fn arr_aib(&mut self, a: &Arr) -> R<TmId> {
        let f = [a[0], a[1], a[2]];
        let (n, _) = self.uq_slot(&f)?;
        let x = self.uq_pts()?;
        let c = self.uq_cells(&f)?;
        let l = self.arr_ai(a)?;
        let u = self.uq_u(a)?;
        let l0 = self.uq_ak(a, 0)?;
        let l1 = self.uq_ak(a, 1)?;
        self.uq_lb(n, x[2], [c[1], c[2], c[3]], u, l0, l1, l)
    }

    /// arr_uniq0(p, q, r; c, k₀, k₁, kᵢ) ≡ X from l_ε : X[x_ε]⁻¹ ; κ_ε ≡ k_ε and
    /// l : uq_l(X, l₀, l₁) ≡ kᵢ
    pub(crate) fn arr_uq(&mut self, a: &Arr, x: TmId, l0: TmId, l1: TmId, l: TmId) -> R<TmId> {
        let f = [a[0], a[1], a[2]];
        let (n, t) = self.uq_slot(&f)?;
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
        let kk = |ck: &mut Checker, x: TmId| -> R<[TmId; 2]> { Ok([ck.uq_k(n, x, z[0], k0)?, ck.uq_k(n, x, z[1], k1)?]) };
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
        let rfr = self.refl_any(r)?;
        let a0 = self.uq_l1(n, t, z[0], k0, rfr)?;
        let a1 = self.uq_l1(n, t, z[1], k1, rfr)?;
        let h = self.rt_head(&format!("uq_b{}_{}", n, t), &mut |ck, g| {
            let (_, _, _, v) = ck.uq_ctx(g, n, t)?;
            let r = ck.refl_any(v[0])?;
            let rf = ck.refl_any(r)?;
            let m0 = ck.uq_l1(n, t, v[1], v[4], rf)?;
            let m1 = ck.uq_l1(n, t, v[2], v[5], rf)?;
            let l = ck.uq_l(n, v[3], [v[4], v[5], v[6]], r, m0, m1)?;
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
        let ub = self.uq_ub(&f)?;
        let base = self.mf_chain(vec![t0, t1, t2, ub])?;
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

    // ---------- j = 1: cells between maps (W⃗, I ▸ C), in the gap before I ----------

    /// [f] ≡ c for f = (s, t, p, q, r), from c's κ₀, κ₁, κᵢ
    pub(crate) fn uq1_u(&mut self, f: &[TmId], c: TmId, k: [TmId; 3]) -> R<TmId> {
        let (cc, pc) = self.uq1_fam(f)?;
        self.acs_sg_pub(SgK::ArrU(cc), [f, &[c, k[0], k[1], k[2], pc]].concat())
    }

    fn uq1_gen(&mut self, f: &[TmId]) -> R<(Vec<VarId>, Vec<TmId>)> {
        let nm: Vec<String> = ["d", "d0", "d1", "di"].iter().map(|x| x.to_string()).collect();
        let vs = self.arrow_generic1(f, &nm)?;
        let v = vs.iter().map(|&x| self.st.var(x)).collect();
        Ok((vs, v))
    }

    fn uq1_fam(&mut self, f: &[TmId]) -> R<(TyId, TmId)> {
        let s = self.acs_sg_pub(SgK::ArrL, f.to_vec())?;
        let (vs, v) = self.uq1_gen(f)?;
        let body = self.eqv_of(s, v[0])?;
        Ok((self.st.close_ty(body, &vs), self.refl_any(s)?))
    }

    /// k⁻¹ for k : s ≡ c between cells P → Q of maps (W⃗, K ▸ C), before K
    pub(crate) fn uq1_esym(&mut self, k: TmId) -> R<TmId> {
        let (ct, _, _) = self.eq_ends(k)?;
        let (mt, _, _) = self.cell_parts(ct, "uq1")?;
        let n = self.io(mt)?.0.len() - 1;
        let h = self.rt_head(&format!("uq1_s{}", n), &mut |ck, g| {
            let (_, _, _, _, mk, _) = ck.uq_objs(g, n, 0);
            let p = g.v(ck, "P", mk);
            let q = g.v(ck, "Q", mk);
            let ty = ck.st.ty(Ty::Gap(n as u32, mk, p, q));
            let s = g.v(ck, "s", ty);
            let c = g.v(ck, "c", ty);
            let ty = ck.eqv_of(s, c)?;
            g.v(ck, "k", ty);
            ck.eqv_of(c, s)
        })?;
        self.rt_inst(h, &[("k", k)])
    }

    /// X[z] for X : s ≡ c between cells P → Q of maps (W⃗, K ▸ C), before K
    pub(crate) fn uq1_wz(&mut self, x: TmId, n: usize, z: TmId) -> R<TmId> {
        let h = self.rt_head(&format!("uq1_wz{}", n), &mut |ck, g| {
            let (ws, kk, _, _, mk, _) = ck.uq_objs(g, n, 0);
            let p = g.v(ck, "P", mk);
            let q = g.v(ck, "Q", mk);
            let ty = ck.st.ty(Ty::Gap(n as u32, mk, p, q));
            let s = g.v(ck, "s", ty);
            let c = g.v(ck, "c", ty);
            let ty = ck.eqv_of(s, c)?;
            g.v(ck, "X", ty);
            let pt = ck.st.multi(vec![], kk);
            let z = g.v(ck, "z", pt);
            let l = ck.plug(s, &ws, &[z])?;
            let r = ck.plug(c, &ws, &[z])?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(h, &[("X", x), ("z", z)])
    }

    /// κ_ε ≡ U[x_ε] ; k_ε for U := uq1_u(f, c, k)
    pub(crate) fn uq1_akb(&mut self, f: &[TmId], c: TmId, k: [TmId; 3], eps: usize) -> R<TmId> {
        let x = self.uq_pts()?;
        let (pt, _, _) = { let t = self.infer(f[0])?; (t, 0, 0) };
        let n = self.io(pt)?.0.len() - 1;
        let ke = self.acs_sg_pub(if eps == 0 { SgK::ArrK0 } else { SgK::ArrK1 }, f.to_vec())?;
        let (vs, v) = self.uq1_gen(f)?;
        let u = self.uq1_u(f, v[0], [v[1], v[2], v[3]])?;
        let w = self.uq1_wz(u, n, x[eps])?;
        let r = self.mf_etr(w, v[1 + eps])?;
        let body = self.eqv_of(ke, r)?;
        let fam = self.st.close_ty(body, &vs);
        let (cc, pc) = self.uq1_fam(f)?;
        let ub = self.acs_sg_pub(SgK::ArrUB(cc), [f, &[pc]].concat())?;
        let h = self.rt_head(&format!("uq1_l{}", n), &mut |ck, g| {
            let (ws, kk, _, _, mk, _) = ck.uq_objs(g, n, 0);
            let p = g.v(ck, "P", mk);
            let q = g.v(ck, "Q", mk);
            let ty = ck.st.ty(Ty::Gap(n as u32, mk, p, q));
            let s = g.v(ck, "s", ty);
            let ty = ck.eqv_of(s, s)?;
            let x = g.v(ck, "X", ty);
            let r = ck.refl_any(s)?;
            let ty = ck.eqv_of(x, r)?;
            g.v(ck, "u", ty);
            let pt = ck.st.multi(vec![], kk);
            let z = g.v(ck, "z", pt);
            let sz = ck.plug(s, &ws, &[z])?;
            let at = ck.infer(sz)?;
            let a = g.v(ck, "a", at);
            let ty = ck.eqv_of(sz, a)?;
            let k = g.v(ck, "k", ty);
            let w = ck.uq1_wz(x, n, z)?;
            let r = ck.mf_etr(w, k)?;
            ck.eqv_of(k, r)
        })?;
        let base = self.rt_inst(h, &[("u", ub), ("z", x[eps]), ("k", ke)])?;
        self.acs_sg_pub(SgK::ArrU(fam), [f, &[c, k[0], k[1], k[2], base]].concat())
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
            let e = ck.uq_k(n, x, z, k)?;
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
        ck.arr_aib(&a)?;
        // the slot of I before another input
        if n == 2 {
            let ty = ck.st.ty(Ty::Gap(1, mt, p, q));
            let r = var(&mut ck, "r", ty);
            let nm: Vec<String> = ["d", "d0", "d1", "di"].iter().map(|x| x.to_string()).collect();
            let v: Vec<TmId> = ck.arrow_generic(p, q, r, &nm)?.iter().map(|&x| ck.st.var(x)).collect();
            let a = [p, q, r, v[0], v[1], v[2], v[3]];
            ck.uq_akb(&a, 0)?;
            ck.arr_aib(&a)?;
        }
        Ok(())
    }

    #[test]
    fn equalities_out_of_an_arrow() {
        for n in 1..3 {
            uq(n).unwrap_or_else(|e| panic!("{} inputs: {}", n, e));
        }
    }
}
