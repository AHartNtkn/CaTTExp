//! Cells out of the free object T := First{ (X : ⋆) (m : (V⃗ ▸ X)) } are
//! determined by their values at υ_m : (V⃗ ▸ T).
//!
//! ```text
//! tu_eq(d, d′, r)     d ≡ d′ for d, d′ : a ≡ b, from r : υ ◃ d ≡ υ ◃ d′
//! tu_cell(φ, ψ, r)    φ ≡ ψ for φ, ψ : a → b,   from r : υ ◃ φ ≡ υ ◃ ψ
//! ```
//!
//! `tu_eq` is `cu_eq` with T's uniqueness in place of the cone's. For
//! `tu_cell` let A_φ := [a, b, φ] : (T, I ▸ C) and B := [υ;a, υ;b, υ ◃ ψ].
//! Both A_φ ∘ (υ, 1) and A_ψ ∘ (υ, 1) are ≡ B by (arrow), so the transposes
//! T → C/I of A_φ and A_ψ are both [T; C/I, [B]] by T's (unit). This gives
//! X : A_φ ≡ A_ψ. Its two ends are loops of a and b whose values at υ are
//! trivial, so they are trivial by `tu_eq`, and X[i] is φ ≡ ψ.

use crate::check::Checker;
use crate::syntax::*;

type R<T> = Result<T, String>;

impl Checker {
    /// (A ∘ (u, 1))[z] ≡ a ∘ u from k : A[z] ≡ a, u : (V⃗ ▸ T), A : (T, K ▸ C)
    pub(crate) fn tw_z(&mut self, u: TmId, z: TmId, k: TmId, aa: TmId) -> R<TmId> {
        let tu = self.infer(u)?;
        let n = self.io(tu)?.0.len();
        let h = self.rt_head(&format!("tw_z{}", n), &mut |ck, g| {
            let s = ck.st.star;
            let vs = ck.objs_n(g, n, "V");
            let t = g.v(ck, "T", s);
            let ut = ck.st.multi(vs.clone(), t);
            let u = g.v(ck, "u", ut);
            let kk = g.v(ck, "K", s);
            let c = g.v(ck, "C", s);
            let at = ck.st.multi(vec![t, kk], c);
            let aa = g.v(ck, "A", at);
            let pt = ck.st.multi(vec![], kk);
            let z = g.v(ck, "z", pt);
            let az = ck.plug(aa, &[t], &[z])?;
            let mt = ck.st.arr(s, t, c);
            let a = g.v(ck, "a", mt);
            let t0 = ck.st.ty(Ty::Eqv(mt, az, a));
            g.v(ck, "k", t0);
            let ik = ck.slot(kk)?;
            let au = ck.mcomp_canon(vec![aa, u, ik])?;
            let l = ck.plug(au, &vs, &[z])?;
            let r = ck.mcomp_canon(vec![a, u])?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(h, &[("u", u), ("z", z), ("A", aa), ("k", k)])
    }

    /// mv((A ∘ (u, 1))[e]; tw_z(k₀), tw_z(k₁)) ≡ u ◃ φ from kᵢ : mv(A[e]; k₀, k₁) ≡ φ
    pub(crate) fn tw_i(&mut self, u: TmId, e: TmId, aa: TmId, k0: TmId, k1: TmId, ki: TmId) -> R<TmId> {
        let tu = self.infer(u)?;
        let n = self.io(tu)?.0.len();
        let h = self.rt_head(&format!("tw_i{}", n), &mut |ck, g| {
            let s = ck.st.star;
            let vs = ck.objs_n(g, n, "V");
            let t = g.v(ck, "T", s);
            let ut = ck.st.multi(vs.clone(), t);
            let u = g.v(ck, "u", ut);
            let kk = g.v(ck, "K", s);
            let c = g.v(ck, "C", s);
            let at = ck.st.multi(vec![t, kk], c);
            let aa = g.v(ck, "A", at);
            let (z0, z1, e) = ck.points(g, kk, "z");
            let mt = ck.st.arr(s, t, c);
            let mut v = vec![];
            for (x, z) in [z0, z1].into_iter().enumerate() {
                let az = ck.plug(aa, &[t], &[z])?;
                let a = g.v(ck, &format!("a{}", x), mt);
                let t0 = ck.st.ty(Ty::Eqv(mt, az, a));
                v.push((a, g.v(ck, &format!("k{}", x), t0)));
            }
            let ft = ck.st.arr(mt, v[0].0, v[1].0);
            let f = g.v(ck, "f", ft);
            let ae = ck.plug(aa, &[t], &[e])?;
            let m = ck.mv(ae, v[0].1, v[1].1)?;
            let t0 = ck.eqv_of(m, f)?;
            g.v(ck, "ki", t0);
            let ik = ck.slot(kk)?;
            let au = ck.mcomp_canon(vec![aa, u, ik])?;
            let l = ck.plug(au, &vs, &[e])?;
            let w0 = ck.tw_z(u, z0, v[0].1, aa)?;
            let w1 = ck.tw_z(u, z1, v[1].1, aa)?;
            let l = ck.mv(l, w0, w1)?;
            let r = ck.whisk_l(u, f)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(h, &[("u", u), ("ze", e), ("A", aa), ("k0", k0), ("k1", k1), ("ki", ki)])
    }

    /// d ≡ d′ for d, d′ : a ≡ b between maps T → C, from r : υ ◃ d ≡ υ ◃ d′
    /// (`eqv_whisk` with υ_m)
    pub(crate) fn tu_eq(&mut self, tb: StructureId, d: TmId, d2: TmId, r: TmId) -> R<TmId> {
        let um = self.sig_upsilon(tb)?[1];
        let (mt, u, v) = self.eq_ends(d)?;
        let (_, _, c) = self.arr_parts(mt, "tu_eq")?;
        let vu = self.mcomp_canon(vec![v, um])?;
        let tau = vec![c, vu];
        let rf = self.refl_any(v)?;
        let e0 = self.eqv_whisk_pub(rf, &[um])?;
        let d0 = self.ac_tuniq(tb, &tau, v, e0)?;
        let fam = self.over_pt(true, v, &mut |ck, y, c| {
            let e = ck.eqv_whisk_pub(c, &[um])?;
            let x = ck.ac_tuniq(tb, &tau, y, e)?;
            let l = ck.etr_any(x, c)?;
            ck.eqv_of(l, d0)
        })?;
        let base = self.cone_c11(d0)?;
        let mut sol = vec![];
        for c in [d, d2] {
            let m = self.con_pt(true, v, fam, base, u, c)?;
            sol.push(self.cu_solve(m)?);
        }
        let (_, a, a2) = self.eq_ends(r)?;
        let mid = self.cong1(false, a, a2, r, &mut |ck, y| {
            let x = ck.ac_tuniq(tb, &tau, u, y)?;
            let xs = ck.esym1(x)?;
            ck.etr_any(xs, d0)
        })?;
        let s2 = self.mf_esym(sol[1])?;
        self.mf_chain(vec![sol[0], mid, s2])
    }

    /// ev ∘ (f, 1) ≡ ev ∘ (g, 1) from e : f ≡ g : (V⃗ ▸ R), ev : (R, I ▸ C)
    fn tw_ev(&mut self, ev: TmId, e: TmId) -> R<TmId> {
        let (mt, _, _) = self.eq_ends(e)?;
        let n = self.io(mt)?.0.len();
        let h = self.rt_head(&format!("tw_ev{}", n), &mut |ck, g| {
            let s = ck.st.star;
            let vs = ck.objs_n(g, n, "V");
            let r = g.v(ck, "R", s);
            let mt = ck.st.multi(vs, r);
            let f = g.v(ck, "f", mt);
            let f2 = g.v(ck, "f2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f, f2));
            g.v(ck, "e", t);
            let ii = g.v(ck, "I", s);
            let c = g.v(ck, "C", s);
            let t = ck.st.multi(vec![r, ii], c);
            let ev = g.v(ck, "ev", t);
            let i = ck.slot(ii)?;
            let l = ck.mcomp_canon(vec![ev, f, i])?;
            let r = ck.mcomp_canon(vec![ev, f2, i])?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(h, &[("ev", ev), ("e", e)])
    }

    /// [s] ≡ f : (V⃗ ▸ C/I) from κ : evr ∘ (f, 1) ≡ s, by the residual (unit)
    fn res_uniq(&mut self, s: TmId, f: TmId, k: TmId) -> R<TmId> {
        let (cc, pc) = self.res_uniq_fam(s)?;
        let t = self.st.tm(Tm::Res(ResK::U(Row::R, cc), vec![s, f, k, pc]));
        self.infer(t)?;
        Ok(t)
    }

    fn res_uniq_fam(&mut self, s: TmId) -> R<(TyId, TmId)> {
        let lift = self.st.tm(Tm::MM(Mm::CutC(Row::R), vec![s]));
        self.infer(lift)?;
        let vs = self.res_generic(Row::R, s, &["f".to_string(), "k".to_string()])?;
        let f = self.st.var(vs[0]);
        let body = self.eqv_of(lift, f)?;
        let cc = self.st.close_ty(body, &vs);
        Ok((cc, self.refl_any(lift)?))
    }

    /// (evr ∘ (U, 1))⁻¹ ; cell([s]) ≡ κ for U := res_uniq(s, f, κ)
    fn res_law(&mut self, s: TmId, f: TmId, k: TmId) -> R<TmId> {
        let ts = self.infer(s)?;
        let (ins, z) = self.io(ts)?;
        let ev = self.st.tm(Tm::MM(Mm::EvR, vec![ins[ins.len() - 1], z]));
        let (cc, pc) = self.res_uniq_fam(s)?;
        let lift = self.st.tm(Tm::MM(Mm::CutC(Row::R), vec![s]));
        let cell = self.st.tm(Tm::Res(ResK::Cell(Row::R), vec![s]));
        self.infer(cell)?;
        let vs = self.res_generic(Row::R, s, &["f".to_string(), "k".to_string()])?;
        let (fv, kv) = (self.st.var(vs[0]), self.st.var(vs[1]));
        let u = self.res_uniq(s, fv, kv)?;
        let w = self.tw_ev(ev, u)?;
        let w = self.esym1(w)?;
        let l = self.etr_any(w, cell)?;
        let body = self.eqv_of(l, kv)?;
        let c1 = self.st.close_ty(body, &vs);
        // at [s] itself, by (unit-β)
        let ul = self.res_uniq(s, lift, cell)?;
        let ub = self.st.tm(Tm::Res(ResK::UB(Row::R, cc), vec![s, pc]));
        self.infer(ub)?;
        let n = ins.len() - 1;
        let h = self.rt_head(&format!("res_l{}", n), &mut |ck, g| {
            let s = ck.st.star;
            let vs = ck.objs_n(g, n, "V");
            let r = g.v(ck, "R", s);
            let mt = ck.st.multi(vs.clone(), r);
            let f = g.v(ck, "f", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f, f));
            let x = g.v(ck, "X", t);
            let rf = ck.refl_any(f)?;
            let t = ck.eqv_of(x, rf)?;
            g.v(ck, "u", t);
            let ii = g.v(ck, "I", s);
            let c = g.v(ck, "C", s);
            let t = ck.st.multi(vec![r, ii], c);
            let ev = g.v(ck, "ev", t);
            let i = ck.slot(ii)?;
            let l = ck.mcomp_canon(vec![ev, f, i])?;
            let bt = ck.infer(l)?;
            let b = g.v(ck, "B", bt);
            let t = ck.eqv_of(l, b)?;
            let k = g.v(ck, "k", t);
            let w = ck.tw_ev(ev, x)?;
            let w = ck.esym1(w)?;
            let l = ck.etr_any(w, k)?;
            ck.eqv_of(l, k)
        })?;
        let base = self.rt_inst(h, &[("ev", ev), ("u", ub), ("k", cell)])?;
        let t = self.st.tm(Tm::Res(ResK::U(Row::R, c1), vec![s, f, k, base]));
        self.infer(t)?;
        Ok(t)
    }

    /// evr ∘ (g ∘ u, 1) ≡ B from rc : evr ∘ (g, 1) ≡ A and U : B ≡ A ∘ (u, 1)
    fn tw_k(&mut self, u: TmId, ev: TmId, g0: TmId, rc: TmId, uu: TmId) -> R<TmId> {
        let tu = self.infer(u)?;
        let n = self.io(tu)?.0.len();
        let h = self.rt_head(&format!("tw_k{}", n), &mut |ck, g| {
            let v = ck.tw_ctx(g, n)?;
            let [_, u, _, ii, _, ev, gg, aa, rc] = v;
            let _ = rc;
            let i = ck.slot(ii)?;
            let au = ck.mcomp_canon(vec![aa, u, i])?;
            let bt = ck.infer(au)?;
            let b = g.v(ck, "B", bt);
            let t = ck.eqv_of(b, au)?;
            g.v(ck, "U", t);
            let gu = ck.mcomp_canon(vec![gg, u])?;
            let l = ck.mcomp_canon(vec![ev, gu, i])?;
            ck.eqv_of(l, b)
        })?;
        self.rt_inst(h, &[("u", u), ("ev", ev), ("g", g0), ("rc", rc), ("U", uu)])
    }

    /// B ≡ A ∘ (u, 1) from κ : evr ∘ (g ∘ u, 1) ≡ B
    fn tw_ku(&mut self, u: TmId, ev: TmId, g0: TmId, rc: TmId, k: TmId) -> R<TmId> {
        let tu = self.infer(u)?;
        let n = self.io(tu)?.0.len();
        let h = self.rt_head(&format!("tw_ku{}", n), &mut |ck, g| {
            let [_, u, _, ii, _, ev, gg, aa, _] = ck.tw_ctx(g, n)?;
            let i = ck.slot(ii)?;
            let gu = ck.mcomp_canon(vec![gg, u])?;
            let l = ck.mcomp_canon(vec![ev, gu, i])?;
            let bt = ck.infer(l)?;
            let b = g.v(ck, "B", bt);
            let t = ck.eqv_of(l, b)?;
            g.v(ck, "k", t);
            let au = ck.mcomp_canon(vec![aa, u, i])?;
            ck.eqv_of(b, au)
        })?;
        self.rt_inst(h, &[("u", u), ("ev", ev), ("g", g0), ("rc", rc), ("k", k)])
    }

    /// U ≡ tw_ku(κ) from κ ≡ tw_k(U)
    fn tw_kk(&mut self, u: TmId, ev: TmId, g0: TmId, rc: TmId, uu: TmId, l: TmId) -> R<TmId> {
        let tu = self.infer(u)?;
        let n = self.io(tu)?.0.len();
        let h = self.rt_head(&format!("tw_kk{}", n), &mut |ck, g| {
            let [_, u, _, ii, _, ev, gg, aa, rc] = ck.tw_ctx(g, n)?;
            let i = ck.slot(ii)?;
            let au = ck.mcomp_canon(vec![aa, u, i])?;
            let bt = ck.infer(au)?;
            let b = g.v(ck, "B", bt);
            let t = ck.eqv_of(b, au)?;
            let uu = g.v(ck, "U", t);
            let k0 = ck.tw_k(u, ev, gg, rc, uu)?;
            let t = ck.infer(k0)?;
            let k = g.v(ck, "k", t);
            let t = ck.eqv_of(k, k0)?;
            g.v(ck, "l", t);
            let r = ck.tw_ku(u, ev, gg, rc, k)?;
            ck.eqv_of(uu, r)
        })?;
        self.rt_inst(h, &[("u", u), ("ev", ev), ("g", g0), ("rc", rc), ("U", uu), ("l", l)])
    }

    /// b ≡ a⁻¹ from a ≡ b⁻¹
    pub(crate) fn tw_inv(&mut self, l: TmId, b: TmId) -> R<TmId> {
        let (mt, _, _) = self.eq_ends(b)?;
        let n = self.io(mt)?.0.len();
        let h = self.rt_head(&format!("tw_inv{}", n), &mut |ck, g| {
            let (_, _, mt) = ck.gmaps(g, n);
            let x = g.v(ck, "x", mt);
            let y = g.v(ck, "y", mt);
            let t = ck.eqv_of(x, y)?;
            let b = g.v(ck, "b", t);
            let bs = ck.esym1(b)?;
            let t = ck.infer(bs)?;
            let a = g.v(ck, "a", t);
            let t = ck.eqv_of(a, bs)?;
            g.v(ck, "l", t);
            let r = ck.esym1(a)?;
            ck.eqv_of(b, r)
        })?;
        self.rt_inst(h, &[("b", b), ("l", l)])
    }

    /// V⃗, T, u, R, I, C, ev : (R, I ▸ C), g : T → R, A, rc : ev ∘ (g, 1) ≡ A;
    /// returned from T on
    fn tw_ctx(&mut self, g: &mut crate::grpd::Gen, n: usize) -> R<[TmId; 9]> {
        let s = self.st.star;
        let vs = self.objs_n(g, n, "V");
        let t = g.v(self, "T", s);
        let ut = self.st.multi(vs, t);
        let u = g.v(self, "u", ut);
        let r = g.v(self, "R", s);
        let ii = g.v(self, "I", s);
        let c = g.v(self, "C", s);
        let et = self.st.multi(vec![r, ii], c);
        let ev = g.v(self, "ev", et);
        let gt = self.st.arr(s, t, r);
        let gg = g.v(self, "g", gt);
        let i = self.slot(ii)?;
        let eg = self.mcomp_canon(vec![ev, gg, i])?;
        let at = self.infer(eg)?;
        let aa = g.v(self, "A", at);
        let t0 = self.eqv_of(eg, aa)?;
        let rc = g.v(self, "rc", t0);
        Ok([t, u, r, ii, c, ev, gg, aa, rc])
    }

    /// A ∘ (u, 1) ≡ A′ ∘ (u, 1) from X : A ≡ A′ : (T, K ▸ C), u : (V⃗ ▸ T)
    pub(crate) fn tw_xw(&mut self, u: TmId, x: TmId) -> R<TmId> {
        let tu = self.infer(u)?;
        let n = self.io(tu)?.0.len();
        let h = self.rt_head(&format!("tw_xw{}", n), &mut |ck, g| {
            let s = ck.st.star;
            let vs = ck.objs_n(g, n, "V");
            let t = g.v(ck, "T", s);
            let ut = ck.st.multi(vs, t);
            let u = g.v(ck, "u", ut);
            let kk = g.v(ck, "K", s);
            let c = g.v(ck, "C", s);
            let at = ck.st.multi(vec![t, kk], c);
            let aa = g.v(ck, "A", at);
            let ab = g.v(ck, "A'", at);
            let ty = ck.eqv_of(aa, ab)?;
            g.v(ck, "X", ty);
            let i = ck.slot(kk)?;
            let l = ck.mcomp_canon(vec![aa, u, i])?;
            let r = ck.mcomp_canon(vec![ab, u, i])?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(h, &[("u", u), ("X", x)])
    }

    /// X := rc⁻¹ ; (ev ∘ (t⁻¹ ; t′, 1) ; rc′) : A ≡ A′ for t : τ ≡ g, t′ : τ ≡ g′
    fn tw_x(&mut self, ev: TmId, rc: TmId, rc2: TmId, t: TmId, t2: TmId) -> R<TmId> {
        let ts = self.esym1(t)?;
        let g = self.etr_any(ts, t2)?;
        let w = self.tw_ev(ev, g)?;
        let r = self.esym1(rc)?;
        let x = self.etr_any(w, rc2)?;
        self.etr_any(r, x)
    }

    /// X ∘ (u, 1) ≡ U⁻¹ ; U′ from the laws of T and of the residual:
    /// V ≡ ((t ∘ u)⁻¹ ; β)⁻¹ and U ≡ tw_ku((ev ∘ (V, 1))⁻¹ ; c), and the same for ′
    #[allow(clippy::too_many_arguments)]
    fn tw_xu(&mut self, u: TmId, ev: TmId, g0: [TmId; 2], rc: [TmId; 2], t: [TmId; 2], v: [TmId; 2], uu: [TmId; 2], tl: [TmId; 2], rl: [TmId; 2]) -> R<TmId> {
        let tu = self.infer(u)?;
        let n = self.io(tu)?.0.len();
        let h = self.rt_head(&format!("tw_xu{}", n), &mut |ck, g| {
            let s = ck.st.star;
            let vs = ck.objs_n(g, n, "V");
            let tt = g.v(ck, "T", s);
            let ut = ck.st.multi(vs.clone(), tt);
            let u = g.v(ck, "u", ut);
            let r = g.v(ck, "R", s);
            let ii = g.v(ck, "I", s);
            let c = g.v(ck, "C", s);
            let et = ck.st.multi(vec![r, ii], c);
            let ev = g.v(ck, "ev", et);
            let i = ck.slot(ii)?;
            let gt = ck.st.arr(s, tt, r);
            let t0 = g.v(ck, "t0", gt);
            let mt = ck.st.multi(vs, r);
            let m = g.v(ck, "m", mt);
            let tu = ck.mcomp_canon(vec![t0, u])?;
            let ty = ck.eqv_of(tu, m)?;
            let be = g.v(ck, "be", ty);
            let em = ck.mcomp_canon(vec![ev, m, i])?;
            let bt = ck.infer(em)?;
            let b = g.v(ck, "B", bt);
            let ty = ck.eqv_of(em, b)?;
            let ce = g.v(ck, "c", ty);
            let mut o = vec![];
            for q in ["", "'"] {
                let gg = g.v(ck, &format!("g{}", q), gt);
                let ty = ck.eqv_of(t0, gg)?;
                let t = g.v(ck, &format!("t{}", q), ty);
                let gu = ck.mcomp_canon(vec![gg, u])?;
                let ty = ck.eqv_of(m, gu)?;
                let v = g.v(ck, &format!("v{}", q), ty);
                let w = ck.eqv_whisk_pub(t, &[u])?;
                let w = ck.esym1(w)?;
                let l = ck.etr_any(w, be)?;
                let l = ck.esym1(l)?;
                let ty = ck.eqv_of(v, l)?;
                g.v(ck, &format!("tl{}", q), ty);
                let eg = ck.mcomp_canon(vec![ev, gg, i])?;
                let at = ck.infer(eg)?;
                let aa = g.v(ck, &format!("A{}", q), at);
                let ty = ck.eqv_of(eg, aa)?;
                let rc = g.v(ck, &format!("rc{}", q), ty);
                let au = ck.mcomp_canon(vec![aa, u, i])?;
                let ty = ck.eqv_of(b, au)?;
                let uu = g.v(ck, &format!("U{}", q), ty);
                let w = ck.tw_ev(ev, v)?;
                let w = ck.esym1(w)?;
                let l = ck.etr_any(w, ce)?;
                let k = ck.tw_ku(u, ev, gg, rc, l)?;
                let ty = ck.eqv_of(uu, k)?;
                g.v(ck, &format!("rl{}", q), ty);
                o.push((rc, t, uu));
            }
            let x = ck.tw_x(ev, o[0].0, o[1].0, o[0].1, o[1].1)?;
            let l = ck.tw_xw(u, x)?;
            let us = ck.esym1(o[0].2)?;
            let r = ck.etr_any(us, o[1].2)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(h, &[
            ("u", u), ("ev", ev), ("g", g0[0]), ("g'", g0[1]), ("rc", rc[0]), ("rc'", rc[1]), ("t", t[0]), ("t'", t[1]),
            ("v", v[0]), ("v'", v[1]), ("U", uu[0]), ("U'", uu[1]), ("tl", tl[0]), ("tl'", tl[1]), ("rl", rl[0]), ("rl'", rl[1]),
        ])
    }

    /// ω := κ⁻¹ ; (X[z] ; κ′) : a ≡ a′ for X : A ≡ A′, κ : A[z] ≡ a, κ′ : A′[z] ≡ a′
    fn tw_om(&mut self, t: &[TmId], x: TmId, z: TmId, k: TmId, k2: TmId) -> R<TmId> {
        let xz = self.acs_wz_pub(x, t, z)?;
        let r = self.etr_any(xz, k2)?;
        let ks = self.esym1(k)?;
        self.etr_any(ks, r)
    }

    /// υ ◃ ω ≡ tw(κ)⁻¹ ; (X_u[z] ; tw(κ′)) from Y : X ∘ (u, 1) ≡ X_u
    fn tw_omu(&mut self, u: TmId, x: TmId, z: TmId, k: TmId, k2: TmId, y: TmId) -> R<TmId> {
        let tu = self.infer(u)?;
        let n = self.io(tu)?.0.len();
        let h = self.rt_head(&format!("tw_omu{}", n), &mut |ck, g| {
            let s = ck.st.star;
            let vs = ck.objs_n(g, n, "V");
            let t = g.v(ck, "T", s);
            let ut = ck.st.multi(vs.clone(), t);
            let u = g.v(ck, "u", ut);
            let kk = g.v(ck, "K", s);
            let c = g.v(ck, "C", s);
            let at = ck.st.multi(vec![t, kk], c);
            let aa = g.v(ck, "A", at);
            let ab = g.v(ck, "A'", at);
            let ty = ck.eqv_of(aa, ab)?;
            let x = g.v(ck, "X", ty);
            let pt = ck.st.multi(vec![], kk);
            let z = g.v(ck, "z", pt);
            let mt = ck.st.arr(s, t, c);
            let mut v = vec![];
            for (q, m) in [("", aa), ("'", ab)] {
                let az = ck.plug(m, &[t], &[z])?;
                let a = g.v(ck, &format!("a{}", q), mt);
                let t0 = ck.eqv_of(az, a)?;
                v.push(g.v(ck, &format!("k{}", q), t0));
            }
            let ik = ck.slot(kk)?;
            let xu = ck.tw_xw(u, x)?;
            let ty = ck.infer(xu)?;
            let w = g.v(ck, "Xu", ty);
            let ty = ck.eqv_of(xu, w)?;
            g.v(ck, "Y", ty);
            let om = ck.tw_om(&[t], x, z, v[0], v[1])?;
            let l = ck.eqv_whisk_pub(om, &[u])?;
            let k0 = ck.tw_z(u, z, v[0], aa)?;
            let k1 = ck.tw_z(u, z, v[1], ab)?;
            let r = ck.tw_om(&vs, w, z, k0, k1)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(h, &[("u", u), ("X", x), ("z", z), ("k", k), ("k'", k2), ("Y", y)])
    }

    /// k⁻¹ ; ((U⁻¹ ; U′)[z] ; k′) ≡ υ ◃ refl_a, from the laws
    /// U[z]⁻¹ ; b ≡ k and U′[z]⁻¹ ; b ≡ k′ of (arrow), with b : B[z] ≡ a ∘ u
    #[allow(clippy::too_many_arguments)]
    fn tw_tr(&mut self, u: TmId, a: TmId, z: TmId, uu: [TmId; 2], b: TmId, l: [TmId; 2]) -> R<TmId> {
        let tu = self.infer(u)?;
        let n = self.io(tu)?.0.len();
        let h = self.rt_head(&format!("tw_tr{}", n), &mut |ck, g| {
            let s = ck.st.star;
            let vs = ck.objs_n(g, n, "V");
            let kk = g.v(ck, "K", s);
            let c = g.v(ck, "C", s);
            let mk = ck.st.multi([vs.clone(), vec![kk]].concat(), c);
            let mt = ck.st.multi(vs.clone(), c);
            let bb = g.v(ck, "B", mk);
            let pt = ck.st.multi(vec![], kk);
            let z = g.v(ck, "z", pt);
            let bz = ck.plug(bb, &vs, &[z])?;
            let a = g.v(ck, "a", mt);
            let ty = ck.eqv_of(bz, a)?;
            let b = g.v(ck, "b", ty);
            let mut o = vec![];
            for q in ["", "'"] {
                let aa = g.v(ck, &format!("A{}", q), mk);
                let ty = ck.eqv_of(bb, aa)?;
                let uu = g.v(ck, &format!("U{}", q), ty);
                let az = ck.plug(aa, &vs, &[z])?;
                let ty = ck.eqv_of(az, a)?;
                let k = g.v(ck, &format!("k{}", q), ty);
                let w = ck.acs_wz_pub(uu, &vs, z)?;
                let w = ck.esym1(w)?;
                let l = ck.etr_any(w, b)?;
                let ty = ck.eqv_of(l, k)?;
                g.v(ck, &format!("l{}", q), ty);
                o.push((uu, k));
            }
            let us = ck.esym1(o[0].0)?;
            let x = ck.etr_any(us, o[1].0)?;
            let l = ck.tw_om(&vs, x, z, o[0].1, o[1].1)?;
            let r = ck.refl_any(a)?;
            ck.eqv_of(l, r)
        })?;
        let e1 = self.rt_inst(h, &[("z", z), ("U", uu[0]), ("U'", uu[1]), ("b", b), ("l", l[0]), ("l'", l[1])])?;
        // refl_{a ∘ u} ≡ refl_a ∘ u
        let h = self.rt_head(&format!("tw_rf{}", n), &mut |ck, g| {
            let s = ck.st.star;
            let vs = ck.objs_n(g, n, "V");
            let t = g.v(ck, "T", s);
            let ut = ck.st.multi(vs, t);
            let u = g.v(ck, "u", ut);
            let c = g.v(ck, "C", s);
            let mt = ck.st.arr(s, t, c);
            let a = g.v(ck, "a", mt);
            let au = ck.mcomp_canon(vec![a, u])?;
            let l = ck.refl_any(au)?;
            let r = ck.refl_any(a)?;
            let r = ck.eqv_whisk_pub(r, &[u])?;
            ck.eqv_of(l, r)
        })?;
        let e2 = self.rt_inst(h, &[("u", u), ("a", a)])?;
        self.mf_etr(e1, e2)
    }

    /// φ ≡ ψ from X : A ≡ A′ and mv(A[e]; k₀, k₁) ≡ φ, mv(A′[e]; k₀′, k₁′) ≡ ψ,
    /// with k_ε′ ≡ X[z_ε]⁻¹ ; (k_ε⁻¹⁻¹ ; refl)
    #[allow(clippy::too_many_arguments)]
    fn tw_fin(&mut self, ws: &[TmId], e: TmId, x: TmId, k: [TmId; 3], k2: [TmId; 3], l: [TmId; 2]) -> R<TmId> {
        let n = ws.len();
        let h = self.rt_head(&format!("tw_fin{}", n), &mut |ck, g| {
            let s = ck.st.star;
            let vs = ck.objs_n(g, n, "V");
            let kk = g.v(ck, "K", s);
            let c = g.v(ck, "C", s);
            let mk = ck.st.multi([vs.clone(), vec![kk]].concat(), c);
            let mt = ck.st.multi(vs.clone(), c);
            let aa = g.v(ck, "A", mk);
            let ab = g.v(ck, "A'", mk);
            let ty = ck.eqv_of(aa, ab)?;
            let x = g.v(ck, "X", ty);
            let (z0, z1, e) = ck.points(g, kk, "z");
            let (mut k, mut k2, mut ends) = (vec![], vec![], vec![]);
            for (q, z) in [z0, z1].into_iter().enumerate() {
                let az = ck.plug(aa, &vs, &[z])?;
                let a = g.v(ck, &format!("a{}", q), mt);
                let ty = ck.eqv_of(az, a)?;
                let kq = g.v(ck, &format!("k{}", q), ty);
                let abz = ck.plug(ab, &vs, &[z])?;
                let ty = ck.eqv_of(abz, a)?;
                let kq2 = g.v(ck, &format!("k{}'", q), ty);
                let r = ck.tw_solved(&vs, x, z, kq)?;
                let ty = ck.eqv_of(kq2, r)?;
                g.v(ck, &format!("l{}", q), ty);
                k.push(kq);
                k2.push(kq2);
                ends.push(a);
            }
            let ft = ck.st.arr(mt, ends[0], ends[1]);
            let mut fs = vec![];
            for (q, m, k) in [("", aa, &k), ("'", ab, &k2)] {
                let f = g.v(ck, &format!("f{}", q), ft);
                let ae = ck.plug(m, &vs, &[e])?;
                let mm = ck.mv(ae, k[0], k[1])?;
                let ty = ck.eqv_of(mm, f)?;
                g.v(ck, &format!("ki{}", q), ty);
                fs.push(f);
            }
            ck.eqv_of(fs[0], fs[1])
        })?;
        self.rt_inst(h, &[
            ("ze", e), ("X", x), ("k0", k[0]), ("k1", k[1]), ("ki", k[2]), ("k0'", k2[0]), ("k1'", k2[1]), ("ki'", k2[2]),
            ("l0", l[0]), ("l1", l[1]),
        ])
    }

    /// X[z]⁻¹ ; (k⁻¹⁻¹ ; refl), what `cu_solve` gives for k′ from ω ≡ refl
    fn tw_solved(&mut self, ws: &[TmId], x: TmId, z: TmId, k: TmId) -> R<TmId> {
        let (_, _, a) = self.eq_ends(k)?;
        let rf = self.refl_any(a)?;
        let ks = self.esym1(k)?;
        let kss = self.esym1(ks)?;
        let r = self.etr_any(kss, rf)?;
        let xz = self.acs_wz_pub(x, ws, z)?;
        let xs = self.esym1(xz)?;
        self.etr_any(xs, r)
    }

    /// φ ≡ ψ for φ, ψ : a → b between maps T → C, from r : υ ◃ φ ≡ υ ◃ ψ
    pub(crate) fn tu_cell(&mut self, tb: StructureId, phi: TmId, psi: TmId, r: TmId) -> R<TmId> {
        let ups = self.sig_upsilon(tb)?;
        let (tcar, um) = (ups[0], ups[1]);
        let (mt, a, b) = self.cell_of(phi)?;
        let (_, _, c) = self.arr_parts(mt, "tu_cell")?;
        let bi = self.interval()?;
        let icar = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        let xs: Vec<TmId> = (1..=3).map(|x| self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]))).collect();
        let umt = self.infer(um)?;
        let (vs, _) = self.io(umt)?;
        let i = self.slot(icar)?;
        let (au, bu) = (self.mcomp_canon(vec![a, um])?, self.mcomp_canon(vec![b, um])?);
        let pu = self.whisk_l(um, psi)?;
        let bf = vec![au, bu, pu];
        let bb = self.acs_sg_pub(SgK::ArrL, bf.clone())?;
        let bk = [self.acs_sg_pub(SgK::ArrK0, bf.clone())?, self.acs_sg_pub(SgK::ArrK1, bf)?];
        let res = self.st.tm(Tm::MM(Mm::RRes, vec![c, icar]));
        let mb = self.st.tm(Tm::MM(Mm::CutC(Row::R), vec![bb]));
        self.infer(mb)?;
        let ev = self.st.tm(Tm::MM(Mm::EvR, vec![icar, c]));
        let rp = self.refl_any(pu)?;
        let mut o = vec![];
        for (f, rf) in [(phi, r), (psi, rp)] {
            let fr = vec![a, b, f];
            let aa = self.acs_sg_pub(SgK::ArrL, fr.clone())?;
            let k = [
                self.acs_sg_pub(SgK::ArrK0, fr.clone())?,
                self.acs_sg_pub(SgK::ArrK1, fr.clone())?,
                self.acs_sg_pub(SgK::ArrKi, fr)?,
            ];
            let w0 = self.tw_z(um, xs[0], k[0], aa)?;
            let w1 = self.tw_z(um, xs[1], k[1], aa)?;
            let wi = self.tw_i(um, xs[2], aa, k[0], k[1], k[2])?;
            let wi = self.mf_etr(wi, rf)?;
            let ab = self.mcomp_canon(vec![aa, um, i])?;
            let uu = self.arr_uniq0(au, bu, pu, ab, w0, w1, wi)?;
            let l = [
                self.arr_ak_at(au, bu, pu, ab, w0, w1, wi, 0)?,
                self.arr_ak_at(au, bu, pu, ab, w0, w1, wi, 1)?,
            ];
            let g = self.st.tm(Tm::MM(Mm::CutC(Row::R), vec![aa]));
            self.infer(g)?;
            let rc = self.st.tm(Tm::Res(ResK::Cell(Row::R), vec![aa]));
            self.infer(rc)?;
            let kf = self.tw_k(um, ev, g, rc, uu)?;
            let gu = self.mcomp_canon(vec![g, um])?;
            let v = self.res_uniq(bb, gu, kf)?;
            let rl = self.res_law(bb, gu, kf)?;
            let rl = self.tw_kk(um, ev, g, rc, uu, rl)?;
            let vi = self.esym1(v)?;
            let t = self.ac_tuniq(tb, &[res, mb], g, vi)?;
            let tl = self.ac_tlk(tb, t)?;
            let tl = self.tw_inv(tl, v)?;
            o.push((k, uu, l, g, rc, v, rl, t, tl));
        }
        let (p, q) = (o[0].clone(), o[1].clone());
        let x = self.tw_x(ev, p.4, q.4, p.7, q.7)?;
        let y = self.tw_xu(um, ev, [p.3, q.3], [p.4, q.4], [p.7, q.7], [p.5, q.5], [p.1, q.1], [p.8, q.8], [p.6, q.6])?;
        let _ = vs;
        let mut l = vec![];
        for (e, end) in [a, b].into_iter().enumerate() {
            let om = self.tw_om(&[tcar], x, xs[e], p.0[e], q.0[e])?;
            let s1 = self.tw_omu(um, x, xs[e], p.0[e], q.0[e], y)?;
            let s2 = self.tw_tr(um, end, xs[e], [p.1, q.1], bk[e], [p.2[e], q.2[e]])?;
            let s = self.mf_etr(s1, s2)?;
            let rf = self.refl_any(end)?;
            let w = self.tu_eq(tb, om, rf, s)?; // ω ≡ refl
            let w = self.cu_solve(w)?;
            l.push(self.cu_solve(w)?);
        }
        self.tw_fin(&[tcar], xs[2], x, p.0, q.0, [l[0], l[1]])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cells(n: usize) -> R<()> {
        let mut ck = Checker::new();
        let star = ck.st.star;
        let var = |ck: &mut Checker, n: &str, t: TyId| {
            let v = ck.st.fresh_var(n, t);
            ck.st.var(v)
        };
        let vs: Vec<TmId> = (0..n).map(|i| var(&mut ck, &format!("V{}", i), star)).collect();
        let c = var(&mut ck, "C", star);
        let (tb, t, um) = ck.ac_tsig(&vs)?;
        let mt = ck.st.arr(star, t, c);
        let (a, b) = (var(&mut ck, "a", mt), var(&mut ck, "b", mt));
        let ct = ck.st.arr(mt, a, b);
        let (f, f2) = (var(&mut ck, "f", ct), var(&mut ck, "f2", ct));
        let (l, l2) = (ck.whisk_l(um, f)?, ck.whisk_l(um, f2)?);
        let rt = ck.eqv_of(l, l2)?;
        let r = var(&mut ck, "r", rt);
        let e = ck.tu_cell(tb, f, f2, r)?;
        let want = ck.eqv_of(f, f2)?;
        assert_eq!(ck.infer(e)?, want);
        Ok(())
    }

    #[test]
    fn cells_out_of_t() {
        for n in 1..4 {
            cells(n).unwrap_or_else(|e| panic!("{} inputs: {}", n, e));
        }
    }
}
