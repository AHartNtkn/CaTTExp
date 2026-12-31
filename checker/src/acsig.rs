//! The arrow components of Λ on cells into a cone with arrows.
//!
//! For an arrow f : x → y of the diagram with θ := θ_f, cells m_x : c_x →
//! c′_x, m_y : c_y → c′_y between maps W → A_v and the arrow
//! component m_f : c_f ; (m_x ▹ θ) → m_y ; c′_f:
//!
//! ```text
//! P := [c_y, θ c_x, c_f], Q := [c′_y, θ c′_x, c′_f]          (arrow, j = 0)
//! p′ := mv(m_y; κ₀(P)⁻¹, κ₀(Q)⁻¹), q′ := mv(m_x ▹ θ; κ₁(P)⁻¹, κ₁(Q)⁻¹)
//! r′ := mv2(Ks, Kt; m_f)                                     m_f moved
//! R := [P, Q; p′, q′, r′] : P →[n] Q                          (arrow, j = 1)
//! M := [P, Q, R] : (W⃗, I, I ▸ A_y)                            (arrow, j = 0)
//! σ_f := M[–, i]       a cell in the last gap, M[–, x₀] → M[–, x₁]
//! ```
//!
//! with M[–, x₀] ≡ [c_y, c′_y, m_y] and M[–, x₁] ≡ [θ c_x, θ c′_x, m_x ▹ θ]
//! by (arrow)'s (unit) at j = 0; their κᵢ come from κᵢ(M), κ₀(R), κ₁(R)
//! through one head (acs_ki) and two small ones (mv congruence, mv
//! cancellation). Same derivation shape as
//! `grpd2.rs`.

use crate::check::Checker;
use crate::syntax::*;

type R<T> = Result<T, String>;

pub(crate) struct AcSigma {
    pub sigma: TmId,
    /// [c_y, c′_y, m_y] ≡ M[–, x₀]
    pub ky: TmId,
    /// [θ c_x, θ c′_x, m_x ▹ θ] ≡ M[–, x₁]
    pub kx: TmId,
    /// σ_f moved: [c_y, c′_y, m_y] → θ ∘ [c_x, c′_x, m_x]
    pub cell: TmId,
    /// for the evaluation at x_ε: [M, κ₀(M), P, κ₀(P), κ₁(P), κᵢ(P), U₁, U_θ,
    /// κ₁(M), Q, κ₀(Q), κ₁(Q), κᵢ(Q)]
    /// with U₁ := ends[1], U_θ : [θ c_x, θ c′_x, m_x ▹ θ] ≡ θ ∘ p_x
    pub ev: Vec<TmId>,
    /// the arguments (p, q, r, c, k₀, k₁, kᵢ) of arr_uniq0 for ky, U₁, U_θ
    pub aks: Vec<Vec<TmId>>,
    /// [R, κ₀(R), κ₁(R), κᵢ(R), p′, q′, κᵢ(M), r′]
    pub rparts: Vec<TmId>,
    /// at the ends y and x, when the entry's end is a leg followed by a map θ:
    /// U_θ : [θ c, θ c′, m ▹ θ] ≡ θ ∘ [c, c′, m] and the arguments of
    /// arr_uniq0 for it
    pub uth: [Option<(TmId, Vec<TmId>)>; 2],
}

impl Checker {
    pub(crate) fn acs_sg_pub(&mut self, k: SgK, a: Vec<TmId>) -> R<TmId> {
        self.acs_sg(k, a)
    }

    pub(crate) fn acs_mvcong_pub(&mut self, k: TmId, ka: TmId, kb: TmId) -> R<TmId> {
        self.acs_mvcong(k, ka, kb)
    }

    pub(crate) fn acs_sg(&mut self, k: SgK, a: Vec<TmId>) -> R<TmId> {
        let bi = self.interval()?;
        let t = self.st.tm(Tm::Sg(k, bi, a));
        self.infer(t)?;
        Ok(t)
    }

    /// (M ∘ (1⃗, 1_J, z)) ∘ (1⃗, a) ≡ (M ∘ (1⃗, a, 1_K)) ∘ (1⃗, z), over
    /// (W⃗, J, K, C, M, a, z) with a, z points (or cells between points: a
    /// is given as a term of J's points)
    pub(crate) fn acs_xc(&mut self, ws: &[TmId], m: TmId, a: TmId, z: TmId) -> R<TmId> {
        let n = ws.len();
        let h = self.mf_head(&format!("acs_xc{}", n), &mut |ck, g| {
            let s = ck.st.star;
            let ws = ck.objs_n(g, n, "W");
            let j = g.v(ck, "J", s);
            let k = g.v(ck, "K", s);
            let c = g.v(ck, "C", s);
            let mtt = ck.st.multi([ws.clone(), vec![j, k]].concat(), c);
            let m = g.v(ck, "M", mtt);
            let pj = ck.st.multi(vec![], j);
            let a = g.v(ck, "a", pj);
            let pk = ck.st.multi(vec![], k);
            let z = g.v(ck, "z", pk);
            let ij = ck.slot(j)?;
            let ik = ck.slot(k)?;
            let mz = ck.plug(m, &ws, &[ij, z])?;
            let l = ck.plug(mz, &ws, &[a])?;
            let ma = ck.plug(m, &ws, &[a, ik])?;
            let r = ck.plug(ma, &ws, &[z])?;
            ck.eqv_of(l, r)
        })?;
        let tm = self.infer(m)?;
        let (ins, c) = self.io(tm)?;
        let mut args = ws.to_vec();
        args.extend([ins[n], ins[n + 1], c, m, a, z]);
        self.coh_at(h, args)
    }

    /// k ▹ (1⃗, z) for k : u ≡ v between (W⃗, K ▸ C), z a point of K
    pub(crate) fn acs_wz_pub(&mut self, k: TmId, ws: &[TmId], z: TmId) -> R<TmId> {
        self.acs_wz(k, ws, z)
    }

    pub(crate) fn acs_wz(&mut self, k: TmId, ws: &[TmId], z: TmId) -> R<TmId> {
        let n = ws.len();
        let h = self.mf_head(&format!("acs_wz{}", n), &mut |ck, g| {
            let s = ck.st.star;
            let ws = ck.objs_n(g, n, "W");
            let kk = g.v(ck, "K", s);
            let c = g.v(ck, "C", s);
            let mtk = ck.st.multi([ws.clone(), vec![kk]].concat(), c);
            let u = g.v(ck, "u", mtk);
            let v = g.v(ck, "v", mtk);
            let t = ck.st.ty(Ty::Eqv(mtk, u, v));
            g.v(ck, "k", t);
            let pk = ck.st.multi(vec![], kk);
            let z = g.v(ck, "z", pk);
            let uz = ck.plug(u, &ws, &[z])?;
            let vz = ck.plug(v, &ws, &[z])?;
            ck.eqv_of(uz, vz)
        })?;
        let (mtk, u, v) = self.eq_ends(k)?;
        let (ins, c) = self.io(mtk)?;
        let mut args = ws.to_vec();
        args.extend([ins[n], c, u, v, k, z]);
        self.coh_at(h, args)
    }

    /// the κ₀ (e = a₀) or κ₁ (e = a₁) of c := M[–, z]:
    /// c[e] ≡ M[e, –][z] ≡ P[z] ≡ f₀
    pub(crate) fn acs_kend(&mut self, ws: &[TmId], m: TmId, e: TmId, z: TmId, km: TmId, kp: TmId) -> R<TmId> {
        let x = self.acs_xc(ws, m, e, z)?;
        let w = self.acs_wz(km, ws, z)?;
        let r = self.etr_any(w, kp)?;
        self.etr_any(x, r)
    }

    /// acs_ki : mv(c[ae]; K₀, K₁) ≡ mv(R[z]; k₀P, k₀Q) for c := M[–, z],
    /// K_ε := acs_kend, over (W⃗, J, K, C, M, a₀, a₁, ae, z, P, Q, kM₀, kM₁,
    /// R, kMᵢ, f₀, k₀P, g₀, k₀Q); ≡ variables contract n₀ … into M's ends
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn acs_ki(&mut self, ws: &[TmId], m: TmId, ae: TmId, z: TmId, p: TmId, q: TmId, km0: TmId, km1: TmId, r: TmId, kmi: TmId, kp: TmId, kq: TmId) -> R<TmId> {
        let n = ws.len();
        let h = self.mf_head(&format!("acs_ki{}", n), &mut |ck, g| {
            let s = ck.st.star;
            let ws = ck.objs_n(g, n, "W");
            let j = g.v(ck, "J", s);
            let k = g.v(ck, "K", s);
            let c = g.v(ck, "C", s);
            let mtt = ck.st.multi([ws.clone(), vec![j, k]].concat(), c);
            let m = g.v(ck, "M", mtt);
            let (a0, a1, ae) = ck.points(g, j, "a");
            let pk = ck.st.multi(vec![], k);
            let z = g.v(ck, "z", pk);
            let mtk = ck.st.multi([ws.clone(), vec![k]].concat(), c);
            let mt = ck.st.multi(ws.clone(), c);
            let ik = ck.slot(k)?;
            let ij = ck.slot(j)?;
            let p = g.v(ck, "P", mtk);
            let q = g.v(ck, "Q", mtk);
            let m0 = ck.plug(m, &ws, &[a0, ik])?;
            let m1 = ck.plug(m, &ws, &[a1, ik])?;
            let mi = ck.plug(m, &ws, &[ae, ik])?;
            let t = ck.st.ty(Ty::Eqv(mtk, m0, p));
            let km0 = g.v(ck, "kM0", t);
            let t = ck.st.ty(Ty::Eqv(mtk, m1, q));
            let km1 = g.v(ck, "kM1", t);
            let rt = ck.st.ty(Ty::Gap(n as u32, mtk, p, q));
            let r = g.v(ck, "R", rt);
            let mmi = ck.mv(mi, km0, km1)?;
            let t = ck.eqv_of(mmi, r)?;
            g.v(ck, "kMi", t);
            let pz = ck.plug(p, &ws, &[z])?;
            let f0 = g.v(ck, "f0", mt);
            let t = ck.st.ty(Ty::Eqv(mt, pz, f0));
            let kp = g.v(ck, "k0P", t);
            let qz = ck.plug(q, &ws, &[z])?;
            let g0 = g.v(ck, "g0", mt);
            let t = ck.st.ty(Ty::Eqv(mt, qz, g0));
            let kq = g.v(ck, "k0Q", t);
            let cz = ck.plug(m, &ws, &[ij, z])?;
            let ci = ck.plug(cz, &ws, &[ae])?;
            let k0 = ck.acs_kend(&ws, m, a0, z, km0, kp)?;
            let k1 = ck.acs_kend(&ws, m, a1, z, km1, kq)?;
            let l = ck.mv(ci, k0, k1)?;
            let rz = ck.plug(r, &ws, &[z])?;
            let rr = ck.mv(rz, kp, kq)?;
            ck.eqv_of(l, rr)
        })?;
        let tm = self.infer(m)?;
        let (ins, c) = self.io(tm)?;
        let (_, _, f0) = self.eq_ends(kp)?;
        let (_, _, g0) = self.eq_ends(kq)?;
        let (_, a0, a1) = self.cell_of(ae)?;
        let mut args = ws.to_vec();
        args.extend([ins[n], ins[n + 1], c, m, a0, a1, ae, z, p, q, km0, km1, r, kmi, f0, kp, g0, kq]);
        self.coh_at(h, args)
    }

    /// mv(x; ka, kb) ≡ mv(x′; ka, kb) from k : x ≡ x′, x in the last gap
    fn acs_mvcong(&mut self, k: TmId, ka: TmId, kb: TmId) -> R<TmId> {
        let (ct, x, x2) = self.eq_ends(k)?;
        let (mt, a, b) = self.cell_parts(ct, "mv congruence")?;
        let (ws, c) = self.io(mt)?;
        let n = ws.len();
        let h = self.mf_head(&format!("acs_mvcong{}", n), &mut |ck, g| {
            let (_, _, mt) = ck.gmaps(g, n);
            let a = g.v(ck, "a", mt);
            let b = g.v(ck, "b", mt);
            let ct = ck.st.arr(mt, a, b);
            let x = g.v(ck, "x", ct);
            let x2 = g.v(ck, "x2", ct);
            let t = ck.st.ty(Ty::Eqv(ct, x, x2));
            g.v(ck, "k", t);
            let a2 = g.v(ck, "a2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, a, a2));
            let ka = g.v(ck, "ka", t);
            let b2 = g.v(ck, "b2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, b, b2));
            let kb = g.v(ck, "kb", t);
            let l = ck.mv(x, ka, kb)?;
            let r = ck.mv(x2, ka, kb)?;
            ck.eqv_of(l, r)
        })?;
        let (_, _, a2) = self.eq_ends(ka)?;
        let (_, _, b2) = self.eq_ends(kb)?;
        let mut args = ws;
        args.extend([c, a, b, x, x2, k, a2, ka, b2, kb]);
        self.coh_at(h, args)
    }

    /// mv(mv(m; ka⁻¹, kb⁻¹); ka, kb) ≡ m for m : a′ → b′, ka : a ≡ a′, kb : b ≡ b′
    pub(crate) fn acs_mvcancel(&mut self, m: TmId, ka: TmId, kb: TmId) -> R<TmId> {
        let (mt, a, a2) = self.eq_ends(ka)?;
        let (_, b, b2) = self.eq_ends(kb)?;
        let (ws, c) = self.io(mt)?;
        let n = ws.len();
        let h = self.mf_head(&format!("acs_mvcancel{}", n), &mut |ck, g| {
            let (_, _, mt) = ck.gmaps(g, n);
            let a = g.v(ck, "a", mt);
            let a2 = g.v(ck, "a2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, a, a2));
            let ka = g.v(ck, "ka", t);
            let b = g.v(ck, "b", mt);
            let b2 = g.v(ck, "b2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, b, b2));
            let kb = g.v(ck, "kb", t);
            let ct = ck.st.arr(mt, a2, b2);
            let m = g.v(ck, "m", ct);
            let ea = ck.esym1(ka)?;
            let eb = ck.esym1(kb)?;
            let m1 = ck.mv(m, ea, eb)?;
            let l = ck.mv(m1, ka, kb)?;
            ck.eqv_of(l, m)
        })?;
        let mut args = ws;
        args.extend([c, a, a2, ka, b, b2, kb, m]);
        self.coh_at(h, args)
    }

    /// (arrow)'s (unit) at j = 0 at C := [d d₀ d₁ dᵢ ⇒ [p, q, r] ≡ d]:
    /// [p, q, r] ≡ c from c's κ₀, κ₁, κᵢ
    pub(crate) fn arr_uniq0(&mut self, p: TmId, q: TmId, r: TmId, c: TmId, k0: TmId, k1: TmId, ki: TmId) -> R<TmId> {
        let bi = self.interval()?;
        let (ins, out, g, tp, tr) = self.arrow_parts(p, q, r)?;
        let u = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        let mut ins2 = ins[..g as usize].to_vec();
        ins2.push(u);
        ins2.extend_from_slice(&ins[g as usize..]);
        let cty = self.st.multi(ins2, out);
        let lift = self.acs_sg(SgK::ArrL, vec![p, q, r])?;
        let dv = self.st.fresh_var("d", cty);
        let d = self.st.var(dv);
        let c0 = self.arrow_end(bi, d, g, 1)?;
        let c1 = self.arrow_end(bi, d, g, 2)?;
        let t0 = self.st.ty(Ty::Eqv(tp, c0, p));
        let t1 = self.st.ty(Ty::Eqv(tp, c1, q));
        let d0v = self.st.fresh_var("d0", t0);
        let d1v = self.st.fresh_var("d1", t1);
        let (d0, d1) = (self.st.var(d0v), self.st.var(d1v));
        let (_, _, ti) = self.arrow_cells_ty(bi, d, g, p, q, r, tp, tr, d0, d1)?;
        let div = self.st.fresh_var("di", ti);
        let body = self.st.ty(Ty::Eqv(cty, lift, d));
        let cc = self.st.close_ty(body, &[dv, d0v, d1v, div]);
        let pc = self.refl_any(lift)?;
        self.acs_sg(SgK::ArrU(cc), vec![p, q, r, c, k0, k1, ki, pc])
    }

    /// (θ ∘ p)(1⃗, z) ≡ θ ∘ f from k : p(1⃗, z) ≡ f, p : (W⃗, K ▸ A), θ : A → B
    pub(crate) fn acs_thz(&mut self, th: TmId, p: TmId, z: TmId, k: TmId) -> R<TmId> {
        let tp = self.infer(p)?;
        let (ins, a) = self.io(tp)?;
        let n = ins.len() - 1;
        let ws = ins[..n].to_vec();
        let h = self.mf_head(&format!("acs_thz{}", n), &mut |ck, g| {
            let s = ck.st.star;
            let ws = ck.objs_n(g, n, "W");
            let kk = g.v(ck, "K", s);
            let a = g.v(ck, "A", s);
            let b = g.v(ck, "B", s);
            let tt = ck.st.arr(s, a, b);
            let th = g.v(ck, "th", tt);
            let mtk = ck.st.multi([ws.clone(), vec![kk]].concat(), a);
            let p = g.v(ck, "p", mtk);
            let pk = ck.st.multi(vec![], kk);
            let z = g.v(ck, "z", pk);
            let mt = ck.st.multi(ws.clone(), a);
            let f = g.v(ck, "f", mt);
            let pz = ck.plug(p, &ws, &[z])?;
            let t = ck.st.ty(Ty::Eqv(mt, pz, f));
            g.v(ck, "k", t);
            let tp = ck.mcomp_canon(vec![th, p])?;
            let l = ck.plug(tp, &ws, &[z])?;
            let r = ck.mcomp_canon(vec![th, f])?;
            ck.eqv_of(l, r)
        })?;
        let tth = self.infer(th)?;
        let (_, _, b) = self.arr_parts(tth, "θ")?;
        let (_, _, f) = self.eq_ends(k)?;
        let mut args = ws;
        args.extend([ins[n], a, b, th, p, z, f, k]);
        self.coh_at(h, args)
    }

    /// mv((θ ∘ p)(1⃗, ze); thz(k₀), thz(k₁)) ≡ θ ∘ m from kᵢ : mv(p(1⃗, ze); k₀, k₁) ≡ m
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn acs_thi_pub(&mut self, th: TmId, p: TmId, ze: TmId, k0: TmId, k1: TmId, ki: TmId) -> R<TmId> {
        let tp = self.infer(p)?;
        let (ins, a) = self.io(tp)?;
        let n = ins.len() - 1;
        let ws = ins[..n].to_vec();
        let h = self.mf_head(&format!("acs_thi{}", n), &mut |ck, g| {
            let s = ck.st.star;
            let ws = ck.objs_n(g, n, "W");
            let kk = g.v(ck, "K", s);
            let a = g.v(ck, "A", s);
            let b = g.v(ck, "B", s);
            let tt = ck.st.arr(s, a, b);
            let th = g.v(ck, "th", tt);
            let mtk = ck.st.multi([ws.clone(), vec![kk]].concat(), a);
            let p = g.v(ck, "p", mtk);
            let (z0, z1, ze) = ck.points(g, kk, "z");
            let mt = ck.st.multi(ws.clone(), a);
            let f0 = g.v(ck, "f0", mt);
            let pz = ck.plug(p, &ws, &[z0])?;
            let t = ck.st.ty(Ty::Eqv(mt, pz, f0));
            let k0 = g.v(ck, "k0", t);
            let f1 = g.v(ck, "f1", mt);
            let pz = ck.plug(p, &ws, &[z1])?;
            let t = ck.st.ty(Ty::Eqv(mt, pz, f1));
            let k1 = g.v(ck, "k1", t);
            let mty = ck.st.arr(mt, f0, f1);
            let m = g.v(ck, "m", mty);
            let pe = ck.plug(p, &ws, &[ze])?;
            let mpe = ck.mv(pe, k0, k1)?;
            let t = ck.eqv_of(mpe, m)?;
            g.v(ck, "ki", t);
            let tp = ck.mcomp_canon(vec![th, p])?;
            let tpe = ck.plug(tp, &ws, &[ze])?;
            let t0 = ck.acs_thz(th, p, z0, k0)?;
            let t1 = ck.acs_thz(th, p, z1, k1)?;
            let l = ck.mv(tpe, t0, t1)?;
            let r = ck.whisk_r(m, th)?;
            ck.eqv_of(l, r)
        })?;
        let tth = self.infer(th)?;
        let (_, _, b) = self.arr_parts(tth, "θ")?;
        let (_, z0, z1) = self.cell_of(ze)?;
        let (_, _, f0) = self.eq_ends(k0)?;
        let (_, _, f1) = self.eq_ends(k1)?;
        let (_, _, m) = self.eq_ends(ki)?;
        let mut args = ws;
        args.extend([ins[n], a, b, th, p, z0, z1, ze, f0, k0, f1, k1, m, ki]);
        self.coh_at(h, args)
    }


    /// Ak at the end ε: etr((U ▹ x_ε)⁻¹, κ_ε[p, q, r]) ≡ k_ε
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn arr_ak_at(&mut self, p: TmId, q: TmId, r: TmId, c: TmId, k0: TmId, k1: TmId, ki: TmId, eps: usize) -> R<TmId> {
        let bi = self.interval()?;
        let x0 = self.st.tm(Tm::Sg(SgK::Up(1 + eps as u32), bi, vec![]));
        let (ins, out, g, tp, tr) = self.arrow_parts(p, q, r)?;
        if g as usize != ins.len() {
            return Err("internal: Ak at the last slot only".into());
        }
        let u = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        let mut ins2 = ins.clone();
        ins2.push(u);
        let cty = self.st.multi(ins2, out);
        let f = vec![p, q, r];
        let lift = self.acs_sg(SgK::ArrL, f.clone())?;
        let kl0 = self.acs_sg(SgK::ArrK0, f.clone())?;
        let kl1 = self.acs_sg(SgK::ArrK1, f.clone())?;
        let kli = self.acs_sg(SgK::ArrKi, f.clone())?;
        // the family's variables (d, d₀, d₁, dᵢ)
        let mk = |ck: &mut Checker| -> R<(Vec<VarId>, Vec<TmId>)> {
            let dv = ck.st.fresh_var("d", cty);
            let d = ck.st.var(dv);
            let c0 = ck.arrow_end(bi, d, g, 1)?;
            let c1 = ck.arrow_end(bi, d, g, 2)?;
            let t0 = ck.st.ty(Ty::Eqv(tp, c0, p));
            let t1 = ck.st.ty(Ty::Eqv(tp, c1, q));
            let d0v = ck.st.fresh_var("d0", t0);
            let d1v = ck.st.fresh_var("d1", t1);
            let (d0, d1) = (ck.st.var(d0v), ck.st.var(d1v));
            let (_, _, ti) = ck.arrow_cells_ty(bi, d, g, p, q, r, tp, tr, d0, d1)?;
            let div = ck.st.fresh_var("di", ti);
            let di = ck.st.var(div);
            Ok((vec![dv, d0v, d1v, div], vec![d, d0, d1, di]))
        };
        // C₀ := lift ≡ d, as in arr_uniq0
        let (v0, t0v) = mk(self)?;
        let body0 = self.st.ty(Ty::Eqv(cty, lift, t0v[0]));
        let cc = self.st.close_ty(body0, &v0);
        let pc = self.refl_any(lift)?;
        // C′ := etr((U(d…) ▹ x_ε)⁻¹, κ_ε(lift)) ≡ d_ε
        let kle = if eps == 0 { kl0 } else { kl1 };
        let (v1, t1v) = mk(self)?;
        let ud = self.acs_sg(SgK::ArrU(cc), [f.clone(), t1v.clone(), vec![pc]].concat())?;
        let w = self.acs_wz(ud, &ins, x0)?;
        let ws = self.esym1(w)?;
        let lhs = self.etr_any(ws, kle)?;
        let lt = self.infer(lhs)?;
        let body1 = self.st.ty(Ty::Eqv(lt, lhs, t1v[1 + eps]));
        let c1 = self.st.close_ty(body1, &v1);
        // at the lift: U(lift…) ≡ refl by (unit-β)
        let ul = self.acs_sg(SgK::ArrU(cc), [f.clone(), vec![lift, kl0, kl1, kli, pc]].concat())?;
        let ub = self.acs_sg(SgK::ArrUB(cc), [f.clone(), vec![pc]].concat())?;
        let base = self.acs_l1z(&ins, x0, kle, ul, ub)?;
        self.acs_sg(SgK::ArrU(c1), [f, vec![c, k0, k1, ki, base]].concat())
    }

    /// L1z : etr((X ▹ z)⁻¹, k) ≡ k from u : X ≡ refl(s), k : s(1⃗, z) ≡ f
    fn acs_l1z(&mut self, ws: &[TmId], z: TmId, k: TmId, x: TmId, u: TmId) -> R<TmId> {
        let n = ws.len();
        let h = self.mf_head(&format!("acs_l1z{}", n), &mut |ck, g| {
            let st = ck.st.star;
            let ws = ck.objs_n(g, n, "W");
            let kk = g.v(ck, "K", st);
            let c = g.v(ck, "C", st);
            let mtk = ck.st.multi([ws.clone(), vec![kk]].concat(), c);
            let s = g.v(ck, "s", mtk);
            let pk = ck.st.multi(vec![], kk);
            let z = g.v(ck, "z", pk);
            let mt = ck.st.multi(ws.clone(), c);
            let f = g.v(ck, "f", mt);
            let sz = ck.plug(s, &ws, &[z])?;
            let kt = ck.st.ty(Ty::Eqv(mt, sz, f));
            let k = g.v(ck, "k", kt);
            let xt = ck.st.ty(Ty::Eqv(mtk, s, s));
            let x = g.v(ck, "X", xt);
            let rs = ck.refl_any(s)?;
            let ut = ck.st.ty(Ty::Eqv(xt, x, rs));
            g.v(ck, "u", ut);
            let w = ck.acs_wz(x, &ws, z)?;
            let wsy = ck.esym1(w)?;
            let l = ck.etr_any(wsy, k)?;
            Ok(ck.st.ty(Ty::Eqv(kt, l, k)))
        })?;
        let (mtk, s, _) = self.eq_ends(x)?;
        let (ins, c) = self.io(mtk)?;
        let (_, _, f) = self.eq_ends(k)?;
        let mut args = ws.to_vec();
        args.extend([ins[n], c, s, z, f, k, x, u]);
        self.coh_at(h, args)
    }

    /// σ_f and its ends' identifications (module comment)
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn ac_sigma(&mut self, th: TmId, mx: TmId, my: TmId, cf: TmId, cf2: TmId, mf: TmId) -> R<AcSigma> {
        self.ac_sigma_at([None, Some(th)], mx, my, cf, cf2, mf)
    }

    /// as `ac_sigma`, for an arrow entry with any ends: `ths` are the maps
    /// that follow the legs y and x
    pub(crate) fn ac_sigma_at(&mut self, ths: [Option<TmId>; 2], mx: TmId, my: TmId, cf: TmId, cf2: TmId, mf: TmId) -> R<AcSigma> {
        let bi = self.interval()?;
        let iu = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        let ups: Vec<TmId> = (1..=3).map(|x| self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]))).collect();
        let (x0, x1, i) = (ups[0], ups[1], ups[2]);
        let (mt, cy, tcx) = self.cell_of(cf)?;
        let (_, cy2, tcx2) = self.cell_of(cf2)?;
        let (ws, c) = self.io(mt)?;
        let n = ws.len();
        let legs = [my, mx];
        let mxt = match ths[1] { Some(th) => self.whisk_r(mx, th)?, None => mx };
        let my = match ths[0] { Some(th) => self.whisk_r(my, th)?, None => my };
        let src = self.comp(cf, mxt)?;
        let tgt = self.comp(my, cf2)?;
        let (_, s0, t0) = self.cell_of(mf)?;
        if s0 != src || t0 != tgt {
            return Err(format!("Λ on cells, arrow component: {} is not of type c_f ; (m_x ▹ θ) → m_y ; c′_f", self.pp(mf)));
        }
        let fp = vec![cy, tcx, cf];
        let fq = vec![cy2, tcx2, cf2];
        let pf = self.acs_sg(SgK::ArrL, fp.clone())?;
        let k0p = self.acs_sg(SgK::ArrK0, fp.clone())?;
        let k1p = self.acs_sg(SgK::ArrK1, fp.clone())?;
        let kip = self.acs_sg(SgK::ArrKi, fp)?;
        let pg = self.acs_sg(SgK::ArrL, fq.clone())?;
        let k0q = self.acs_sg(SgK::ArrK0, fq.clone())?;
        let k1q = self.acs_sg(SgK::ArrK1, fq.clone())?;
        let kiq = self.acs_sg(SgK::ArrKi, fq)?;
        let e0p = self.esym1(k0p)?;
        let e0q = self.esym1(k0q)?;
        let e1p = self.esym1(k1p)?;
        let e1q = self.esym1(k1q)?;
        let pp = self.mv(my, e0p, e0q)?;
        let qq = self.mv(mxt, e1p, e1q)?;
        let px0 = self.plug(pf, &ws, &[x0])?;
        let px1 = self.plug(pf, &ws, &[x1])?;
        let pxi = self.plug(pf, &ws, &[i])?;
        let qx0 = self.plug(pg, &ws, &[x0])?;
        let qx1 = self.plug(pg, &ws, &[x1])?;
        let qxi = self.plug(pg, &ws, &[i])?;
        let hks = self.h_ks(n)?;
        let mut ka = ws.clone();
        ka.extend([c, px0, px1, pxi, cy, k0p, tcx, k1p, cf, kip, qx1, tcx2, k1q, mxt]);
        let ks = self.coh_at(hks, ka)?;
        let hkt = self.h_kt(n)?;
        let mut kb = ws.clone();
        kb.extend([c, px0, cy, k0p, qx0, cy2, k0q, my, qx1, qxi, tcx2, k1q, cf2, kiq]);
        let kt = self.coh_at(hkt, kb)?;
        let rr = self.mv2_at(e0p, e1q, ks, kt, mf)?;
        let fr = vec![pf, pg, pp, qq, rr];
        let r = self.acs_sg(SgK::ArrL, fr.clone())?;
        let k0r = self.acs_sg(SgK::ArrK0, fr.clone())?;
        let k1r = self.acs_sg(SgK::ArrK1, fr)?;
        let fm = vec![pf, pg, r];
        let m = self.acs_sg(SgK::ArrL, fm.clone())?;
        let k0m = self.acs_sg(SgK::ArrK0, fm.clone())?;
        let k1m = self.acs_sg(SgK::ArrK1, fm.clone())?;
        let kim = self.acs_sg(SgK::ArrKi, fm)?;
        let idi = self.slot(iu)?;
        let sigma = self.plug(m, &ws, &[idi, i])?;
        let mut ends = vec![];
        let mut aks = vec![];
        for (z, kp, kq, kr, f, g, mm) in [(x0, k0p, k0q, k0r, cy, cy2, my), (x1, k1p, k1q, k1r, tcx, tcx2, mxt)] {
            let cz = self.plug(m, &ws, &[idi, z])?;
            let kz0 = self.acs_kend(&ws, m, x0, z, k0m, kp)?;
            let kz1 = self.acs_kend(&ws, m, x1, z, k1m, kq)?;
            let h1 = self.acs_ki(&ws, m, i, z, pf, pg, k0m, k1m, r, kim, kp, kq)?;
            let h2 = self.acs_mvcong(kr, kp, kq)?;
            let h3 = self.acs_mvcancel(mm, kp, kq)?;
            let h23 = self.etr_any(h2, h3)?;
            let kzi = self.etr_any(h1, h23)?;
            ends.push(self.arr_uniq0(f, g, mm, cz, kz0, kz1, kzi)?);
            aks.push(vec![f, g, mm, cz, kz0, kz1, kzi]);
        }
        // [θ c, θ c′, m ▹ θ] ≡ θ ∘ [c, c′, m] at each end followed by a θ
        let mut uth = [None, None];
        for q in 0..2 {
            let Some(th) = ths[q] else { continue };
            let (f, g, mm) = if q == 0 { (cy, cy2, my) } else { (tcx, tcx2, mxt) };
            let (_, cx, cx2) = self.cell_of(legs[q])?;
            let fx = vec![cx, cx2, legs[q]];
            let px = self.acs_sg(SgK::ArrL, fx.clone())?;
            let k0x = self.acs_sg(SgK::ArrK0, fx.clone())?;
            let k1x = self.acs_sg(SgK::ArrK1, fx.clone())?;
            let kix = self.acs_sg(SgK::ArrKi, fx)?;
            let tpx = self.mcomp_canon(vec![th, px])?;
            self.infer(tpx)?;
            let t0 = self.acs_thz(th, px, x0, k0x)?;
            let t1 = self.acs_thz(th, px, x1, k1x)?;
            let ti = self.acs_thi_pub(th, px, i, k0x, k1x, kix)?;
            let u = self.arr_uniq0(f, g, mm, tpx, t0, t1, ti)?;
            uth[q] = Some((u, vec![f, g, mm, tpx, t0, t1, ti]));
        }
        let mut mvs = vec![];
        for q in 0..2 {
            let e = self.esym1(ends[q])?;
            mvs.push(match &uth[q] { Some((u, _)) => self.etr_any(e, *u)?, None => e });
        }
        let cell = self.mv(sigma, mvs[0], mvs[1])?;
        // U_θ at x, or refl's place taken by U₁ when no θ follows a_x
        let ux = uth[1].as_ref().map_or(ends[1], |u| u.0);
        aks.extend(uth[1].iter().map(|u| u.1.clone()));
        let ev = vec![m, k0m, pf, k0p, k1p, kip, ends[1], ux, k1m, pg, k0q, k1q, kiq];
        let rparts = vec![r, k0r, k1r, self.acs_sg(SgK::ArrKi, vec![pf, pg, pp, qq, rr])?, pp, qq, kim, rr];
        Ok(AcSigma { sigma, ky: ends[0], kx: ends[1], cell, ev, aks, rparts, uth })
    }

    /// (a ; θ) ∘ u ≡ θ ∘ p from k : a ∘ u ≡ p, u : (V⃗ ▸ T₀), a : T₀ → A, θ : A → B
    pub(crate) fn acs_tas(&mut self, u: TmId, a: TmId, th: TmId, k: TmId) -> R<TmId> {
        let tu = self.infer(u)?;
        let (vs, t0) = self.io(tu)?;
        let n = vs.len();
        let h = self.mf_head(&format!("acs_tas{}", n), &mut |ck, g| {
            let s = ck.st.star;
            let vs = ck.objs_n(g, n, "V");
            let t0 = g.v(ck, "T0", s);
            let ut = ck.st.multi(vs.clone(), t0);
            let u = g.v(ck, "u", ut);
            let aa = g.v(ck, "A", s);
            let at = ck.st.arr(s, t0, aa);
            let a = g.v(ck, "a", at);
            let b = g.v(ck, "B", s);
            let tt = ck.st.arr(s, aa, b);
            let th = g.v(ck, "th", tt);
            let pt = ck.st.multi(vs.clone(), aa);
            let p = g.v(ck, "p", pt);
            let au = ck.mcomp_canon(vec![a, u])?;
            let t = ck.st.ty(Ty::Eqv(pt, au, p));
            g.v(ck, "k", t);
            let ath = ck.comp(a, th)?;
            let l = ck.mcomp_canon(vec![ath, u])?;
            let r = ck.mcomp_canon(vec![th, p])?;
            ck.eqv_of(l, r)
        })?;
        let (_, aa) = self.ends3(a)?;
        let (_, b) = self.ends3(th)?;
        let (_, _, p) = self.eq_ends(k)?;
        let mut args = vs;
        args.extend([t0, u, aa, a, b, th, p, k]);
        self.coh_at(h, args)
    }

    /// â_v := [T; A_v, p_v] and β_v : â_v ∘ υ_m ≡ p_v, for p_v : (W⃗, I ▸ A_v)
    pub(crate) fn acs_tlift(&mut self, tb: StructureId, p: TmId) -> R<(TmId, TmId)> {
        let tp = self.infer(p)?;
        let (_, av) = self.io(tp)?;
        let ups = self.sig_upsilon(tb)?;
        let sgj = vec![av, p];
        let l = self.st.tm(Tm::Sg(SgK::Lift(0), tb, sgj.clone()));
        self.infer(l)?;
        let d = self.cone_det_at(tb, &ups, &sgj, &[l], 1, true)?;
        let ds = self.esym1(d)?;
        let l1 = self.st.tm(Tm::Sg(SgK::Lift(1), tb, sgj));
        self.infer(l1)?;
        Ok((l, self.etr_any(ds, l1)?))
    }

    /// The type of component j (0-based, the apex entry left out) of Λ on
    /// cells into a cone with arrows, given the components at j's ends: a leg's
    /// is c_j → c′_j, an arrow's c_f ; (m_x ▹ θ) → (m_y ▹ θ′) ; c′_f. None while an
    /// end is not set.
    pub(crate) fn ac_lamc_entry_ty(&mut self, b: StructureId, c: &[TmId], c2: &[TmId], m: &[Option<TmId>], j: usize) -> R<Option<TyId>> {
        if self.cone_legs_at(b, j + 1).is_some() {
            let t = self.infer(c[j])?;
            return Ok(Some(self.st.arr(t, c[j], c2[j])));
        }
        let ends = self.ac_ends(b, j + 1)?;
        let (Some(mx), Some(my)) = (m[ends.x - 1], m[ends.y - 1]) else { return Ok(None) };
        let mxt = match ends.thx { Some(th) => self.whisk_r(mx, th)?, None => mx };
        let my = match ends.thy { Some(th) => self.whisk_r(my, th)?, None => my };
        let src = self.comp(c[j], mxt)?;
        let tgt = self.comp(my, c2[j])?;
        let t = self.infer(src)?;
        Ok(Some(self.st.arr(t, src, tgt)))
    }

    /// the arrow component of the cone over T: â_f : â_y ; θ′ → â_x ; θ, as
    /// Cut(σ_f) moved along T's (unit) at [T; A, θ ∘ p] ≡ â ; θ, at each end
    /// that is a leg followed by a map
    pub(crate) fn ac_arrow_comp(&mut self, tb: StructureId, ths: [Option<TmId>; 2], mx: TmId, my: TmId, cf: TmId, cf2: TmId, mf: TmId) -> R<TmId> {
        let sg = self.ac_sigma_at(ths, mx, my, cf, cf2, mf)?;
        let (cut, _, _, _) = self.ac_cut(tb, sg.cell)?;
        let (_, src, tgt) = self.cell_of(cut)?;
        let ky = self.ac_tends(tb, ths[0], my, src)?;
        let kx = self.ac_tends(tb, ths[1], mx, tgt)?;
        self.mv(cut, ky, kx)
    }

    /// [T; A, θ ∘ p] ≡ â ; θ for p := [c, c′, m] (T's (unit)); refl(e) when no
    /// map follows
    pub(crate) fn ac_tends(&mut self, tb: StructureId, th: Option<TmId>, m: TmId, e: TmId) -> R<TmId> {
        let Some(th) = th else { return self.refl_any(e) };
        let (_, c, c2) = self.cell_of(m)?;
        let p = self.acs_sg(SgK::ArrL, vec![c, c2, m])?;
        let (a, be) = self.acs_tlift(tb, p)?;
        let ups = self.sig_upsilon(tb)?;
        let h0 = self.comp(a, th)?;
        let hh = self.acs_tas(ups[1], a, th, be)?;
        let tp = self.mcomp_canon(vec![th, p])?;
        let tpt = self.infer(tp)?;
        let (_, out) = self.io(tpt)?;
        self.ac_tuniq(tb, &[out, tp], h0, hh)
    }
}
