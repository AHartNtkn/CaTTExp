//! D_f, the evaluation lemma: for the arrow component
//! â_f of the cone over T := First{X; m : (W⃗, I ▸ X)} and u := υ_m(1⃗, x₀),
//!
//! ```text
//! (u ◃ â_f) ; assoc_r(u, â_x, θ) ; (|G_x| ▹ θ) ≡ |G_y| ; c_f
//! G_v := (Kp_v)⁻¹ ; κ₀(p_v) : u ; â_v ≡ c_v,  Kp_v := (β_v ▹ x₀)⁻¹ ; Z
//! ```
//!
//! with Z : (υ_m ; â_v)(1⃗, x₀) ≡ u ; â_v. The steps:
//!
//! - EA, σ_f at x₀ is c_f moved along the κ₀'s:
//!   σ_f.cell(1⃗, x₀) ≡ mv(c_f, κ₀(p_y)⁻¹, t₀⁻¹), t₀ : (θ ∘ p_x)(1⃗, x₀) ≡ θ c_x.
//!   The cell is mv(M(1⃗, 1, i), ky⁻¹, kx); plugging commutes with mv (PLMV);
//!   M(1⃗, 1, i)(1⃗, x₀) is M(1⃗, x₀, 1)(1⃗, i) moved (XCC); κ₀(M) moves it to
//!   P(1⃗, i) (CC); κᵢ(P) gives c_f. The ≡'s collected are identified by
//!   two heads over Ak for ky, U₁ and U_θ (YSRC, YTGT).
//! - D₀ : u ◃ â_f ≡ mv(c_f, K_a, K_b): whiskering commutes with mv (WMV);
//!   u ◃ Cut(σ) is σ(1⃗, x₀) moved, by Cut-β and one head (PB).
//! - K_a ≡ G_y⁻¹ (Y) and assoc_r ; |G_x| ▹ θ ≡ |K_b⁻¹| (ZP, over Tk for U);
//!   the final step is one generic head (FD).
//!
//! Every head's context contracts to a pasting context.

use crate::check::Checker;
use crate::syntax::*;

type R<T> = Result<T, String>;

impl Checker {
    /// Z : (υ ; a)(1⃗, z) ≡ υ(1⃗, z) ; a for υ : (W⃗, K ▸ T), a : T → A
    pub(crate) fn adf_za(&mut self, um: TmId, a: TmId, ws: &[TmId], z: TmId) -> R<TmId> {
        let n = ws.len();
        let h = self.mf_head(&format!("adf_za{}", n), &mut |ck, g| {
            let st = ck.st.star;
            let ws = ck.objs_n(g, n, "W");
            let kk = g.v(ck, "K", st);
            let t = g.v(ck, "T", st);
            let ut = ck.st.multi([ws.clone(), vec![kk]].concat(), t);
            let um = g.v(ck, "um", ut);
            let aa = g.v(ck, "A", st);
            let at = ck.st.arr(st, t, aa);
            let a = g.v(ck, "a", at);
            let pk = ck.st.multi(vec![], kk);
            let z = g.v(ck, "z", pk);
            let ua = ck.comp(um, a)?;
            let l = ck.plug(ua, &ws, &[z])?;
            let u = ck.plug(um, &ws, &[z])?;
            let r = ck.comp(u, a)?;
            ck.eqv_of(l, r)
        })?;
        let ut = self.infer(um)?;
        let (ins, t) = self.io(ut)?;
        let (_, aa) = self.ends3(a)?;
        let mut args = ws.to_vec();
        args.extend([ins[n], t, um, aa, a, z]);
        self.coh_at(h, args)
    }

    /// Kp := (β ▹ (1⃗, z))⁻¹ ; Z : p(1⃗, z) ≡ υ(1⃗, z) ; a, for β : υ ; a ≡ p
    pub(crate) fn adf_kp(&mut self, um: TmId, a: TmId, beta: TmId, ws: &[TmId], z: TmId) -> R<TmId> {
        let w = self.acs_wz(beta, ws, z)?;
        let ws_ = self.esym1(w)?;
        let za = self.adf_za(um, a, ws, z)?;
        self.etr_any(ws_, za)
    }

    /// G_v := Kp_v⁻¹ ; κ₀(p_v) : u ; â_v ≡ c_v
    pub(crate) fn adf_g(&mut self, um: TmId, a: TmId, beta: TmId, ws: &[TmId], z: TmId, k0: TmId) -> R<TmId> {
        let kp = self.adf_kp(um, a, beta, ws, z)?;
        let kps = self.esym1(kp)?;
        self.etr_any(kps, k0)
    }

    /// PB : υ(1⃗, z) ◃ X ≡ mv(s(1⃗, z), Kp_a, Kp_b) from
    /// CB : mv(υ ◃ X, β_a, β_b) ≡ s
    pub(crate) fn adf_pb(&mut self, um: TmId, x: TmId, cb: TmId, ws: &[TmId], z: TmId) -> R<TmId> {
        let n = ws.len();
        let h = self.mf_head(&format!("adf_pb{}", n), &mut |ck, g| {
            let st = ck.st.star;
            let ws = ck.objs_n(g, n, "W");
            let kk = g.v(ck, "K", st);
            let t = g.v(ck, "T", st);
            let ut = ck.st.multi([ws.clone(), vec![kk]].concat(), t);
            let um = g.v(ck, "um", ut);
            let aa = g.v(ck, "A", st);
            let at = ck.st.arr(st, t, aa);
            let a = g.v(ck, "a", at);
            let b = g.v(ck, "b", at);
            let xt = ck.st.arr(at, a, b);
            let x = g.v(ck, "X", xt);
            let pk = ck.st.multi(vec![], kk);
            let z = g.v(ck, "z", pk);
            let mt = ck.st.multi([ws.clone(), vec![kk]].concat(), aa);
            let p = g.v(ck, "p", mt);
            let ua = ck.comp(um, a)?;
            let tt = ck.st.ty(Ty::Eqv(mt, ua, p));
            let ba = g.v(ck, "ba", tt);
            let q = g.v(ck, "q", mt);
            let ub = ck.comp(um, b)?;
            let tt = ck.st.ty(Ty::Eqv(mt, ub, q));
            let bb = g.v(ck, "bb", tt);
            let wx = ck.whisk_l(um, x)?;
            let mw = ck.mv(wx, ba, bb)?;
            let stt = ck.infer(mw)?;
            let s = g.v(ck, "s", stt);
            let tt = ck.st.ty(Ty::Eqv(stt, mw, s));
            g.v(ck, "cb", tt);
            let u = ck.plug(um, &ws, &[z])?;
            let l = ck.whisk_l(u, x)?;
            let sz = ck.plug(s, &ws, &[z])?;
            let ka = ck.adf_kp(um, a, ba, &ws, z)?;
            let kb = ck.adf_kp(um, b, bb, &ws, z)?;
            let r = ck.mv(sz, ka, kb)?;
            ck.eqv_of(l, r)
        })?;
        let ut = self.infer(um)?;
        let (ins, t) = self.io(ut)?;
        let (xt, a, b) = self.cell_of(x)?;
        let (_, aa) = self.arr_parts(xt, "PB").map(|(_, _, y)| ((), y))?;
        let (_, mw, s) = self.eq_ends(cb)?;
        let mwa = match self.st.tmd(mw).clone() {
            Tm::Coh(_, v) => v,
            _ => return Err("internal: PB".into()),
        };
        let (ba, bb) = (mwa[mwa.len() - 5], mwa[mwa.len() - 2]);
        let (_, _, p) = self.eq_ends(ba)?;
        let (_, _, q) = self.eq_ends(bb)?;
        let mut args = ws.to_vec();
        args.extend([ins[n], t, um, aa, a, b, x, z, p, ba, q, bb, s, cb]);
        self.coh_at(h, args)
    }

    /// mv(x, a, b) ≡ y from K : x ≡ mv(y, a⁻¹, b⁻¹)
    pub(crate) fn adf_mvsolve(&mut self, kk: TmId) -> R<TmId> {
        let (_, _, r) = self.eq_ends(kk)?;
        let ra = match self.st.tmd(r).clone() {
            Tm::Coh(_, v) => v,
            _ => return Err("internal: mvsolve".into()),
        };
        let (y, eas, ebs) = (ra[ra.len() - 1], ra[ra.len() - 5], ra[ra.len() - 2]);
        let a = self.esym_arg_pub(eas)?;
        let b = self.esym_arg_pub(ebs)?;
        let c = self.acs_mvcong_pub(kk, a, b)?;
        let d = self.acs_mvcancel(y, a, b)?;
        self.etr_any(c, d)
    }

    /// mv(x, c, d) ≡ mv(y, a ; c, b ; d) from E : x ≡ mv(y, a, b)
    pub(crate) fn adf_sub(&mut self, e: TmId, c: TmId, d: TmId) -> R<TmId> {
        let (_, _, r) = self.eq_ends(e)?;
        let ra = match self.st.tmd(r).clone() {
            Tm::Coh(_, v) => v,
            _ => return Err("internal: sub".into()),
        };
        let (y, a, b) = (ra[ra.len() - 1], ra[ra.len() - 5], ra[ra.len() - 2]);
        let s1 = self.acs_mvcong_pub(e, c, d)?;
        let s2 = self.acc_mvmv(y, a, b, c, d)?;
        self.etr_any(s1, s2)
    }

    pub(crate) fn adf_mvk_pub(&mut self, t: TmId) -> R<(TmId, TmId)> {
        self.adf_mvk(t)
    }

    /// the a, b of a term mv(y, a, b)
    fn adf_mvk(&mut self, t: TmId) -> R<(TmId, TmId)> {
        let ra = match self.st.tmd(t).clone() {
            Tm::Coh(_, v) => v,
            _ => return Err("internal: mv expected".into()),
        };
        Ok((ra[ra.len() - 5], ra[ra.len() - 2]))
    }

    /// PLMV : mv(x, ka, kb)(1⃗, z) ≡ mv(x(1⃗, z), ka ▹ z, kb ▹ z)
    pub(crate) fn adf_plmv(&mut self, x: TmId, ka: TmId, kb: TmId, ws: &[TmId], z: TmId) -> R<TmId> {
        let n = ws.len();
        let h = self.mf_head(&format!("adf_plmv{}", n), &mut |ck, g| {
            let st = ck.st.star;
            let ws = ck.objs_n(g, n, "W");
            let kk = g.v(ck, "K", st);
            let c = g.v(ck, "C", st);
            let mt = ck.st.multi([ws.clone(), vec![kk]].concat(), c);
            let f = g.v(ck, "f", mt);
            let f2 = g.v(ck, "f2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f, f2));
            let ka = g.v(ck, "ka", t);
            let gg = g.v(ck, "g", mt);
            let g2 = g.v(ck, "g2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, gg, g2));
            let kb = g.v(ck, "kb", t);
            let xt = ck.st.arr(mt, f, gg);
            let x = g.v(ck, "x", xt);
            let pk = ck.st.multi(vec![], kk);
            let z = g.v(ck, "z", pk);
            let m = ck.mv(x, ka, kb)?;
            let l = ck.plug(m, &ws, &[z])?;
            let xz = ck.plug(x, &ws, &[z])?;
            let az = ck.acs_wz(ka, &ws, z)?;
            let bz = ck.acs_wz(kb, &ws, z)?;
            let r = ck.mv(xz, az, bz)?;
            ck.eqv_of(l, r)
        })?;
        let (mt, f, f2) = self.eq_ends(ka)?;
        let (_, gg, g2) = self.eq_ends(kb)?;
        let (ins, c) = self.io(mt)?;
        let mut args = ws.to_vec();
        args.extend([ins[n], c, f, f2, ka, gg, g2, kb, x, z]);
        self.coh_at(h, args)
    }

    /// XCC : mv(M(1⃗, 1, e)(1⃗, a), xc(k₀), xc(k₁)) ≡ M(1⃗, a, 1)(1⃗, e) for
    /// e : k₀ → k₁, xc := acs_xc
    pub(crate) fn adf_xcc(&mut self, ws: &[TmId], m: TmId, a: TmId, ke: TmId) -> R<TmId> {
        let n = ws.len();
        let h = self.mf_head(&format!("adf_xcc{}", n), &mut |ck, g| {
            let st = ck.st.star;
            let ws = ck.objs_n(g, n, "W");
            let j = g.v(ck, "J", st);
            let kk = g.v(ck, "K", st);
            let c = g.v(ck, "C", st);
            let mtt = ck.st.multi([ws.clone(), vec![j, kk]].concat(), c);
            let m = g.v(ck, "M", mtt);
            let pj = ck.st.multi(vec![], j);
            let a = g.v(ck, "a", pj);
            let (k0, k1, ke) = ck.points(g, kk, "k");
            let ij = ck.slot(j)?;
            let ik = ck.slot(kk)?;
            let me = ck.plug(m, &ws, &[ij, ke])?;
            let mea = ck.plug(me, &ws, &[a])?;
            let x0 = ck.acs_xc(&ws, m, a, k0)?;
            let x1 = ck.acs_xc(&ws, m, a, k1)?;
            let l = ck.mv(mea, x0, x1)?;
            let ma = ck.plug(m, &ws, &[a, ik])?;
            let r = ck.plug(ma, &ws, &[ke])?;
            ck.eqv_of(l, r)
        })?;
        let tm = self.infer(m)?;
        let (ins, c) = self.io(tm)?;
        let (_, k0, k1) = self.cell_of(ke)?;
        let mut args = ws.to_vec();
        args.extend([ins[n], ins[n + 1], c, m, a, k0, k1, ke]);
        self.coh_at(h, args)
    }

    /// SL : k ≡ a ; m from X : a⁻¹ ; k ≡ m (multimaps)
    pub(crate) fn adf_sl(&mut self, x: TmId) -> R<TmId> {
        let (_, l, m) = self.eq_ends(x)?;
        let (ea, k) = self.etr_parts(l)?;
        let a = self.esym_arg_pub(ea)?;
        let (mt, f, gg) = self.eq_ends(a)?;
        let (_, _, c) = self.eq_ends(k)?;
        let (ins, cc) = self.io(mt)?;
        let n = ins.len();
        let h = self.mf_head(&format!("adf_sl{}", n), &mut |ck, g| {
            let st = ck.st.star;
            let ws = ck.objs_n(g, n, "W");
            let cc = g.v(ck, "C", st);
            let mt = ck.st.multi(ws.clone(), cc);
            let f = g.v(ck, "f", mt);
            let gg = g.v(ck, "g", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f, gg));
            let a = g.v(ck, "a", t);
            let c = g.v(ck, "c", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f, c));
            let k = g.v(ck, "k", t);
            let t = ck.st.ty(Ty::Eqv(mt, gg, c));
            let m = g.v(ck, "m", t);
            let eas = ck.esym1(a)?;
            let l = ck.etr_any(eas, k)?;
            let t = ck.eqv_of(l, m)?;
            g.v(ck, "X", t);
            let r = ck.etr_any(a, m)?;
            ck.eqv_of(k, r)
        })?;
        let mut args = ins;
        args.extend([cc, f, gg, a, c, k, m, x]);
        self.coh_at(h, args)
    }

    /// YSRC : κ₀P⁻¹ ; w₀⁻¹ ; xc⁻¹ ; (ky⁻¹ ▹ z) ≡ κ₀(p_y)⁻¹ from
    /// AK : κ₀(p_y) ≡ (ky ▹ z) ; xc ; w₀ ; κ₀P
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn adf_ysrc(&mut self, ws: &[TmId], z: TmId, ky: TmId, xc: TmId, w0: TmId, kp: TmId, k: TmId, ak: TmId) -> R<TmId> {
        let n = ws.len();
        let h = self.mf_head(&format!("adf_ysrc{}", n), &mut |ck, g| {
            let st = ck.st.star;
            let ws = ck.objs_n(g, n, "W");
            let kk = g.v(ck, "K", st);
            let c = g.v(ck, "C", st);
            let mtk = ck.st.multi([ws.clone(), vec![kk]].concat(), c);
            let mt = ck.st.multi(ws.clone(), c);
            let u = g.v(ck, "u", mtk);
            let v = g.v(ck, "v", mtk);
            let t = ck.st.ty(Ty::Eqv(mtk, u, v));
            let ky = g.v(ck, "ky", t);
            let pk = ck.st.multi(vec![], kk);
            let z = g.v(ck, "z", pk);
            let vz = ck.plug(v, &ws, &[z])?;
            let uz = ck.plug(u, &ws, &[z])?;
            let hh = g.v(ck, "hh", mt);
            let t = ck.st.ty(Ty::Eqv(mt, vz, hh));
            let xc = g.v(ck, "xc", t);
            let p0 = g.v(ck, "P0", mt);
            let t = ck.st.ty(Ty::Eqv(mt, hh, p0));
            let w0 = g.v(ck, "w0", t);
            let cy = g.v(ck, "cy", mt);
            let t = ck.st.ty(Ty::Eqv(mt, p0, cy));
            let kp = g.v(ck, "kp", t);
            let t = ck.st.ty(Ty::Eqv(mt, uz, cy));
            let k = g.v(ck, "k", t);
            let kyz = ck.acs_wz(ky, &ws, z)?;
            let r3 = ck.etr_any(w0, kp)?;
            let r2 = ck.etr_any(xc, r3)?;
            let r1 = ck.etr_any(kyz, r2)?;
            let t = ck.eqv_of(k, r1)?;
            g.v(ck, "ak", t);
            let kys = ck.esym1(ky)?;
            let kysz = ck.acs_wz(kys, &ws, z)?;
            let xcs = ck.esym1(xc)?;
            let w0s = ck.esym1(w0)?;
            let kps = ck.esym1(kp)?;
            let l3 = ck.etr_any(xcs, kysz)?;
            let l2 = ck.etr_any(w0s, l3)?;
            let l = ck.etr_any(kps, l2)?;
            let r = ck.esym1(k)?;
            ck.eqv_of(l, r)
        })?;
        let (mtk, u, v) = self.eq_ends(ky)?;
        let (ins, c) = self.io(mtk)?;
        let (_, _, hh) = self.eq_ends(xc)?;
        let (_, _, p0) = self.eq_ends(w0)?;
        let (_, _, cy) = self.eq_ends(kp)?;
        let mut args = ws.to_vec();
        args.extend([ins[n], c, u, v, ky, z, hh, xc, p0, w0, cy, kp, k, ak]);
        self.coh_at(h, args)
    }

    /// YTGT : κ₁P⁻¹ ; w₁⁻¹ ; xc⁻¹ ; ((U₁⁻¹ ; U_θ) ▹ z) ≡ t₀⁻¹ from
    /// AK₁ : κ ≡ (U₁ ▹ z) ; xc ; w₁ ; κ₁P and AK₂ : (U_θ ▹ z)⁻¹ ; κ ≡ t₀
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn adf_ytgt(&mut self, ws: &[TmId], z: TmId, e1: TmId, xc: TmId, w1: TmId, kp: TmId, kk: TmId, ak1: TmId, uth: TmId, t0: TmId, ak2: TmId) -> R<TmId> {
        let n = ws.len();
        let h = self.mf_head(&format!("adf_ytgt{}", n), &mut |ck, g| {
            let st = ck.st.star;
            let ws = ck.objs_n(g, n, "W");
            let kv = g.v(ck, "K", st);
            let c = g.v(ck, "C", st);
            let mtk = ck.st.multi([ws.clone(), vec![kv]].concat(), c);
            let mt = ck.st.multi(ws.clone(), c);
            let u = g.v(ck, "u", mtk);
            let v = g.v(ck, "v", mtk);
            let t = ck.st.ty(Ty::Eqv(mtk, u, v));
            let e1 = g.v(ck, "e1", t);
            let pk = ck.st.multi(vec![], kv);
            let z = g.v(ck, "z", pk);
            let vz = ck.plug(v, &ws, &[z])?;
            let uz = ck.plug(u, &ws, &[z])?;
            let hh = g.v(ck, "hh", mt);
            let t = ck.st.ty(Ty::Eqv(mt, vz, hh));
            let xc = g.v(ck, "xc", t);
            let p1 = g.v(ck, "P1", mt);
            let t = ck.st.ty(Ty::Eqv(mt, hh, p1));
            let w1 = g.v(ck, "w1", t);
            let d = g.v(ck, "d", mt);
            let t = ck.st.ty(Ty::Eqv(mt, p1, d));
            let kp = g.v(ck, "kp", t);
            let t = ck.st.ty(Ty::Eqv(mt, uz, d));
            let kk = g.v(ck, "kk", t);
            let e1z = ck.acs_wz(e1, &ws, z)?;
            let r3 = ck.etr_any(w1, kp)?;
            let r2 = ck.etr_any(xc, r3)?;
            let r1 = ck.etr_any(e1z, r2)?;
            let t = ck.eqv_of(kk, r1)?;
            g.v(ck, "ak1", t);
            let q = g.v(ck, "q", mtk);
            let t = ck.st.ty(Ty::Eqv(mtk, u, q));
            let uth = g.v(ck, "uth", t);
            let qz = ck.plug(q, &ws, &[z])?;
            let t = ck.st.ty(Ty::Eqv(mt, qz, d));
            let t0 = g.v(ck, "t0", t);
            let uz_ = ck.acs_wz(uth, &ws, z)?;
            let uzs = ck.esym1(uz_)?;
            let l = ck.etr_any(uzs, kk)?;
            let t = ck.eqv_of(l, t0)?;
            g.v(ck, "ak2", t);
            let e1s = ck.esym1(e1)?;
            let kx = ck.etr_any(e1s, uth)?;
            let kxz = ck.acs_wz(kx, &ws, z)?;
            let xcs = ck.esym1(xc)?;
            let w1s = ck.esym1(w1)?;
            let kps = ck.esym1(kp)?;
            let l3 = ck.etr_any(xcs, kxz)?;
            let l2 = ck.etr_any(w1s, l3)?;
            let l = ck.etr_any(kps, l2)?;
            let r = ck.esym1(t0)?;
            ck.eqv_of(l, r)
        })?;
        let (mtk, u, v) = self.eq_ends(e1)?;
        let (ins, c) = self.io(mtk)?;
        let (_, _, hh) = self.eq_ends(xc)?;
        let (_, _, p1) = self.eq_ends(w1)?;
        let (_, _, d) = self.eq_ends(kp)?;
        let (_, _, q) = self.eq_ends(uth)?;
        let mut args = ws.to_vec();
        args.extend([ins[n], c, u, v, e1, z, hh, xc, p1, w1, d, kp, kk, ak1, q, uth, t0, ak2]);
        self.coh_at(h, args)
    }

    /// Y : κ⁻¹ ; Kp ; (refl(â) ▹ u) ≡ (Kp⁻¹ ; κ)⁻¹
    pub(crate) fn adf_y(&mut self, u: TmId, ah: TmId, kp: TmId, kap: TmId) -> R<TmId> {
        let ut = self.infer(u)?;
        let (ins, t) = self.io(ut)?;
        let n = ins.len();
        let h = self.mf_head(&format!("adf_y{}", n), &mut |ck, g| {
            let st = ck.st.star;
            let ws = ck.objs_n(g, n, "W");
            let t = g.v(ck, "T", st);
            let ut = ck.st.multi(ws.clone(), t);
            let u = g.v(ck, "u", ut);
            let aa = g.v(ck, "A", st);
            let at = ck.st.arr(st, t, aa);
            let ah = g.v(ck, "ah", at);
            let mt = ck.st.multi(ws.clone(), aa);
            let gg = g.v(ck, "g", mt);
            let ua = ck.comp(u, ah)?;
            let tt = ck.st.ty(Ty::Eqv(mt, gg, ua));
            let kp = g.v(ck, "kp", tt);
            let c = g.v(ck, "c", mt);
            let tt = ck.st.ty(Ty::Eqv(mt, gg, c));
            let kap = g.v(ck, "kap", tt);
            let rf = ck.refl_any(ah)?;
            let r1 = ck.eqv_whisk_pub(rf, &[u])?;
            let kas = ck.esym1(kap)?;
            let l2 = ck.etr_any(kp, r1)?;
            let l = ck.etr_any(kas, l2)?;
            let kps = ck.esym1(kp)?;
            let gv = ck.etr_any(kps, kap)?;
            let r = ck.esym1(gv)?;
            ck.eqv_of(l, r)
        })?;
        let (_, aa) = self.ends3(ah)?;
        let (_, gg, _) = self.eq_ends(kp)?;
        let (_, _, c) = self.eq_ends(kap)?;
        let mut args = ins;
        args.extend([t, u, aa, ah, gg, kp, c, kap]);
        self.coh_at(h, args)
    }

    /// ZP : assoc_r(u, â_x, θ) ; (|G_x| ▹ θ) ≡ |K_b⁻¹| with
    /// K_b := t₀⁻¹ ; Kp_b ; (U ▹ u), from TK : β_b ≡ (U ▹ υ) ; H
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn adf_zp(&mut self, ws: &[TmId], z: TmId, um: TmId, ahx: TmId, bx: TmId, kx: TmId, th: TmId, uu: TmId, tk: TmId) -> R<TmId> {
        let n = ws.len();
        let h = self.mf_head(&format!("adf_zp{}", n), &mut |ck, g| {
            let st = ck.st.star;
            let ws = ck.objs_n(g, n, "W");
            let kv = g.v(ck, "K", st);
            let t = g.v(ck, "T", st);
            let ut = ck.st.multi([ws.clone(), vec![kv]].concat(), t);
            let um = g.v(ck, "um", ut);
            let ax = g.v(ck, "Ax", st);
            let at = ck.st.arr(st, t, ax);
            let ahx = g.v(ck, "ahx", at);
            let mtx = ck.st.multi([ws.clone(), vec![kv]].concat(), ax);
            let px = g.v(ck, "px", mtx);
            let ua = ck.comp(um, ahx)?;
            let tt = ck.st.ty(Ty::Eqv(mtx, ua, px));
            let bx = g.v(ck, "bx", tt);
            let ay = g.v(ck, "Ay", st);
            let tht = ck.st.arr(st, ax, ay);
            let th = g.v(ck, "th", tht);
            let bt = ck.st.arr(st, t, ay);
            let b = g.v(ck, "b", bt);
            let ht = ck.comp(ahx, th)?;
            let tt = ck.st.ty(Ty::Eqv(bt, b, ht));
            let uu = g.v(ck, "U", tt);
            let mty = ck.st.multi([ws.clone(), vec![kv]].concat(), ay);
            let ub = ck.comp(um, b)?;
            let tpx = ck.mcomp_canon(vec![th, px])?;
            let tt = ck.st.ty(Ty::Eqv(mty, ub, tpx));
            let bc = g.v(ck, "bc", tt);
            let uw = ck.eqv_whisk_pub(uu, &[um])?;
            let hh = ck.acs_tas(um, ahx, th, bx)?;
            let r = ck.etr_any(uw, hh)?;
            let tt = ck.eqv_of(bc, r)?;
            g.v(ck, "tk", tt);
            let pk = ck.st.multi(vec![], kv);
            let z = g.v(ck, "z", pk);
            let mt = ck.st.multi(ws.clone(), ax);
            let cx = g.v(ck, "cx", mt);
            let pxz = ck.plug(px, &ws, &[z])?;
            let tt = ck.st.ty(Ty::Eqv(mt, pxz, cx));
            let kx = g.v(ck, "kx", tt);
            let u = ck.plug(um, &ws, &[z])?;
            let gx = ck.adf_g(um, ahx, bx, &ws, z, kx)?;
            let a1 = ck.assoc_r(u, ahx, th)?;
            let agx = ck.coh_abs(gx)?;
            let a2 = ck.whisk_r(agx, th)?;
            let l = ck.comp(a1, a2)?;
            let t0 = ck.acs_thz(th, px, z, kx)?;
            let t0s = ck.esym1(t0)?;
            let kpb = ck.adf_kp(um, b, bc, &ws, z)?;
            let uwu = ck.eqv_whisk_pub(uu, &[u])?;
            let k2 = ck.etr_any(kpb, uwu)?;
            let kb = ck.etr_any(t0s, k2)?;
            let kbs = ck.esym1(kb)?;
            let r = ck.coh_abs(kbs)?;
            ck.eqv_of(l, r)
        })?;
        let ut = self.infer(um)?;
        let (ins, t) = self.io(ut)?;
        let (_, ax) = self.ends3(ahx)?;
        let (_, _, px) = self.eq_ends(bx)?;
        let (_, ay) = self.ends3(th)?;
        let (_, b, _) = self.eq_ends(uu)?;
        let (_, _, cx) = self.eq_ends(kx)?;
        let (_, bc, _) = self.eq_ends(tk)?;
        let mut args = ws.to_vec();
        args.extend([ins[n], t, um, ax, ahx, px, bx, ay, th, b, uu, bc, tk, z, cx, kx]);
        self.coh_at(h, args)
    }

    /// FD : mv(x, ka, kb) ; v ≡ |ga| ; x from Y : ka ≡ ga⁻¹ and
    /// Zv : v ≡ |kb⁻¹|
    pub(crate) fn adf_fd(&mut self, x: TmId, ga: TmId, yy: TmId, kb: TmId, v: TmId, zv: TmId) -> R<TmId> {
        let (mt, f, gg) = self.cell_of(x)?;
        let (ins, c) = self.io(mt)?;
        let n = ins.len();
        let h = self.mf_head(&format!("adf_fd{}", n), &mut |ck, g| {
            let st = ck.st.star;
            let ws = ck.objs_n(g, n, "W");
            let c = g.v(ck, "C", st);
            let mt = ck.st.multi(ws.clone(), c);
            let f = g.v(ck, "f", mt);
            let gg = g.v(ck, "g", mt);
            let xt = ck.st.arr(mt, f, gg);
            let x = g.v(ck, "x", xt);
            let ff = g.v(ck, "F", mt);
            let t = ck.st.ty(Ty::Eqv(mt, ff, f));
            let ga = g.v(ck, "ga", t);
            let t = ck.st.ty(Ty::Eqv(mt, f, ff));
            let ka = g.v(ck, "ka", t);
            let gas = ck.esym1(ga)?;
            let t = ck.eqv_of(ka, gas)?;
            g.v(ck, "Y", t);
            let g2 = g.v(ck, "G", mt);
            let t = ck.st.ty(Ty::Eqv(mt, gg, g2));
            let kb = g.v(ck, "kb", t);
            let vt = ck.st.arr(mt, g2, gg);
            let v = g.v(ck, "v", vt);
            let kbs = ck.esym1(kb)?;
            let akb = ck.coh_abs(kbs)?;
            let t = ck.eqv_of(v, akb)?;
            g.v(ck, "zv", t);
            let m = ck.mv(x, ka, kb)?;
            let l = ck.comp(m, v)?;
            let aga = ck.coh_abs(ga)?;
            let r = ck.comp(aga, x)?;
            ck.eqv_of(l, r)
        })?;
        let (_, ff, _) = self.eq_ends(ga)?;
        let (_, ka, _) = self.eq_ends(yy)?;
        let (_, _, g2) = self.eq_ends(kb)?;
        let mut args = ins;
        args.extend([c, f, gg, x, ff, ga, ka, yy, g2, kb, v, zv]);
        self.coh_at(h, args)
    }

    /// EA at the end ε: σ_f.cell(1⃗, x_ε) ≡ mv(c, κ_ε(p_y)⁻¹, t_ε⁻¹) with
    /// c := c_f (ε = 0) or c′_f (ε = 1)
    pub(crate) fn adf_ea(&mut self, sg: &crate::acsig::AcSigma, ws: &[TmId], eps: usize) -> R<TmId> {
        let bi = self.interval()?;
        let ups: Vec<TmId> = (1..=3).map(|x| self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]))).collect();
        let (x0, x1, i) = (ups[0], ups[1], ups[2]);
        let z = ups[eps];
        let ev = sg.ev.clone();
        let (m, e1) = (ev[0], ev[6]);
        // κ_ε(M), and κ₀, κ₁, κᵢ of P (ε = 0) or Q (ε = 1)
        let (kem, kz0, kz1, kzi) = if eps == 0 { (ev[1], ev[3], ev[4], ev[5]) } else { (ev[8], ev[10], ev[11], ev[12]) };
        // the cell is mv(σ, ky⁻¹, kx)
        let (ka0, kb0) = self.adf_mvk(sg.cell)?;
        let s0 = self.adf_plmv(sg.sigma, ka0, kb0, ws, z)?;
        let (_, _, s0r) = self.eq_ends(s0)?;
        let (c1, d1) = self.adf_mvk(s0r)?;
        let xcc = self.adf_xcc(ws, m, z, i)?;
        let e_x = self.acc_mvi(xcc)?;
        let cc = self.acc_cc(kem, ws, i)?;
        let e_c = self.acc_mvi(cc)?;
        let e_p = self.acc_mvi(kzi)?;
        let st1 = self.adf_sub(e_x, c1, d1)?;
        let (_, _, r1) = self.eq_ends(st1)?;
        let (c2, d2) = self.adf_mvk(r1)?;
        let st2 = self.adf_sub(e_c, c2, d2)?;
        let (_, _, r2) = self.eq_ends(st2)?;
        let (c3, d3) = self.adf_mvk(r2)?;
        let st3 = self.adf_sub(e_p, c3, d3)?;
        let chain = self.mf_chain(vec![s0, st1, st2, st3])?;
        // the ≡'s at the ends y and x, by Ak at ε for ky, U₁ and the U_θ's
        let mut ks = vec![];
        for (q, zq, kzq) in [(0, x0, kz0), (1, x1, kz1)] {
            let ak = self.adf_ak(&sg.aks[q], eps)?;
            let ak = self.adf_sl(ak)?;
            let xc = self.acs_xc(ws, m, z, zq)?;
            let wq = self.acs_wz(kem, ws, zq)?;
            let (_, k, _) = self.eq_ends(ak)?;
            let e = if q == 0 { sg.ky } else { e1 };
            ks.push(match &sg.uth[q] {
                None => self.adf_ysrc(ws, z, e, xc, wq, kzq, k, ak)?,
                Some((uth, aa)) => {
                    let akt = self.adf_ak(aa, eps)?;
                    let (_, _, t0) = self.eq_ends(akt)?;
                    self.adf_ytgt(ws, z, e, xc, wq, kzq, k, ak, *uth, t0, akt)?
                }
            });
        }
        let (ys, yt) = (ks[0], ks[1]);
        let (_, _, cr) = self.eq_ends(chain)?;
        let ra = match self.st.tmd(cr).clone() {
            Tm::Coh(_, v) => v,
            _ => return Err("internal: EA".into()),
        };
        let cf = ra[ra.len() - 1];
        let fin = self.acc_mvc2(cf, ys, yt)?;
        self.mf_chain(vec![chain, fin])
    }

    /// Ak at the end ε, from the arguments of arr_uniq0
    fn adf_ak(&mut self, a: &[TmId], eps: usize) -> R<TmId> {
        self.arr_ak_at(a[0], a[1], a[2], a[3], a[4], a[5], a[6], eps)
    }

    /// D_f for the arrow component â_f, and G_x, G_y
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn adf_df(&mut self, tb: StructureId, th: TmId, mx: TmId, my: TmId, cf: TmId, cf2: TmId, mf: TmId, eps: usize) -> R<(TmId, TmId, TmId)> {
        let bi = self.interval()?;
        let x0 = self.st.tm(Tm::Sg(SgK::Up(1 + eps as u32), bi, vec![]));
        let ke = if eps == 0 { SgK::ArrK0 } else { SgK::ArrK1 };
        let sg = self.ac_sigma(th, mx, my, cf, cf2, mf)?;
        let (cut, _, _, _) = self.ac_cut(tb, sg.cell)?;
        let (_, cx, cx2) = self.cell_of(mx)?;
        let px = self.acs_sg_pub(SgK::ArrL, vec![cx, cx2, mx])?;
        let k0x = self.acs_sg_pub(ke.clone(), vec![cx, cx2, mx])?;
        let (_, cy, cy2) = self.cell_of(my)?;
        let py = self.acs_sg_pub(SgK::ArrL, vec![cy, cy2, my])?;
        let k0y = self.acs_sg_pub(ke, vec![cy, cy2, my])?;
        let (ax, bx) = self.acs_tlift(tb, px)?;
        let (ay, by) = self.acs_tlift(tb, py)?;
        let ups = self.sig_upsilon(tb)?;
        let um = ups[1];
        let umt = self.infer(um)?;
        let (vs, _) = self.io(umt)?;
        let ws = vs[..vs.len() - 1].to_vec();
        let h0 = self.comp(ax, th)?;
        let hh = self.acs_tas(um, ax, th, bx)?;
        let tpx = self.mcomp_canon(vec![th, px])?;
        let tpt = self.infer(tpx)?;
        let (_, aty) = self.io(tpt)?;
        let uu = self.ac_tuniq(tb, &[aty, tpx], h0, hh)?;
        let (_, src, _) = self.cell_of(cut)?;
        let rf = self.refl_any(src)?;
        let af = self.mv(cut, rf, uu)?;
        let u = self.plug(um, &ws, &[x0])?;
        // D₀ : u ◃ â_f ≡ mv(c_f, K_a, K_b)
        let b1 = self.acc_wmv(u, cut, rf, uu)?;
        let cbeta = self.acc_cutbeta(tb, sg.cell)?;
        let cb = self.adf_mvsolve(cbeta)?;
        let pb = self.adf_pb(um, cut, cb, &ws, x0)?;
        let (_, _, b1r) = self.eq_ends(b1)?;
        let (r1, u1) = self.adf_mvk(b1r)?;
        let s1 = self.adf_sub(pb, r1, u1)?;
        let ea = self.adf_ea(&sg, &ws, eps)?;
        let (_, _, s1r) = self.eq_ends(s1)?;
        let (c2, d2) = self.adf_mvk(s1r)?;
        let s2 = self.adf_sub(ea, c2, d2)?;
        let d0 = self.mf_chain(vec![b1, s1, s2])?;
        let (_, _, d0r) = self.eq_ends(d0)?;
        let (kav, kbv) = self.adf_mvk(d0r)?;
        // G_x, G_y
        let gx = self.adf_g(um, ax, bx, &ws, x0, k0x)?;
        let gy = self.adf_g(um, ay, by, &ws, x0, k0y)?;
        // Y : K_a ≡ G_y⁻¹
        let kpy = self.adf_kp(um, ay, by, &ws, x0)?;
        let yy = self.adf_y(u, ay, kpy, k0y)?;
        let (_, ka_y, _) = self.eq_ends(yy)?;
        if ka_y != kav {
            return Err(format!("internal: D_f, K_a mismatch:\n  {}\n  {}", self.pp(ka_y), self.pp(kav)));
        }
        // ZP over Tk
        let tk0 = self.ac_tlk(tb, uu)?;
        let tk = self.adf_sl(tk0)?;
        let zp = self.adf_zp(&ws, x0, um, ax, bx, k0x, th, uu, tk)?;
        // the final step
        let w = self.whisk_l(u, af)?;
        let a1 = self.assoc_r(u, ax, th)?;
        let agx = self.coh_abs(gx)?;
        let a2 = self.whisk_r(agx, th)?;
        let xs = vec![w, a1, a2];
        let g1 = self.ch_group(&xs, 1, 3)?;
        let v = self.comp(a1, a2)?;
        let g2 = self.ch_cong(&[w, v], 0, d0)?;
        let (_, _, d0r2) = self.eq_ends(d0)?;
        let ce = match self.st.tmd(d0r2).clone() {
            Tm::Coh(_, v) => v[v.len() - 1],
            _ => return Err("internal: D_f".into()),
        };
        let fd = self.adf_fd(ce, gy, yy, kbv, v, zp)?;
        let df = self.mf_chain(vec![g1, g2, fd])?;
        Ok((df, gx, gy))
    }
}
