//! Cut-β (slice 2, step 2, the evaluation lemma's first part): for
//! s : b → c in the last gap of (W⃗ ▸ Z) and T := First{X; m : (W⃗ ▸ X)},
//!
//! ```text
//! υ_m ◃ Cut(s) ≡ mv(s, β_b⁻¹, β_c⁻¹)        β_e : [T; Z, e] ∘ υ_m ≡ e (T's β at m)
//! ```
//!
//! Cut(s) = mv(M(1, i), κ₀, κ₁) with M := evr ∘ (g, 1). Whiskering
//! commutes with mv (WMV); υ_m ◃ M(1, i) is N(1⃗, i) moved, N := M ∘ (υ_m, 1)
//! (ZEV); N ≡ A by the mcomp associativity, gb and `rescell` (E); a cell
//! moves along an ≡ of multimaps (CC); κᵢ(A) gives s. The ≡'s collected
//! on the way are T's β by Tk: the path equals H⁻¹ (H0P, a pure coherence
//! over the context of ac_tunit's head) and Tk : (tu ▹ υ_m)⁻¹ ; β ≡ H
//! (G1). Every step is a generic head over a context that contracts.

use crate::check::Checker;
use crate::syntax::*;

type R<T> = Result<T, String>;

impl Checker {
    /// whisk_l(υ, mv(m, ka, kb)) ≡ mv(whisk_l(υ, m), ka ▹ υ, kb ▹ υ)
    pub(crate) fn acc_wmv(&mut self, um: TmId, m: TmId, ka: TmId, kb: TmId) -> R<TmId> {
        let ut = self.infer(um)?;
        let (vs, t0) = self.io(ut)?;
        let n = vs.len();
        let h = self.mf_head(&format!("acc_wmv{}", n), &mut |ck, g| {
            let st = ck.st.star;
            let vs = ck.objs_n(g, n, "V");
            let t0 = g.v(ck, "T0", st);
            let ut = ck.st.multi(vs.clone(), t0);
            let um = g.v(ck, "um", ut);
            let z = g.v(ck, "Z", st);
            let mt = ck.st.arr(st, t0, z);
            let a = g.v(ck, "a", mt);
            let a2 = g.v(ck, "a2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, a, a2));
            let ka = g.v(ck, "ka", t);
            let b = g.v(ck, "b", mt);
            let b2 = g.v(ck, "b2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, b, b2));
            let kb = g.v(ck, "kb", t);
            let mty = ck.st.arr(mt, a, b);
            let m = g.v(ck, "m", mty);
            let mm = ck.mv(m, ka, kb)?;
            let l = ck.whisk_l(um, mm)?;
            let wm = ck.whisk_l(um, m)?;
            let wa = ck.eqv_whisk_pub(ka, &[um])?;
            let wb = ck.eqv_whisk_pub(kb, &[um])?;
            let r = ck.mv(wm, wa, wb)?;
            ck.eqv_of(l, r)
        })?;
        let (mt, a, a2) = self.eq_ends(ka)?;
        let (_, b, b2) = self.eq_ends(kb)?;
        let (_, _, z) = self.arr_parts(mt, "WMV")?;
        let mut args = vs;
        args.extend([t0, um, z, a, a2, ka, b, b2, kb, m]);
        self.coh_at(h, args)
    }

    /// Z_ε : N(1⃗, k) ≡ υ ; M(1, k) for N := M ∘ (υ, 1_K)
    fn acc_zx(&mut self, um: TmId, m: TmId, k: TmId) -> R<TmId> {
        let ut = self.infer(um)?;
        let (vs, t0) = self.io(ut)?;
        let mt = self.infer(m)?;
        let (ins, z) = self.io(mt)?;
        let n = vs.len();
        let h = self.mf_head(&format!("acc_zx{}", n), &mut |ck, g| {
            let st = ck.st.star;
            let vs = ck.objs_n(g, n, "V");
            let t0 = g.v(ck, "T0", st);
            let kk = g.v(ck, "K", st);
            let z = g.v(ck, "Z", st);
            let ut = ck.st.multi(vs.clone(), t0);
            let um = g.v(ck, "um", ut);
            let mt = ck.st.multi(vec![t0, kk], z);
            let m = g.v(ck, "M", mt);
            let pk = ck.st.multi(vec![], kk);
            let k = g.v(ck, "k", pk);
            let ik = ck.slot(kk)?;
            let nn = ck.mcomp_canon(vec![m, um, ik])?;
            let l = ck.plug(nn, &vs, &[k])?;
            let it = ck.slot(t0)?;
            let mk = ck.mcomp_canon(vec![m, it, k])?;
            let r = ck.comp(um, mk)?;
            ck.eqv_of(l, r)
        })?;
        let mut args = vs;
        args.extend([t0, ins[1], z, um, m, k]);
        self.coh_at(h, args)
    }

    /// ZEV : υ ◃ M(1, ke) ≡ mv(N(1⃗, ke), Z₀, Z₁)
    fn acc_zev(&mut self, um: TmId, m: TmId, ke: TmId) -> R<TmId> {
        let ut = self.infer(um)?;
        let (vs, t0) = self.io(ut)?;
        let mt = self.infer(m)?;
        let (ins, z) = self.io(mt)?;
        let n = vs.len();
        let h = self.mf_head(&format!("acc_zev{}", n), &mut |ck, g| {
            let st = ck.st.star;
            let vs = ck.objs_n(g, n, "V");
            let t0 = g.v(ck, "T0", st);
            let kk = g.v(ck, "K", st);
            let z = g.v(ck, "Z", st);
            let ut = ck.st.multi(vs.clone(), t0);
            let um = g.v(ck, "um", ut);
            let mt = ck.st.multi(vec![t0, kk], z);
            let m = g.v(ck, "M", mt);
            let (k0, k1, ke) = ck.points(g, kk, "k");
            let it = ck.slot(t0)?;
            let mke = ck.mcomp_canon(vec![m, it, ke])?;
            let l = ck.whisk_l(um, mke)?;
            let ik = ck.slot(kk)?;
            let nn = ck.mcomp_canon(vec![m, um, ik])?;
            let ne = ck.plug(nn, &vs, &[ke])?;
            let z0 = ck.acc_zx(um, m, k0)?;
            let z1 = ck.acc_zx(um, m, k1)?;
            let r = ck.mv(ne, z0, z1)?;
            ck.eqv_of(l, r)
        })?;
        let (_, k0, k1) = self.cell_of(ke)?;
        let mut args = vs;
        args.extend([t0, ins[1], z, um, m, k0, k1, ke]);
        self.coh_at(h, args)
    }

    /// CC : mv(N(1⃗, ke), E(k₀), E(k₁)) ≡ A(1⃗, ke) from E : N ≡ A
    pub(crate) fn acc_cc(&mut self, e: TmId, ws: &[TmId], ke: TmId) -> R<TmId> {
        let n = ws.len();
        let h = self.mf_head(&format!("acc_cc{}", n), &mut |ck, g| {
            let st = ck.st.star;
            let ws = ck.objs_n(g, n, "W");
            let kk = g.v(ck, "K", st);
            let c = g.v(ck, "C", st);
            let mt = ck.st.multi([ws.clone(), vec![kk]].concat(), c);
            let nn = g.v(ck, "N", mt);
            let a = g.v(ck, "A", mt);
            let t = ck.st.ty(Ty::Eqv(mt, nn, a));
            let e = g.v(ck, "E", t);
            let (k0, k1, ke) = ck.points(g, kk, "k");
            let ne = ck.plug(nn, &ws, &[ke])?;
            let e0 = ck.acs_wz_pub(e, &ws, k0)?;
            let e1 = ck.acs_wz_pub(e, &ws, k1)?;
            let l = ck.mv(ne, e0, e1)?;
            let r = ck.plug(a, &ws, &[ke])?;
            ck.eqv_of(l, r)
        })?;
        let (mt, nn, a) = self.eq_ends(e)?;
        let (ins, c) = self.io(mt)?;
        let (_, k0, k1) = self.cell_of(ke)?;
        let mut args = ws.to_vec();
        args.extend([ins[n], c, nn, a, e, k0, k1, ke]);
        self.coh_at(h, args)
    }

    /// MVI : x ≡ mv(y, ka⁻¹, kb⁻¹) from K : mv(x, ka, kb) ≡ y (last gap)
    pub(crate) fn acc_mvi(&mut self, kk: TmId) -> R<TmId> {
        let (ct, l, y) = self.eq_ends(kk)?;
        let Tm::Coh(_, la) = self.st.tmd(l).clone() else { return Err("internal: MVI".into()) };
        let (x, ka, kb) = (la[la.len() - 1], la[la.len() - 5], la[la.len() - 2]);
        let _ = ct;
        let (mt, a, a2) = self.eq_ends(ka)?;
        let (_, b, b2) = self.eq_ends(kb)?;
        let (ws, c) = self.io(mt)?;
        let n = ws.len();
        let h = self.mf_head(&format!("acc_mvi{}", n), &mut |ck, g| {
            let (_, _, mt) = ck.gmaps(g, n);
            let a = g.v(ck, "a", mt);
            let a2 = g.v(ck, "a2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, a, a2));
            let ka = g.v(ck, "ka", t);
            let b = g.v(ck, "b", mt);
            let b2 = g.v(ck, "b2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, b, b2));
            let kb = g.v(ck, "kb", t);
            let xt = ck.st.arr(mt, a, b);
            let x = g.v(ck, "x", xt);
            let yt = ck.st.arr(mt, a2, b2);
            let y = g.v(ck, "y", yt);
            let mx = ck.mv(x, ka, kb)?;
            let t = ck.eqv_of(mx, y)?;
            g.v(ck, "K", t);
            let eas = ck.esym1(ka)?;
            let ebs = ck.esym1(kb)?;
            let r = ck.mv(y, eas, ebs)?;
            ck.eqv_of(x, r)
        })?;
        let mut args = ws;
        args.extend([c, a, a2, ka, b, b2, kb, x, y, kk]);
        self.coh_at(h, args)
    }

    /// MVMV : mv(mv(x, a, b), c, d) ≡ mv(x, a ; c, b ; d)
    pub(crate) fn acc_mvmv(&mut self, x: TmId, ka: TmId, kb: TmId, kc: TmId, kd: TmId) -> R<TmId> {
        let (mt, a, a2) = self.eq_ends(ka)?;
        let (_, b, b2) = self.eq_ends(kb)?;
        let (_, _, a3) = self.eq_ends(kc)?;
        let (_, _, b3) = self.eq_ends(kd)?;
        let (ws, c) = self.io(mt)?;
        let n = ws.len();
        let h = self.mf_head(&format!("acc_mvmv{}", n), &mut |ck, g| {
            let (_, _, mt) = ck.gmaps(g, n);
            let a = g.v(ck, "a", mt);
            let a2 = g.v(ck, "a2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, a, a2));
            let ka = g.v(ck, "ka", t);
            let a3 = g.v(ck, "a3", mt);
            let t = ck.st.ty(Ty::Eqv(mt, a2, a3));
            let kc = g.v(ck, "kc", t);
            let b = g.v(ck, "b", mt);
            let b2 = g.v(ck, "b2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, b, b2));
            let kb = g.v(ck, "kb", t);
            let b3 = g.v(ck, "b3", mt);
            let t = ck.st.ty(Ty::Eqv(mt, b2, b3));
            let kd = g.v(ck, "kd", t);
            let xt = ck.st.arr(mt, a, b);
            let x = g.v(ck, "x", xt);
            let m1 = ck.mv(x, ka, kb)?;
            let l = ck.mv(m1, kc, kd)?;
            let ac = ck.etr_any(ka, kc)?;
            let bd = ck.etr_any(kb, kd)?;
            let r = ck.mv(x, ac, bd)?;
            ck.eqv_of(l, r)
        })?;
        let mut args = ws;
        args.extend([c, a, a2, ka, a3, kc, b, b2, kb, b3, kd, x]);
        self.coh_at(h, args)
    }

    /// MVC2 : mv(x, ka, kb) ≡ mv(x, ka′, kb′) from P : ka ≡ ka′, Q : kb ≡ kb′
    pub(crate) fn acc_mvc2(&mut self, x: TmId, p: TmId, q: TmId) -> R<TmId> {
        let (_, ka, ka2) = self.eq_ends(p)?;
        let (_, kb, kb2) = self.eq_ends(q)?;
        let (mt, a, a2) = self.eq_ends(ka)?;
        let (_, b, b2) = self.eq_ends(kb)?;
        let (ws, c) = self.io(mt)?;
        let n = ws.len();
        let h = self.mf_head(&format!("acc_mvc2{}", n), &mut |ck, g| {
            let (_, _, mt) = ck.gmaps(g, n);
            let a = g.v(ck, "a", mt);
            let a2 = g.v(ck, "a2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, a, a2));
            let ka = g.v(ck, "ka", t);
            let ka2 = g.v(ck, "ka2", t);
            let tp = ck.st.ty(Ty::Eqv(t, ka, ka2));
            g.v(ck, "P", tp);
            let b = g.v(ck, "b", mt);
            let b2 = g.v(ck, "b2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, b, b2));
            let kb = g.v(ck, "kb", t);
            let kb2 = g.v(ck, "kb2", t);
            let tq = ck.st.ty(Ty::Eqv(t, kb, kb2));
            g.v(ck, "Q", tq);
            let xt = ck.st.arr(mt, a, b);
            let x = g.v(ck, "x", xt);
            let l = ck.mv(x, ka, kb)?;
            let r = ck.mv(x, ka2, kb2)?;
            ck.eqv_of(l, r)
        })?;
        let mut args = ws;
        args.extend([c, a, a2, ka, ka2, p, b, b2, kb, kb2, q, x]);
        self.coh_at(h, args)
    }

    /// E₁ : (e ∘ (g, 1)) ∘ (υ, 1) ≡ e ∘ (υ ; g, 1)
    fn acc_e1(&mut self, e: TmId, g0: TmId, um: TmId) -> R<TmId> {
        let ut = self.infer(um)?;
        let (vs, t0) = self.io(ut)?;
        let et = self.infer(e)?;
        let (eins, z) = self.io(et)?;
        let (r, j) = (eins[0], eins[1]);
        let n = vs.len();
        let h = self.mf_head(&format!("acc_e1{}", n), &mut |ck, g| {
            let st = ck.st.star;
            let vs = ck.objs_n(g, n, "V");
            let j = g.v(ck, "J", st);
            let z = g.v(ck, "Z", st);
            let t0 = g.v(ck, "T0", st);
            let r = g.v(ck, "R", st);
            let ut = ck.st.multi(vs.clone(), t0);
            let um = g.v(ck, "um", ut);
            let gt = ck.st.arr(st, t0, r);
            let g0 = g.v(ck, "g", gt);
            let et = ck.st.multi(vec![r, j], z);
            let e = g.v(ck, "e", et);
            let ij = ck.slot(j)?;
            let m = ck.mcomp_canon(vec![e, g0, ij])?;
            let l = ck.mcomp_canon(vec![m, um, ij])?;
            let ug = ck.comp(um, g0)?;
            let rr = ck.mcomp_canon(vec![e, ug, ij])?;
            ck.eqv_of(l, rr)
        })?;
        let mut args = vs;
        args.extend([j, z, t0, r, um, g0, e]);
        self.coh_at(h, args)
    }

    /// E₂ : e ∘ (x, 1) ≡ e ∘ (y, 1) from k : x ≡ y
    fn acc_e2(&mut self, e: TmId, k: TmId) -> R<TmId> {
        let (xt, x, y) = self.eq_ends(k)?;
        let (vs, r) = self.io(xt)?;
        let et = self.infer(e)?;
        let (eins, z) = self.io(et)?;
        let j = eins[1];
        let n = vs.len();
        let h = self.mf_head(&format!("acc_e2{}", n), &mut |ck, g| {
            let st = ck.st.star;
            let vs = ck.objs_n(g, n, "V");
            let j = g.v(ck, "J", st);
            let z = g.v(ck, "Z", st);
            let r = g.v(ck, "R", st);
            let et = ck.st.multi(vec![r, j], z);
            let e = g.v(ck, "e", et);
            let xt = ck.st.multi(vs.clone(), r);
            let x = g.v(ck, "x", xt);
            let y = g.v(ck, "y", xt);
            let t = ck.st.ty(Ty::Eqv(xt, x, y));
            g.v(ck, "k", t);
            let ij = ck.slot(j)?;
            let l = ck.mcomp_canon(vec![e, x, ij])?;
            let rr = ck.mcomp_canon(vec![e, y, ij])?;
            ck.eqv_of(l, rr)
        })?;
        let mut args = vs;
        args.extend([j, z, r, e, x, y, k]);
        self.coh_at(h, args)
    }

    /// WE : (k⁻¹) ▹ υ ≡ (k ▹ υ)⁻¹
    fn acc_we(&mut self, k: TmId, um: TmId) -> R<TmId> {
        let ut = self.infer(um)?;
        let (vs, t0) = self.io(ut)?;
        let (mt, a, b) = self.eq_ends(k)?;
        let (_, _, z) = self.arr_parts(mt, "WE")?;
        let n = vs.len();
        let h = self.mf_head(&format!("acc_we{}", n), &mut |ck, g| {
            let st = ck.st.star;
            let vs = ck.objs_n(g, n, "V");
            let t0 = g.v(ck, "T0", st);
            let ut = ck.st.multi(vs.clone(), t0);
            let um = g.v(ck, "um", ut);
            let z = g.v(ck, "Z", st);
            let mt = ck.st.arr(st, t0, z);
            let a = g.v(ck, "a", mt);
            let b = g.v(ck, "b", mt);
            let t = ck.st.ty(Ty::Eqv(mt, a, b));
            let k = g.v(ck, "k", t);
            let ks = ck.esym1(k)?;
            let l = ck.eqv_whisk_pub(ks, &[um])?;
            let w = ck.eqv_whisk_pub(k, &[um])?;
            let r = ck.esym1(w)?;
            ck.eqv_of(l, r)
        })?;
        let mut args = vs;
        args.extend([t0, um, z, a, b, k]);
        self.coh_at(h, args)
    }

    /// ETC : etr(p, q) ≡ etr(p′, q′) from P : p ≡ p′, Q : q ≡ q′ (multimaps)
    fn acc_etc(&mut self, pp: TmId, qq: TmId) -> R<TmId> {
        let (_, p, _) = self.eq_ends(pp)?;
        let (_, q, _) = self.eq_ends(qq)?;
        let (mt, a, b) = self.eq_ends(p)?;
        let (_, _, c) = self.eq_ends(q)?;
        let (_, p2) = { let (_, _, p2) = self.eq_ends(pp)?; ((), p2) };
        let (_, q2) = { let (_, _, q2) = self.eq_ends(qq)?; ((), q2) };
        let (ws, z) = self.io(mt)?;
        let n = ws.len();
        let h = self.mf_head(&format!("acc_etc{}", n), &mut |ck, g| {
            let (_, _, mt) = ck.gmaps(g, n);
            let a = g.v(ck, "a", mt);
            let b = g.v(ck, "b", mt);
            let t = ck.st.ty(Ty::Eqv(mt, a, b));
            let p = g.v(ck, "p", t);
            let p2 = g.v(ck, "p2", t);
            let tp = ck.st.ty(Ty::Eqv(t, p, p2));
            g.v(ck, "P", tp);
            let c = g.v(ck, "c", mt);
            let t = ck.st.ty(Ty::Eqv(mt, b, c));
            let q = g.v(ck, "q", t);
            let q2 = g.v(ck, "q2", t);
            let tq = ck.st.ty(Ty::Eqv(t, q, q2));
            g.v(ck, "Q", tq);
            let l = ck.etr_any(p, q)?;
            let r = ck.etr_any(p2, q2)?;
            ck.eqv_of(l, r)
        })?;
        let mut args = ws;
        args.extend([z, a, b, p, p2, pp, c, q, q2, qq]);
        self.coh_at(h, args)
    }

    /// G1 : etr(h⁻¹, a⁻¹) ≡ b⁻¹ from T : etr(a⁻¹, b) ≡ h (multimaps)
    fn acc_g1(&mut self, tt: TmId) -> R<TmId> {
        let (_, l, hh) = self.eq_ends(tt)?;
        let (eas, b) = self.etr_parts(l)?;
        let a = self.esym_arg_pub(eas)?;
        let (mt, x, y) = self.eq_ends(a)?;
        let (_, _, z) = self.eq_ends(b)?;
        let (ws, c) = self.io(mt)?;
        let n = ws.len();
        let h = self.mf_head(&format!("acc_g1{}", n), &mut |ck, g| {
            let (_, _, mt) = ck.gmaps(g, n);
            let x = g.v(ck, "x", mt);
            let y = g.v(ck, "y", mt);
            let t = ck.st.ty(Ty::Eqv(mt, x, y));
            let a = g.v(ck, "a", t);
            let z = g.v(ck, "z", mt);
            let t = ck.st.ty(Ty::Eqv(mt, x, z));
            let b = g.v(ck, "b", t);
            let t = ck.st.ty(Ty::Eqv(mt, y, z));
            let h = g.v(ck, "h", t);
            let eas = ck.esym1(a)?;
            let l = ck.etr_any(eas, b)?;
            let tt = ck.eqv_of(l, h)?;
            g.v(ck, "T", tt);
            let hs = ck.esym1(h)?;
            let lhs = ck.etr_any(hs, eas)?;
            let rhs = ck.esym1(b)?;
            ck.eqv_of(lhs, rhs)
        })?;
        let mut args = ws;
        args.extend([c, x, y, a, z, b, hh, tt]);
        self.coh_at(h, args)
    }

    /// H0P : etr(etr(ke⁻¹, E(z)⁻¹), Z(z)) ≡ H⁻¹ over ac_tunit's context, H
    /// that head's instance (a pure coherence)
    fn acc_h0p(&mut self, hh: TmId) -> R<TmId> {
        let Tm::Coh(th, targs) = self.st.tmd(hh).clone() else { return Err("internal: H0P".into()) };
        let n = targs.len() - 14;
        let h = self.mf_head(&format!("acc_h0p{}", n), &mut |ck, g| {
            let star = ck.st.star;
            let v: Vec<TmId> = (0..n).map(|i| g.v(ck, &format!("V{}", i), star)).collect();
            let j = g.v(ck, "J", star);
            let zz = g.v(ck, "Z", star);
            let t0 = g.v(ck, "T0", star);
            let r = g.v(ck, "R", star);
            let ut = ck.st.multi(v.clone(), t0);
            let u = g.v(ck, "u", ut);
            let gt = ck.st.arr(star, t0, r);
            let g0 = g.v(ck, "g", gt);
            let et = ck.st.multi(vec![r, j], zz);
            let e = g.v(ck, "e", et);
            let mpt = ck.st.multi(v.clone(), r);
            let mp = g.v(ck, "mp", mpt);
            let gu = ck.mcomp_canon(vec![g0, u])?;
            let gbt = ck.st.ty(Ty::Eqv(mpt, gu, mp));
            let gb = g.v(ck, "gb", gbt);
            let at = ck.st.multi([v.clone(), vec![j]].concat(), zz);
            let a = g.v(ck, "A", at);
            let ij = ck.slot(j)?;
            let emp = ck.mcomp_canon(vec![e, mp, ij])?;
            let rct = ck.st.ty(Ty::Eqv(at, emp, a));
            let rc = g.v(ck, "rc", rct);
            let pt = ck.st.multi(vec![], j);
            let zp = g.v(ck, "z", pt);
            let bt = ck.st.multi(v.clone(), zz);
            let b = g.v(ck, "b", bt);
            let az = ck.plug(a, &v, &[zp])?;
            let ket = ck.st.ty(Ty::Eqv(bt, az, b));
            let ke = g.v(ck, "ke", ket);
            let hi = ck.coh_at(th, vec![v.clone(), vec![j, zz, t0, r, u, g0, e, mp, gb, a, rc, zp, b, ke]].concat())?;
            let m = ck.mcomp_canon(vec![e, g0, ij])?;
            let e1 = ck.acc_e1(e, g0, u)?;
            let e2 = ck.acc_e2(e, gb)?;
            let e12 = ck.etr_any(e1, e2)?;
            let ee = ck.etr_any(e12, rc)?;
            let e0 = ck.acs_wz_pub(ee, &v, zp)?;
            let z0 = ck.acc_zx(u, m, zp)?;
            let kes = ck.esym1(ke)?;
            let e0s = ck.esym1(e0)?;
            let p1 = ck.etr_any(kes, e0s)?;
            let lhs = ck.etr_any(p1, z0)?;
            let rhs = ck.esym1(hi)?;
            ck.eqv_of(lhs, rhs)
        })?;
        self.coh_at(h, targs)
    }

    /// Cut-β : υ_m ◃ Cut(s) ≡ mv(s, β_b⁻¹, β_c⁻¹)
    pub(crate) fn acc_cutbeta(&mut self, tb: StructureId, s: TmId) -> R<TmId> {
        let (cut, m, k0, k1) = self.ac_cut(tb, s)?;
        let (_, b, c) = self.cell_of(s)?;
        let bi = self.interval()?;
        let ups: Vec<TmId> = (1..=3).map(|x| self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]))).collect();
        let ii = ups[2];
        let ut = self.sig_upsilon(tb)?;
        let (tcar, um) = (ut[0], ut[1]);
        let umt = self.infer(um)?;
        let (vs, _) = self.io(umt)?;
        let it = self.slot(tcar)?;
        let mi = self.mcomp_canon(vec![m, it, ii])?;
        self.infer(mi)?;
        // the two (unit)s and H's
        let mut tus = vec![];
        let mut hhs = vec![];
        for k in [k0, k1] {
            let tu = self.esym_arg_pub(k)?;
            let Tm::Sg(SgK::Unit(_), _, a) = self.st.tmd(tu).clone() else { return Err("internal: Cut-β".into()) };
            let (_, hh) = self.etr_parts(a[3])?;
            tus.push(tu);
            hhs.push(hh);
        }
        let Tm::Coh(_, ta) = self.st.tmd(hhs[0]).clone() else { return Err("internal: Cut-β".into()) };
        let nn = ta.len() - 14;
        let (g0, ev, gb, a, rc) = (ta[nn + 5], ta[nn + 6], ta[nn + 8], ta[nn + 9], ta[nn + 10]);
        // S1 : υ ◃ Cut ≡ mv(υ ◃ M(1, i), κ₀ ▹ υ, κ₁ ▹ υ)
        let s1 = self.acc_wmv(um, mi, k0, k1)?;
        // υ ◃ M(1, i) ≡ mv(N(1⃗, i), Z₀, Z₁)
        let s2 = self.acc_zev(um, m, ii)?;
        // E : N ≡ A, then N(1⃗, i) ≡ mv(A(1⃗, i), E₀⁻¹, E₁⁻¹)
        let e1 = self.acc_e1(ev, g0, um)?;
        let e2 = self.acc_e2(ev, gb)?;
        let e12 = self.etr_any(e1, e2)?;
        let ee = self.etr_any(e12, rc)?;
        let cc = self.acc_cc(ee, &vs, ii)?;
        let n_a = self.acc_mvi(cc)?;
        // A(1⃗, i) ≡ mv(s, κ₀(A)⁻¹, κ₁(A)⁻¹)
        let kia = self.acs_sg_pub(SgK::ArrKi, vec![b, c, s])?;
        let a_s = self.acc_mvi(kia)?;
        let (_, _, na_r) = self.eq_ends(n_a)?;
        let Tm::Coh(_, nar) = self.st.tmd(na_r).clone() else { return Err("internal: Cut-β".into()) };
        let (e0s, e1s) = (nar[nar.len() - 5], nar[nar.len() - 2]);
        let c1 = self.acs_mvcong_pub(a_s, e0s, e1s)?;
        let (_, _, c1r) = self.eq_ends(c1)?;
        let Tm::Coh(_, c1a) = self.st.tmd(c1r).clone() else { return Err("internal: Cut-β".into()) };
        let inner = c1a[c1a.len() - 1];
        let Tm::Coh(_, ia) = self.st.tmd(inner).clone() else { return Err("internal: Cut-β".into()) };
        let (sx, ka, kb) = (ia[ia.len() - 1], ia[ia.len() - 5], ia[ia.len() - 2]);
        let c2 = self.acc_mvmv(sx, ka, kb, e0s, e1s)?;
        let n_s = self.mf_chain(vec![n_a, c1, c2])?; // N(1⃗, i) ≡ mv(s, P, Q)
        let (_, _, z_r) = self.eq_ends(s2)?;
        let Tm::Coh(_, zr) = self.st.tmd(z_r).clone() else { return Err("internal: Cut-β".into()) };
        let (z0, z1) = (zr[zr.len() - 5], zr[zr.len() - 2]);
        let c3 = self.acs_mvcong_pub(n_s, z0, z1)?;
        let (_, _, nsr) = self.eq_ends(n_s)?;
        let Tm::Coh(_, nsa) = self.st.tmd(nsr).clone() else { return Err("internal: Cut-β".into()) };
        let (pp, qq) = (nsa[nsa.len() - 5], nsa[nsa.len() - 2]);
        let c4 = self.acc_mvmv(s, pp, qq, z0, z1)?;
        let wmi = self.mf_chain(vec![s2, c3, c4])?; // υ ◃ M(1, i) ≡ mv(s, P′, Q′)
        let (_, _, s1r) = self.eq_ends(s1)?;
        let Tm::Coh(_, s1a) = self.st.tmd(s1r).clone() else { return Err("internal: Cut-β".into()) };
        let (w0, w1) = (s1a[s1a.len() - 5], s1a[s1a.len() - 2]);
        let c5 = self.acs_mvcong_pub(wmi, w0, w1)?;
        let (_, _, wr) = self.eq_ends(wmi)?;
        let Tm::Coh(_, wa) = self.st.tmd(wr).clone() else { return Err("internal: Cut-β".into()) };
        let (p2, q2) = (wa[wa.len() - 5], wa[wa.len() - 2]);
        let c6 = self.acc_mvmv(s, p2, q2, w0, w1)?;
        // the ≡'s are T's β's
        let mut rs = vec![];
        for q in 0..2 {
            let h0p = self.acc_h0p(hhs[q])?;
            let we = self.acc_we(tus[q], um)?;
            let etc = self.acc_etc(h0p, we)?;
            let tk = self.ac_tlk(tb, tus[q])?;
            let g1 = self.acc_g1(tk)?;
            rs.push(self.mf_etr(etc, g1)?);
        }
        let c7 = self.acc_mvc2(s, rs[0], rs[1])?;
        let _ = (a, cut);
        self.mf_chain(vec![s1, c5, c6, c7])
    }
}
