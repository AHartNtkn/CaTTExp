//! betaC at an arrow entry of a cone with arrows (slice 2, gap (a); plan in
//! `notes/checker-lim-mu-retirement.md`). The type is `betacl.rs`'s
//! path_B ⇛ path_A with the cone formers in place of the old ones.

use std::collections::HashMap;
use crate::check::Checker;
use crate::syntax::*;

type R<T> = Result<T, String>;

pub(crate) struct AcBcaTy {
    pub path_b: TmId,
    pub path_a: TmId,
}

impl Checker {
    /// (path_B, path_A) at the arrow entry g (1-based entry index) of the
    /// cone b, for cones c, c′ and components m (apex entry left out)
    pub(crate) fn ac_bca_type(&mut self, b: BrepId, w: TmId, c: &[TmId], c2: &[TmId], m: &[TmId], g: usize) -> R<AcBcaTy> {
        self.betacl_lib()?;
        let (xi, yi, theta) = self.ac_arrow_ends(b, g)?;
        let bu = self.sig_upsilon(b)?;
        let (pif, pix, piy) = (bu[g], bu[xi], bu[yi]);
        let mut sg1 = vec![w];
        sg1.extend_from_slice(c);
        let mut sg2 = vec![w];
        sg2.extend_from_slice(c2);
        let l1 = self.st.tm(Tm::Sg(SgK::Lift(0), b, sg1.clone()));
        let l2 = self.st.tm(Tm::Sg(SgK::Lift(0), b, sg2.clone()));
        self.infer(l1)?;
        self.infer(l2)?;
        let aa = self.ac_lamc(b, w, c, c2, m)?;
        let e = self.cone_beta_eq(b, &sg2, xi)?;
        let b2x = self.coh_abs(e)?;
        let e = self.cone_beta_eq(b, &sg1, xi)?;
        let b1x = self.coh_abs(e)?;
        let e = self.cone_beta_eq(b, &sg2, yi)?;
        let b2y = self.coh_abs(e)?;
        let e = self.cone_beta_eq(b, &sg1, yi)?;
        let b1y = self.coh_abs(e)?;
        let e = self.ac_beta_arrow(b, &sg1, g)?;
        let b1f = self.coh_abs(e)?;
        let e = self.ac_beta_arrow(b, &sg2, g)?;
        let b2f = self.coh_abs(e)?;
        let e = self.ac_betac_leg(b, w, c, c2, m, xi)?;
        let bcx = self.coh_abs(e)?;
        let e = self.ac_betac_leg(b, w, c, c2, m, yi)?;
        let bcy = self.coh_abs(e)?;
        let (mx, my, mf) = (m[xi - 1], m[yi - 1], m[g - 1]);
        let (c1f, c2f) = (c[g - 1], c2[g - 1]);
        let v = |ck: &mut Checker, xs: &[TmId]| -> R<TmId> {
            let mut acc = *xs.last().unwrap();
            for x in xs[..xs.len() - 1].iter().rev() {
                acc = ck.comp(*x, acc)?;
            }
            Ok(acc)
        };
        let l1pif = self.whisk_l(l1, pif)?;
        let l2pif = self.whisk_l(l2, pif)?;
        let a2 = self.assoc_r(l2, pix, theta)?;
        let a1 = self.assoc_r(l1, pix, theta)?;
        let b2xt = self.whisk_r(b2x, theta)?;
        let b1xt = self.whisk_r(b1x, theta)?;
        let aapy = self.whisk_r(aa, piy)?;
        let mxt = self.whisk_r(mx, theta)?;
        let rest = self.comp(a2, b2xt)?;
        let ich = self.lib_app("bcl_ich", &[aa, pif])?;
        let p1 = self.lib_app("bcl_wr3v", &[ich, rest])?;
        let p2 = self.lib_app("bcl_brk1", &[aapy, l2pif, a2, b2xt])?;
        let p3 = self.lib_app("bcl_wl3", &[aapy, b2f])?;
        let p4 = self.lib_app("bcl_va", &[aapy, b2y, c2f])?;
        let p5 = self.lib_app("bcl_wr3v", &[bcy, c2f])?;
        let p6 = self.lib_app("bcl_va'", &[b1y, my, c2f])?;
        let path_b = v(self, &[p1, p2, p3, p4, p5, p6])?;
        let pxt = self.comp(pix, theta)?;
        let aapxt = self.whisk_r(aa, pxt)?;
        let q1 = self.lib_app("bcl_brk2", &[l1pif, aapxt, a2, b2xt])?;
        let an = self.lib_app("bcl_anat", &[aa, pix, theta])?;
        let q2 = self.lib_app("bcl_mid3", &[l1pif, an, b2xt])?;
        let aapx = self.whisk_r(aa, pix)?;
        let aapxt2 = self.whisk_r(aapx, theta)?;
        let q3 = self.lib_app("bcl_brk3", &[l1pif, a1, aapxt2, b2xt])?;
        let w1 = self.lib_app("bcl_wrv'", &[aapx, b2x, theta])?;
        let w2 = self.lib_app("bcl_wr3", &[bcx, theta])?;
        let w3 = self.lib_app("bcl_wrv", &[b1x, mx, theta])?;
        let ww = v(self, &[w1, w2, w3])?;
        let q4 = self.lib_app("bcl_lst3", &[l1pif, a1, ww])?;
        let q5 = self.lib_app("bcl_brk4", &[l1pif, a1, b1xt, mxt])?;
        let q6 = self.lib_app("bcl_wr3v", &[b1f, mxt])?;
        let q7 = self.lib_app("bcl_va'", &[b1y, c1f, mxt])?;
        let q8 = self.lib_app("bcl_wl3", &[b1y, mf])?;
        let path_a = v(self, &[q1, q2, q3, q4, q5, q6, q7, q8])?;
        let tb = self.infer(path_b)?;
        let ta = self.infer(path_a)?;
        if tb != ta {
            return Err(format!("internal: betaC at an arrow: the two paths have types {} and {}", self.pp_ty(tb), self.pp_ty(ta)));
        }
        Ok(AcBcaTy { path_b, path_a })
    }
}

impl Checker {
    /// PA : mv(x(k₀) ; t(e), Z(p, k₀), Z(q, k₁)) ≡ (F(k₀) ◃ π) ; (F(e) ▹ q) for x := F ◃ π, t := F ; q
    /// (src = true), or s(e) ; x(k₁) ≡ (F(e) ▹ p) ; (F(k₁) ◃ π) (src = false),
    /// for F : (W⃗, K ▸ L), π : p → q between maps L → B, e : k₀ → k₁ in K
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn abc_pa(&mut self, ws: &[TmId], kk: TmId, k0: TmId, k1: TmId, e: TmId, f: TmId, pi: TmId, src: bool) -> R<TmId> {
        let n = ws.len();
        let h = self.mf_head(&format!("abc_pa{}{}", n, if src { "s" } else { "t" }), &mut |ck, gn| {
            let st = ck.st.star;
            let ws = ck.objs_n(gn, n, "W");
            let kk = gn.v(ck, "K", st);
            let (k0, k1, e) = ck.points(gn, kk, "k");
            let ll = gn.v(ck, "L", st);
            let ft = ck.st.multi([ws.clone(), vec![kk]].concat(), ll);
            let f = gn.v(ck, "F", ft);
            let b = gn.v(ck, "B", st);
            let pt = ck.st.arr(st, ll, b);
            let p = gn.v(ck, "p", pt);
            let q = gn.v(ck, "q", pt);
            let pit = ck.st.arr(pt, p, q);
            let pi = gn.v(ck, "pi", pit);
            let (l, r) = ck.abc_pa_sides(&ws, k0, k1, e, f, p, q, pi, src)?;
            ck.eqv_of(l, r)
        })?;
        let (ft, _, _) = (self.infer(f)?, 0, 0);
        let (_, ll) = self.io(ft)?;
        let (pt, p, q) = self.cell_of(pi)?;
        let (_, _, b) = self.arr_parts(pt, "PA")?;
        let mut args = ws.to_vec();
        args.extend([kk, k0, k1, e, ll, f, b, p, q, pi]);
        self.coh_at(h, args)
    }

    #[allow(clippy::too_many_arguments)]
    fn abc_pa_sides(&mut self, ws: &[TmId], k0: TmId, k1: TmId, e: TmId, f: TmId, p: TmId, q: TmId, pi: TmId, src: bool) -> R<(TmId, TmId)> {
        let x = self.mcomp_canon(vec![pi, f])?;
        self.infer(x)?;
        let fe = self.plug(f, ws, &[e])?;
        let za = self.adf_za(f, p, ws, k0)?;
        let zb = self.adf_za(f, q, ws, k1)?;
        if src {
            let t = self.mcomp_canon(vec![q, f])?;
            let xk = self.plug(x, ws, &[k0])?;
            let te = self.plug(t, ws, &[e])?;
            let l0 = self.vc(xk, te)?;
            let l = self.mv(l0, za, zb)?;
            let fk = self.plug(f, ws, &[k0])?;
            let a = self.whisk_l(fk, pi)?;
            let bq = self.whisk_r(fe, q)?;
            Ok((l, self.vc(a, bq)?))
        } else {
            let s = self.mcomp_canon(vec![p, f])?;
            let se = self.plug(s, ws, &[e])?;
            let xk = self.plug(x, ws, &[k1])?;
            let l0 = self.vc(se, xk)?;
            let l = self.mv(l0, za, zb)?;
            let bp = self.whisk_r(fe, p)?;
            let fk = self.plug(f, ws, &[k1])?;
            let a = self.whisk_l(fk, pi)?;
            Ok((l, self.vc(bp, a)?))
        }
    }

    /// L2 : ich(F(e), π) ≡ mv2(Z(p, k₀), Z(q, k₁), PA_s, PA_t; sqa(F ◃ π, e))
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn abc_ich_sqa(&mut self, ws: &[TmId], kk: TmId, k0: TmId, k1: TmId, e: TmId, f: TmId, pi: TmId) -> R<TmId> {
        self.betacl_lib()?;
        let n = ws.len();
        let h = self.mf_head(&format!("abc_ich_sqa{}", n), &mut |ck, gn| {
            let st = ck.st.star;
            let ws = ck.objs_n(gn, n, "W");
            let kk = gn.v(ck, "K", st);
            let (k0, k1, e) = ck.points(gn, kk, "k");
            let ll = gn.v(ck, "L", st);
            let ft = ck.st.multi([ws.clone(), vec![kk]].concat(), ll);
            let f = gn.v(ck, "F", ft);
            let b = gn.v(ck, "B", st);
            let pt = ck.st.arr(st, ll, b);
            let p = gn.v(ck, "p", pt);
            let q = gn.v(ck, "q", pt);
            let pit = ck.st.arr(pt, p, q);
            let pi = gn.v(ck, "pi", pit);
            let fe = ck.plug(f, &ws, &[e])?;
            let l = ck.lib_app("bcl_ich", &[fe, pi])?;
            let x = ck.mcomp_canon(vec![pi, f])?;
            let s = ck.mcomp_canon(vec![p, f])?;
            let t = ck.mcomp_canon(vec![q, f])?;
            let sq = ck.sqa_at(&ws, kk, b, s, t, x, k0, k1, e)?;
            let ka = ck.abc_pa(&ws, kk, k0, k1, e, f, pi, true)?;
            let kb = ck.abc_pa(&ws, kk, k0, k1, e, f, pi, false)?;
            let za = ck.adf_za(f, p, &ws, k0)?;
            let zb = ck.adf_za(f, q, &ws, k1)?;
            let r = ck.mv2_at(za, zb, ka, kb, sq)?;
            ck.eqv_of(l, r)
        })?;
        let ft = self.infer(f)?;
        let (_, ll) = self.io(ft)?;
        let (pt, p, q) = self.cell_of(pi)?;
        let (_, _, b) = self.arr_parts(pt, "L2")?;
        let mut args = ws.to_vec();
        args.extend([kk, k0, k1, e, ll, f, b, p, q, pi]);
        self.coh_at(h, args)
    }
}

impl Checker {
    /// the context of L1: X : f → g between (W⃗ ▸ L), ka : f ≡ f2,
    /// kb : g ≡ g2, π : p → q between maps L → B
    fn abc_l1_ctx(&mut self, gn: &mut crate::grpd::Gen, n: usize) -> R<[TmId; 8]> {
        let st = self.st.star;
        let ws = self.objs_n(gn, n, "W");
        let ll = gn.v(self, "L", st);
        let mt = self.st.multi(ws, ll);
        let f = gn.v(self, "f", mt);
        let f2 = gn.v(self, "f2", mt);
        let t = self.st.ty(Ty::Eqv(mt, f, f2));
        let ka = gn.v(self, "ka", t);
        let g = gn.v(self, "g", mt);
        let g2 = gn.v(self, "g2", mt);
        let t = self.st.ty(Ty::Eqv(mt, g, g2));
        let kb = gn.v(self, "kb", t);
        let xt = self.st.arr(mt, f, g);
        let x = gn.v(self, "x", xt);
        let b = gn.v(self, "B", st);
        let pt = self.st.arr(st, ll, b);
        let p = gn.v(self, "p", pt);
        let q = gn.v(self, "q", pt);
        let pit = self.st.arr(pt, p, q);
        let pi = gn.v(self, "pi", pit);
        Ok([x, ka, kb, pi, f, g, p, q])
    }

    fn abc_l1_args(&mut self, x: TmId, ka: TmId, kb: TmId, pi: TmId) -> R<Vec<TmId>> {
        let (mt, f, f2) = self.eq_ends(ka)?;
        let (_, g, g2) = self.eq_ends(kb)?;
        let (ins, ll) = self.io(mt)?;
        let (pt, p, q) = self.cell_of(pi)?;
        let (_, _, b) = self.arr_parts(pt, "L1")?;
        let mut a = ins;
        a.extend([ll, f, f2, ka, g, g2, kb, x, b, p, q, pi]);
        Ok(a)
    }

    /// L1s : mv((f ◃ π) ; (x ▹ q), ka ▹ p, kb ▹ q) ≡ (f2 ◃ π) ; (mv(x) ▹ q)
    /// (src), or mv((x ▹ p) ; (g ◃ π), …) ≡ (mv(x) ▹ p) ; (g2 ◃ π)
    pub(crate) fn abc_l1k(&mut self, x: TmId, ka: TmId, kb: TmId, pi: TmId, src: bool) -> R<TmId> {
        let (mt, _, _) = self.eq_ends(ka)?;
        let n = self.io(mt)?.0.len();
        let h = self.mf_head(&format!("abc_l1k{}{}", n, if src { "s" } else { "t" }), &mut |ck, gn| {
            let [x, ka, kb, pi, f, g, p, q] = ck.abc_l1_ctx(gn, n)?;
            let (_, _, f2) = ck.eq_ends(ka)?;
            let (_, _, g2) = ck.eq_ends(kb)?;
            let mx = ck.mv(x, ka, kb)?;
            let (l0, r) = if src {
                let a = ck.whisk_l(f, pi)?;
                let bq = ck.whisk_r(x, q)?;
                let a2 = ck.whisk_l(f2, pi)?;
                let bq2 = ck.whisk_r(mx, q)?;
                (ck.vc(a, bq)?, ck.vc(a2, bq2)?)
            } else {
                let bp = ck.whisk_r(x, p)?;
                let a = ck.whisk_l(g, pi)?;
                let bp2 = ck.whisk_r(mx, p)?;
                let a2 = ck.whisk_l(g2, pi)?;
                (ck.vc(bp, a)?, ck.vc(bp2, a2)?)
            };
            let kf = ck.cone_apl_pub(ka, p)?;
            let kg = ck.cone_apl_pub(kb, q)?;
            let l = ck.mv(l0, kf, kg)?;
            ck.eqv_of(l, r)
        })?;
        let args = self.abc_l1_args(x, ka, kb, pi)?;
        self.coh_at(h, args)
    }

    /// L1 : ich(mv(x, ka, kb), π) ≡ mv2(ka ▹ p, kb ▹ q, L1s, L1t; ich(x, π))
    pub(crate) fn abc_l1(&mut self, x: TmId, ka: TmId, kb: TmId, pi: TmId) -> R<TmId> {
        self.betacl_lib()?;
        let (mt, _, _) = self.eq_ends(ka)?;
        let n = self.io(mt)?.0.len();
        let h = self.mf_head(&format!("abc_l1_{}", n), &mut |ck, gn| {
            let [x, ka, kb, pi, _, _, p, q] = ck.abc_l1_ctx(gn, n)?;
            let mx = ck.mv(x, ka, kb)?;
            let l = ck.lib_app("bcl_ich", &[mx, pi])?;
            let i0 = ck.lib_app("bcl_ich", &[x, pi])?;
            let kf = ck.cone_apl_pub(ka, p)?;
            let kg = ck.cone_apl_pub(kb, q)?;
            let ks = ck.abc_l1k(x, ka, kb, pi, true)?;
            let kt = ck.abc_l1k(x, ka, kb, pi, false)?;
            let r = ck.mv2_at(kf, kg, ks, kt, i0)?;
            ck.eqv_of(l, r)
        })?;
        let args = self.abc_l1_args(x, ka, kb, pi)?;
        self.coh_at(h, args)
    }
}

impl Checker {
    /// the forward chain at the arrow entry g: ich(Φ, π_g) ≡ … (in progress)
    pub(crate) fn abc_fwd(&mut self, b: BrepId, w: TmId, c: &[TmId], c2: &[TmId], m: &[TmId], g: usize) -> R<String> {
        let lp = self.ac_lamc_parts(b, w, c, c2, m)?;
        let bi = self.interval()?;
        let icar = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        let ups: Vec<TmId> = (1..=3).map(|x| self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]))).collect();
        let bu = self.sig_upsilon(b)?;
        let pig = bu[g];
        let ws = lp.ws.clone();
        let (kap0, kap1) = (lp.ends[0].3, lp.ends[1].3);
        let s1 = self.abc_l1(lp.ci, kap0, kap1, pig)?;
        let sig = self.mcomp_canon(vec![lp.l2, lp.um])?;
        let s2 = self.abc_ich_sqa(&ws, icar, ups[0], ups[1], ups[2], sig, pig)?;
        let xp = self.ac_det_conj(b, &lp.sgt, g)?;
        let e1 = self.abc_as(lp.um, lp.l2, pig)?;
        let (_, _, cj) = self.eq_ends(xp)?;
        let (ke, ag, ke2) = self.ac_conj_parts(cj)?;
        let cm = self.abc_cm(ke, ag, ke2)?;
        let xpm = self.mf_etr(xp, cm)?;
        // â_g = mv(Cut(σ_f), refl, u), then Cut-β
        // 1 ◃ â_g ≡ mv(â_g, λ⁻¹, λ⁻¹)
        let ag1 = ag;
        let Tm::Coh(_, wa) = self.st.tmd(ag1).clone() else { return Err("internal: 1 ◃ â_g".into()) };
        let ag = *wa.last().unwrap();
        if ag != lp.sgt[g] { return Err(format!("â_g differs: {}", self.ppr(ag))); }
        let ul = self.abc_ul(ag)?;
        let uli = self.acc_mvi(ul)?;
        let (_, _, ulr) = self.eq_ends(uli)?;
        let Tm::Coh(_, ula) = self.st.tmd(ulr).clone() else { return Err("internal: UL".into()) };
        let (l0, l1) = (ula[ula.len() - 5], ula[ula.len() - 2]);
        let u2 = self.acs_mvcong_pub(uli, ke, ke2)?;
        let u3 = self.acc_mvmv(ag, l0, l1, ke, ke2)?;
        let xpm = self.mf_chain(vec![xpm, u2, u3])?;
        let (_, _, xr) = self.eq_ends(xpm)?;
        let Tm::Coh(_, xa) = self.st.tmd(xr).clone() else { return Err("internal: X".into()) };
        let (ke, ke2) = (xa[xa.len() - 5], xa[xa.len() - 2]);
        let e2 = self.abc_wle(lp.um, xpm)?;
        let e3 = self.acc_wmv(lp.um, ag, ke, ke2)?;
        let Tm::Coh(_, aa) = self.st.tmd(ag).clone() else { return Err("internal: â_g".into()) };
        let (cut, rf, uu) = (aa[aa.len() - 1], aa[aa.len() - 5], aa[aa.len() - 2]);
        let (_, _, e3r) = self.eq_ends(e3)?;
        let Tm::Coh(_, e3a) = self.st.tmd(e3r).clone() else { return Err("internal: E3".into()) };
        let (w0, w1) = (e3a[e3a.len() - 5], e3a[e3a.len() - 2]);
        let e4a = self.acc_wmv(lp.um, cut, rf, uu).map_err(|x| format!("[e4a] {}", x))?;
        let e4 = self.acs_mvcong_pub(e4a, w0, w1).map_err(|x| format!("[e4] {}", x))?;
        let (_, _, e4ar) = self.eq_ends(e4a)?;
        let Tm::Coh(_, e4aa) = self.st.tmd(e4ar).clone() else { return Err("internal: E4".into()) };
        let (v0, v1, wcut) = (e4aa[e4aa.len() - 5], e4aa[e4aa.len() - 2], e4aa[e4aa.len() - 1]);
        let e5 = self.acc_mvmv(wcut, v0, v1, w0, w1).map_err(|x| format!("[e5] {}", x))?;
        let mut wsi = ws.clone();
        wsi.push(icar);
        let (tb, _, _) = self.ac_tsig(&wsi)?;
        let (xi, yi, th) = self.ac_arrow_ends(b, g)?;
        let sgm = self.ac_sigma(th, m[xi - 1], m[yi - 1], c[g - 1], c2[g - 1], m[g - 1])?;
        let cb = self.acc_cutbeta(tb, sgm.cell).map_err(|x| format!("[cb] {}", x))?;
        let (_, _, e5r) = self.eq_ends(e5)?;
        let Tm::Coh(_, e5a) = self.st.tmd(e5r).clone() else { return Err("internal: E5".into()) };
        let (y0, y1) = (e5a[e5a.len() - 5], e5a[e5a.len() - 2]);
        let e6 = self.acs_mvcong_pub(cb, y0, y1).map_err(|x| format!("[e6] {}", x))?;
        let (_, _, cbr) = self.eq_ends(cb)?;
        let Tm::Coh(_, cba) = self.st.tmd(cbr).clone() else { return Err("internal: Cut-β".into()) };
        let (sf, z0, z1) = (cba[cba.len() - 1], cba[cba.len() - 5], cba[cba.len() - 2]);
        let e7 = self.acc_mvmv(sf, z0, z1, y0, y1).map_err(|x| format!("[e7] {}", x))?;
        let ee = self.mf_chain(vec![e1, e2, e3, e4, e5, e6, e7])?;
        // x1 ≡ mv(σ_f, Ka ; ap⁻¹, Kb ; aq⁻¹)
        let ei = self.acc_mvi(ee).map_err(|x| format!("[mvi] {}", x))?;
        let (_, _, eir) = self.eq_ends(ei)?;
        let Tm::Coh(_, eia) = self.st.tmd(eir).clone() else { return Err("internal: E′".into()) };
        let (inner, q0, q1) = (eia[eia.len() - 1], eia[eia.len() - 5], eia[eia.len() - 2]);
        let Tm::Coh(_, ina) = self.st.tmd(inner).clone() else { return Err("internal: E′".into()) };
        let (ka0, kb0) = (ina[ina.len() - 5], ina[ina.len() - 2]);
        let mm = self.acc_mvmv(sgm.cell, ka0, kb0, q0, q1)?;
        let ef = self.mf_etr(ei, mm)?;
        let sqe = self.abc_sqe(&ws, icar, ef, ups[0], ups[1], ups[2]).map_err(|x| format!("[SQE] {}", x))?;
        // σ_f = mv(N, κ_y⁻¹, κ_x), N := M[–, i]: SQE along refl
        let rf = self.refl_any(sgm.cell)?;
        let sqe2 = self.abc_sqe(&ws, icar, rf, ups[0], ups[1], ups[2]).map_err(|x| format!("[SQE2] {}", x))?;
        // S12 : mv2(reo, reo, rvs, rvt; sqa(N, i)) ≡ M[i, –][i]
        let mm = sgm.ev[0];
        let (_, _, cc) = { let t = self.infer(mm)?; let (ins, c) = self.io(t)?; (ins, 0, c) };
        let jkc = [icar, icar, cc];
        let v = vec![ups[0], ups[1], ups[2], ups[0], ups[1], ups[2], mm];
        let hs12 = self.h_s12(ws.len())?;
        let s12 = self.coh_at(hs12, Self::gm2_args(&ws, jkc, &v)).map_err(|x| format!("[S12] {}", x))?;
        let s12i = self.abc_mv2i(s12).map_err(|x| format!("[S12 inv] {}", x))?;
        let (_, sq2l, _) = self.eq_ends(sqe2)?;
        let (_, _, sqer) = self.eq_ends(sqe)?;
        let (_, s12l, _) = self.eq_ends(s12i)?;
        // CYLMV, MVI, κᵢ(R)
        let rp = sgm.rparts.clone();
        let ev = sgm.ev.clone();
        let (cy, mi) = self.g2_cyl_mvi(&ws, icar, cc, ups[0], ups[1], ups[2], mm, ev[2], ev[1], ev[9], ev[8], rp[0], rp[6], rp[4], rp[1], rp[5], rp[2]).map_err(|x| format!("[CYLMV/MVI] {}", x))?;
        let cyi = self.abc_mv2i(cy).map_err(|x| format!("[CYLMV inv] {}", x))?;
        let mvi_r = self.mf_etr(mi, rp[3]).map_err(|x| format!("[MVI;κᵢ] {}", x))?;
        let mhi = self.abc_mvhi(mvi_r).map_err(|x| format!("[MVH inv] {}", x))?;
        let lk = |ck: &mut Checker, a: TmId, b: TmId| -> R<bool> { let (_, _, r) = ck.eq_ends(a)?; let Tm::Coh(_, aa) = ck.st.tmd(r).clone() else { return Ok(false) }; let (_, l, _) = ck.eq_ends(b)?; Ok(*aa.last().unwrap() == l) };
        let l1 = lk(self, s12i, cyi)?;
        let l2 = lk(self, cyi, mhi)?;
        let t = self.infer(mhi)?;
        let out0 = format!("CY/MVI links {} {} rr {}", l1, l2, self.pp_ty(t).len());
        let x6 = self.abc_fold(cyi, mhi).map_err(|x| format!("[fold 6] {}", x))?;
        let x5 = self.abc_fold(s12i, x6).map_err(|x| format!("[fold 5] {}", x))?;
        let x4 = self.abc_fold(sqe2, x5).map_err(|x| format!("[fold 4] {}", x))?;
        let x3 = self.abc_fold(sqe, x4).map_err(|x| format!("[fold 3] {}", x))?;
        let x2 = self.abc_fold(s2, x3).map_err(|x| format!("[fold 2] {}", x))?;
        let x1 = self.abc_fold(s1, x2).map_err(|x| format!("[fold 1] {}", x))?;
        let tx = self.infer(x1)?;
        let out0 = out0 + &format!(" FOLD {}", self.pp_ty(tx).len());
        // collapse the outer two moves as a test
        let c1 = self.abc_collapse(x1).map_err(|x| format!("[collapse] {}", x))?;
        let (_, _, cr) = self.eq_ends(c1)?;
        let Tm::Coh(_, ca) = self.st.tmd(cr).clone() else { return Err("x".into()) };
        let inner_last = *ca.last().unwrap();
        let nn = ca.len() - 14;
        let kf_of = |ck: &mut Checker, st: TmId, off: usize| -> R<TmId> {
            let (_, _, r) = ck.eq_ends(st)?;
            let Tm::Coh(_, a) = ck.st.tmd(r).clone() else { return Err("internal: a step's mv2".into()) };
            Ok(a[a.len() - 14 + off])
        };
        // kf ≡ e_y(c)⁻¹: IKA (the Ak half), then KFB
        let kfid = {
            let kfn = ca[nn + 3];
            let k1 = kf_of(self, s1, 3)?;
            let k2 = kf_of(self, s2, 3)?;
            let k3 = kf_of(self, sqe, 3)?;
            let rest = { let x = self.etr_any(k2, k1)?; self.etr_any(k3, x)? };
            let a = sgm.aks[0].clone();
            let ak = self.arr_ak_at(a[0], a[1], a[2], a[3], a[4], a[5], a[6], 0)?;
            let ak0 = self.adf_sl(ak)?;
            let (_, k, _) = self.eq_ends(ak0)?;
            let ika = self.abc_ika(&ws, icar, icar, cc, mm, ups[0], ups[0], ev[1], ev[3], sgm.ky, k, ak0, rest).map_err(|x| format!("[IKA] {}", x))?;
            let (_, il, _) = self.eq_ends(ika)?;
            if il != kfn {
                return Err("internal: IKA's left end is not kf".into());
            }
            let el = self.cone_beta_eq(b, &lp.sgt.clone(), yi)?;
            let beta = lp.tl[yi].ok_or("internal: β_y")?.1;
            let mut sg1 = vec![w];
            sg1.extend_from_slice(c);
            let ej = self.cone_beta_eq(b, &sg1, yi)?;
            let (k0, e0, bf0, _) = lp.ends[0].clone();
            let lk0 = self.ac_lk(b, &sg1, k0, &e0, &bf0, yi)?;
            let lk = self.adf_sl(lk0)?;
            let (_, _, lkr) = self.eq_ends(lk)?;
            let (upi, _) = self.etr_parts(lkr)?;
            let uu = self.cone_apl_arg(upi)?;
            let mut lv = vec![];
            self.abc_etr_factors(el, &mut lv);
            if lv.len() != 3 {
                return Err("internal: e_L's shape".into());
            }
            let v1 = self.esym_arg_pub(lv[0])?;
            let kfb = self.abc_kfb(lp.um, lp.l2, bu[yi], &ws, ups[0], [v1, lv[1], lv[2]], beta, k, uu, ej, lk).map_err(|x| format!("[KFB] {}", x))?;
            self.mf_etr(ika, kfb)?
        };
        // kg ≡ thz(κ₁(p_x))⁻¹ ; REST: IKG (Ak at U₁ and at U_θ)
        let kgi = {
            let kgn = ca[nn + 6];
            let k1 = kf_of(self, s1, 6)?;
            let k2 = kf_of(self, s2, 6)?;
            let k3 = kf_of(self, sqe, 6)?;
            let rest = { let x = self.etr_any(k2, k1)?; self.etr_any(k3, x)? };
            let a = sgm.aks[1].clone();
            let ak = self.arr_ak_at(a[0], a[1], a[2], a[3], a[4], a[5], a[6], 1)?;
            let ak1 = self.adf_sl(ak).map_err(|x| format!("[AK1 sl] {}", x))?;
            let (_, k, _) = self.eq_ends(ak1)?;
            let a = sgm.aks[2].clone();
            let ak = self.arr_ak_at(a[0], a[1], a[2], a[3], a[4], a[5], a[6], 1)?;
            let akt = self.adf_sl(ak).map_err(|x| format!("[AKθ sl] {}", x))?;
            let (_, kt0, akr) = self.eq_ends(akt)?;
            if kt0 != k {
                return Err("internal: the two Ak's at x₁ are about different κ's".into());
            }
            let (_, t1) = self.etr_parts(akr)?;
            let akt2 = self.abc_mvl(akt).map_err(|x| format!("[MVL] {}", x))?;
            let ikg = if std::env::var("KAC_LT").is_ok() {
                let _ = (t1, akt2);
                self.abc_ika(&ws, icar, icar, cc, mm, ups[1], ups[1], ev[8], ev[11], sgm.kx, k, ak1, rest).map_err(|x| format!("[IKX] {}", x))?
            } else { self.abc_ikg(&ws, icar, icar, cc, mm, ups[1], ups[1], ev[8], ev[11], sgm.kx, k, ak1, ev[7], t1, akt2, rest).map_err(|x| format!("[IKG] {}", x))? };
            let (_, il, _) = self.eq_ends(ikg)?;
            if il != kgn {
                let mut f1 = vec![]; self.abc_etr_factors(il, &mut f1);
                let mut f2 = vec![]; self.abc_etr_factors(kgn, &mut f2);
                let same: Vec<bool> = f1.iter().zip(f2.iter()).map(|(a, b)| a == b).collect();
                return Err(format!("IKG's left end is not kg: {} vs {} factors, {:?}", f1.len(), f2.len(), same));
            }
            ikg
        };
        // the parts of kg's rest
        let kgid = {
            let (_, _, ir) = self.eq_ends(kgi)?;
            let lt_ = std::env::var("KAC_LT").is_ok();
            // with KAC_LT, U_θ's Ak at x₁: k ≡ wz(U_θ, z) ; thz(κ)
            let (lt_k, lt_akt, lt_uth) = if lt_ {
                let a = sgm.aks[2].clone();
                let ak = self.arr_ak_at(a[0], a[1], a[2], a[3], a[4], a[5], a[6], 1)?;
                let akt = self.adf_sl(ak)?;
                let (_, k, _) = self.eq_ends(akt)?;
                (k, akt, self.arr_uniq0(a[0], a[1], a[2], a[3], a[4], a[5], a[6])?)
            } else { (ir, ir, ir) };
            let t1 = if lt_ { let (_, _, akr) = self.eq_ends(lt_akt)?; self.etr_parts(akr)?.1 } else { let (t1s, _) = self.etr_parts(ir)?; self.esym_arg_pub(t1s)? };
            let Tm::Coh(_, ta) = self.st.tmd(t1).clone() else { return Err("internal: thz".into()) };
            let (ppx, kap) = (ta[ta.len() - 4], ta[ta.len() - 1]);
            let k3 = kf_of(self, sqe, 6)?;
            let Tm::Coh(_, a) = self.st.tmd(k3).clone() else { return Err("internal: kg₃".into()) };
            let x3 = a[a.len() - 2];
            let mut lv = vec![];
            self.abc_etr_factors(x3, &mut lv);
            if lv.len() != 4 {
                return Err("internal: KA′'s shape".into());
            }
            let betap = self.esym_arg_pub(lv[0])?;
            let Tm::Coh(_, a) = self.st.tmd(lv[1]).clone() else { return Err("internal: unit".into()) };
            let unit = *a.last().unwrap();
            let Tm::Coh(_, a) = self.st.tmd(lv[2]).clone() else { return Err("internal: E′".into()) };
            let ev2 = *a.last().unwrap();
            let mut sg2 = vec![w];
            sg2.extend_from_slice(c2);
            let ejx = self.cone_beta_eq(b, &sg2, xi)?;
            let (k1, e1, bf1, _) = lp.ends[1].clone();
            let lk0 = self.ac_lk(b, &sg2, k1, &e1, &bf1, xi)?;
            let lkx = self.adf_sl(lk0)?;
            let (_, _, lkr) = self.eq_ends(lkx)?;
            let (upi, _) = self.etr_parts(lkr)?;
            let uux = self.cone_apl_arg(upi)?;
            let lhs = if lt_ { self.abc_kgb_lhs_k(lp.um, lp.l2, bu[xi], th, &ws, ups[1], lt_k, unit, betap, ev2, uux)? } else { self.abc_kgb_lhs(lp.um, lp.l2, bu[xi], th, &ws, ups[1], ppx, kap, unit, betap, ev2, uux)? };
            if lhs != ir {
                let mut f1 = vec![]; self.abc_etr_factors(lhs, &mut f1);
                let mut f2 = vec![]; self.abc_etr_factors(ir, &mut f2);
                let same: Vec<bool> = f1.iter().zip(f2.iter()).map(|(a, b)| a == b).collect();
                return Err(format!("KGB's generic left end is not kg's: {} vs {} factors, {:?}", f1.len(), f2.len(), same));
            }
            // E′ ≡ E″
            let elx = self.cone_beta_eq(b, &lp.sgt.clone(), xi)?;
            let mut ef = vec![];
            self.abc_etr_factors(ev2, &mut ef);
            let mut xf = vec![];
            self.abc_etr_factors(elx, &mut xf);
            if ef.len() != 4 || xf.len() != 3 {
                return Err("internal: E′ / e_Lx shapes".into());
            }
            let v1 = self.esym_arg_pub(xf[0])?;
            let ge = self.abc_ge(v1, xf[1], xf[2]).map_err(|x| format!("[GE] {}", x))?;
            let (p12, _) = self.etr_parts(ev2)?;
            let (p1, _) = (ef[0], p12);
            let Tm::Coh(_, wa) = self.st.tmd(ef[2]).clone() else { return Err("internal: E′ ▹ θ".into()) };
            let zz = wa[wa.len() - 3];
            let (_, gl, _) = self.eq_ends(ge)?;
            if gl != zz {
                return Err(format!("internal: GE's left end is not E′'s Z: {} / {}", self.abc_tree(gl, 0), self.abc_tree(zz, 0)));
            }
            let cg = self.abc_cg(p1, ef[1], th, ef[3], ge).map_err(|x| format!("[CG] {}", x))?;
            let (_, cl, cr) = self.eq_ends(cg)?;
            let ahx = { let (_, _, a) = self.eq_ends(elx)?; a };
            let e2 = self.abc_e2(ahx, th, elx, lp.l2, bu[xi])?;
            if cl != ev2 || cr != e2 {
                return Err(format!("internal: CG's ends: {} {} ({} vs {})", cl == ev2, cr == e2, self.abc_tree(cr, 0), self.abc_tree(e2, 0)));
            }
            let tk0 = self.ac_tlk(tb, unit).map_err(|x| format!("[Tk] {}", x))?;
            let tk = self.abc_mvl2(tk0).map_err(|x| format!("[MVL2] {}", x))?;
            let betax = lp.tl[xi].ok_or("internal: β_x")?.1;
            let kgb = if lt_ { self.abc_kgb_lt(lp.um, lp.l2, bu[xi], th, &ws, ups[1], elx, betax, kap, uux, ejx, lkx, lt_uth, lt_k, lt_akt, unit, betap, tk, ev2, cg).map_err(|x| format!("[KGBlt] {}", x))? } else { self.abc_kgb(lp.um, lp.l2, bu[xi], th, &ws, ups[1], elx, betax, kap, uux, ejx, lkx, unit, betap, tk, ev2, cg).map_err(|x| format!("[KGB] {}", x))? };
            let (_, kl, _) = self.eq_ends(kgb)?;
            if kl != ir {
                return Err("internal: KGB's left end".into());
            }
            self.mf_etr(kgi, kgb)?
        };
        // KF′ (from step 1's PA, hp's cy and KFB's Lk term) in place of
        // IKA ; KFB, so that Kα and the assembly use the same move identity
        let kfid_mv = {
            let r = (|| -> R<TmId> {
                let (an_, _, _) = self.abc_split_rec(ca[nn + 9])?;
                let la = self.abc_kcomp_leaves(an_)?;
                let Tm::Coh(_, l7) = self.st.tmd(la[7]).clone() else { return Err("KF′: l7".into()) };
                let n7 = l7.len();
                let (kap, pig) = (l7[n7 - 5], l7[n7 - 1]);
                let (za, uns) = self.etr_parts(kap)?;
                let x = self.rt_l1ac(za, uns, pig)?;
                let k1 = self.rt_kα1(&la, x)?;
                let (_, _, r) = self.eq_ends(k1)?;
                let (mkp, _) = self.etr_parts(r)?;
                let Tm::Coh(_, mka) = self.st.tmd(mkp).clone() else { return Err("KF′: MVK".into()) };
                let pp = mka[mka.len() - 7];
                let bf0 = lp.ends[0].2.iter().flatten().next().copied().ok_or("KF′: no B_f")?;
                let (_, xsb) = self.etr_parts(bf0)?;
                let (x12b, _) = self.etr_parts(xsb)?;
                let (x1b, _) = self.etr_parts(x12b)?;
                let Tm::Coh(_, x1ba) = self.st.tmd(x1b).clone() else { return Err("KF′: XS".into()) };
                let hq_ = self.esym_arg_pub(x1ba[6])?;
                let (mks, _) = self.etr_parts(hq_)?;
                let mk = self.esym_arg_pub(mks)?;
                let Tm::Coh(_, mka) = self.st.tmd(mk).clone() else { return Err("KF′: mk".into()) };
                let cym = mka[mka.len() - 7];
                let (_, kfb) = self.etr_parts(kfid)?;
                let Tm::Coh(_, fa) = self.st.tmd(kfb).clone() else { return Err("KF′: KFB".into()) };
                self.rt_kfp(pp, cym, *fa.last().unwrap())
            })();
            match r { Ok(k) => { let (_, _, _) = self.eq_ends(k)?; let (_, _, _) = self.eq_ends(kfid)?; (); k } Err(_) => { (); kfid } }
        };
        // X′ : ich(Φ, π_g) ≡ mv2(e_y⁻¹, (e′_x ▹ θ)⁻¹ ; as, ks′, kt′; m_g)
        let xp = {
            let (kfn, kgn, ksn, ktn) = (ca[nn + 3], ca[nn + 6], ca[nn + 9], ca[nn + 12]);
            let k = self.abc_mv2k(kfn, kgn, ksn, ktn, m[g - 1], kfid_mv, kgid).map_err(|x| format!("[MV2K] {}", x))?;
            self.mf_etr(c1, k)?
        };
        {
            let (_, _, xr) = self.eq_ends(xp)?;
            let Tm::Coh(_, _) = self.st.tmd(xr).clone() else { return Err("x".into()) };
            ();
            ();
            let gl = self.abc_goals(b, w, c, c2, m, g, xp).map_err(|x| format!("[goals] {}", x))?;
            self.slots.insert("VS", gl.vs); self.slots.insert("XIQ", gl.xiq); self.slots.insert("VT", gl.vt);
            let ty = self.ac_bca_type(b, w, c, c2, m, g)?;
            ();
            let os_t = self.eqv_of(gl.vs, gl.xiq)?;
            let ov = self.st.fresh_var("OS", os_t, Marks::default());
            let os = self.st.var(ov);
            let (_, vtl, vtr) = self.eq_ends(gl.vt)?;
            if vtl != vtr { return Err("VT is not an endo-≡".into()); }
            let rf = self.refl_any(vtl)?;
            let ot_t = self.eqv_of(gl.vt, rf)?;
            let tv = self.st.fresh_var("OT", ot_t, Marks::default());
            let ot = self.st.var(tv);
            let asm = self.abc_assemble(&gl, os, ot, ty.path_a).map_err(|x| format!("[assemble] {}", x))?;
            let t = self.infer(asm)?;
            eprintln!("ASSEMBLY ok (with test hypotheses): {}", self.pp_ty(t).len());
            // split step 1's ks: L1s at the middle move ka ▹ q
            let k1 = kf_of(self, s1, 9)?;
            let (_, _, sp1) = self.abc_split(k1, "l1s", &|ck, v| { let n = v.len() - 12; ck.cone_apl_pub(v[n + 3], v[n + 10]) }).map_err(|x| format!("[split l1s] {}", x))?;
            self.infer(sp1)?;
            ();
            let ksn = ca[nn + 9];
            let (an, bn, spn) = self.abc_split_rec(ksn).map_err(|x| format!("[split ksN] {}", x))?;
            let kmid_out: TmId = {
            let (_, l, _) = self.eq_ends(an)?;
            let Tm::Coh(_, la) = self.st.tmd(l).clone() else { return Err("x".into()) };
            let km_n = la[la.len() - 2];
        // kg ≡ thz(κ₁(p_x))⁻¹ ; REST: IKG (Ak at U₁ and at U_θ)
        let kmi = {
            let kgn = km_n;
            let mut kmf = vec![];
            self.abc_etr_factors(km_n, &mut kmf);
            if kmf.len() != 8 { return Err("internal: km's shape".into()) }
            let rest = { let x = self.etr_any(kmf[6], kmf[7])?; self.etr_any(kmf[5], x)? };
            let a = sgm.aks[1].clone();
            let ak = self.arr_ak_at(a[0], a[1], a[2], a[3], a[4], a[5], a[6], 0)?;
            let ak1 = self.adf_sl(ak).map_err(|x| format!("[AK1 sl] {}", x))?;
            let (_, k, _) = self.eq_ends(ak1)?;
            let a = sgm.aks[2].clone();
            let ak = self.arr_ak_at(a[0], a[1], a[2], a[3], a[4], a[5], a[6], 0)?;
            let akt = self.adf_sl(ak).map_err(|x| format!("[AKθ sl] {}", x))?;
            let (_, kt0, akr) = self.eq_ends(akt)?;
            if kt0 != k {
                return Err("internal: the two Ak's at x₁ are about different κ's".into());
            }
            let (_, t1) = self.etr_parts(akr)?;
            let akt2 = self.abc_mvl(akt).map_err(|x| format!("[MVL] {}", x))?;
            let ikg = if std::env::var("KAC_LT").is_ok() {
                let _ = (t1, akt2);
                self.abc_ika(&ws, icar, icar, cc, mm, ups[0], ups[1], ev[1], ev[4], sgm.kx, k, ak1, rest).map_err(|x| format!("[IKMX] {}", x))?
            } else { self.abc_ikg(&ws, icar, icar, cc, mm, ups[0], ups[1], ev[1], ev[4], sgm.kx, k, ak1, ev[7], t1, akt2, rest).map_err(|x| format!("[IKM] {}", x))? };
            let (_, il, _) = self.eq_ends(ikg)?;
            if il != kgn {
                let mut f1 = vec![]; self.abc_etr_factors(il, &mut f1);
                let mut f2 = vec![]; self.abc_etr_factors(kgn, &mut f2);
                let same: Vec<bool> = f1.iter().zip(f2.iter()).map(|(a, b)| a == b).collect();
                return Err(format!("IKM's left end is not km: {} vs {} factors, {:?}", f1.len(), f2.len(), same));
            }
            ikg
        };
        // the parts of kg's rest
        let kmid = {
            let (_, _, ir) = self.eq_ends(kmi)?;
            let lt_ = std::env::var("KAC_LT").is_ok();
            let (lt_k, lt_akt, lt_uth) = if lt_ {
                let a = sgm.aks[2].clone();
                let ak = self.arr_ak_at(a[0], a[1], a[2], a[3], a[4], a[5], a[6], 0)?;
                let akt = self.adf_sl(ak)?;
                let (_, k, _) = self.eq_ends(akt)?;
                (k, akt, self.arr_uniq0(a[0], a[1], a[2], a[3], a[4], a[5], a[6])?)
            } else { (ir, ir, ir) };
            let t1 = if lt_ { let (_, _, akr) = self.eq_ends(lt_akt)?; self.etr_parts(akr)?.1 } else { let (t1s, _) = self.etr_parts(ir)?; self.esym_arg_pub(t1s)? };
            let Tm::Coh(_, ta) = self.st.tmd(t1).clone() else { return Err("internal: thz".into()) };
            let (ppx, kap) = (ta[ta.len() - 4], ta[ta.len() - 1]);
            let k3 = kf_of(self, sqe, 6)?;
            let Tm::Coh(_, a) = self.st.tmd(k3).clone() else { return Err("internal: kg₃".into()) };
            let x3 = a[a.len() - 2];
            let mut lv = vec![];
            self.abc_etr_factors(x3, &mut lv);
            if lv.len() != 4 {
                return Err("internal: KA′'s shape".into());
            }
            let betap = self.esym_arg_pub(lv[0])?;
            let Tm::Coh(_, a) = self.st.tmd(lv[1]).clone() else { return Err("internal: unit".into()) };
            let unit = *a.last().unwrap();
            let Tm::Coh(_, a) = self.st.tmd(lv[2]).clone() else { return Err("internal: E′".into()) };
            let ev2 = *a.last().unwrap();
            let mut sg1 = vec![w];
            sg1.extend_from_slice(c);
            let ejx = self.cone_beta_eq(b, &sg1, xi)?;
            let (k0, e0, bf0, _) = lp.ends[0].clone();
            let lk0 = self.ac_lk(b, &sg1, k0, &e0, &bf0, xi)?;
            let lkx = self.adf_sl(lk0)?;
            let (_, _, lkr) = self.eq_ends(lkx)?;
            let (upi, _) = self.etr_parts(lkr)?;
            let uux = self.cone_apl_arg(upi)?;
            let lhs = if lt_ { self.abc_kgb_lhs_k(lp.um, lp.l2, bu[xi], th, &ws, ups[0], lt_k, unit, betap, ev2, uux)? } else { self.abc_kgb_lhs(lp.um, lp.l2, bu[xi], th, &ws, ups[0], ppx, kap, unit, betap, ev2, uux)? };
            if lhs != ir {
                let mut f1 = vec![]; self.abc_etr_factors(lhs, &mut f1);
                let mut f2 = vec![]; self.abc_etr_factors(ir, &mut f2);
                let same: Vec<bool> = f1.iter().zip(f2.iter()).map(|(a, b)| a == b).collect();
                return Err(format!("KMB's generic left end is not kg's: {} vs {} factors, {:?}", f1.len(), f2.len(), same));
            }
            // E′ ≡ E″
            let elx = self.cone_beta_eq(b, &lp.sgt.clone(), xi)?;
            let mut ef = vec![];
            self.abc_etr_factors(ev2, &mut ef);
            let mut xf = vec![];
            self.abc_etr_factors(elx, &mut xf);
            if ef.len() != 4 || xf.len() != 3 {
                return Err("internal: E′ / e_Lx shapes".into());
            }
            let v1 = self.esym_arg_pub(xf[0])?;
            let ge = self.abc_ge(v1, xf[1], xf[2]).map_err(|x| format!("[GE] {}", x))?;
            let (p12, _) = self.etr_parts(ev2)?;
            let (p1, _) = (ef[0], p12);
            let Tm::Coh(_, wa) = self.st.tmd(ef[2]).clone() else { return Err("internal: E′ ▹ θ".into()) };
            let zz = wa[wa.len() - 3];
            let (_, gl, _) = self.eq_ends(ge)?;
            if gl != zz {
                return Err(format!("internal: GE's left end is not E′'s Z: {} / {}", self.abc_tree(gl, 0), self.abc_tree(zz, 0)));
            }
            let cg = self.abc_cg(p1, ef[1], th, ef[3], ge).map_err(|x| format!("[CG] {}", x))?;
            let (_, cl, cr) = self.eq_ends(cg)?;
            let ahx = { let (_, _, a) = self.eq_ends(elx)?; a };
            let e2 = self.abc_e2(ahx, th, elx, lp.l2, bu[xi])?;
            if cl != ev2 || cr != e2 {
                return Err(format!("internal: CG's ends: {} {} ({} vs {})", cl == ev2, cr == e2, self.abc_tree(cr, 0), self.abc_tree(e2, 0)));
            }
            let tk0 = self.ac_tlk(tb, unit).map_err(|x| format!("[Tk] {}", x))?;
            let tk = self.abc_mvl2(tk0).map_err(|x| format!("[MVL2] {}", x))?;
            let betax = lp.tl[xi].ok_or("internal: β_x")?.1;
            let kgb = if lt_ { self.abc_kgb_lt(lp.um, lp.l2, bu[xi], th, &ws, ups[0], elx, betax, kap, uux, ejx, lkx, lt_uth, lt_k, lt_akt, unit, betap, tk, ev2, cg).map_err(|x| format!("[KMBlt] {}", x))? } else { self.abc_kgb(lp.um, lp.l2, bu[xi], th, &ws, ups[0], elx, betax, kap, uux, ejx, lkx, unit, betap, tk, ev2, cg).map_err(|x| format!("[KMB] {}", x))? };
            let (_, kl, _) = self.eq_ends(kgb)?;
            if kl != ir {
                return Err("internal: KMB's left end".into());
            }
            self.mf_etr(kmi, kgb)?
        };
            ();
            kmid
            };
            ();
            {
                // xs (VS's middle) down to XC(A) and XC(B)
                let (_, _, xr) = self.eq_ends(xp)?;
                let Tm::Coh(_, xa) = self.st.tmd(xr).clone() else { return Err("x".into()) };
                let k = xa.len() - 14;
                let (kf2, kg2, ks2_) = (xa[k + 3], xa[k + 6], xa[k + 9]);
                let e = self.esym1(kf2)?;
                let (ksss, _) = self.abc_kss(e, kg2, ks2_, xa[k + 12])?;
                let r = (|| -> R<TmId> {
                    let s0 = self.rt_xsxc(e, kg2, ksss).map_err(|x| format!("[XSXC] {}", x))?;
                    // ksss = MVK(ESS, refl)⁻¹ ; ks′, ks′ = MVK(KF, KG)⁻¹ ; ksN
                    let (m1s, ksp) = self.etr_parts(ksss)?;
                    let m1 = self.esym_arg_pub(m1s)?;
                    let Tm::Coh(_, m1a) = self.st.tmd(m1).clone() else { return Err("m1".into()) };
                    let s1 = self.rt_x1i(m1a[m1a.len() - 7], m1a[m1a.len() - 2], ksp).map_err(|x| format!("[X1I a] {}", x))?;
                    let (m2s, ksn0) = self.etr_parts(ksp)?;
                    let m2 = self.esym_arg_pub(m2s)?;
                    let Tm::Coh(_, m2a) = self.st.tmd(m2).clone() else { return Err("m2".into()) };
                    let s2 = self.rt_x1i(m2a[m2a.len() - 7], m2a[m2a.len() - 2], ksn0).map_err(|x| format!("[X1I b] {}", x))?;
                    ();
                    let s3 = self.rt_xcc(spn).map_err(|x| format!("[XCC] {}", x))?;
                    let s4 = self.rt_x2(an, bn).map_err(|x| format!("[X2] {}", x))?;
                    for (k_, v_) in [("OS0", s0), ("OS1", s1), ("OS2", s2), ("OS3", s3), ("OS4", s4)] { self.slots.insert(k_, v_); }
                    Ok(s4)
                })();
            }
            {
                // end 1: VS_t := v1_t ; XS_t ; vas_t, with XS_t down to XC(A′), XC(B′)
                let (_, _, xr) = self.eq_ends(xp)?;
                let Tm::Coh(_, xa) = self.st.tmd(xr).clone() else { return Err("x".into()) };
                let k = xa.len() - 14;
                let (kf2, kg2, ks2_, kt2_) = (xa[k + 3], xa[k + 6], xa[k + 9], xa[k + 12]);
                let e = self.esym1(kf2)?;
                let (_, ktss) = self.abc_kss(e, kg2, ks2_, kt2_)?;
                let r = (|| -> R<()> {
                    let xst = self.abc_xs(e, kg2, ktss)?;
                    let s0 = self.rt_xsxc(e, kg2, ktss).map_err(|x| format!("[XSXC t] {}", x))?;
                    let (m1s, ktp) = self.etr_parts(ktss)?;
                    let m1 = self.esym_arg_pub(m1s)?;
                    let Tm::Coh(_, m1a) = self.st.tmd(m1).clone() else { return Err("m1".into()) };
                    let s1 = self.rt_x1i(m1a[m1a.len() - 7], m1a[m1a.len() - 2], ktp).map_err(|x| format!("[X1I a t] {}", x))?;
                    let (m2s, ktn0) = self.etr_parts(ktp)?;
                    let m2 = self.esym_arg_pub(m2s)?;
                    let Tm::Coh(_, m2a) = self.st.tmd(m2).clone() else { return Err("m2".into()) };
                    let s2 = self.rt_x1i(m2a[m2a.len() - 7], m2a[m2a.len() - 2], ktn0).map_err(|x| format!("[X1I b t] {}", x))?;
                    ();
                    let (ant, bnt, spt) = self.abc_split_rec(ktn0).map_err(|x| format!("[split ktN] {}", x))?;
                    let s3 = self.rt_xcc(spt).map_err(|x| format!("[XCC t] {}", x))?;
                    let s4 = self.rt_x2(ant, bnt).map_err(|x| format!("[X2 t] {}", x))?;
                    let mut cur = xst;
                    let mut chs = vec![];
                    for (nm, st) in [("XSXC", s0), ("X1I a", s1), ("X1I b", s2), ("XCC", s3), ("X2", s4)] {
                        let r = self.rt_rewrite(cur, st).map_err(|x| format!("[rewrite {}] {}", nm, x))?;
                        cur = self.eq_rhs_of(r)?;
                        chs.push(r);
                    }
                    let xsch = self.mf_chain(chs)?;
                    self.slots.insert("OTXS0", xsch);
                    ();
                    for (_, _) in [("A′", ant), ("B′", bnt)] {
                        ();
                    }
                    self.slots.insert("OTA", ant); self.slots.insert("OTB", bnt); self.slots.insert("OTXS", cur);
                    // VS_t = v1_t ; (XS_t ; vas_t)
                    let vst = {
                        let (xi, _, theta) = self.ac_arrow_ends(b, g)?;
                        let bu = self.sig_upsilon(b)?;
                        let mut sg2 = vec![w]; sg2.extend_from_slice(c2);
                        let l2 = self.st.tm(Tm::Sg(SgK::Lift(0), b, sg2.clone()));
                        let (_, ich, _) = self.eq_ends(xp)?;
                        let ej = self.esym_arg_pub(kf2)?;
                        let e2x = self.cone_beta_eq(b, &sg2, xi)?;
                        let rk = self.abc_rk(l2, bu[xi], theta, e2x)?;
                        let (_, _, t2) = self.cell_of(ich)?;
                        let (_, _, tt) = self.cell_of(m[g - 1])?;
                        let ess = self.abc_ess(ej)?;
                        let esss = self.mf_esym(ess)?;
                        let ae = self.abc_absc1(esss)?;
                        let vas_t = self.ac_vwr(ae, tt)?;
                        let v1_t = self.mf_vwl(t2, rk)?;
                        let r0 = self.etr_any(xst, vas_t)?;
                        self.etr_any(v1_t, r0)?
                    };
                    let (_, vl, vr) = self.eq_ends(vst)?;
                    let (xip0, _, _) = self.abc_xip(b, w, c, c2, m, g)?;
                    let (_, pl, pr) = self.eq_ends(xip0)?;
                    eprintln!("OT: VS_t parallel to Ξ_P: {} {}", vl == pl, vr == pr);
                    self.slots.insert("VST", vst); self.slots.insert("XIP", xip0);
                    let vsr = self.rt_rewrite(vst, self.slots["OTXS0"])?; let _ = vsr;
                    if crate::elab::kenv("KOT_KA").is_ok() {
                        let mut ef = vec![]; self.abc_etr_factors(cur, &mut ef);
                        let mut xf = vec![]; self.abc_etr_factors(xip0, &mut xf);
                        for (i, f) in ef.iter().enumerate() { eprintln!("OTK: E_t f{} = {}", i + 1, self.abc_dtree(*f, 3).chars().take(400).collect::<String>()); }
                        for (i, f) in xf.iter().enumerate() { eprintln!("OTK: Ξ_P x{} = {}", i + 1, self.abc_dtree(*f, 3).chars().take(400).collect::<String>()); }
                        {
                            let named: Vec<(&str, TmId)> = vec![("kfid", kfid), ("kfid_mv", kfid_mv), ("kgid", kgid), ("kmid", kmid_out)];
                            let mut idl = vec![];
                            for (n_, t_) in &named { let (_, l_, r_) = self.eq_ends(*t_)?; idl.push((n_.to_string(), l_)); idl.push((format!("{}.rhs", n_), r_)); }
                            for (nm, x) in [("A", an), ("B", bn), ("A′", ant), ("B′", bnt)] {
                                for (side, e_) in { let (_, l_, r_) = self.eq_ends(x)?; [("lhs", l_), ("rhs", r_)] } {
                                    let Tm::Coh(_, ea) = self.st.tmd(e_).clone() else { continue };
                                    let mut d = vec![];
                                    for (j, a_) in ea.iter().enumerate() {
                                        if !matches!(self.infer(*a_).map(|t| self.st.tyd(t).clone()), Ok(Ty::Eqv(..))) { continue }
                                        let hit: Vec<String> = idl.iter().filter(|q| q.1 == *a_).map(|q| q.0.clone()).collect();
                                        d.push(format!("{}:{}{:?}", j, self.abc_dtree(*a_, 1).chars().take(80).collect::<String>(), hit));
                                    }
                                    eprintln!("OTK: {} {} = {} [{}]", nm, side, self.abc_hname(e_).unwrap_or_default(), d.join(" | "));
                                }
                            }
                        }
                        {
                            let (_, l_, _) = self.eq_ends(ant)?;
                            let Tm::Coh(_, la_) = self.st.tmd(l_).clone() else { return Err("kn".into()) };
                            let kn = la_[la_.len() - 2];
                            let mut fk = vec![]; self.abc_etr_factors(kn, &mut fk);
                            for (nm, t_) in [("kf", kfid), ("km", kmid_out), ("kg", kgid)] {
                                let (_, l2_, _) = self.eq_ends(t_)?;
                                let mut f2 = vec![]; self.abc_etr_factors(l2_, &mut f2);
                                eprintln!("OTK: kn vs {}: {} / {} factors, same {:?}", nm, fk.len(), f2.len(), fk.iter().zip(f2.iter()).map(|(a, b)| a == b).collect::<Vec<_>>());
                            }
                            {
                                let rest = { let x = self.etr_any(fk[6], fk[7])?; self.etr_any(fk[5], x)? };
                                let a = sgm.aks[0].clone();
                                for lvl in [0usize, 1] {
                                    let ak = self.arr_ak_at(a[0], a[1], a[2], a[3], a[4], a[5], a[6], lvl)?;
                                    let ak0 = self.adf_sl(ak)?;
                                    let (_, k, _) = self.eq_ends(ak0)?;
                                    for (pi, qi) in [(0usize, 0usize), (0, 1), (1, 0), (1, 1)] {
                                        for (i, j) in [(1usize, 3usize), (1, 10), (8, 10), (8, 3), (1, 4), (8, 11)] {
                                            match self.abc_ika_sides(&ws, icar, icar, cc, mm, ups[pi], ups[qi], sgm.ev[i], sgm.ev[j], sgm.ky, k, rest) {
                                                Ok((l_, _)) => { if l_ == kn { eprintln!("OTK: KN IKA match lvl {} p{} q{} ev{} ev{}", lvl, pi, qi, i, j); } }
                                                Err(_) => {}
                                            }
                                        }
                                    }
                                }
                            }
                            let knid = (|| -> R<TmId> {
                                let rest = { let x = self.etr_any(fk[6], fk[7])?; self.etr_any(fk[5], x)? };
                                let a = sgm.aks[0].clone();
                                let ak = self.arr_ak_at(a[0], a[1], a[2], a[3], a[4], a[5], a[6], 1)?;
                                let ak1 = self.adf_sl(ak)?;
                                let (_, k, _) = self.eq_ends(ak1)?;
                                let ika = self.abc_ika(&ws, icar, icar, cc, mm, ups[1], ups[0], sgm.ev[8], sgm.ev[10], sgm.ky, k, ak1, rest).map_err(|x| format!("[IKN] {}", x))?;
                                let (_, il, _) = self.eq_ends(ika)?;
                                if il != kn { return Err("IKN's left end is not kn".into()); }
                                let (_, yi_, _) = self.ac_arrow_ends(b, g)?;
                                let el = self.cone_beta_eq(b, &lp.sgt.clone(), yi_)?;
                                let beta = lp.tl[yi_].ok_or("internal: β_y")?.1;
                                let mut sg2 = vec![w]; sg2.extend_from_slice(c2);
                                let ej = self.cone_beta_eq(b, &sg2, yi_)?;
                                let (k1, e1, bf1, _) = lp.ends[1].clone();
                                let lk0 = self.ac_lk(b, &sg2, k1, &e1, &bf1, yi_)?;
                                let lk = self.adf_sl(lk0)?;
                                let (_, _, lkr) = self.eq_ends(lk)?;
                                let (upi, _) = self.etr_parts(lkr)?;
                                let uu = self.cone_apl_arg(upi)?;
                                let mut lv = vec![]; self.abc_etr_factors(el, &mut lv);
                                if lv.len() != 3 { return Err("internal: e_L's shape".into()); }
                                let v1 = self.esym_arg_pub(lv[0])?;
                                let kfb = self.abc_kfb(lp.um, lp.l2, bu[yi_], &ws, ups[1], [v1, lv[1], lv[2]], beta, k, uu, ej, lk).map_err(|x| format!("[KNB] {}", x))?;
                                self.mf_etr(ika, kfb)
                            })();
                            match &knid { Ok(x) => { let t_ = self.infer(*x)?; eprintln!("OTK: KN ok ({})", self.pp_ty(t_).len()); } Err(x) => eprintln!("OTK: KN failed: {}", x.chars().take(1500).collect::<String>()) }
                            if let Ok(knid) = knid {
                                let r = (|| -> R<TmId> {
                                    let (_, yi_, _) = self.ac_arrow_ends(b, g)?;
                                    let chy = self.ac_betac_leg(b, w, c, c2, m, yi_)?;
                                    let (_, _, kgc) = self.eq_ends(kgid)?;
                                    let (_, _, knc) = self.eq_ends(knid)?;
                                    let (_, bl_, br_) = self.eq_ends(bnt)?;
                                    let Tm::Coh(_, bla_) = self.st.tmd(bl_).clone() else { return Err("B′ lhs".into()) };
                                    let s_ = *bla_.last().unwrap();
                                    let a1 = { let x = self.esym1(kgc)?; self.coh_abs(x)? };
                                    let l = self.comp(br_, a1)?;
                                    let a2 = { let x = self.esym1(knc)?; self.coh_abs(x)? };
                                    let r = self.comp(a2, s_)?;
                                    let (_, cl, cr) = self.eq_ends(chy)?;
                                    eprintln!("OTK: MID′ ends vs chy: {} {} / {} {}", l == cl, r == cr, self.abc_dtree(l, 2), self.abc_dtree(cl, 2));
                                    let sv = self.abc_solve(chy)?;
                                    let rts = self.rt_rts(chy)?;
                                    let Tm::Coh(_, cra) = self.st.tmd(cr).clone() else { return Err("chy rhs".into()) };
                                    let Tm::Coh(_, cla) = self.st.tmd(cl).clone() else { return Err("chy lhs".into()) };
                                    let abe = self.st.strip_ev(cra[cra.len() - 3]);
                                    let abe2 = self.st.strip_ev(*cla.last().unwrap());
                                    let ex = self.abs_arg(abe)?; let ex2 = self.abs_arg(abe2)?;
                                    eprintln!("OTK: chy ex: {}  ex2: {}", self.abc_dtree(ex, 2), self.abc_dtree(ex2, 2));
                                    let (_, _, cx) = self.eq_ends(ex)?; let (_, _, cx2) = self.eq_ends(ex2)?;
                                    eprintln!("OTK: cx = {}  cx2 = {}", self.ppr(cx).chars().take(200).collect::<String>(), self.ppr(cx2).chars().take(200).collect::<String>());
                                    { let _ = cx; let mut at_: Vec<(&str, TmId)> = vec![("cx", cx), ("!ex", ex), ("cx2", cx2), ("!ex2", ex2), ("!chy", chy), ("!S", sv), ("!RTS", rts)]; if let Ok(d) = std::env::var("KMID_DROP") { at_.retain(|x| !d.split(',').any(|q| q == x.0)); } self.rt_gen_auto(l, r, &at_) }
                                })();
                                match r { Ok(_) => eprintln!("OTK: MID′ ok"), Err(x) => { let n = x.chars().count(); eprintln!("OTK: MID′ failed: {} … {}", x.chars().take(600).collect::<String>(), x.chars().skip(n.saturating_sub(600)).collect::<String>()) } }
                            }
                            if let Ok(knid) = knid {
                                let (_, yi_, _) = self.ac_arrow_ends(b, g)?;
                                let chy = self.ac_betac_leg(b, w, c, c2, m, yi_)?;
                                let (_, _, ar_) = self.eq_ends(ant)?;
                                let Tm::Coh(_, ara) = self.st.tmd(ar_).clone() else { return Err("A′ rhs".into()) };
                                let (phi_, q_) = (ara[ara.len() - 3], ara[ara.len() - 1]);
                                eprintln!("OTK: A′ rhs q = {}", self.ppr(q_).chars().take(200).collect::<String>());
                                for (nm, kl) in [("kfid", kfid), ("kfid_mv", kfid_mv)] {
                                    match self.rt_kt_mid_y(chy, kl, knid, phi_, q_) {
                                        Ok(mid) => {
                                            eprintln!("OTK: MIDy ok with {}", nm);
                                            let (_, al_, _) = self.eq_ends(ant)?;
                                            let Tm::Coh(_, ala) = self.st.tmd(al_).clone() else { return Err("A′ lhs".into()) };
                                            let rth = self.rt_kt_target(kl, knid, mid, ar_, *ala.last().unwrap())?;
                                            let xca = self.rt_xc(ant)?;
                                            let (_, x1, x2) = self.eq_ends(xca)?; let (_, r1, r2) = self.eq_ends(rth)?;
                                            eprintln!("OTK: R_θ′ parallel to XC(A′): {} {}", x1 == r1, x2 == r2);
                                            if nm == "kfid_mv" { self.slots.insert("OTMID", mid); self.slots.insert("OTRTH", rth); self.slots.insert("OTKN", knid); }
                                            if nm == "kfid_mv" {
                                                let base: Vec<(String, TmId)> = vec![("K".into(), icar), ("z0".into(), ups[0]), ("z1".into(), ups[1]), ("zi".into(), ups[2])];
                                                match self.abc_xc_gen(xca, rth, ant, &base, &[], true) { Ok(_) => eprintln!("OTK: Kθ′ direct GEN ok"), Err(x) => { let n = x.chars().count(); eprintln!("OTK: Kθ′ direct GEN failed: {} … {}", x.chars().take(500).collect::<String>(), x.chars().skip(n.saturating_sub(500)).collect::<String>()) } }
                                            }
                                        }
                                        Err(x) => eprintln!("OTK: MIDy with {} failed: {}", nm, x.chars().take(700).collect::<String>()) }
                                }
                            }
                            for (i, f_) in fk.iter().enumerate() { eprintln!("OTK: kn[{}] = {}", i, self.ppr(*f_).chars().take(300).collect::<String>()); }
                            let (_, l2_, _) = self.eq_ends(kmid_out)?;
                            let mut f2 = vec![]; self.abc_etr_factors(l2_, &mut f2);
                            for (i, f_) in f2.iter().enumerate() { eprintln!("OTK: km[{}] = {}", i, self.ppr(*f_).chars().take(300).collect::<String>()); }
                        }
                        {
                            let (_, yi_, _) = self.ac_arrow_ends(b, g)?;
                            let (xi_, _, _) = self.ac_arrow_ends(b, g)?;
                            let chy = self.ac_betac_leg(b, w, c, c2, m, yi_)?;
                            let chx = self.ac_betac_leg(b, w, c, c2, m, xi_)?;
                            for (nm, x) in [("chx", chx), ("chy", chy)] { let (_, l_, r_) = self.eq_ends(x)?; eprintln!("OTK: {} : {}  ≡  {}", nm, self.ppr(l_).chars().take(700).collect::<String>(), self.ppr(r_).chars().take(700).collect::<String>()); }
                            for (nm, x) in [("B", bn), ("B′", bnt), ("A", an), ("A′", ant)] {
                                let xc = self.rt_xc(x)?; let (_, l_, r_) = self.eq_ends(xc)?;
                                eprintln!("OTK: XC({}) : {}  ≡  {}", nm, self.abc_dtree(l_, 2).chars().take(500).collect::<String>(), self.abc_dtree(r_, 2).chars().take(500).collect::<String>());
                                let (_, _, br_) = self.eq_ends(x)?;
                                eprintln!("OTK: {} rhs = {}", nm, self.ppr(br_).chars().take(900).collect::<String>());
                            }
                        }
                        {
                            for (nm, k_) in [("B", bn), ("A′", ant), ("A", an), ("B′", bnt)] {
                                let mut lv_ = vec![]; self.abc_leaves(k_, &mut lv_)?;
                                for (i, x) in lv_.iter().enumerate() { eprintln!("OTK: leaf {} [{}] = {}", nm, i, self.abc_dtree(*x, 3).chars().take(400).collect::<String>()); }
                            }
                        }
                        if crate::elab::kenv("KOT_L14").is_ok() {
                            let r = (|| -> R<()> {
                                let (xi, yi, th) = self.ac_arrow_ends(b, g)?;
                                let sgm = self.ac_sigma(th, m[xi - 1], m[yi - 1], c[g - 1], c2[g - 1], m[g - 1])?;
                                let a1 = sgm.aks[0].clone();
                                let mut lv = vec![]; self.abc_leaves(ant, &mut lv)?;
                                let k14 = self.abc_kcomp_n(&lv[0..4])?;
                                let (_, ml, _) = self.eq_ends(k14)?;
                                let Tm::Coh(_, ma) = self.st.tmd(ml).clone() else { return Err("L14: lhs".into()) };
                                let s0 = ma[ma.len() - 1];
                                let (c0, c1, ci) = (a1[4], a1[5], a1[6]);
                                let e0 = self.esym1(c0)?; let e1 = self.esym1(c1)?;
                                let bi = self.interval()?;
                                let kk = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
                                let upz: Vec<TmId> = (1..=3).map(|x| self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]))).collect();
                                let rp = sgm.rparts.clone();
                                let ev = sgm.ev.clone();
                                let (mm_, k0m, pf, k0p, k1p, kip, k1m, pg, k0q, k1q, kiq) = (ev[0], ev[1], ev[2], ev[3], ev[4], ev[5], ev[8], ev[9], ev[10], ev[11], ev[12]);
                                let Tm::Sg(_, _, pfa) = self.st.tmd(pf).clone() else { return Err("L14: P".into()) };
                                let Tm::Sg(_, _, pga) = self.st.tmd(pg).clone() else { return Err("L14: Q".into()) };
                                let (z0k, rts0) = self.rt_mvsolve(rp[1])?;
                                let (z1k, rts1) = self.rt_mvsolve(rp[2])?;
                                let mut ex14: Vec<(&str, TmId)> = vec![("K", kk), ("z0", upz[0]), ("z1", upz[1]), ("zi", upz[2]),
                                    ("cy", pfa[0]), ("!tcx", pfa[1]), ("%cf", pfa[2]), ("cy2", pga[0]), ("!tcx2", pga[1]), ("%cf2", pga[2]),
                                    ("P", pf), ("k0P", k0p), ("k1P", k1p), ("kiP", kip), ("Q", pg), ("k0Q", k0q), ("k1Q", k1q), ("kiQ", kiq),
                                    ("!mxt", sgm.aks[1][2]), ("my", sgm.aks[0][2]), ("!rr", rp[7]), ("!rl", rp[0]), ("!k0r", rp[1]), ("!k1r", rp[2]), ("kir", rp[3]),
                                    ("!Z0", z0k), ("!RTS0", rts0), ("!Z1", z1k), ("!RTS1", rts1), ("m", mm_), ("k0m", k0m), ("k1m", k1m), ("kim", rp[6])];
                                if let Ok(d) = std::env::var("KL14_DROP") { ex14.retain(|x| !d.split(',').any(|q| q == x.0)); }
                                let (kf14, kg14) = (ma[ma.len() - 5], ma[ma.len() - 2]);
                                let p0 = self.rt_gen_k(None, kf14, e0, &ex14).map_err(|e| format!("[P′₀] {}", e.chars().take(1500).collect::<String>()))?;
                                eprintln!("OTK: L14 P0 ok");
                                let p1 = self.rt_gen_k(None, kg14, e1, &ex14).map_err(|e| format!("[P′₁] {}", e.chars().take(1500).collect::<String>()))?;
                                eprintln!("OTK: L14 P1 ok");
                                let mk = self.abc_mvk(s0, p0, p1)?;
                                let mi = self.abc_mvinv(ci)?;
                                let rhs = self.mf_etr(mk, mi)?;
                                let l14b = self.rt_gen_k(None, k14, rhs, &ex14).map_err(|e| format!("[L14″] {}", e.chars().take(1500).collect::<String>()))?;
                                self.slots.insert("OTL14", l14b);
                                eprintln!("OTK: L14 ok");
                                let (h0, h1) = self.rt_fky_h(&a1)?;
                                eprintln!("OTK: Hy ok");
                                let fk2 = self.rt_fky2(&a1, lv[4], h0, h1)?;
                                eprintln!("OTK: F_ky″ ok");
                                self.slots.insert("OTFK2", fk2);
                                let kli = { let f = vec![a1[0], a1[1], a1[2]]; self.acs_sg_pub(SgK::ArrKi, f)? };
                                let y = self.abc_mvinv(kli)?;
                                let om = self.rt_omega(p0, p1, ci, h0, h1, y).map_err(|e| format!("[Ω y] {}", e.chars().take(1500).collect::<String>()))?;
                                eprintln!("OTK: Ω y ok");
                                let thi = self.refl_any(kli)?;
                                let bs2 = self.rt_bsub2(&lv, l14b, fk2, om, thi).map_err(|e| format!("[BSUB2 y] {}", e.chars().take(1500).collect::<String>()))?;
                                eprintln!("OTK: BSUB2 y ok");
                                self.slots.insert("OTBS2", bs2);
                                let (_, _, b2r) = self.eq_ends(bs2)?;
                                let (_, b5) = self.etr_parts(b2r)?;
                                let (_, kfbp) = self.etr_parts(kfid)?;
                                let knid = self.slots.get("OTKN").copied().ok_or("no KN")?;
                                let mid = self.slots.get("OTMID").copied().ok_or("no MID′")?;
                                let (_, knbp) = self.etr_parts(knid)?;
                                let (_, al_, ar_) = self.eq_ends(ant)?;
                                let Tm::Coh(_, ala) = self.st.tmd(al_).clone() else { return Err("A′ lhs".into()) };
                                let r5 = self.rt_kt_target(kfbp, knbp, mid, ar_, *ala.last().unwrap())?;
                                let x5 = self.rt_xc(b5)?;
                                let (_, x1, x2) = self.eq_ends(x5)?; let (_, r1, r2) = self.eq_ends(r5)?;
                                eprintln!("OTK: K5 y parallel {} {}", x1 == r1, x2 == r2);
                                let base: Vec<(String, TmId)> = vec![("K".into(), kk), ("z0".into(), upz[0]), ("z1".into(), upz[1]), ("zi".into(), upz[2])];
                                let k5 = self.abc_xc_gen(x5, r5, b5, &base, &[], true).map_err(|x| { let n = x.chars().count(); format!("[K5 y] {} … {}", x.chars().take(400).collect::<String>(), x.chars().skip(n.saturating_sub(800)).collect::<String>()) })?;
                                eprintln!("OTK: K5 y ok");
                                self.slots.insert("OTK5", k5);
                                {
                                    let r = (|| -> R<()> {
                                        let la = self.abc_kcomp_leaves(bnt)?;
                                        let Tm::Coh(_, l7) = self.st.tmd(la[7]).clone() else { return Err("Kα′: l7".into()) };
                                        let n7 = l7.len();
                                        let (kap, pig) = (l7[n7 - 5], l7[n7 - 1]);
                                        let (za, uns) = self.etr_parts(kap)?;
                                        let x = self.rt_l1ac(za, uns, pig).map_err(|e| format!("[L1AC] {}", e))?;
                                        eprintln!("OTK: Kα′ L1AC ok");
                                        let k1 = self.rt_kα1(&la, x).map_err(|e| format!("[Kα1] {}", e.chars().take(1500).collect::<String>()))?;
                                        eprintln!("OTK: Kα′ Kα1 ok");
                                        self.slots.insert("OTKA1", k1);
                                        let (_, _, r) = self.eq_ends(k1)?;
                                        let (mkp, kcr) = self.etr_parts(r)?;
                                        let Tm::Coh(_, mka) = self.st.tmd(mkp).clone() else { return Err("Kα′: MVK".into()) };
                                        let (pp, qq) = (mka[mka.len() - 7], mka[mka.len() - 2]);
                                        let lc = self.etr_parts(kcr)?.1;
                                        // B_f at end 1: hq = mk⁻¹ ; hp, and mk's moves
                                        let bf1 = lp.ends[1].2.iter().flatten().next().copied().ok_or("Kα′: no B_f(1)")?;
                                        let mut f = vec![]; self.abc_etr_factors(bf1, &mut f);
                                        let Tm::Coh(_, x1a) = self.st.tmd(f[2]).clone() else { return Err("Kα′: x1".into()) };
                                        let hq = self.esym_arg_pub(x1a[6])?;
                                        let (mks, hp) = self.etr_parts(hq)?;
                                        let mk = self.esym_arg_pub(mks)?;
                                        let Tm::Coh(_, mka2) = self.st.tmd(mk).clone() else { return Err("Kα′: mk".into()) };
                                        let (cym, cxm) = (mka2[mka2.len() - 7], mka2[mka2.len() - 2]);
                                        let knb = self.etr_parts(knid)?.1;
                                        let knid2: TmId = { let (_, _, b2r_) = self.eq_ends(bs2)?; let (b2l2_, _) = self.etr_parts(b2r_)?; let (_, rg_) = self.rt_mvk_parts(b2l2_)?; self.mf_etr(rg_, knb)? };
                                        let Tm::Coh(_, fa) = self.st.tmd(knb).clone() else { return Err("Kα′: KNB".into()) };
                                        let kfp = self.rt_kfp(pp, cym, *fa.last().unwrap()).map_err(|e| format!("[KN′] {}", e.chars().take(800).collect::<String>()))?;
                                        eprintln!("OTK: Kα′ KN′ ok");
                                        if crate::elab::kenv("KNN_SPLIT").is_ok() {
                                            let lk_ = *fa.last().unwrap();
                                            let r_ = self.abc_kn_split(pp, cym, lk_, knid, kfp, "KNN_FIN");
                                            if let Err(e) = r_ { eprintln!("OTK: split failed: {}", e); }
                                        }
                                        let (_, kgb) = self.etr_parts(kgid)?;
                                        let Tm::Coh(_, ga) = self.st.tmd(kgb).clone() else { return Err("Kα′: KGB".into()) };
                                        let ltk = self.abc_hname(kgb).map(|h| h.starts_with("abc_kgb_lt")).unwrap_or(false);
                                        let ng = ga.len() - if ltk { 30 } else { 26 };
                                        let (lkx, th_) = (ga[ng + if ltk { 23 } else { 19 }], ga[ng + 8]);
                                        let kmx = self.rt_kmx(qq, cxm, lkx, th_).map_err(|e| format!("[KG″] {}", e.chars().take(800).collect::<String>()))?;
                                        eprintln!("OTK: Kα′ KG″ ok");
                                        if crate::elab::kenv("KOT_KGN").is_ok() {
                                            match self.abc_kmn_at(kmx, kgid, qq, cxm, lkx, th_, b, g, m, c, c2, "KGN") { Ok(_) => eprintln!("OTK: KG″ split ran; slot {}", self.slots.contains_key("KGN")), Err(e) => eprintln!("OTK: KG″ split failed: {}", e.chars().take(600).collect::<String>()) }
                                        }
                                        let mut sg2 = vec![w]; sg2.extend_from_slice(c2);
                                        let (k1e, e1e, bfs1e, _) = lp.ends[1].clone();
                                        if std::env::var("KOT_KA2").is_ok() {
                                            { let (_, _, b2r_) = self.eq_ends(bs2)?; let (b2l2_, _) = self.etr_parts(b2r_)?; let rn_ = self.rt_mvk_parts(b2l2_)?.1; let (_, _, xm_) = self.eq_ends(rn_)?;
                                              if std::env::var("KAX_RN").is_ok() { self.slots.insert("KAX_RN", rn_); }
                                              if std::env::var("KAX_X").is_ok() { self.slots.insert("KAX_X", xm_); }
                                              if std::env::var("KAX_KNB").is_ok() { self.slots.insert("KAX_KNB", knb); }
                                              if std::env::var("KAX_IKA").is_ok() { let ika_ = self.etr_parts(knid)?.0; self.slots.insert("KAX_IKA", ika_); } }
                                            match self.abc_kalpha(b, &sg2, g, k1e, &e1e, &bfs1e, bnt, k1, pp, qq, hp, lc, kcr, cym, cxm, knid2, kmx, lkx) { Ok(_) => eprintln!("OTK: Kα′ with R_n;KNB ok"), Err(e) => eprintln!("OTK: Kα′ with R_n;KNB failed: {}", e.chars().take(3000).collect::<String>()) }
                                            let ikn_knb = knid;
                                            match self.abc_kalpha(b, &sg2, g, k1e, &e1e, &bfs1e, bnt, k1, pp, qq, hp, lc, kcr, cym, cxm, ikn_knb, kmx, lkx) { Ok(_) => eprintln!("OTK: Kα′ with IKA;KNB ok"), Err(e) => eprintln!("OTK: Kα′ with IKA;KNB failed: {}", e.chars().take(600).collect::<String>()) }
                                        }
                                        for k in ["KAX_RN", "KAX_X", "KAX_KNB", "KAX_IKA"] { self.slots.remove(k); }
                                        let ka = self.abc_kalpha(b, &sg2, g, k1e, &e1e, &bfs1e, bnt, k1, pp, qq, hp, lc, kcr, cym, cxm, kfp, kmx, lkx).map_err(|e| format!("[Kα′] {}", e.chars().take(1500).collect::<String>()))?;
                                        eprintln!("OTK: Kα′ ok");
                                        self.slots.insert("OTKAL", ka);
                                        if let Some(&fin) = self.slots.get("KNN_FIN") {
                                            // Kα′ at IKA;KNB: R_α′(KN′) ≡ R_α′(IKA;KNB) by congruence of AC along KN′ ≡ IKA;KNB
                                            let r_ = (|| -> R<TmId> {
                                                let (_, _, ra) = self.eq_ends(ka)?;
                                                let (s1, rest) = self.etr_parts(ra)?;
                                                let (_, kn1, _) = self.eq_ends(fin)?;
                                                let ac0 = self.rt_ac(kn1)?;
                                                if std::env::var("KA2_DBG").is_ok() { eprintln!("KA2: kn1 == kfp {}; s1 = {}", kn1 == kfp, self.abc_dtree(s1, 2).chars().take(600).collect::<String>()); let mut fs = vec![]; self.abc_etr_factors(ra, &mut fs); for f in fs.iter() { eprintln!("KA2: factor {}", self.abc_dtree(*f, 1).chars().take(200).collect::<String>()); } let mut st = vec![ra]; let mut sn = std::collections::HashSet::new(); while let Some(t) = st.pop() { if !sn.insert(t) { continue; } if self.ppr(t).starts_with("rt_ac") { eprintln!("KA2: ac {} = ac0 {}", self.abc_dtree(t, 1).chars().take(200).collect::<String>(), t == ac0); } if let Tm::Coh(_, a) = self.st.tmd(t).clone() { st.extend(a); } } }
                                                let ac1 = self.rt_cong_at(ac0, kn1, fin)?;
                                                let x = match self.rt_cong_at(s1, ac0, ac1) { Ok(s1c) => self.rt_cwr(s1c, rest)?, Err(_) => self.rt_rewrite(ra, ac1)? };
                                                let mut ka2 = self.mf_etr(ka, x)?;
                                                if let Some(&kgn) = self.slots.get("KGN") {
                                                    // and from KG″ to IKG ; KGB by KG″ ≡ IKG ; KGB
                                                    let (_, kg1, _) = self.eq_ends(kgn)?;
                                                    let acg0 = self.rt_ac(kg1)?;
                                                    let acg1 = self.rt_cong_at(acg0, kg1, kgn)?;
                                                    let (_, _, r2) = self.eq_ends(ka2)?;
                                                    let x2 = self.rt_rewrite(r2, acg1)?;
                                                    ka2 = self.mf_etr(ka2, x2)?;
                                                    eprintln!("OTK: Kα′ at IKG;KGB too");
                                                }
                                                self.infer(ka2)?;
                                                Ok(ka2)
                                            })();
                                            match r_ { Ok(ka2) => { eprintln!("OTK: Kα′ at IKA;KNB ok"); self.slots.insert("OTKA2", ka2); } Err(e) => eprintln!("OTK: Kα′ at IKA;KNB failed: {}", e.chars().take(800).collect::<String>()) }
                                        }
                                        {
                                            let (_, a1_, a2_) = self.eq_ends(kfp)?; let (_, b1_, b2_) = self.eq_ends(knid2)?;
                                            eprintln!("OTK: KN′ vs R_n;KNB: same {} parallel {} {}", kfp == knid2, a1_ == b1_, a2_ == b2_);
                                            eprintln!("OTK: KN′ = {}", self.abc_dtree(kfp, 2).chars().take(400).collect::<String>());
                                            eprintln!("OTK: R_n;KNB = {}", self.abc_dtree(knid2, 2).chars().take(400).collect::<String>());
                                            self.slots.insert("OTKNP", kfp); self.slots.insert("OTKN2", knid2); self.slots.insert("OTKGX", kmx);
                                            if std::env::var("KOT_KNN").is_ok() {
                                                let rn_ = { let (_, _, b2r_) = self.eq_ends(bs2)?; let (b2l2_, _) = self.etr_parts(b2r_)?; self.rt_mvk_parts(b2l2_)?.1 };
                                                let ika_ = self.etr_parts(knid)?.0;
                                                let (rn_, ika_) = if std::env::var("KNN_CORE").is_ok() {
                                                    let (_, x2) = self.etr_parts(rn_)?;
                                                    let Tm::Coh(_, ka) = self.st.tmd(x2).clone() else { return Err("core: KCMVK".into()) };
                                                    let yr = ka[6];
                                                    let Tm::Coh(_, ia) = self.st.tmd(ika_).clone() else { return Err("core: IKA".into()) };
                                                    let n = ia.len() - 16; let w = ia[..n].to_vec(); let g = |i: usize| ia[n + i];
                                                    let yi = self.abc_ikya(&w, g(0), g(1), g(2), g(3), g(4), g(5), g(7), g(9), g(11), g(12), g(13))?;
                                                    let (_, a1, a2) = self.eq_ends(yr)?; let (_, b1, b2) = self.eq_ends(yi)?;
                                                    eprintln!("OTK: core Q vs IKYA parallel {} {}", a1 == b1, a2 == b2);
                                                    {
                                                        let mut ex: Vec<(String, TmId)> = vec![];
                                                        if std::env::var("KCORE_RULES").is_ok() {
                                                            for (ix, &t) in ia.iter().enumerate() {
                                                                if ix == n + 15 || ix == n + 14 || ex.iter().any(|e| e.1 == t) || matches!(self.st.tmd(t), Tm::Var(_) | Tm::Coh(..)) { continue; }
                                                                let ty = self.infer(t)?;
                                                                ex.push((format!("{}i{}", if matches!(self.st.tyd(ty), Ty::Eqv(..)) { "!" } else { "" }, ix), t));
                                                            }
                                                        }
                                                        let mut st = vec![yr, yi]; let mut sn = std::collections::HashSet::new(); let mut pqr: Option<Vec<TmId>> = None; let mut fl: Vec<TmId> = vec![];
                                                        while let Some(x) = st.pop() {
                                                            if !sn.insert(x) { continue; }
                                                            if let Tm::Sg(k, _, a) = self.st.tmd(x).clone() {
                                                                if matches!(k, SgK::ArrU(_)) && pqr.is_none() { pqr = Some(a[..3].to_vec()); }
                                                                let txt = self.ppr(x);
                                                                if (txt.starts_with("lift0(B2, W,") || txt.starts_with("unit(B2, W,")) && !fl.contains(&x) && std::env::var("KNN_B2").is_ok() { fl.push(x); }
                                                            }
                                                            if let Ok(t) = self.infer(x) { let mut ws = vec![]; self.tms_in_ty_c(t, &mut ws); st.extend(ws); }
                                                            match self.st.tmd(x).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
                                                        }
                                                        for (i, x) in fl.iter().enumerate() { eprintln!("OTK: core B2 atom {} = {}", i, self.ppr(*x).chars().take(100).collect::<String>()); ex.push((format!("!LB{}", i), *x)); }
                                                        if std::env::var("KCORE_Q").is_ok() {
                                                            let mut st = vec![yr, yi]; let mut sn = std::collections::HashSet::new(); let mut qs: Vec<(String, TmId)> = vec![];
                                                            while let Some(x) = st.pop() {
                                                                if !sn.insert(x) { continue; }
                                                                let txt = self.ppr(x);
                                                                if txt.len() < 40 && (txt.starts_with("comp(u") || txt.starts_with("whiskR(m")) && !qs.iter().any(|q| q.1 == x) { qs.push((txt, x)); }
                                                                if let Ok(t) = self.infer(x) { let mut ws = vec![]; self.tms_in_ty_c(t, &mut ws); st.extend(ws); }
                                                                match self.st.tmd(x).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
                                                            }
                                                            qs.sort_by_key(|q| q.0.starts_with("whiskR"));
                                                            for (i, (t_, x)) in qs.iter().enumerate() { eprintln!("OTK: core Q atom {} = {}", i, t_); ex.push((format!("!Q{}", i), *x)); }
                                                        }
                                                        let exr: Vec<(&str, TmId)> = ex.iter().map(|(a, b)| (a.as_str(), *b)).collect();
                                                        if let Some(pqr) = pqr {
                                                            if std::env::var("KGEN_NOAUTO").is_ok() { std::env::set_var("KGEN_NOAUTO_ON", "1"); }
                                                            let r = self.rt_jarr_base(yr, yi, pqr[0], pqr[1], pqr[2], &exr);
                                                            std::env::remove_var("KGEN_NOAUTO_ON");
                                                            match r { Ok(_) => eprintln!("OTK: core Q ≡ IKYA by J base ok"), Err(e) => { let i = e.rfind("]:").unwrap_or(0); eprintln!("OTK: core J base failed: {} … {}", e.chars().take(200).collect::<String>(), &e[i..]) } }
                                                        }
                                                    }
                                                    (yr, yi)
                                                } else { (rn_, ika_) };
                                                let lk_ = *fa.last().unwrap();
                                                for (nm, t) in [("PA", pp), ("CYM", cym), ("LK", lk_), ("KNB", knb), ("R_n", rn_), ("IKA", ika_)] {
                                                    let mut has = [false; 3];
                                                    let mut st = vec![t]; let mut sn = std::collections::HashSet::new();
                                                    while let Some(x) = st.pop() {
                                                        if !sn.insert(x) { continue; }
                                                        let p_ = self.ppr(x);
                                                        if p_.starts_with("dlift1(B3, u1y, u2y") { has[0] = true; }
                                                        if p_.starts_with("dlift0(B3, u2y") { has[1] = true; }
                                                        if p_.starts_with("arrunit(B3, u1y, u2y") { has[2] = true; }
                                                        if let Ok(ty) = self.infer(x) { let mut ws = vec![]; self.tms_in_ty_c(ty, &mut ws); st.extend(ws); }
                                                        match self.st.tmd(x).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
                                                    }
                                                    eprintln!("OTK: {} has dlift1(ℓ) {} dlift0(c2) {} arrunit(ℓ) {}", nm, has[0], has[1], has[2]);
                                                }
                                                let base: Vec<(String, TmId)> = vec![("K".into(), kk), ("z0".into(), upz[0]), ("z1".into(), upz[1]), ("zi".into(), upz[2])];
                                                {
                                                    // KN′ ≡ IKA ; KNB over the three heads' own arguments (forced)
                                                    let Tm::Coh(_, ia) = self.st.tmd(ika_).clone() else { return Err("IKA".into()) };
                                                    let Tm::Coh(_, fa2) = self.st.tmd(knb).clone() else { return Err("KNB".into()) };
                                                    let Tm::Coh(_, pa_) = self.st.tmd(kfp).clone() else { return Err("KN′".into()) };
                                                    let mode = std::env::var("KNN_MODE").unwrap_or_default();
                                                    for variant in 0..4 {
                                                        let mut ex: Vec<(String, TmId)> = base.clone();
                                                        let srcs: Vec<(&str, &Vec<TmId>)> = match variant { 0 => vec![("p", &pa_), ("i", &ia), ("f", &fa2)], 1 => vec![("p", &pa_)], 2 => vec![("i", &ia), ("f", &fa2)], _ => vec![("p", &pa_), ("f", &fa2)] };
                                                        for (pre, xs) in srcs {
                                                            for (k, &x) in xs.iter().enumerate() {
                                                                if ex.iter().any(|e| e.1 == x) { continue; }
                                                                let ty = self.infer(x)?;
                                                                let isobj = matches!(self.st.tyd(ty), Ty::Star);
                                                                let isv = matches!(self.st.tmd(x), Tm::Var(_));
                                                                if isv { continue; }
                                                                let hn = self.abc_hname(x).unwrap_or_default();
                                                                let skipn: Vec<String> = std::env::var("KNN_SKIP").unwrap_or_else(|_| "comp,id".into()).split(',').map(|x| x.to_string()).collect();
                                                                if skipn.contains(&hn) { continue; }
                                                                let forced = !isobj && (mode.is_empty() || matches!(self.st.tyd(ty), Ty::Eqv(..)));
                                                                ex.push((format!("{}{}{}", if forced { "!" } else { "" }, pre, k), x));
                                                            }
                                                        }
                                                        let exr: Vec<(&str, TmId)> = ex.iter().map(|(n, t)| (n.as_str(), *t)).collect();
                                                        match self.rt_gen_auto(kfp, knid, &exr) { Ok(_) => eprintln!("OTK: KNN args variant {} ok", variant), Err(e) => { let n = e.chars().count(); eprintln!("OTK: KNN args variant {} failed: … {}", variant, { let _ = n; let i = e.find("argument for").or(e.find("entry ")).unwrap_or(0); e[i..].chars().take(500).collect::<String>() }) } }
                                                    }
                                                }
                                                {
                                                    let ka_ = self.rt_kfp_atoms(pp, cym, lk_)?;
                                                    let Tm::Coh(_, ia) = self.st.tmd(ika_).clone() else { return Err("IKA".into()) };
                                                    let Tm::Coh(_, fa2) = self.st.tmd(knb).clone() else { return Err("KNB".into()) };
                                                    {
                                                        let (_, rl, rr_) = self.eq_ends(rn_)?; let (_, il, ir) = self.eq_ends(ika_)?;
                                                        eprintln!("OTK: R_n vs IKA parallel {} {}", rl == il, rr_ == ir);
                                                        {
                                                            let i4 = ia[4];
                                                            let t4 = self.infer(i4)?;
                                                            let mut st = vec![rn_]; let mut sn = std::collections::HashSet::new(); let mut found = vec![];
                                                            while let Some(x) = st.pop() {
                                                                if !sn.insert(x) { continue; }
                                                                if let Ok(t) = self.infer(x) { if t == t4 && matches!(self.st.tmd(x), Tm::Sg(..)) && !found.contains(&x) { found.push(x); } let mut ws = vec![]; self.tms_in_ty_c(t, &mut ws); st.extend(ws); }
                                                                match self.st.tmd(x).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
                                                            }
                                                            {
                                                                // the arrunits in R_n and IKA, and J over each for R_n ≡ IKA
                                                                let mut us: Vec<TmId> = vec![];
                                                                for root in [rn_, ika_] {
                                                                    let mut st = vec![root]; let mut sn = std::collections::HashSet::new();
                                                                    while let Some(x) = st.pop() {
                                                                        if !sn.insert(x) { continue; }
                                                                        if let Tm::Sg(SgK::ArrU(_), _, a) = self.st.tmd(x).clone() { if !us.iter().any(|u| { if let Tm::Sg(_, _, b) = self.st.tmd(*u).clone() { b[..7] == a[..7] } else { false } }) { us.push(x); } }
                                                                        if let Ok(t) = self.infer(x) { let mut ws = vec![]; self.tms_in_ty_c(t, &mut ws); st.extend(ws); }
                                                                        match self.st.tmd(x).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
                                                                    }
                                                                }
                                                                let mut exj: Vec<(String, TmId)> = base.clone();
                                                                for (k, &x) in ia.iter().enumerate() {
                                                                    if exj.iter().any(|e| e.1 == x) || matches!(self.st.tmd(x), Tm::Var(_) | Tm::Coh(..)) { continue; }
                                                                    let ty = self.infer(x)?;
                                                                    if matches!(self.st.tyd(ty), Ty::Eqv(..)) { exj.push((format!("!i{}", k), x)); }
                                                                }
                                                                for (ui, u) in us.iter().enumerate() {
                                                                    let Tm::Sg(_, _, a) = self.st.tmd(*u).clone() else { continue };
                                                                    eprintln!("OTK: arrunit {} over [{} | {}]", ui, self.ppr(a[0]).chars().take(80).collect::<String>(), self.ppr(a[1]).chars().take(80).collect::<String>());
                                                                    if std::env::var("KNN_J").is_ok() {
                                                                        let exr: Vec<(&str, TmId)> = exj.iter().map(|(n, t)| (n.as_str(), *t)).collect();
                                                                        match self.rt_jarr(rn_, ika_, &a[..7], &exr) { Ok(_) => eprintln!("OTK: R_n ≡ IKA by J over arrunit {} ok", ui), Err(e) => eprintln!("OTK: J over arrunit {} failed: {}", ui, e.chars().take(500).collect::<String>()) }
                                                                    }
                                                                }
                                                            }
                                                            eprintln!("OTK: IKA i4 = {}", self.ppr(i4).chars().take(1500).collect::<String>());
                                                            for f in &found { eprintln!("OTK: R_n 2-lift (same {}) = {}", *f == i4, self.ppr(*f).chars().take(1500).collect::<String>()); if *f != i4 { eprintln!("OTK: diff {}", self.tm_diff(*f, i4).chars().take(1500).collect::<String>()); } }
                                                            for f in &found { if *f == i4 { continue; }
                                                                if let Tm::Sg(_, _, ta) = self.st.tmd(*f).clone() { let r_ = ta[2];
                                                                    if let Tm::Coh(h_, ra) = self.st.tmd(r_).clone() { eprintln!("OTK: T's move head {:?} with {} args", self.st.head_names.get(&h_), ra.len());
                                                                        if std::env::var("KNN_UT").is_ok() {
                                                                            let r_ut = (|| -> R<()> {
                                                                                let (p_, q_) = (ta[0], ta[1]);
                                                                                let (e0_, e1_) = (ra[5], ra[8]);
                                                                                let ci_ = self.refl_any(r_)?;
                                                                                let ut = self.arr_uniq0(p_, q_, r_, i4, e0_, e1_, ci_)?;
                                                                                let utt = self.infer(ut).map_err(|e| format!("U_T ill-typed: {}", e.chars().take(600).collect::<String>()))?;
                                                                                eprintln!("OTK: U_T : {}", self.pp_ty(utt).chars().take(300).collect::<String>());
                                                                                let mut ex: Vec<(String, TmId)> = if std::env::var("KGEN_NOAUTO").is_ok() { vec![] } else { base.clone() };
                                                                                for (k, &x) in ia.iter().enumerate() {
                                                                                    if ex.iter().any(|e| e.1 == x) || matches!(self.st.tmd(x), Tm::Var(_)) { continue; }
                                                                                    if std::env::var("KNN_UT_SKIP").unwrap_or_default().split(',').any(|q| q == k.to_string()) { continue; }
                                                                                    { let p2 = self.ppr(x); if p2.starts_with("comp(") || p2.starts_with("mcomp(") || p2.starts_with("id(") || matches!(self.st.tmd(x), Tm::Coh(..)) { continue; } }
                                                                                    let ty = self.infer(x)?;
                                                                                    if std::env::var("KGEN_NOAUTO").is_ok() && (matches!(self.st.tyd(ty), Ty::Star) || { let mut vs = vec![]; self.st.vars_in(x, &mut vs); !vs.iter().any(|v| { let vt = self.st.vars[*v as usize].ty; !matches!(self.st.tyd(vt), Ty::Star) }) }) { continue; }
                                                                                    let f_ = matches!(self.st.tyd(ty), Ty::Eqv(..));
                                                                                    ex.push((format!("{}i{}", if f_ { "!" } else { "" }, k), x));
                                                                                }
                                                                                for (k, &x) in ia.iter().enumerate() {
                                                                                    if ex.iter().any(|e| e.1 == x) || !matches!(self.st.tmd(x), Tm::Coh(..)) { continue; }
                                                                                    let Ok((_, l_, r2)) = self.eq_ends(x) else { continue };
                                                                                    if ex.iter().any(|e| (e.1 == l_ || e.1 == r2) && e.0.starts_with('!')) { ex.push((format!("!ic{}", k), x)); }
                                                                                }
                                                                                if std::env::var("KNN_UT_Q").is_ok() {
                                                                                    // θ u_x, θ m_x, θ ℓ_x as atoms (IKA's head has them free)
                                                                                    let ra7 = ra[7];
                                                                                    let mut qs: Vec<TmId> = vec![];
                                                                                    let mut stq = vec![rn_, ika_]; let mut snq = std::collections::HashSet::new();
                                                                                    while let Some(x) = stq.pop() {
                                                                                        if !snq.insert(x) { continue; }
                                                                                        if let Ok(t) = self.infer(x) { let mut ws = vec![]; self.tms_in_ty_c(t, &mut ws); stq.extend(ws); }
                                                                                        let p2 = self.ppr(x);
                                                                                        if (p2 == "comp(u1x, F)" || p2 == "comp(u2x, F)" || p2 == "whiskR(mx, F)") && !qs.contains(&x) { qs.push(x); }
                                                                                        match self.st.tmd(x).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => stq.extend(a), _ => {} }
                                                                                    }
                                                                                    for (k, q) in qs.iter().enumerate() { let nm = self.ppr(*q); eprintln!("OTK: Q atom {} = {}", k, nm); ex.push((format!("!Q{}", k), *q)); }
                                                                                    if std::env::var("KNN_UT_P").is_ok() { ex.push(("!P".into(), ra7)); }
                                                                                    // the cone's cells into θ u_x, renamed so their types follow
                                                                                    {
                                                                                        let mut stq = vec![rn_, ika_]; let mut snq = std::collections::HashSet::new(); let mut vs: Vec<TmId> = vec![];
                                                                                        while let Some(x) = stq.pop() {
                                                                                            if !snq.insert(x) { continue; }
                                                                                            if let Ok(t) = self.infer(x) { let mut ws = vec![]; self.tms_in_ty_c(t, &mut ws); stq.extend(ws); }
                                                                                            if let Tm::Var(_) = self.st.tmd(x) { if let Ok(t) = self.infer(x) { let mut ws = vec![]; self.tms_in_ty_c(t, &mut ws); if ws.iter().any(|w| qs.contains(w)) && !vs.contains(&x) { vs.push(x); } } }
                                                                                            match self.st.tmd(x).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => stq.extend(a), _ => {} }
                                                                                        }
                                                                                        for v in vs { let nm = self.ppr(v); eprintln!("OTK: renamed var {}", nm); ex.push((format!("%{}", nm), v)); }
                                                                                    }
                                                                                }
                                                                                if std::env::var("KNN_UT_AKT").is_ok() {
                                                                                    // the θ-side lift [θu₁x, θu₂x, θm_x]: its arrunits' Ak's in solved form, unit-β at it
                                                                                    let mut st2 = vec![rn_, ika_]; let mut sn2 = std::collections::HashSet::new(); let mut lth: Option<TmId> = None;
                                                                                    while let Some(t) = st2.pop() {
                                                                                        if !sn2.insert(t) { continue; }
                                                                                        if let Tm::Sg(SgK::ArrL, _, a) = self.st.tmd(t).clone() { if self.ppr(a[0]) == "comp(u1x, F)" { lth = Some(t); } }
                                                                                        if let Ok(ty) = self.infer(t) { let mut ws = vec![]; self.tms_in_ty_c(ty, &mut ws); st2.extend(ws); }
                                                                                        match self.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st2.extend(a), _ => {} }
                                                                                    }
                                                                                    if let Some(lt) = lth {
                                                                                        let Tm::Sg(_, _, fl) = self.st.tmd(lt).clone() else { return Err("Lθ".into()) };
                                                                                        let kl0 = self.acs_sg_pub(SgK::ArrK0, fl.clone())?;
                                                                                        let kl1 = self.acs_sg_pub(SgK::ArrK1, fl.clone())?;
                                                                                        let kli = self.acs_sg_pub(SgK::ArrKi, fl.clone())?;
                                                                                        let mut aks: Vec<TmId> = vec![]; let mut ubs: Vec<TmId> = vec![];
                                                                                        for &t in sn2.iter() {
                                                                                            if let Tm::Sg(SgK::ArrU(_), _, a) = self.st.tmd(t).clone() {
                                                                                                if a.len() > 3 && a[0] == fl[0] && a[1] == fl[1] && a[2] == fl[2] {
                                                                                                    if a[3] == lt { if !ubs.contains(&t) { ubs.push(t); } continue; }
                                                                                                    if let Ok((_, l, _)) = self.eq_ends(t) { if let Ok((ws_, k)) = self.etr_parts(l) {
                                                                                                        let ok = ((k == kl0 || k == kl1) && self.esym_arg_pub(ws_).is_ok()) || (k == kli);
                                                                                                        if ok && !aks.contains(&t) { aks.push(t); } } }
                                                                                                }
                                                                                            }
                                                                                        }
                                                                                        eprintln!("OTK: Lθ found; {} Ak's, {} at the lift", aks.len(), ubs.len());
                                                                                        for (i, t) in aks.iter().enumerate() { let (sx, stt) = self.rt_aks(*t).map_err(|e| format!("[Lθ solve] {}", e))?; ex.push((format!("!TAS{}", i), sx)); ex.push((format!("!TAT{}", i), stt)); }
                                                                                        for (i, t) in ubs.iter().enumerate() { let b_ = self.rt_akb(*t)?; ex.push((format!("TUB{}", i), b_)); }
                                                                                    } else { eprintln!("OTK: no Lθ"); }
                                                                                }
                                                                                if std::env::var("KNN_UT_AK").is_ok() {
                                                                                    // ky's (and any arrunit's) Ak at ℓ_y's κ's, in solved form
                                                                                    let fl = vec![p_, ra[4]]; let _ = fl;
                                                                                    let Tm::Sg(_, _, la_) = self.st.tmd(p_).clone() else { return Err("ℓ_y".into()) };
                                                                                    let fly = la_.clone();
                                                                                    let liftl = p_;
                                                                                    let kl0 = self.acs_sg_pub(SgK::ArrK0, fly.clone())?;
                                                                                    let kl1 = self.acs_sg_pub(SgK::ArrK1, fly.clone())?;
                                                                                    let kli = self.acs_sg_pub(SgK::ArrKi, fly.clone())?;
                                                                                    let mut st2 = vec![rn_, ika_]; let mut sn2 = std::collections::HashSet::new(); let mut aks: Vec<TmId> = vec![];
                                                                                    while let Some(t) = st2.pop() {
                                                                                        if !sn2.insert(t) { continue; }
                                                                                        if let Tm::Sg(SgK::ArrU(_), _, a) = self.st.tmd(t).clone() {
                                                                                            if a.len() > 3 && a[3] != liftl {
                                                                                                if let Ok((_, l, _)) = self.eq_ends(t) { if let Ok((ws_, k)) = self.etr_parts(l) {
                                                                                                    let ok = ((k == kl0 || k == kl1) && self.esym_arg_pub(ws_).is_ok()) || (k == kli);
                                                                                                    if ok && !aks.contains(&t) { aks.push(t); } } }
                                                                                            }
                                                                                        }
                                                                                        match self.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st2.extend(a), _ => {} }
                                                                                    }
                                                                                    eprintln!("OTK: {} Ak's at ℓ_y's κ's", aks.len());
                                                                                    for (i, t) in aks.iter().enumerate() {
                                                                                        let (sx, stt) = self.rt_aks(*t).map_err(|e| format!("[ℓ_y solve] {}", e))?;
                                                                                        ex.push((format!("!LAS{}", i), sx)); ex.push((format!("!LAT{}", i), stt));
                                                                                    }
                                                                                    if std::env::var("KNN_UT_NOIC").is_ok() { ex.retain(|e| !e.0.starts_with("!ic")); }
                                                                                }
                                                                                if std::env::var("KNN_UT_RARGS").is_ok() {
                                                                                    // R_n's own arguments, by the same rules as IKA's
                                                                                    let Tm::Coh(_, rna) = self.st.tmd(rn_).clone() else { return Err("R_n".into()) };
                                                                                    for (k, &x) in rna.iter().enumerate() {
                                                                                        if ex.iter().any(|e| e.1 == x) || matches!(self.st.tmd(x), Tm::Var(_)) { continue; }
                                                                                        { let p2 = self.ppr(x); if p2.starts_with("comp(") || p2.starts_with("mcomp(") || p2.starts_with("id(") || matches!(self.st.tmd(x), Tm::Coh(..)) { continue; } }
                                                                                        let ty = self.infer(x)?;
                                                                                        if matches!(self.st.tyd(ty), Ty::Star) { continue; }
                                                                                        { let mut vs = vec![]; self.st.vars_in(x, &mut vs); if !vs.iter().any(|v| { let vt = self.st.vars[*v as usize].ty; !matches!(self.st.tyd(vt), Ty::Star) }) { continue; } }
                                                                                        let f_ = matches!(self.st.tyd(ty), Ty::Eqv(..));
                                                                                        ex.push((format!("{}r{}", if f_ { "!" } else { "" }, k), x));
                                                                                    }
                                                                                }
                                                                                ex.push(("T".into(), *f));
                                                                                if std::env::var("KNN_UT_NOU").is_err() { ex.push(("!UT".into(), ut)); }
                                                                                for eps in 0..2usize {
                                                                                    let ak = self.arr_ak_at(p_, q_, r_, i4, e0_, e1_, ci_, eps)?;
                                                                                    let (sx, stt) = self.rt_aks(ak).map_err(|e| format!("[UT solve {}] {}", eps, e))?;
                                                                                    ex.push((format!("!UAS{}", eps), sx));
                                                                                    if std::env::var("KNN_UT_NOT").is_err() { ex.push((format!("!UAT{}", eps), stt)); }
                                                                                }
                                                                                let exr: Vec<(&str, TmId)> = ex.iter().map(|(n, t)| (n.as_str(), *t)).collect();
                                                                                if std::env::var("KNN_UT_FAC").is_ok() {
                                                                                    let (_, rl, rr2) = self.eq_ends(rn_)?; let (_, il, ir2) = self.eq_ends(ika_)?;
                                                                                    for (nm, x, y) in [("lhs", rl, il), ("rhs", rr2, ir2)] {
                                                                                        let mut fx = vec![]; self.abc_etr_factors(x, &mut fx); let mut fy = vec![]; self.abc_etr_factors(y, &mut fy);
                                                                                        eprintln!("OTK: R_n {} {} factors, IKA {} {} factors", nm, fx.len(), nm, fy.len());
                                                                                        for (k, t) in fx.iter().enumerate() { let inb = fy.contains(t); eprintln!("OTK:  R_n.{}[{}] shared {} : {}", nm, k, inb, self.abc_dtree(*t, 1).chars().take(160).collect::<String>()); }
                                                                                        for (k, t) in fy.iter().enumerate() { let inb = fx.contains(t); eprintln!("OTK:  IKA.{}[{}] shared {} : {}", nm, k, inb, self.abc_dtree(*t, 1).chars().take(160).collect::<String>()); }
                                                                                    }
                                                                                }
                                                                                if std::env::var("KNN_UT_VL").is_ok() {
                                                                                    // composites with the B4 lift of ℓ_y as forced atoms, so its β and naturality contract them
                                                                                    let mut stq = vec![rn_, ika_]; let mut snq = std::collections::HashSet::new(); let mut vl: Vec<TmId> = vec![];
                                                                                    while let Some(x) = stq.pop() {
                                                                                        if !snq.insert(x) { continue; }
                                                                                        if let Ok(t) = self.infer(x) { let mut ws = vec![]; self.tms_in_ty_c(t, &mut ws); stq.extend(ws); }
                                                                                        if self.abc_hname(x).map(|h| h == "comp").unwrap_or(false) {
                                                                                            if let Tm::Coh(_, ca) = self.st.tmd(x).clone() { let lst_ = *ca.last().unwrap(); if let Tm::Sg(SgK::Lift(_), _, la2) = self.st.tmd(lst_).clone() { if la2.last() == Some(&p_) && !vl.contains(&x) { vl.push(x); } } }
                                                                                        }
                                                                                        if std::env::var("KNN_UT_VLA").is_ok() && matches!(self.st.tmd(x), Tm::Coh(..)) && !vl.contains(&x) {
                                                                                            // every non-object leaf of x is ℓ_y's B4 lift
                                                                                            let mut ok = true; let mut hasl = false; let mut s3 = vec![x];
                                                                                            while let Some(y) = s3.pop() {
                                                                                                let isobj = self.infer(y).map(|t| matches!(self.st.tyd(t), Ty::Star)).unwrap_or(false);
                                                                                                if isobj { continue; }
                                                                                                match self.st.tmd(y).clone() {
                                                                                                    Tm::Coh(_, a) | Tm::MM(_, a) => s3.extend(a),
                                                                                                    Tm::Sg(SgK::Lift(_), _, la2) if la2.last() == Some(&p_) => { hasl = true; }
                                                                                                    Tm::Sg(SgK::Up(_), _, _) | Tm::Sg(SgK::Car(_), _, _) => {}
                                                                                                    _ => { let mut vs = vec![]; self.st.vars_in(y, &mut vs); if !vs.is_empty() { ok = false; break; } }
                                                                                                }
                                                                                            }
                                                                                            if ok && hasl { vl.push(x); }
                                                                                        }
                                                                                        if std::env::var("KNN_UT_VLU").is_ok() && self.abc_hname(x).map(|h| h != "comp" && h != "refl").unwrap_or(false) {
                                                                                            if let Tm::Coh(_, ca) = self.st.tmd(x).clone() { if let Some(&lst_) = ca.last() { if let Tm::Sg(SgK::Lift(_), _, la2) = self.st.tmd(lst_).clone() { if la2.last() == Some(&p_) && ca.len() <= 4 && !vl.contains(&x) { vl.push(x); } } } }
                                                                                        }
                                                                                        match self.st.tmd(x).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => stq.extend(a), _ => {} }
                                                                                    }
                                                                                    for (k, x) in vl.iter().enumerate() { eprintln!("OTK: VL {} = {}", k, self.ppr(*x).chars().take(150).collect::<String>()); ex.push((format!("!VL{}", k), *x)); }
                                                                                }
                                                                                if std::env::var("KNN_UT_KEEPL").is_ok() {
                                                                                    // ℓ_y's B4 (and other sig) lifts kept as terms over ℓ_y, as IKA's head has them
                                                                                    let mut stq = vec![rn_, ika_]; let mut snq = std::collections::HashSet::new(); let mut kl: Vec<TmId> = vec![];
                                                                                    while let Some(x) = stq.pop() {
                                                                                        if !snq.insert(x) { continue; }
                                                                                        if let Ok(t) = self.infer(x) { let mut ws = vec![]; self.tms_in_ty_c(t, &mut ws); stq.extend(ws); }
                                                                                        if let Tm::Sg(SgK::Lift(_), _, la2) = self.st.tmd(x).clone() { if la2.last() == Some(&p_) && !kl.contains(&x) { kl.push(x); } }
                                                                                        if std::env::var("KNN_UT_KEEPX").is_ok() { if let Tm::Sg(SgK::Lift(_), bx, la2) = self.st.tmd(x).clone() { if la2.len() == 2 && (self.ppr(la2[1]).starts_with("dlift(B3, u1x") || la2[1] == ra[7]) && !kl.contains(&x) { let _ = bx; kl.push(x); } } }
                                                                                        match self.st.tmd(x).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => stq.extend(a), _ => {} }
                                                                                    }
                                                                                    if std::env::var("KNN_UT_KEEPB").is_ok() {
                                                                                        // every term at ℓ_y's B4 signature
                                                                                        let b4 = kl.iter().find_map(|x| if let Tm::Sg(SgK::Lift(_), b, _) = self.st.tmd(*x) { Some(*b) } else { None });
                                                                                        if let Some(b4) = b4 { for &x in snq.iter() { if let Tm::Sg(k, b, _) = self.st.tmd(x).clone() { if b == b4 && matches!(k, SgK::Lift(_)) && !kl.contains(&x) { kl.push(x); } } } }
                                                                                    }
                                                                                    if std::env::var("KNN_UT_KEEPN").is_ok() {
                                                                                        // and every non-object signature term built on a kept one
                                                                                        loop {
                                                                                            let mut added = false;
                                                                                            for &x in snq.iter() {
                                                                                                if kl.contains(&x) { continue; }
                                                                                                if let Tm::Sg(_, _, a) = self.st.tmd(x).clone() {
                                                                                                    let isobj = self.infer(x).map(|t| matches!(self.st.tyd(t), Ty::Star)).unwrap_or(true);
                                                                                                    let deep = |ck: &Checker, ys: &Vec<TmId>, kl: &Vec<TmId>| -> bool { let mut st6: Vec<TmId> = ys.clone(); let mut n6 = 0; while let Some(z) = st6.pop() { n6 += 1; if n6 > 5000 { break; } if kl.contains(&z) { return true; } if let Tm::Coh(_, a6) | Tm::MM(_, a6) = ck.st.tmd(z).clone() { st6.extend(a6); } } false };
                                                                                                    if !isobj && deep(self, &a, &kl) { kl.push(x); added = true; }
                                                                                                }
                                                                                            }
                                                                                            if !added { break; }
                                                                                        }
                                                                                        // and the signature terms inside kept ones that do not contain ℓ_y or a given atom
                                                                                        let given: Vec<TmId> = ex.iter().map(|e| e.1).collect();
                                                                                        let mut s4: Vec<TmId> = kl.clone(); let mut sn4 = std::collections::HashSet::new();
                                                                                        while let Some(x) = s4.pop() {
                                                                                            if !sn4.insert(x) { continue; }
                                                                                            if let Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) = self.st.tmd(x).clone() {
                                                                                                for y in a {
                                                                                                    if y == p_ || given.contains(&y) { continue; }
                                                                                                    let isobj = self.infer(y).map(|t| matches!(self.st.tyd(t), Ty::Star)).unwrap_or(true);
                                                                                                    if matches!(self.st.tmd(y), Tm::Sg(..)) && !isobj && !kl.contains(&y) {
                                                                                                        // contains ℓ_y?
                                                                                                        let mut s5 = vec![y]; let mut hit = false; let mut sn5 = std::collections::HashSet::new();
                                                                                                        while let Some(z) = s5.pop() { if !sn5.insert(z) { continue; } if z == p_ || (given.contains(&z) && !matches!(self.infer(z).map(|t| self.st.tyd(t).clone()), Ok(Ty::Star))) { hit = true; break; } if let Tm::Sg(_, _, a5) | Tm::Coh(_, a5) | Tm::MM(_, a5) = self.st.tmd(z).clone() { s5.extend(a5); } }
                                                                                                        if !hit { let mut vs = vec![]; self.st.vars_in(y, &mut vs); if vs.iter().any(|v| { let vt = self.st.vars[*v as usize].ty; !matches!(self.st.tyd(vt), Ty::Star) }) { hit = true; } }
                                                                                                        if !hit { kl.push(y); }
                                                                                                    }
                                                                                                    s4.push(y);
                                                                                                }
                                                                                            }
                                                                                        }
                                                                                    }
                                                                                    for (k, x) in kl.iter().enumerate() { eprintln!("OTK: kept {} = {}", k, self.ppr(*x).chars().take(150).collect::<String>()); ex.push((format!("=L{}", k), *x)); }
                                                                                }
                                                                                if std::env::var("KNN_UT_SUF").is_ok() {
                                                                                    let (_, rl, rr2) = self.eq_ends(rn_)?;
                                                                                    // the shared suffix: the longest common right-nested tail of both ends
                                                                                    let tails = |ck: &mut Checker, x: TmId| -> Vec<TmId> { let mut v = vec![x]; let mut c = x; while let Ok((_, b2)) = ck.etr_parts(c) { if !matches!(ck.st.tmd(c), Tm::Coh(..)) || ck.abc_hname(c).map(|h| h != "etr").unwrap_or(true) { break; } v.push(b2); c = b2; } v };
                                                                                    let tl = tails(self, rl); let tr = tails(self, rr2);
                                                                                    let sfx = tl.iter().find(|t| tr.contains(t)).copied();
                                                                                    if let Some(sx) = sfx {
                                                                                        let (_, sa, sb) = self.eq_ends(sx)?;
                                                                                        eprintln!("OTK: shared suffix : {} ≡ {}", self.ppr(sa).chars().take(120).collect::<String>(), self.ppr(sb).chars().take(200).collect::<String>());
                                                                                        ex.push(("!SFX".into(), sx));
                                                                                        if std::env::var("KNN_UT_SUF_CC").is_ok() { ex.push(("!CC".into(), sb)); }
                                                                                    } else { eprintln!("OTK: no shared suffix"); }
                                                                                }
                                                                                if std::env::var("KNN_UT_PLUS").is_ok() {
                                                                                    let (_, rl, rr2) = self.eq_ends(rn_)?;
                                                                                    let mut k_ = 0;
                                                                                    for x in [rl, rr2] { let mut fx = vec![]; self.abc_etr_factors(x, &mut fx);
                                                                                        for t in fx { let ps = self.ppr(t); if ps.contains("B4") || ps.contains("B2") { if !ex.iter().any(|e| e.1 == t) { eprintln!("OTK: + atom {} = {}", k_, self.abc_dtree(t, 1).chars().take(100).collect::<String>()); ex.push((format!("+E{}", k_), t)); k_ += 1; } } } }
                                                                                }
                                                                                if std::env::var("KNN_UT_OPQ").is_ok() {
                                                                                    // the cone's lift at U0(B4) (every component, and its arrow) as opaque atoms
                                                                                    let mut st9 = vec![rn_, ika_]; let mut sn9 = std::collections::HashSet::new(); let mut opq: Vec<TmId> = vec![];
                                                                                    while let Some(x) = st9.pop() {
                                                                                        if !sn9.insert(x) { continue; }
                                                                                        if let Tm::Sg(SgK::Lift(_), b9, a9) = self.st.tmd(x).clone() {
                                                                                            let has_tas = { let mut s9 = a9.clone(); let mut sn = std::collections::HashSet::new(); let mut h9 = false; while let Some(z) = s9.pop() { if !sn.insert(z) { continue; } if self.abc_hname(z).map(|h| h.starts_with("acs_tas")).unwrap_or(false) { h9 = true; break; } if let Tm::Sg(_, _, a8) | Tm::Coh(_, a8) | Tm::MM(_, a8) = self.st.tmd(z).clone() { s9.extend(a8); } } h9 };
                                                                                            if has_tas {
                                                                                                for k in 0..4u32 { let t = self.st.tm(Tm::Sg(SgK::Lift(k), b9, a9.clone())); if self.infer(t).is_ok() && !opq.contains(&t) { opq.push(t); } }
                                                                                                if let Some(&ar) = a9.last() { if !opq.contains(&ar) { opq.push(ar); } }
                                                                                            }
                                                                                        }
                                                                                        if let Ok(t) = self.infer(x) { let mut ws = vec![]; self.tms_in_ty_c(t, &mut ws); st9.extend(ws); }
                                                                                        match self.st.tmd(x).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st9.extend(a), _ => {} }
                                                                                    }
                                                                                    for (i, &x) in opq.iter().enumerate() { eprintln!("OTK: OPQ{} = {}", i, self.ppr(x).chars().take(100).collect::<String>()); ex.insert(0, (format!("!OPQ{}", i), x)); }
                                                                                }
                                                                                if std::env::var("KNN_UT_REST").is_ok() {
                                                                                    // IKA's REST (the shared suffix, where the cone's lift and U_θ sit) as one opaque atom
                                                                                    if let Tm::Coh(_, a9) = self.st.tmd(ika_).clone() {
                                                                                        let rest9 = a9[a9.len() - 1];
                                                                                        eprintln!("OTK: REST = {}", self.ppr(rest9).chars().take(200).collect::<String>());
                                                                                        ex.insert(0, ("!REST".to_string(), rest9));
                                                                                        if std::env::var("KNN_UT_RESTF").is_ok() { ex.insert(0, ("RF".to_string(), a9[a9.len() - 2])); }
                                                                                    }
                                                                                }
                                                                                let exr: Vec<(&str, TmId)> = ex.iter().map(|(n, t)| (n.as_str(), *t)).collect();
                                                                                if std::env::var("KNN_UT_JTH").is_ok() {
                                                                                    // J over U_θ (sgm.aks[2]), as R_f ≡ IKM at end 0
                                                                                    let (xi_, yi_, th_) = self.ac_arrow_ends(b, g)?;
                                                                                    let sgm2 = self.ac_sigma(th_, m[xi_ - 1], m[yi_ - 1], c[g - 1], c2[g - 1], m[g - 1])?;
                                                                                    let mut a2u = sgm2.aks[2].clone();
                                                                                    if std::env::var("KNN_UT_JU3").is_ok() {
                                                                                        let mut st8 = vec![rn_, ika_]; let mut sn8 = std::collections::HashSet::new(); let mut us: Vec<Vec<TmId>> = vec![];
                                                                                        while let Some(x) = st8.pop() {
                                                                                            if !sn8.insert(x) { continue; }
                                                                                            if let Tm::Sg(SgK::ArrU(_), _, a) = self.st.tmd(x).clone() { if a.len() > 6 && a[..3] == a2u[..3] && a[3] != a2u[3] && !us.iter().any(|u| u[3] == a[3]) { us.push(a[..7].to_vec()); } }
                                                                                            if let Ok(t) = self.infer(x) { let mut ws = vec![]; self.tms_in_ty_c(t, &mut ws); st8.extend(ws); }
                                                                                            match self.st.tmd(x).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st8.extend(a), _ => {} }
                                                                                        }
                                                                                        for u in &us { eprintln!("OTK: other arrunit at L_θ, d = {}", self.ppr(u[3]).chars().take(120).collect::<String>()); }
                                                                                        if let Some(u) = us.first() { a2u = u.clone(); }
                                                                                    }
                                                                                    eprintln!("OTK: U_θ d = {}", self.ppr(a2u[3]).chars().take(120).collect::<String>());
                                                                                    let exr2: Vec<(&str, TmId)> = exr.iter().filter(|e| !(std::env::var("KNN_UT_NOIC").is_ok() && e.0.starts_with("!ic"))).copied().collect();
                                                                                    if std::env::var("KGEN_NOAUTO").is_ok() { std::env::set_var("KGEN_NOAUTO_ON", "1"); }
                                                                                    if std::env::var("KNN_UT_FREEZE").is_ok() {
                                                                                        // hold fixed the shared suffix of the two sides' ends (its type has no θ ℓ_x)
                                                                                        let (_, rl, rr2) = self.eq_ends(rn_)?;
                                                                                        let tails = |ck: &mut Checker, x: TmId| -> Vec<TmId> { let mut v = vec![x]; let mut c_ = x; while let Ok((_, b2)) = ck.etr_parts(c_) { if ck.abc_hname(c_).map(|h| h != "etr").unwrap_or(true) { break; } v.push(b2); c_ = b2; } v };
                                                                                        let tl = tails(self, rl); let tr = tails(self, rr2);
                                                                                        let mut fz: Vec<TmId> = vec![];
                                                                                        // the longest shared tail, and every factor in it
                                                                                        if let Some(sx) = tl.iter().find(|t| tr.contains(t)).copied() { fz.push(sx); let mut fs = vec![]; self.abc_etr_factors(sx, &mut fs); fz.extend(fs); }
                                                                                        // and every subterm of R_n, IKA whose pp mentions acs_tas2 but whose type does not mention θ ℓ_x
                                                                                        if std::env::var("KNN_UT_FREEZE2").is_ok() {
                                                                                            let thl = a2u[3];
                                                                                            let mut st7 = vec![rn_, ika_]; let mut sn7 = std::collections::HashSet::new();
                                                                                            while let Some(x) = st7.pop() {
                                                                                                if !sn7.insert(x) { continue; }
                                                                                                let mut ws = vec![]; if let Ok(t) = self.infer(x) { self.tms_in_ty_c(t, &mut ws); }
                                                                                                let mut s8 = ws.clone(); let mut hit = false; let mut sn8 = std::collections::HashSet::new();
                                                                                                while let Some(z) = s8.pop() { if !sn8.insert(z) { continue; } if z == thl { hit = true; break; } if let Tm::Sg(_, _, a8) | Tm::Coh(_, a8) | Tm::MM(_, a8) = self.st.tmd(z).clone() { s8.extend(a8); } }
                                                                                                let has_tas = { let mut s9 = vec![x]; let mut sn9 = std::collections::HashSet::new(); let mut h9 = false; while let Some(z) = s9.pop() { if !sn9.insert(z) { continue; } if self.abc_hname(z).map(|h| h == "acs_tas2").unwrap_or(false) { h9 = true; break; } if let Tm::Sg(_, _, a9) | Tm::Coh(_, a9) | Tm::MM(_, a9) = self.st.tmd(z).clone() { s9.extend(a9); } } h9 };
                                                                                                if !hit && has_tas && matches!(self.st.tmd(x), Tm::Sg(..)) { if !fz.contains(&x) { eprintln!("OTK: freeze {}", self.ppr(x).chars().take(100).collect::<String>()); fz.push(x); } continue; }
                                                                                                match self.st.tmd(x).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st7.extend(a), _ => {} }
                                                                                            }
                                                                                        }
                                                                                        if std::env::var("KNN_UT_TASDBG").is_ok() {
                                                                                            // where acs_tas2 occurs outside the frozen terms: the chain of heads above it
                                                                                            let mut stp: Vec<(TmId, Vec<String>)> = vec![(rn_, vec!["R_n".into()]), (ika_, vec!["IKA".into()])]; let mut snp = std::collections::HashSet::new(); let mut shown = 0;
                                                                                            while let Some((x, path)) = stp.pop() {
                                                                                                if fz.contains(&x) || !snp.insert(x) { continue; }
                                                                                                let hn = self.abc_hname(x).unwrap_or_else(|| match self.st.tmd(x) { Tm::Sg(k, _, _) => format!("{:?}", k).chars().take(12).collect(), _ => "?".into() });
                                                                                                if hn == "acs_tas2" { if shown < 6 { eprintln!("OTK: tas2 at {}", path.join(" > ")); } shown += 1; continue; }
                                                                                                if let Ok(t) = self.infer(x) { let mut ws = vec![]; self.tms_in_ty_c(t, &mut ws); for w in ws { let mut p2 = path.clone(); p2.push(format!("ty({})", hn)); stp.push((w, p2)); } }
                                                                                                if let Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) = self.st.tmd(x).clone() { for (k, y) in a.into_iter().enumerate() { let mut p2 = path.clone(); p2.push(format!("{}#{}", hn, k)); stp.push((y, p2)); } }
                                                                                            }
                                                                                            eprintln!("OTK: tas2 occurrences outside frozen: {}", shown);
                                                                                        }
                                                                                        eprintln!("OTK: freezing {} terms", fz.len());
                                                                                        std::env::set_var("KJ_FREEZE_IDS", fz.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","));
                                                                                    }
                                                                                    if std::env::var("KNN_UT_AUTOC").is_ok() {
                                                                                        // signature terms with c₁f or c₂f among their arguments stay atoms (their types change with θu_x)
                                                                                        let cfs: Vec<TmId> = { let mut v = vec![]; for &x in [c[g - 1]].iter() { v.push(x); } for &x in [c2[g - 1]].iter() { v.push(x); } v };
                                                                                        let mut st7 = vec![rn_, ika_]; let mut sn7 = std::collections::HashSet::new(); let mut au: Vec<TmId> = vec![];
                                                                                        while let Some(x) = st7.pop() {
                                                                                            if !sn7.insert(x) { continue; }
                                                                                            if let Ok(t) = self.infer(x) { let mut ws = vec![]; self.tms_in_ty_c(t, &mut ws); st7.extend(ws); }
                                                                                            if let Tm::Sg(_, _, a) = self.st.tmd(x).clone() {
                                                                                                if a.iter().any(|y| cfs.contains(y)) && !au.contains(&x) { au.push(x); }
                                                                                            }
                                                                                            match self.st.tmd(x).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st7.extend(a), _ => {} }
                                                                                        }
                                                                                        for x in &au { eprintln!("OTK: auto {}", self.ppr(*x).chars().take(90).collect::<String>()); }
                                                                                        std::env::set_var("KGEN_AUTO_IDS", au.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","));
                                                                                    }
                                                                                    let (mut rn_j, mut ika_j) = (rn_, ika_);
                                                                                    if std::env::var("KNN_UT_HFIX").is_ok() {
                                                                                        // B4's unit at θℓ_x takes h : υ₁ ; g ≡ θℓ_x; write it as (h ; U_θ⁻¹) ; U_θ, so that J moves only the last U_θ
                                                                                        let uth = self.arr_uniq0(a2u[0], a2u[1], a2u[2], a2u[3], a2u[4], a2u[5], a2u[6])?;
                                                                                        let mut st7 = vec![rn_, ika_]; let mut sn7 = std::collections::HashSet::new(); let mut hs: Vec<TmId> = vec![];
                                                                                        while let Some(x) = st7.pop() {
                                                                                            if !sn7.insert(x) { continue; }
                                                                                            if std::env::var("KNN_UT_HFIX2").is_ok() {
                                                                                                if self.abc_hname(x).map(|h| h.starts_with("acs_tas")).unwrap_or(false) { if let Ok((_, _, rr9)) = self.eq_ends(x) { if rr9 == a2u[3] && !hs.contains(&x) { hs.push(x); } } }
                                                                                            } else if let Tm::Sg(SgK::Unit(_), _, a) = self.st.tmd(x).clone() {
                                                                                                for &y in a.iter() { if let Ok((_, _, rr9)) = self.eq_ends(y) { if rr9 == a2u[3] && !hs.contains(&y) && !matches!(self.st.tmd(y), Tm::Sg(SgK::Lift(_), ..)) { hs.push(y); } } }
                                                                                            }
                                                                                            if let Ok(t) = self.infer(x) { let mut ws = vec![]; self.tms_in_ty_c(t, &mut ws); st7.extend(ws); }
                                                                                            match self.st.tmd(x).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st7.extend(a), _ => {} }
                                                                                        }
                                                                                        let mut memo: HashMap<(TmId, u32), TmId> = HashMap::new();
                                                                                        for &h in &hs {
                                                                                            eprintln!("OTK: HFIX h = {}", self.ppr(h).chars().take(160).collect::<String>());
                                                                                            let us = self.esym1(uth)?;
                                                                                            let h0 = self.etr_any(h, us)?;
                                                                                            let h1 = self.etr_any(h0, uth)?;
                                                                                            for k in 0..8 { memo.insert((h, k), h1); }
                                                                                        }
                                                                                        rn_j = self.st.map_tm(rn_, 0, &mut |_, _, _| None, &mut memo);
                                                                                        ika_j = self.st.map_tm(ika_, 0, &mut |_, _, _| None, &mut memo);
                                                                                        if std::env::var("KHF_WHERE").is_ok() {
                                                                                            let mut st = vec![rn_j]; let mut sn = std::collections::HashSet::new();
                                                                                            let contains = |ck: &Checker, t: TmId, h: TmId| { let mut st = vec![t]; let mut sn = std::collections::HashSet::new(); while let Some(x) = st.pop() { if x == h { return true; } if !sn.insert(x) { continue; } match ck.st.tmd(x).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} } } false };
                                                                                            while let Some(x) = st.pop() {
                                                                                                if !sn.insert(x) { continue; }
                                                                                                let a = match self.st.tmd(x).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => a, _ => continue };
                                                                                                for (j, &y) in a.iter().enumerate() { for &h in &hs { if y == h { eprintln!("HFW plain h as arg {} of {}", j, self.ppr(x).chars().take(150).collect::<String>()); } } }
                                                                                                if self.abc_hname(x).map(|h| h.starts_with("abc_mvl2")).unwrap_or(false) {
                                                                                                    let n_ = a.len(); let (e_, bb_, hh_, aa_) = (a[n_-5], a[n_-3], a[n_-2], a[n_-1]);
                                                                                                    if let Ok(ta) = self.infer(aa_) { if let Ty::Eqv(_, l_, r_) = self.st.tyd(ta).clone() {
                                                                                                        let (es_, b2_) = self.etr_parts(l_).unwrap_or((l_, l_));
                                                                                                        let e2_ = self.esym_arg_pub(es_).unwrap_or(es_);
                                                                                                        eprintln!("HFW mvl2: e same {} b same {} h same {}", e2_ == e_, b2_ == bb_, r_ == hh_);
                                                                                                        if b2_ != bb_ { eprintln!("HFW b diff: {}", self.tm_diff(b2_, bb_).chars().take(1500).collect::<String>()); }
                                                                                                        if r_ != hh_ { eprintln!("HFW h diff: {}", self.tm_diff(r_, hh_).chars().take(1500).collect::<String>()); }
                                                                                                    } }
                                                                                                }
                                                                                                let _ = contains;
                                                                                                st.extend(a);
                                                                                            }
                                                                                        }
                                                                                        if std::env::var("KHF_FULL").is_ok() { crate::check::PP_FULL.store(true, std::sync::atomic::Ordering::Relaxed); if let Err(e) = self.infer(rn_j) { eprintln!("HFFULL {}", e); } crate::check::PP_FULL.store(false, std::sync::atomic::Ordering::Relaxed); }
                                                                                        match (self.infer(rn_j), self.infer(ika_j)) { (Ok(a9), Ok(b9)) => eprintln!("OTK: HFIX sides ok, same type {}", a9 == b9), (e1, e2) => eprintln!("OTK: HFIX sides fail {:?} {:?}", e1.err().map(|e| { let i = e.find(" of type ").unwrap_or(0); format!("{} … {}", e.chars().take(200).collect::<String>(), &e[i..]) }), e2.err().map(|e| e.chars().take(300).collect::<String>())) }
                                                                                    }
                                                                                    let jr = self.rt_jarr(rn_j, ika_j, &a2u[..7], &exr2);
                                                                                    std::env::remove_var("KJ_FREEZE_IDS");
                                                                                    std::env::remove_var("KGEN_NOAUTO_ON");
                                                                                    match jr { Ok(_) => eprintln!("OTK: R_n ≡ IKA by J over U_θ ok"), Err(e) => { let i = e.find("argument for").or(e.find("GEN head over")).unwrap_or(0); eprintln!("OTK: R_n ≡ IKA by J over U_θ failed: {} … {}", e.chars().take(300).collect::<String>(), e[i..].chars().take(3000).collect::<String>()) } }
                                                                                }
                                                                                if std::env::var("KNN_UT_JB").is_ok() {
                                                                                    let mut exr: Vec<(&str, TmId)> = exr.iter().filter(|e| !(std::env::var("KNN_UT_NOIC").is_ok() && e.0.starts_with("!ic"))).copied().collect();
                                                                                    let b2n: Vec<String> = (0..16).map(|i| format!("!LB{}", i)).collect();
                                                                                    if std::env::var("KNN_B2").is_ok() {
                                                                                        let mut st = vec![rn_, ika_]; let mut sn = std::collections::HashSet::new(); let mut fl: Vec<TmId> = vec![];
                                                                                        while let Some(x) = st.pop() {
                                                                                            if !sn.insert(x) { continue; }
                                                                                            if let Tm::Sg(k, _, a) = self.st.tmd(x).clone() { let txt = self.ppr(x); if (txt.contains("(B2, W, u2x, u2y") || txt.contains("(B2, W, u1x, u1y")) && txt.len() < 400 && !fl.contains(&x) { let _ = (k, &a); fl.push(x); } }
                                                                                            if let Ok(t) = self.infer(x) { let mut ws = vec![]; self.tms_in_ty_c(t, &mut ws); st.extend(ws); }
                                                                                            match self.st.tmd(x).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
                                                                                        }
                                                                                        if std::env::var("KNN_B2U").is_ok() {
                                                                                            let taus: Vec<Vec<TmId>> = fl.iter().filter_map(|x| if let Tm::Sg(_, _, a) = self.st.tmd(*x).clone() { Some(a) } else { None }).collect();
                                                                                            let mut st = vec![rn_, ika_]; let mut sn = std::collections::HashSet::new();
                                                                                            while let Some(x) = st.pop() {
                                                                                                if !sn.insert(x) { continue; }
                                                                                                if let Tm::Sg(k, _, a) = self.st.tmd(x).clone() { if !matches!(k, SgK::Lift(_)) && taus.iter().any(|t| a.len() > t.len() && a[..t.len()] == t[..]) && !fl.contains(&x) { fl.push(x); } }
                                                                                                if let Ok(t) = self.infer(x) { let mut ws = vec![]; self.tms_in_ty_c(t, &mut ws); st.extend(ws); }
                                                                                                match self.st.tmd(x).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
                                                                                            }
                                                                                        }
                                                                                        for (i, x) in fl.iter().enumerate().take(16) { eprintln!("OTK: B2 atom {} = {}", i, self.ppr(*x).chars().take(120).collect::<String>()); exr.push((b2n[i].as_str(), *x)); }
                                                                                    }
                                                                                    let Tm::Sg(_, _, la_) = self.st.tmd(p_).clone() else { return Err("ℓ_y".into()) };
                                                                                    if std::env::var("KGEN_NOAUTO").is_ok() { std::env::set_var("KGEN_NOAUTO_ON", "1"); }
                                                                                    if std::env::var("KNN_JU3").is_ok() {
                                                                                        let mut st = vec![rn_, ika_]; let mut sn = std::collections::HashSet::new(); let mut cands: Vec<Vec<TmId>> = vec![];
                                                                                        while let Some(x) = st.pop() {
                                                                                            if !sn.insert(x) { continue; }
                                                                                            if let Tm::Sg(SgK::ArrU(_), _, a) = self.st.tmd(x).clone() { if a.len() >= 7 && self.ppr(a[0]).starts_with("comp(") && !self.ppr(a[3]).starts_with("comp(") && !cands.iter().any(|c| c[..7] == a[..7]) { cands.push(a.clone()); } }
                                                                                            match self.st.tmd(x).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
                                                                                        }
                                                                                        for (ci, a) in cands.iter().enumerate() {
                                                                                            eprintln!("OTK: JU3 cand {} target {}", ci, self.ppr(a[3]).chars().take(100).collect::<String>());
                                                                                            let jr = self.rt_jarr(rn_, ika_, &a[..7], &exr);
                                                                                            match jr { Ok(_) => eprintln!("OTK: R_n ≡ IKA by J over U3 ok"), Err(e) => { let n = e.chars().count(); eprintln!("OTK: J over U3 failed: {} … {}", e.chars().take(400).collect::<String>(), e.chars().skip(n.saturating_sub(400)).collect::<String>()) } }
                                                                                        }
                                                                                    }
                                                                                    let jb = self.rt_jarr_base(rn_, ika_, la_[0], la_[1], la_[2], &exr);
                                                                                    std::env::remove_var("KGEN_NOAUTO_ON");
                                                                                    match jb { Ok(_) => eprintln!("OTK: R_n ≡ IKA (jarr_base, U_T) ok"), Err(e) => { let i = e.find("argument for").or(e.find("GEN head over")).unwrap_or(0); eprintln!("OTK: R_n ≡ IKA (jarr_base, U_T) failed: {}", e[i..].chars().take(30000).collect::<String>()) } }
                                                                                }
                                                                                match self.rt_gen_auto(rn_, ika_, &exr) { Ok(_) => eprintln!("OTK: R_n ≡ IKA with U_T ok"), Err(e) => { let i = e.find("argument for").or(e.find("GEN head over")).unwrap_or(0); eprintln!("OTK: R_n ≡ IKA with U_T failed: {}", e[i..].chars().take(3000).collect::<String>()) } }
                                                                                Ok(())
                                                                            })();
                                                                            if let Err(e) = r_ut { eprintln!("OTK: U_T probe: {}", e.chars().take(800).collect::<String>()); }
                                                                        }
                                                                        for k in [3usize, 6, 9] { if let Tm::MM(mk_, ma_) = self.st.tmd(ra[k]).clone() { eprintln!("OTK:   T.r[{}] is MM {:?}: first == i4 {}; rest {:?}", k, mk_, ma_[0] == i4, ma_[1..].iter().map(|x| self.ppr(*x).chars().take(80).collect::<String>()).collect::<Vec<_>>()); } }
                                                                        for (k, x) in ra.iter().enumerate() { let ty_ = self.infer(*x).map(|t| self.pp_ty(t)).unwrap_or_default(); { let ps = self.ppr(*x); let nn = ps.chars().count(); eprintln!("OTK:   T.r[{}] = {} … {}  :  {}", k, ps.chars().take(120).collect::<String>(), ps.chars().skip(nn.saturating_sub(160)).collect::<String>(), ty_.chars().take(100).collect::<String>()); } } } } }
                                                        }
                                                        for force_all in [false, true] {
                                                            let mut ex: Vec<(String, TmId)> = base.clone();
                                                            for (k, &x) in ia.iter().enumerate() {
                                                                if ex.iter().any(|e| e.1 == x) || matches!(self.st.tmd(x), Tm::Var(_)) { continue; }
                                                                { let p_ = self.ppr(x); if p_.starts_with("comp(") || p_.starts_with("mcomp(") || p_.starts_with("id(") || (matches!(self.st.tmd(x), Tm::Coh(..)) && std::env::var("KNN_COHF").is_err()) { continue; } }
                                                                let ty = self.infer(x)?;
                                                                let f_ = force_all || matches!(self.st.tyd(ty), Ty::Eqv(..));
                                                                ex.push((format!("{}i{}", if f_ { "!" } else { "" }, k), x));
                                                            }
                                                            // a coherence argument that contracts one of the atoms above
                                                            for (k, &x) in ia.iter().enumerate() {
                                                                if ex.iter().any(|e| e.1 == x) || !matches!(self.st.tmd(x), Tm::Coh(..)) { continue; }
                                                                let Ok((_, l_, r_)) = self.eq_ends(x) else { continue };
                                                                if ex.iter().any(|e| (e.1 == l_ || e.1 == r_) && e.0.starts_with('!')) { ex.push((format!("!ic{}", k), x)); }
                                                            }
                                                            let exr: Vec<(&str, TmId)> = ex.iter().map(|(n, t)| (n.as_str(), *t)).collect();
                                                            match self.rt_gen_auto(rn_, ika_, &exr) { Ok(_) => eprintln!("OTK: R_n ≡ IKA ({}) ok", force_all), Err(e) => { let i = e.find("argument for").or(e.find("GEN head over")).unwrap_or(0); eprintln!("OTK: R_n ≡ IKA ({}) failed: {}", force_all, e[i..].chars().take(20000).collect::<String>()) } }
                                                        }
                                                    }
                                                    if std::env::var("KNN_NEW").is_ok() {
                                                        let mut ex: Vec<(String, TmId)> = base.clone();
                                                        for (n, t) in ka_.iter() {
                                                            if ex.iter().any(|e| e.1 == *t) { continue; }
                                                            if !matches!(self.st.tmd(*t), Tm::Var(_)) { let p_ = self.ppr(*t); if p_.starts_with("comp(") || p_.starts_with("mcomp(") { eprintln!("OTK: KNN_NEW drop {} = {}", n, p_.chars().take(80).collect::<String>()); continue; } }
                                                            if std::env::var("KNN_NEW_DROP").unwrap_or_default().split(',').any(|d| d == n.as_str()) { eprintln!("OTK: KNN_NEW drop coh {}", n); continue; }
                                                            ex.push((n.clone(), *t));
                                                        }
                                                        for (pre, xs) in [("i", &ia), ("f", &fa2)] {
                                                            let nn = xs.len();
                                                            for (k, &x) in xs.iter().enumerate() {
                                                                if ex.iter().any(|e| e.1 == x) || matches!(self.st.tmd(x), Tm::Var(_)) { continue; }
                                                                { let p_ = self.ppr(x); if p_.starts_with("comp(") || p_.starts_with("mcomp(") || p_.starts_with("id(") { continue; } }
                                                                let ty = self.infer(x)?;
                                                                let f_ = (!matches!(self.st.tmd(x), Tm::Coh(..)) && matches!(self.st.tyd(ty), Ty::Eqv(..))) || (pre == "i" && k + 2 >= nn && std::env::var("KNN_NEW_REST").is_ok());
                                                                ex.push((format!("{}{}{}", if f_ { "!" } else { "" }, pre, k), x));
                                                            }
                                                        }
                                                        let mut subs: Vec<TmId> = vec![]; { let mut st = vec![kfp, knid]; let mut sn = std::collections::HashSet::new(); while let Some(x) = st.pop() { if !sn.insert(x) { continue; } if matches!(self.st.tmd(x), Tm::Sg(..)) { subs.push(x); } match self.st.tmd(x).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} } } }
                                                        for (ix, &t) in subs.iter().enumerate() {
                                                            let Ok((_, l_, _)) = self.eq_ends(t) else { continue };
                                                            let Ok((ws_, k_)) = self.etr_parts(l_) else { continue };
                                                            if self.esym_arg_pub(ws_).is_err() || !ex.iter().any(|e| e.1 == k_ && e.0.starts_with('!')) { continue; }
                                                            let Ok((sx, stt)) = self.rt_aks(t) else { continue };
                                                            if let Some(e) = ex.iter_mut().find(|e| e.1 == t) { e.0 = format!("!nX{}", ix); } else { ex.push((format!("!nX{}", ix), t)); }
                                                            ex.push((format!("!nS{}", ix), sx)); ex.push((format!("!nT{}", ix), stt));
                                                            eprintln!("OTK: KNN_NEW solved {}", ix);
                                                        }
                                                        if std::env::var("KNN_NEW_Q").is_ok() {
                                                            let mut st = vec![kfp, knid]; let mut sn = std::collections::HashSet::new(); let mut qs: Vec<(String, TmId)> = vec![];
                                                            while let Some(x) = st.pop() {
                                                                if !sn.insert(x) { continue; }
                                                                let t_ = self.ppr(x);
                                                                let simple = |s: &str, pre: &str| s.strip_prefix(pre).and_then(|r| r.strip_suffix(')')).map(|r| r.split(", ").count() == 2 && r.split(", ").all(|w| !w.is_empty() && w.chars().all(|c| c.is_alphanumeric() || c == '_' || c == '\'' || c == '′'))).unwrap_or(false);
                                                                if (simple(&t_, "comp(") || simple(&t_, "whiskR(")) && !qs.iter().any(|q| q.1 == x) && !ex.iter().any(|e| e.1 == x) { qs.push((t_, x)); }
                                                                if let Ok(t) = self.infer(x) { let mut ws = vec![]; self.tms_in_ty_c(t, &mut ws); st.extend(ws); }
                                                                match self.st.tmd(x).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
                                                            }
                                                            qs.sort_by_key(|q| q.0.starts_with("whiskR"));
                                                            for (i, (t_, x)) in qs.iter().enumerate() { eprintln!("OTK: KNN_NEW Q {}", t_); ex.push((format!("!nQ{}", i), *x)); }
                                                        }
                                                        let exr: Vec<(&str, TmId)> = ex.iter().map(|(n, t)| (n.as_str(), *t)).collect();
                                                        if std::env::var("KNN_FULL").is_ok() { crate::check::PP_FULL.store(true, std::sync::atomic::Ordering::Relaxed); }
                                                        let rg_ = self.rt_gen_auto(kfp, knid, &exr);
                                                        crate::check::PP_FULL.store(false, std::sync::atomic::Ordering::Relaxed);
                                                        if let Err(e) = &rg_ { if std::env::var("KNN_FULL").is_ok() { let _ = std::fs::write("/tmp/knnfull.txt", e); } }
                                                        match rg_ { Ok(g_) => { eprintln!("OTK: KN′ ≡ IKA;KNB ok"); self.slots.insert("OTKNEQ", g_); }, Err(e) => { let i = e.rfind("]:").unwrap_or(0); eprintln!("OTK: KNN_NEW failed: {} … {}", e.chars().take(200).collect::<String>(), &e[i..]) } }
                                                    }
                                                    for (vn, other) in [("IKA;KNB", knid), ("R_n;KNB", knid2)] {
                                                        let mut ex: Vec<(String, TmId)> = base.clone();
                                                        let onlyf = std::env::var("KNN_ONLYF").is_ok();
                                                        for (n, t) in ka_.iter() {
                                                            if ex.iter().any(|e| e.1 == *t) { continue; }
                                                            if onlyf && !n.starts_with('!') { let ty = self.infer(*t)?; if !matches!(self.st.tyd(ty), Ty::Star) && !matches!(self.st.tmd(*t), Tm::Var(_)) { continue; } }
                                                            ex.push((n.clone(), *t));
                                                        }
                                                        if vn == "IKA;KNB" {
                                                            for (pre, xs) in [("i", &ia), ("f", &fa2)] {
                                                                for (k, &x) in xs.iter().enumerate() {
                                                                    if ex.iter().any(|e| e.1 == x) || matches!(self.st.tmd(x), Tm::Var(_)) { continue; }
                                                                    let hn = self.abc_hname(x).unwrap_or_default();
                                                                    if hn == "comp" || hn == "id" { continue; }
                                                                    { let p_ = self.ppr(x); if p_.starts_with("comp(") || p_.starts_with("mcomp(") || p_.starts_with("id(") || (matches!(self.st.tmd(x), Tm::Coh(..)) && std::env::var("KNN_COHF").is_err()) { continue; } }
                                                                    let ty = self.infer(x)?;
                                                                    let f_ = matches!(self.st.tyd(ty), Ty::Eqv(..));
                                                                    ex.push((format!("{}{}{}", if f_ { "!" } else { "" }, pre, k), x));
                                                                }
                                                            }
                                                        }
                                                        let exr: Vec<(&str, TmId)> = ex.iter().map(|(n, t)| (n.as_str(), *t)).collect();
                                                        match self.rt_gen_auto(kfp, other, &exr) { Ok(_) => eprintln!("OTK: KNN mixed {} ok", vn), Err(e) => { let i = e.find("argument for").or(e.find("entry ")).unwrap_or(0); eprintln!("OTK: KNN mixed {} failed: {}", vn, e[i..].chars().take(600).collect::<String>()) } }
                                                    }
                                                }
                                                for (nm, other) in [("R_n;KNB", knid2), ("IKA;KNB", knid)] {
                                                    for force in [false, true] {
                                                        let mut ex = base.clone();
                                                        if force { ex.push(("!KNB".into(), knb)); }
                                                        let exr: Vec<(&str, TmId)> = ex.iter().map(|(n, t)| (n.as_str(), *t)).collect();
                                                        match self.rt_gen_auto(kfp, other, &exr) { Ok(_) => eprintln!("OTK: KN′ ≡ {} (force {}) ok", nm, force), Err(e) => { let n = e.chars().count(); eprintln!("OTK: KN′ ≡ {} (force {}) failed: … {}",  nm, force, e.chars().skip(n.saturating_sub(1500)).collect::<String>()) } }
                                                    }
                                                }
                                            }
                                        }
                                        Ok(())
                                    })();
                                    if let Err(x) = r { eprintln!("OTK: Kα′ failed: {}", x.chars().take(1500).collect::<String>()); }
                                }
                                {
                                    let (b2l2, _) = self.etr_parts(b2r)?;
                                    let _ = b2l2;
                                    match self.abc_kth_glue(bs2, k5, kfbp, knbp, mid, ar_, *ala.last().unwrap()) {
                                        Ok(kt) => {
                                            let t_ = self.infer(kt)?;
                                            let (_, l_, r_) = self.eq_ends(kt)?;
                                            let xca = self.rt_xc(ant)?; let (_, xl, _) = self.eq_ends(xca)?;
                                            eprintln!("OTK: Kθ′ ok ({}); lhs is XC(A′): {}", self.pp_ty(t_).len(), l_ == xl);
                                            let _ = r_;
                                            self.slots.insert("OTKTH", kt);
                                            if let Some(&cur) = self.slots.get("OTXS") {
                                                match self.rt_rewrite(cur, kt) { Ok(_) => eprintln!("OTK: Kθ′ rewrites E_t"), Err(x) => eprintln!("OTK: Kθ′ rewrite failed: {}", x.chars().take(300).collect::<String>()) }
                                            }
                                            eprintln!("OTK: Kθ′ lhs {}  /  XC(A′) {}", self.abc_dtree(l_, 2).chars().take(300).collect::<String>(), self.abc_dtree(xl, 2).chars().take(300).collect::<String>());
                                        }
                                        Err(x) => eprintln!("OTK: Kθ′ glue failed: {}", x.chars().take(1500).collect::<String>()),
                                    }
                                }
                                let (b2l2, _) = self.etr_parts(b2r)?;
                                let (rf, rg) = self.rt_mvk_parts(b2l2)?;
                                let (ikf, _) = self.etr_parts(kfid)?;
                                let (ikn, _) = self.etr_parts(knid)?;
                                for (nm, ik, rr) in [("F", ikf, rf), ("N", ikn, rg)] {
                                    let (_, a1_, a2_) = self.eq_ends(ik)?; let (_, b1_, b2_) = self.eq_ends(rr)?;
                                    eprintln!("OTK: R_{} vs IK: parallel {} {}", nm, a1_ == b1_, a2_ == b2_);
                                    let mut ex: Vec<(String, TmId)> = base.clone();
                                    let Tm::Coh(_, ia) = self.st.tmd(ik).clone() else { return Err("IK".into()) };
                                    for (ix, t) in ia.iter().enumerate() { if !ex.iter().any(|e| e.1 == *t) { ex.push((format!("i{}", ix), *t)); } }
                                    let exr: Vec<(&str, TmId)> = ex.iter().map(|(n, t)| (n.as_str(), *t)).collect();
                                    let _ = exr;
                                    match self.abc_kth_half_y(ik, rr, &base, &a1) { Ok(k_) => { let _ = self.infer(k_)?; eprintln!("OTK: half {} ok", nm); self.slots.insert(if nm == "F" { "OTHF" } else { "OTHN" }, k_); } Err(x) => { let _ = std::fs::write(format!("/tmp/half{}.err", nm), &x); let n = x.chars().count(); eprintln!("OTK: half {} failed: {} … {}", nm, x.chars().take(300).collect::<String>(), x.chars().skip(n.saturating_sub(400)).collect::<String>()) } }
                                    let mut fa = vec![]; self.abc_etr_factors(rr, &mut fa);
                                    for f in &fa { eprintln!("OTK:   R_{} factor {}", nm, self.abc_dtree(*f, 2).chars().take(300).collect::<String>()); }
                                }
                                if let (Some(&kt), Some(&hn)) = (self.slots.get("OTKTH"), self.slots.get("OTHN")) {
                                    // Kθ′ at IKA;KNB: rewrite R_n to IKA in R_θ′ by half N
                                    let r_ = (|| -> R<TmId> {
                                        let (_, _, rt) = self.eq_ends(kt)?;
                                        let (_, ikn_, rn_) = self.eq_ends(hn)?;
                                        let mut memo = std::collections::HashMap::new();
                                        let has_rn = self.rt_contains_pub(rt, rn_, &mut memo);
                                        let mut memo2 = std::collections::HashMap::new();
                                        let has_ik = self.rt_contains_pub(rt, ikn_, &mut memo2);
                                        eprintln!("OTK: R_θ′ contains R_n {} IKA {}", has_rn, has_ik);
                                        if !has_rn { return Ok(kt); }
                                        let hs = self.mf_esym(hn)?;
                                        let x = self.rt_rewrite(rt, hs)?;
                                        let mut k2 = self.mf_etr(kt, x)?;
                                        if crate::elab::kenv("KOT_HF").is_ok() {
                                            if let Some(&hf) = self.slots.get("OTHF") {
                                                // and R_f to IKA_f by half F
                                                let (_, _, rt2) = self.eq_ends(k2)?;
                                                let (_, _, rf_) = self.eq_ends(hf)?;
                                                let mut memo = std::collections::HashMap::new();
                                                let has_rf = self.rt_contains_pub(rt2, rf_, &mut memo);
                                                eprintln!("OTK: R_θ′ contains R_f {}", has_rf);
                                                if has_rf { let hs = self.mf_esym(hf)?; let x = self.rt_rewrite(rt2, hs)?; k2 = self.mf_etr(k2, x)?; }
                                            }
                                        }
                                        self.infer(k2)?;
                                        Ok(k2)
                                    })();
                                    match r_ { Ok(k2) => { eprintln!("OTK: Kθ′ at IKA;KNB ok"); self.slots.insert("OTKTH2", k2); } Err(e) => eprintln!("OTK: Kθ′ at IKA;KNB failed: {}", e.chars().take(800).collect::<String>()) }
                                }
                                if crate::elab::kenv("KOT_GLUE").is_ok() { match self.abc_ot_glue() { Ok(o) => { let t_ = self.infer(o)?; eprintln!("OT: OS_t glued ({})", self.pp_ty(t_).len()); self.slots.insert("OST", o); } Err(e) => eprintln!("OT: glue failed: {}", e.chars().take(1500).collect::<String>()) } }
                                Ok(())
                            })();
                            if let Err(x) = r { eprintln!("OTK: L14 failed: {}", x.chars().take(1200).collect::<String>()); }
                        }
                        let xcb = self.rt_xc(bnt).map(|x| self.eq_rhs_of(x).unwrap_or(x));
                        let _ = xcb;
                        for (nm, fi, xi_) in [("B′", 3usize, 1usize), ("A′", 5, 3)] {
                            let Tm::Coh(_, fa) = self.st.tmd(ef[fi]).clone() else { continue };
                            let Tm::Coh(_, xa_) = self.st.tmd(xf[xi_]).clone() else { continue };
                            let (_, xl, xr) = self.eq_ends(xf[xi_])?;
                            let (_, el, er) = self.eq_ends(ef[fi])?;
                            eprintln!("OTK: {} factor parallel: {} {}; args {} {}", nm, el == xl, er == xr, fa.len(), xa_.len());
                            for (j, (a1, a2)) in fa.iter().zip(xa_.iter()).enumerate() { if a1 != a2 { eprintln!("   arg {} differs: {}  |  {}", j, self.abc_tree(*a1, 0).chars().take(300).collect::<String>(), self.abc_tree(*a2, 0).chars().take(300).collect::<String>()); } }
                            match self.rt_gen_auto(ef[fi], xf[xi_], &[]) { Ok(_) => eprintln!("OTK: {} GEN_auto ok", nm), Err(x) => { let n = x.chars().count(); eprintln!("OTK: {} GEN_auto: … {}", nm, x.chars().skip(n.saturating_sub(700)).collect::<String>()) } }
                        }
                    }
                    Ok(())
                })();
                match r { Ok(_) => eprintln!("OT: pieces ok"), Err(x) => eprintln!("OT: failed: {}", x.chars().take(1500).collect::<String>()) }
            }
            {
                let r = (|| -> R<()> {
                    ();
                    let (_, l, _) = self.eq_ends(bn)?;
                    let Tm::Coh(_, la) = self.st.tmd(l).clone() else { return Err("x".into()) };
                    let (_, km, _) = (la[la.len() - 1], la[la.len() - 5], la[la.len() - 2]);
                    ();
                    {
                        let (xi, _, th) = self.ac_arrow_ends(b, g)?;
                        let chx = self.ac_betac_leg(b, w, c, c2, m, xi)?;
                        let (_, _, br) = self.eq_ends(bn)?;
                        let Tm::Coh(_, bra) = self.st.tmd(br).clone() else { return Err("KT: B rhs".into()) };
                        let (phi, _) = (bra[bra.len() - 3], bra[bra.len() - 1]);
                        let pix = bu[xi];
                        ();
                        ();
                        self.slots.insert("CHX", chx);
                        match self.rt_kt_mid(chx, kmid_out, kgid, phi, pix, th) {
                            Ok(x) => {
 ();
                                let (_, bl, _) = self.eq_ends(bn)?;
                                let Tm::Coh(_, bla) = self.st.tmd(bl).clone() else { return Err("KT: B lhs".into()) };
                                let s2 = *bla.last().unwrap();
                                match self.rt_kt_target(kmid_out, kgid, x, br, s2) {
                                    Ok(_) => {
                                        ();
                                    }
                                    Err(_) => (),
                                }
                            }
                            Err(_) => (),
                        }
                    }
                    let mut lv = vec![]; self.abc_leaves(bn, &mut lv)?;
                    ();
                    {
                        let mut fs = vec![]; self.abc_etr_factors(km, &mut fs);
                        for f in &fs {
                            let f0 = if let Ok(a) = self.esym_arg_pub(*f) { a } else { *f };
                            if self.abc_hname(f0).map(|h| h.starts_with("acs_wz")).unwrap_or(false) {
                                let Tm::Coh(_, _) = self.st.tmd(f0).clone() else { continue };
                                ();
                            }
                        }
                    }
                    {
                        let (xi, yi, th) = self.ac_arrow_ends(b, g)?;
                        let sgm = self.ac_sigma(th, m[xi - 1], m[yi - 1], c[g - 1], c2[g - 1], m[g - 1])?;
                        let (a1, a2) = (sgm.aks[1].clone(), sgm.aks[2].clone());
                        let mut l14o: Option<TmId> = None;
                        {
                            let r = (|| -> R<()> {
                                let k14 = self.abc_kcomp_n(&lv[0..4])?;
                                let (_, ml, _) = self.eq_ends(k14)?;
                                let Tm::Coh(_, ma) = self.st.tmd(ml).clone() else { return Err("L14: lhs".into()) };
                                let s0 = ma[ma.len() - 1];
                                let (c0, c1, ci) = (a1[4], a1[5], a1[6]);
                                let e0 = self.esym1(c0)?; let e1 = self.esym1(c1)?;
                                let gr = self.mv(s0, e0, e1)?;
                                let bi = self.interval()?;
                                let kk = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
                                let upz: Vec<TmId> = (1..=3).map(|x| self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]))).collect();
                                let rp = sgm.rparts.clone();
                                let ev = sgm.ev.clone();
                                let (mm_, k0m, pf, k0p, k1p, kip, k1m, pg, k0q, k1q, kiq) = (ev[0], ev[1], ev[2], ev[3], ev[4], ev[5], ev[8], ev[9], ev[10], ev[11], ev[12]);
                                let Tm::Sg(_, _, pfa) = self.st.tmd(pf).clone() else { return Err("L14: P".into()) };
                                let Tm::Sg(_, _, pga) = self.st.tmd(pg).clone() else { return Err("L14: Q".into()) };
                                let (z0k, rts0) = self.rt_mvsolve(rp[1]).map_err(|e| format!("[MVSOLVE0] {}", e.chars().take(800).collect::<String>()))?;
                                let (z1k, rts1) = self.rt_mvsolve(rp[2]).map_err(|e| format!("[MVSOLVE1] {}", e.chars().take(800).collect::<String>()))?;
                                ();
                                let ex14: Vec<(&str, TmId)> = vec![("K", kk), ("z0", upz[0]), ("z1", upz[1]), ("zi", upz[2]),
                                    ("cy", pfa[0]), ("!tcx", pfa[1]), ("%cf", pfa[2]), ("cy2", pga[0]), ("!tcx2", pga[1]), ("%cf2", pga[2]),
                                    ("P", pf), ("k0P", k0p), ("k1P", k1p), ("kiP", kip), ("Q", pg), ("k0Q", k0q), ("k1Q", k1q), ("kiQ", kiq),
                                    ("!mxt", a1[2]), ("my", sgm.aks[0][2]), ("!rr", rp[7]), ("!rl", rp[0]), ("!k0r", rp[1]), ("!k1r", rp[2]), ("kir", rp[3]),
                                    ("!Z0", z0k), ("!RTS0", rts0), ("!Z1", z1k), ("!RTS1", rts1), ("m", mm_), ("k0m", k0m), ("k1m", k1m), ("kim", rp[6])];
                                {
                                    let (kf14, kg14) = (ma[ma.len() - 5], ma[ma.len() - 2]);
                                    if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG kf14 = {}", self.abc_dtree(kf14, 4).chars().take(800).collect::<String>()); eprintln!("OSDBG e0 = {}", self.abc_dtree(e0, 3).chars().take(300).collect::<String>()); eprintln!("OSDBGF e0 {}", self.ppr(e0)); eprintln!("OSDBGF kf {}", self.ppr(kf14)); }
                                    let p0 = self.rt_gen_k(None, kf14, e0, &ex14).map_err(|e| format!("[P′₀] {}", e.chars().take(1500).collect::<String>()))?;
                                    let p1 = self.rt_gen_k(None, kg14, e1, &ex14).map_err(|e| format!("[P′₁] {}", e.chars().take(1500).collect::<String>()))?;
                                    ();
                                    let mk = self.abc_mvk(s0, p0, p1)?;
                                    let mi = self.abc_mvinv(ci)?;
                                    let rhs = self.mf_etr(mk, mi)?;
                                    let l14b = self.rt_gen_k(None, k14, rhs, &ex14).map_err(|e| format!("[L14″] {}", e.chars().take(1500).collect::<String>()))?;
 ();
                                    // with KAC_LT the x side has the y side's shape: F_kx is F_ky at U₁, with the lift's own k's
                                    let lt_ = std::env::var("KAC_LT").is_ok();
                                    let (h0, h1) = if lt_ { self.rt_fky_h(&a1)? } else { self.rt_fkx_h(&a1, &a2)? };
                                    let kli = { let f = vec![a1[0], a1[1], a1[2]]; self.acs_sg_pub(SgK::ArrKi, f)? };
                                    let y = self.abc_mvinv(if lt_ { kli } else { a2[6] })?;
                                    let om = self.rt_omega(p0, p1, ci, h0, h1, y).map_err(|e| format!("[Ω] {}", e.chars().take(1500).collect::<String>()))?;
                                    let fk2 = if lt_ { self.rt_fky2(&a1, lv[4], h0, h1).map_err(|e| { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG fky2: {}", e.chars().take(1500).collect::<String>()); } e })? } else { self.rt_fkx2(&a1, &a2, lv[4], h0, h1)? };
                                    let thi = if lt_ { self.refl_any(kli)? } else { self.rt_thi(a2[6])? };
                                    let bs2 = self.rt_bsub2(&lv, l14b, fk2, om, thi).map_err(|e| format!("[BSUB2] {}", e.chars().take(1500).collect::<String>()))?;
                                    ();
                                    {
                                        let (_, _, b2r) = self.eq_ends(bs2)?;
                                        let (_, b5) = self.etr_parts(b2r)?;
                                        let (_, b5l, _) = self.eq_ends(b5)?;
                                        let Tm::Coh(_, b5a) = self.st.tmd(b5l).clone() else { return Err("K5: B⁵".into()) };
                                        let (km5, kg5) = (b5a[b5a.len() - 5], b5a[b5a.len() - 2]);
                                        let (_, kgbf) = self.etr_parts(kmid_out)?;
                                        let (_, kgbg) = self.etr_parts(kgid)?;
                                        let (_, kf0, _) = self.eq_ends(kgbf)?;
                                        ();
                                        {
                                            let (b2l2, _) = self.etr_parts(b2r)?;
                                            let (rf, rg) = self.rt_mvk_parts(b2l2)?;
                                            let (ikf, _) = self.etr_parts(kmid_out)?;
                                            let (ikg, _) = self.etr_parts(kgid)?;
                                            ();
                                            ();
                                            ();
                                            let mut k5_out: Option<(TmId, TmId, TmId, TmId, TmId)> = None;
                                            let mut kth_out: Vec<(char, TmId)> = vec![];
                                            {
                                                let (xi, _, th) = self.ac_arrow_ends(b, g)?;
                                                let chx = self.ac_betac_leg(b, w, c, c2, m, xi)?;
                                                let (_, bl, br) = self.eq_ends(bn)?;
                                                let Tm::Coh(_, bra) = self.st.tmd(br).clone() else { return Err("K5: B rhs".into()) };
                                                let Tm::Coh(_, bla) = self.st.tmd(bl).clone() else { return Err("K5: B lhs".into()) };
                                                let phi = bra[bra.len() - 3];
                                                let pix = bu[xi];
                                                if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG K5 start"); }
                                                let mid = self.rt_kt_mid(chx, kmid_out, kgid, phi, pix, th).map_err(|e| { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG MID: {}", e.chars().take(1500).collect::<String>()); } e })?;
                                                let r5 = self.rt_kt_target(kgbf, kgbg, mid, br, *bla.last().unwrap()).map_err(|e| { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG R5: {}", e.chars().take(1500).collect::<String>()); } e })?;
                                                let x5 = self.rt_xc(b5)?;
                                                ();
                                                let (_, fb) = self.etr_parts(chx)?;
                                                let Tm::Coh(_, fba) = self.st.tmd(fb).clone() else { return Err("K5: fb".into()) };
                                                let (ya, yb) = (fba[fba.len() - 5], fba[fba.len() - 1]);
                                                let (ea, ka, eb, kb) = (fba[fba.len() - 7], fba[fba.len() - 6], fba[fba.len() - 3], fba[fba.len() - 2]);
                                                let mut ex: Vec<(&str, TmId)> = vec![("!ea", ea), ("!eb", eb), ("!ka", ka), ("!kb", kb), ("!Ya", ya), ("!Yb", yb)];
                                                let mut objn: Vec<(String, TmId)> = vec![];
                                                {
                                                    for x in ex14.iter().take(4) { ex.push(*x); }
                                                    {
                                                        let kk0 = ex14[0].1;
                                                        let mut st = vec![x5, r5]; let mut seen = std::collections::HashSet::new();
                                                        let mut found: Vec<TmId> = vec![];
                                                        while let Some(t) = st.pop() {
                                                            if !seen.insert(t) { continue; }
                                                            if let Ok(ty) = self.infer(t) {
                                                                if matches!(self.st.tyd(ty), Ty::Star) && t != kk0 && !matches!(self.st.tmd(t), Tm::Var(_)) && !self.ppr(t).starts_with("lst(") && !found.contains(&t) { found.push(t); }
                                                                let mut ws = vec![]; self.tms_in_ty_pub(ty, &mut ws); st.extend(ws);
                                                            }
                                                            match self.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
                                                        }
                                                        ();
                                                        ();
                                                        for (i, x) in found.iter().enumerate() { if self.has_rres(*x) { continue; } objn.push((format!("K{}", i + 10), *x)); }
                                                    }
                                                }
                                                for (nm, x) in &objn { ex.push((nm.as_str(), *x)); }
                                                { ex.push(("!MID", mid)); ex.push(("!KMB", kgbf)); ex.push(("!KGB", kgbg)); }
                                                let mut fx3s: Vec<(String, TmId)> = vec![];
                                                {
                                                    let (ab5, k2) = self.etr_parts(b5)?;
                                                    let (_, mc) = self.etr_parts(ab5)?;
                                                    let Tm::Coh(_, ca) = self.st.tmd(mc).clone() else { return Err("K5: mvcong".into()) };
                                                    let s5 = *b5a.last().unwrap();
                                                    let mut k1o = None;
                                                    for &x in &ca {
                                                        if let Ok((_, xl, _)) = self.eq_ends(x) { if let Tm::Coh(_, xa) = self.st.tmd(xl).clone() { if xa.last() == Some(&s5) && xa.len() >= 9 { k1o = Some(x); } } }
                                                    }
                                                    let k1 = ca[ca.len() - 5];
                                                    { let (_, _, tr) = self.eq_ends(thi)?; let _ = self.abc_mvinv(tr)?; (); }
                                                    let fx3 = self.rt_x3(k1, k2).map_err(|e| format!("[X3] {}", e))?;
                                                    ();
                                                    let xk1 = self.rt_xc(k1)?; let xk2 = self.rt_xc(k2)?;
                                                    fx3s = vec![("!X5".into(), x5), ("!FX3".into(), fx3), ("!kf0".into(), km5), ("!kg0".into(), kg5), ("!XK1".into(), xk1), ("!XK2".into(), xk2)];
                                                    {
                                                        // split k₆₈ along its KCOMPs: each node gets X3, each leaf its XC
                                                        fx3s.retain(|x| x.0 != "!XK2");
                                                        let mut stack = vec![k2]; let mut ni = 0;
                                                        while let Some(k) = stack.pop() {
                                                            let node: Option<(TmId, TmId)> = (|| -> Option<(TmId, TmId)> {
                                                                let (ab, kk2) = self.etr_parts(k).ok()?;
                                                                let (a0, mc) = self.etr_parts(ab).ok()?;
                                                                if !self.abc_hname(a0).unwrap_or_default().contains("mvmv") && !self.ppr(a0).starts_with("esym") { return None; }
                                                                let Tm::Coh(_, ca) = self.st.tmd(mc).clone() else { return None };
                                                                if ca.len() < 5 { return None; }
                                                                let kk1 = ca[ca.len() - 5];
                                                                self.eq_ends(kk1).ok()?;
                                                                Some((kk1, kk2))
                                                            })();
                                                            match node {
                                                                Some((a, b)) => {
                                                                    match self.rt_x3(a, b) {
                                                                        Ok(f) => {
 let xk = self.rt_xc(k)?;
                                                                            let (_, la, _) = self.eq_ends(a)?; let Tm::Coh(_, laa) = self.st.tmd(la).clone() else { return Err("K5 split".into()) };
                                                                            ();
                                                                            fx3s.push((format!("!XN{}", ni), xk)); fx3s.push((format!("!FXN{}", ni), f));
                                                                            fx3s.push((format!("!kfN{}", ni), laa[laa.len() - 5])); fx3s.push((format!("!kgN{}", ni), laa[laa.len() - 2]));
                                                                            ni += 1; stack.push(a); stack.push(b);
                                                                        }
                                                                        Err(_) => { (); let xk = self.rt_xc(k)?; fx3s.push((format!("!XL{}", ni), xk)); ni += 1; }
                                                                    }
                                                                }
                                                                None => { let xk = self.rt_xc(k)?; (); fx3s.push((format!("!XL{}", ni), xk)); ni += 1; }
                                                            }
                                                        }
                                                    }
                                                }
                                                for (nm, x) in &fx3s { ex.push((nm.as_str(), *x)); }
                                                let mut nbs: Vec<TmId> = vec![];
                                                let mut lkn: Vec<(String, TmId)> = vec![];
                                                {
                                                    let mut st = vec![x5, r5]; st.extend(ex.iter().map(|x| x.1));
                                                    let mut seen = std::collections::HashSet::new(); let mut k = 0;
                                                    let mut found: Vec<TmId> = vec![];
                                                    while let Some(t) = st.pop() {
                                                        if !seen.insert(t) { continue; }
                                                        match self.st.tmd(t).clone() {
                                                            Tm::Sg(SgK::Unit(c), bb, a) => {
                                                                if let Ok(n) = self.cone_check(bb) { if a.len() == 2 * n + 1 { let c0 = self.ac_c0(bb, &a[..n])?; if c != c0 && !found.contains(&t) { found.push(t); } } }
                                                                st.extend(a);
                                                            }
                                                            Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a),
                                                            _ => {}
                                                        }
                                                        if let Ok(ty) = self.infer(t) { let mut ws = vec![]; self.tms_in_ty_pub(ty, &mut ws); st.extend(ws); }
                                                    }
                                                    for x in found {
                                                        match (self.rt_lkr(x), self.rt_lkrt(x)) {
                                                            (Ok(l), Ok(t)) => { lkn.push((format!("!LKX{}", k), x)); lkn.push((format!("!LKR{}", k), l)); lkn.push((format!("!LKT{}", k), t)); (); k += 1; }
                                                            (_, _) => (),
                                                        }
                                                    }
                                                }
                                                {
                                                    let mut st = vec![x5, r5]; st.extend(ex.iter().map(|x| x.1)); st.extend(lkn.iter().map(|x| x.1));
                                                    let mut seen = std::collections::HashSet::new();
                                                    let mut taus: Vec<(BrepId, Vec<TmId>)> = vec![];
                                                    let mut lktaus: Vec<Vec<TmId>> = vec![];
                                                    let mut tus: Vec<TmId> = vec![];
                                                    while let Some(t) = st.pop() {
                                                        if !seen.insert(t) { continue; }
                                                        match self.st.tmd(t).clone() {
                                                            Tm::Sg(SgK::Lift(0), bb, a) => { if self.cone_check(bb).is_ok() && !taus.iter().any(|x| x.0 == bb && x.1 == a) { taus.push((bb, a.clone())); } st.extend(a); }
                                                            Tm::Sg(SgK::Unit(c), bb, a) => {
                                                                if let Ok(n) = self.cone_check(bb) { if a.len() == 2 * n + 1 { let c0 = self.ac_c0(bb, &a[..n])?; if c != c0 { lktaus.push(a[..n].to_vec()); } } }
                                                                else if a.len() == 5 && !tus.contains(&t) { tus.push(t); }
                                                                st.extend(a);
                                                            }
                                                            Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a),
                                                            _ => {}
                                                        }
                                                        if let Ok(ty) = self.infer(t) { let mut ws = vec![]; self.tms_in_ty_pub(ty, &mut ws); st.extend(ws); }
                                                    }
                                                    let mut k = 0;
                                                    for tu in tus.clone() {
                                                        let Tm::Sg(_, tb, _) = self.st.tmd(tu).clone() else { continue };
                                                        let r: R<(TmId, TmId, TmId)> = (|| { let tk = self.ac_tlk(tb, tu)?; Ok((tk, self.rt_lkr(tk)?, self.rt_lkrt(tk)?)) })();
                                                        match r {
                                                            Ok((x, l, t_)) => {
                                                                let ptu = self.ppr(tu); if std::env::var("KXC_DBG").is_ok() { eprintln!("TU {}", ptu.chars().take(400).collect::<String>()); }
                                                                ();
                                                                if !self.abc_tu_lifted(tu) { let _ = &ptu; continue; } lkn.push((format!("!TKX{}", k), x)); lkn.push((format!("!TKR{}", k), l)); lkn.push((format!("!TKT{}", k), t_)); k += 1; }
                                                            Err(e) => { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG L1972: {}", e.chars().take(1500).collect::<String>()); } }
                                                        }
                                                    }
                                                    for (bb, tau) in taus {
                                                        if lktaus.contains(&tau) { continue; }
                                                        let n = self.cone_check(bb)?;
                                                        let jsel: Option<usize> = Ok::<String, std::env::VarError>(String::from("1")).ok().and_then(|x| x.parse().ok());
                                                        for j in 1..n {
                                                            if jsel.map_or(false, |q| q != j) { continue; }
                                                            let r: R<(TmId, TmId)> = (|| {
                                                                let beta = self.cone_beta_eq(bb, &tau, j)?;
                                                                let (ls, d) = self.etr_parts(beta)?;
                                                                let l = self.esym_arg_pub(ls)?;
                                                                Ok((beta, self.rt_brt(l, d)?))
                                                            })();
                                                            match r {
                                                                Ok((b_, _)) => {
                                                                    ();
                                                                    {
                                                                        let (_, dd) = self.etr_parts(b_)?;
                                                                        let (d0, lam) = self.etr_parts(dd)?;
                                                                        let (sv, rts) = self.rt_srt(d0, lam)?;
                                                                        lkn.push((format!("!SL{}", k), sv)); lkn.push((format!("!RTSL{}", k), rts));
                                                                    }
                                                                    k += 1; }
                                                                Err(e) => { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG L1997: {}", e.chars().take(1500).collect::<String>()); } }
                                                            }
                                                        }
                                                    }
                                                }
                                                for (nm, x) in &lkn { ex.push((nm.as_str(), *x)); }
                                                let nbn: Vec<String> = (0..nbs.len()).map(|i| format!("!nb{}", i)).collect();
                                                for (i, &x) in nbs.iter().enumerate() { ex.push((nbn[i].as_str(), x)); }
                                                let drop = Ok::<String, std::env::VarError>(String::from("!ea,!eb,!ka,!kb,!Ya,!Yb,!MID,!KMB,!KGB,!kf0,!kg0,!kfN0,!kgN0,!kfN1,!kgN1,!XL2,!XL3,!XL4,!XK1")).unwrap_or_default();
                                                ex.retain(|x| !drop.split(',').any(|d| d == x.0));
                                                // with KAC_LT, T's (unit) witness carries U_θ: its Ak's at L_θ's κ's, solved
                                                let mut uts: Vec<(String, TmId)> = vec![];
                                                if std::env::var("KAC_LT").is_ok() {
                                                    let (xi_, yi_, th_) = self.ac_arrow_ends(b, g)?;
                                                    let sgm_ = self.ac_sigma(th_, m[xi_ - 1], m[yi_ - 1], c[g - 1], c2[g - 1], m[g - 1])?;
                                                    let a2 = sgm_.aks[2].clone();
                                                    for e in 0..2 {
                                                        let ak = self.arr_ak_at(a2[0], a2[1], a2[2], a2[3], a2[4], a2[5], a2[6], e)?;
                                                        let (sx, stt) = self.rt_aks(ak)?;
                                                        uts.push((format!("!UTS{}", e), sx)); uts.push((format!("!UTT{}", e), stt));
                                                    }
                                                    match self.rt_ai_at(a2[0], a2[1], a2[2], a2[3], a2[4], a2[5], a2[6]).and_then(|ai| self.rt_aks(ai)) {
                                                        Ok((sx, stt)) => { uts.push(("!UTSi".into(), sx)); uts.push(("!UTTi".into(), stt)); }
                                                        Err(e) => { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG Ai: {}", e.chars().take(600).collect::<String>()); } }
                                                    }
                                                }
                                                for (nm, x) in &uts { ex.push((nm.as_str(), *x)); }
                                                if std::env::var("KXC_DBG").is_ok() { for (n_, t_) in &ex { eprintln!("L2009 atom {} = {}", n_, self.ppr(*t_).chars().take(150).collect::<String>()); } }
                                                match self.rt_gen_auto(x5, r5, &ex) {
                                                    Ok(g) => { let _ = self.infer(g)?; (); k5_out = Some((g, r5, mid, br, *bla.last().unwrap())); }
                                                    Err(e) => { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG L2009: {}", e.chars().take(1500).collect::<String>()); } }
                                                }
                                            }
                                            match self.rt_gen_auto(ikf, rf, &[]) {
                                                Ok(g) => { let _ = self.infer(g)?; (); }
                                                Err(e) => { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG L2014: {}", e.chars().take(1500).collect::<String>()); } }
                                            }
                                            for (ikf, rf, side) in [(ikf, rf, 'M'), (ikg, rg, 'G')] { let both = true; if !both && side == 'G' { continue; } if !both && side == 'M' && false { continue; } ();
                                            {
                                                let mut ex: Vec<(&str, TmId)> = ex14.iter().take(4).cloned().collect();
                                                let mut found: Vec<TmId> = vec![];
                                                let mut st = vec![ikf, rf]; let mut seen = std::collections::HashSet::new();
                                                while let Some(t) = st.pop() {
                                                    if !seen.insert(t) { continue; }
                                                    if let Ok(ty) = self.infer(t) {
                                                        if matches!(self.st.tyd(ty), Ty::Star) && t != ex14[0].1 && !matches!(self.st.tmd(t), Tm::Var(_)) && !self.ppr(t).starts_with("lst(") && !self.is_rres(t) && !found.contains(&t) { found.push(t); }
                                                        let mut ws = vec![]; self.tms_in_ty_pub(ty, &mut ws); st.extend(ws);
                                                    }
                                                    match self.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
                                                }
                                                let names: Vec<String> = (0..found.len()).map(|i| format!("K{}", i + 10)).collect();
                                                for (i, x) in found.iter().enumerate() { ex.push((names[i].as_str(), *x)); }
                                                if let Ok(ixs) = Err::<String, std::env::VarError>(std::env::VarError::NotPresent) {
                                                    let Tm::Coh(_, ia) = self.st.tmd(ikf).clone() else { return Err("IKM".into()) };
                                                    for (j, ix) in ixs.split(',').enumerate() {
                                                        let ix: usize = ix.parse().unwrap();
                                                        let (_, _, r) = self.eq_ends(ia[ix])?;
                                                        ();
                                                        ex.push((Box::leak(format!("X{}", j).into_boxed_str()), r));
                                                    }
                                                }
                                                {
                                                    let (_, x2) = self.etr_parts(rf)?;
                                                    let Tm::Coh(_, ka) = self.st.tmd(x2).clone() else { return Err("KCMVK".into()) };
                                                    let yr = ka[6];
                                                    let exj: Vec<(&str, TmId)> = ex.iter().filter(|x| x.0.starts_with('K') && x.0.len() == 3).cloned().collect();
                                                    let Tm::Coh(_, ia) = self.st.tmd(ikf).clone() else { return Err("IKM".into()) };
                                                    let lta = self.abc_hname(ikf).map(|h| h.starts_with("abc_ika")).unwrap_or(false);
                                                    let n = ia.len() - if lta { 16 } else { 20 };
                                                    let w = ia[..n].to_vec();
                                                    let g = |i: usize| ia[n + i];
                                                    let yi = if lta { self.abc_ikya(&w, g(0), g(1), g(2), g(3), g(4), g(5), g(7), g(9), g(11), g(12), g(13)).map_err(|e| format!("[IKYA] {}", e))? } else { self.abc_iky(&w, g(0), g(1), g(2), g(3), g(4), g(5), g(7), g(9), g(11), g(12), g(13), g(15), g(16), g(17)).map_err(|e| format!("[IKY] {}", e))? };
                                                    { let (_, _, _) = self.eq_ends(yr)?; let (_, _, _) = self.eq_ends(yi)?; (); }
                                                    let yr2 = { yi };
                                                    match self.rt_jarr(yr, yr2, &a2, &exj) {
                                                        Ok(z) if true => {
                                                            ();
                                                            let r = (|| -> R<()> {
                                                                let c1 = self.rt_hcong(x2, 6, z).map_err(|e| format!("[cong KCMVK] {}", e))?;
                                                                let Tm::Coh(_, ra) = self.st.tmd(rf).clone() else { return Err("etr".into()) };
                                                                let c2 = self.rt_hcong(rf, ra.len() - 1, c1).map_err(|e| format!("[cong etr] {}", e))?;
                                                                let (_, _, wi) = self.eq_ends(c2)?;
                                                                ();
                                                                let mut c3o: Option<TmId> = None;
                                                                // W′: the regrouping with the shared tail as one factor
                                                                let wi = {
                                                                    let (k8, _) = self.etr_parts(wi)?;
                                                                    let e = self.rt_regroup_tail(k8, 5).map_err(|e| format!("[regroup tail] {}", e))?;
                                                                    let Tm::Coh(_, wa) = self.st.tmd(wi).clone() else { return Err("etr".into()) };
                                                                    let c3 = self.rt_hcong(wi, wa.len() - 3, e).map_err(|e| format!("[cong regroup] {}", e))?;
                                                                    let (_, _, w2) = self.eq_ends(c3)?;
                                                                    ();
                                                                    c3o = Some(c3);
                                                                    w2
                                                                };
                                                                let mut exw = ex.clone();
                                                                {
                                                                    let Tm::Coh(_, ia) = self.st.tmd(ikf).clone() else { return Err("IKM".into()) };
                                                                    let skip: Vec<usize> = Ok::<String, std::env::VarError>(String::from("x")).unwrap().split(',').filter_map(|x| x.parse().ok()).collect();
                                                                    let nocoh = Ok::<String, std::env::VarError>(String::from("x")).unwrap().contains("coh");
                                                                    for (ix, t) in ia.iter().enumerate() { if skip.contains(&ix) { continue; } if nocoh && matches!(self.st.tmd(*t), Tm::Coh(..)) { (); continue; } if !exw.iter().any(|e| e.1 == *t) { exw.push((Box::leak(format!("!G{}", ix).into_boxed_str()), *t)); } }
                                                                }
                                                                {
                                                                    let mut occ = std::collections::HashSet::new();
                                                                    let forced: std::collections::HashSet<TmId> = exw.iter().filter(|x| x.0.starts_with('!')).map(|x| x.1).collect();
                                                                    let mut st = vec![ikf, wi];
                                                                    while let Some(t) = st.pop() {
                                                                        if !occ.insert(t) { continue; }
                                                                        if forced.contains(&t) { if let Ok(ty) = self.infer(t) { let mut ws = vec![]; self.tms_in_ty_c(ty, &mut ws); st.extend(ws); } continue; }
                                                                        if let Ok(ty) = self.infer(t) { let mut ws = vec![]; self.tms_in_ty_c(ty, &mut ws); st.extend(ws); }
                                                                        match self.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
                                                                    }
                                                                    exw.retain(|x| occ.contains(&x.1));
                                                                }
                                                                match self.rt_gen_auto(ikf, wi, &exw) {
                                                                    Ok(g) => {
 ();
                                                                        if let Some(c3) = c3o {
                                                                            let c3s = self.mf_esym(c3)?;
                                                                            let c2s = self.mf_esym(c2)?;
                                                                            let t = self.mf_etr(c3s, c2s)?;
                                                                            let kth = self.mf_etr(g, t)?;
                                                                            ();
                                                                            kth_out.push((side, kth));
                                                                        }
                                                                    }
                                                                    Err(e) => { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG L2105: {}", e.chars().take(1500).collect::<String>()); } }
                                                                }
                                                                Ok(())
                                                            })();
                                                            if let Err(e) = r { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG KTH-r: {}", e.chars().take(2000).collect::<String>()); } }
                                                        }
                                                        Ok(_) => (),
                                                        Err(e) => { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG R_f J: {}", e.chars().take(2000).collect::<String>()); } }
                                                    }
                                                }
                                                if let Ok(fs) = Err::<String, std::env::VarError>(std::env::VarError::NotPresent) {
                                                    let Tm::Coh(_, ia) = self.st.tmd(ikf).clone() else { return Err("IKM".into()) };
                                                    for ix in fs.split(',').filter_map(|x| x.parse::<usize>().ok()) { ex.push((Box::leak(format!("!G{}", ix).into_boxed_str()), ia[ix])); }
                                                }
                                                if let Ok(hs) = Err::<String, std::env::VarError>(std::env::VarError::NotPresent) {
                                                    // force every maximal subterm of R_f and IKM headed by one of these heads
                                                    let hs: Vec<String> = hs.split(',').map(|x| x.to_string()).collect();
                                                    let mut fnd: Vec<TmId> = vec![];
                                                    let mut st = vec![rf, ikf]; let mut sn = std::collections::HashSet::new();
                                                    while let Some(t) = st.pop() { if !sn.insert(t) { continue; }
                                                        if self.abc_hname(t).map(|h| hs.iter().any(|x| h.starts_with(x.as_str()))).unwrap_or(false) { if !fnd.contains(&t) { fnd.push(t); } continue; }
                                                        match self.st.tmd(t).clone() { Tm::Coh(_, a) | Tm::Sg(_, _, a) | Tm::MM(_, a) => st.extend(a), _ => {} } }
                                                    ();
                                                    for (j, x) in fnd.iter().enumerate() { if !ex.iter().any(|e| e.1 == *x) { ex.push((Box::leak(format!("!H{}", j).into_boxed_str()), *x)); } }
                                                }
                                                let fk: Vec<(String, TmId)> = vec![];
                                                if !fk.is_empty() { ex.retain(|x| !["K", "z0", "z1", "zi"].contains(&x.0)); }
                                                let drop = Err::<String, std::env::VarError>(std::env::VarError::NotPresent).unwrap_or_default();
                                                for (n_, x) in &fk { if !drop.split(',').any(|d| d == n_) { ex.push((n_.as_str(), *x)); } }
                                                match self.rt_gen_auto(ikf, rf, &ex) {
                                                    Ok(g) => { let _ = self.infer(g)?; (); }
                                                    Err(e) => { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG L2136: {}", e.chars().take(1500).collect::<String>()); } }
                                                }
                                            } }

                                            if let (Some((k5, _r5, mid, br5, s2l)), 2) = (k5_out, kth_out.len()) {
                                                let r = (|| -> R<()> {
                                                    let em = kth_out.iter().find(|x| x.0 == 'M').unwrap().1;
                                                    let eg = kth_out.iter().find(|x| x.0 == 'G').unwrap().1;
                                                    let wl = |ck: &mut Checker, pp_: TmId, l: TmId| -> R<TmId> { let (_, ls, _) = ck.eq_ends(l)?; let t = ck.mf_etr(pp_, ls)?; let Tm::Coh(_, ta) = ck.st.tmd(t).clone() else { return Err("wl".into()) }; ck.rt_hcong(t, ta.len() - 1, l) };
                                                    let wr = |ck: &mut Checker, l: TmId, q: TmId| -> R<TmId> { let (_, ls, _) = ck.eq_ends(l)?; let t = ck.mf_etr(ls, q)?; let Tm::Coh(_, ta) = ck.st.tmd(t).clone() else { return Err("wr".into()) }; ck.rt_hcong(t, ta.len() - 3, l) };
                                                    let cong = |ck: &mut Checker, t: TmId, x: TmId, e: TmId| -> R<TmId> { let Tm::Coh(_, ta) = ck.st.tmd(t).clone() else { return Err("cong: not a coherence".into()) }; let i = ta.iter().rposition(|a| *a == x).ok_or("cong: no such argument")?; ck.rt_hcong(t, i, e) };
                                                    let s1 = self.rt_xcc(bs2)?;
                                                    let (_, _, b2r) = self.eq_ends(bs2)?;
                                                    let (mvk, b5) = self.etr_parts(b2r)?;
                                                    let (rf, rg) = self.rt_mvk_parts(mvk)?;
                                                    let s2 = self.rt_x1(rf, rg, b5)?;
                                                    { let (_, _, _) = self.eq_ends(s1)?; let (_, _, _) = self.eq_ends(s2)?; (); }
                                                    let (_, _, s2r) = self.eq_ends(s2)?;
                                                    let (t1, v2s) = self.etr_parts(s2r)?;
                                                    let (v1, _xc5) = self.etr_parts(t1)?;
                                                    let s3 = { let a = wl(self, v1, k5)?; wr(self, a, v2s)? };
                                                    let (_, _, s3r) = self.eq_ends(s3)?;
                                                    let (_, kmb) = self.etr_parts(kmid_out)?;
                                                    let (_, kgb) = self.etr_parts(kgid)?;
                                                    let fm = self.mf_etr(rf, kmb)?;
                                                    let fg = self.mf_etr(rg, kgb)?;
                                                    let rtp = self.rt_kt_target(fm, fg, mid, br5, s2l)?;
                                                    let mut at: Vec<(String, TmId)> = vec![];
                                                    {
                                                        for (nm, x) in [("f", rf), ("g", rg)] { let (t, a, _) = self.eq_ends(x)?; if let Ty::Eqv(_, cx_, yy) = self.st.tyd(t).clone() { at.push((format!("!CX{}", nm), cx_)); { at.push((format!("!Y{}", nm), yy)); } if let Tm::Coh(_, _) = self.st.tmd(yy).clone() { {} } let _ = a; } }
                                                    }
                                                    { at.push(("!S2".into(), s2l)); }
                                                    { at.push(("!S2P".into(), br5)); }
                                                    at.extend([("+Rf".to_string(), rf), ("+Rg".into(), rg), ("+KMB".into(), kmb), ("+KGB".into(), kgb), ("!MID".into(), mid)]);
                                                    let _: Vec<(&str, TmId)> = at.iter().map(|(n, t)| (n.as_str(), *t)).collect();
                                                    if let Ok(pat) = Err::<String, std::env::VarError>(std::env::VarError::NotPresent) {
                                                        let stop: std::collections::HashSet<TmId> = at.iter().map(|x| x.1).collect();
                                                        for (_, root) in [("L", s3r), ("R", rtp)] {
                                                            let mut st = vec![(root, String::new())]; let mut sn = std::collections::HashSet::new(); let mut hits = 0;
                                                            while let Some((t, path)) = st.pop() {
                                                                if stop.contains(&t) || !sn.insert(t) || hits > 3 { continue; }
                                                                if self.ppr(t).starts_with(pat.as_str()) { (); hits += 1; continue; }
                                                                let hn = self.abc_hname(t).unwrap_or_else(|| self.ppr(t).chars().take(12).collect());
                                                                if let Tm::Coh(_, a) | Tm::Sg(_, _, a) | Tm::MM(_, a) = self.st.tmd(t).clone() { for (i, x) in a.iter().enumerate() { st.push((*x, format!("{}/{}[{}]", path, hn, i))); } }
                                                            }
                                                        }
                                                    }
                                                    let s4 = {
                                                        // s3r = (v1 ; (a1 ; (MID ; a3))) ; v2s, rtp = a1′ ; (MID ; a3′)
                                                        let (t1_, v2s_) = self.etr_parts(s3r)?;
                                                        let (v1_, r5_) = self.etr_parts(t1_)?;
                                                        let (a1_, t2_) = self.etr_parts(r5_)?;
                                                        let (m_, a3_) = self.etr_parts(t2_)?;
                                                        ();
                                                        let (a1p, t3_) = self.etr_parts(rtp)?;
                                                        let (_, a3p) = self.etr_parts(t3_)?;
                                                        let l = |i: usize| Br::L(i);
                                                        let c = |a: Br, b: Br| Br::C(Box::new(a), Box::new(b));
                                                        let ta = c(c(l(0), c(l(1), c(l(2), l(3)))), l(4));
                                                        let tb = c(c(l(0), l(1)), c(l(2), c(l(3), l(4))));
                                                        let asc = self.abc_eassoc(&[v1_, a1_, m_, a3_, v2s_], &ta, &tb)?;
                                                        let mut at2 = at.clone(); at2.retain(|x| x.0 != "!MID");
                                                        let occf = |ck: &mut Checker, l: TmId, r: TmId, ats: &Vec<(String, TmId)>| -> Vec<(String, TmId)> {
                                                            let stop: std::collections::HashSet<TmId> = ats.iter().map(|x| x.1).collect();
                                                            let mut occ = std::collections::HashSet::new();
                                                            let mut st = vec![l, r];
                                                            while let Some(t) = st.pop() {
                                                                if !occ.insert(t) { continue; }
                                                                if stop.contains(&t) { if let Ok(ty) = ck.infer(t) { let mut ws = vec![]; ck.tms_in_ty_c(ty, &mut ws); st.extend(ws); } continue; }
                                                                if let Tm::Coh(_, a) | Tm::Sg(_, _, a) | Tm::MM(_, a) = ck.st.tmd(t).clone() { st.extend(a); }
                                                            }
                                                            ats.iter().filter(|x| occ.contains(&x.1)).cloned().collect()
                                                        };
                                                        let la = self.mf_etr(v1_, a1_)?;
                                                        let mut at2a = occf(self, la, a1p, &at2);
                                                        if let Ok(d) = Ok::<String, std::env::VarError>(String::from("!S2,!CXf")) { at2a.retain(|x| !d.split(',').any(|q| q == x.0)); }
                                                        let at2r: Vec<(&str, TmId)> = at2a.iter().map(|(n, t)| (n.as_str(), *t)).collect();
                                                        let ga = self.rt_gen_auto(la, a1p, &at2r).map_err(|e| format!("[glue Ga] {}", e.chars().take(1200).collect::<String>()))?;
 ();
                                                        let lb = self.mf_etr(a3_, v2s_)?;
                                                        let mut at2b = occf(self, lb, a3p, &at2);
                                                        if let Ok(d) = Err::<String, std::env::VarError>(std::env::VarError::NotPresent) { at2b.retain(|x| !d.split(',').any(|q| q == x.0)); }
                                                        let at2r: Vec<(&str, TmId)> = at2b.iter().map(|(n, t)| (n.as_str(), *t)).collect();
                                                        let gb = self.rt_gen_auto(lb, a3p, &at2r).map_err(|e| format!("[glue Gb] {}", e.chars().take(1200).collect::<String>()))?;
 ();
                                                        let tl = self.mf_etr(m_, lb)?;
                                                        let w1 = wr(self, ga, tl)?;
                                                        let w2 = { let t = wl(self, m_, gb)?; wl(self, a1p, t)? };
                                                        self.mf_chain(vec![asc, w1, w2])?
                                                    };
 ();
                                                    // R_θ′ ≡ R_θ by congruence along R_f ≡ IKM, R_g ≡ IKG
                                                    let ems = self.mf_esym(em)?; let egs = self.mf_esym(eg)?;
                                                    let qf = wr(self, ems, kmb)?; let qg = wr(self, egs, kgb)?;
                                                    let acg0 = self.rt_ac(fg)?; let acg = cong(self, acg0, fg, qg)?;
                                                    let a1p = self.evcr_at(br5, acg0)?; let ca1 = cong(self, a1p, acg0, acg)?;
                                                    let acf0 = self.rt_ac(fm)?; let acf = cong(self, acf0, fm, qf)?;
                                                    let esf0 = self.mf_esym(acf0)?; let esf = cong(self, esf0, acf0, acf)?;
                                                    let a3p = self.evcl_at(esf0, s2l)?; let ca3 = cong(self, a3p, esf0, esf)?;
                                                    let xin = self.mf_etr(mid, a3p)?;
                                                    let s5 = wr(self, ca1, xin)?;
                                                    let (_, _, a1) = self.eq_ends(ca1)?;
                                                    let s6 = { let t = wl(self, mid, ca3)?; wl(self, a1, t)? };
                                                    let kt = self.mf_chain(vec![s1, s2, s3, s4, s5, s6])?;
                                                    self.slots.insert("KTH", kt);
                                                    ();
                                                    Ok(())
                                                })();
                                                if let Err(e) = r { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG KTH: {}", e.chars().take(2500).collect::<String>()); } }
                                            }
                                            match self.rt_gen_k(None, ikf, rf, &ex14) {
                                                Ok(g) => { let _ = self.infer(g)?; (); }
                                                Err(_) => (),
                                            }
                                        }
                                        if km5 != kf0 {
                                            let mut f1 = vec![]; self.abc_etr_factors(km5, &mut f1);
                                            let mut f2 = vec![]; self.abc_etr_factors(kf0, &mut f2);
                                            ();
                                            ();
                                            for (_, _) in f1.iter().zip(f2.iter()) { (); }
                                        }
                                    }
                                }
                                let gp = self.rt_gen_k(None, ml, gr, &ex14).map_err(|e| format!("[G′] {}", e.chars().take(1500).collect::<String>()))?;
                                ();
                                let mi = self.abc_mvinv(ci)?;
                                let rhs = self.mf_etr(gp, mi)?;
                                let ex2 = ex14.clone();
                                let l14 = self.rt_gen_k(None, k14, rhs, &ex2).map_err(|e| format!("[L14] {}", e.chars().take(1500).collect::<String>()))?;
 ();
                                l14o = Some(l14);
                                Ok(())
                            })();
                            if let Err(e) = r { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG L2271: {}", e.chars().take(1500).collect::<String>()); } }
                        }
                        match self.rt_fkx(&a1, &a2, lv[4]) {
                            Ok((_, _, f)) => {
 ();
                                if let (Some(l14), true) = (l14o, false) {
                                    let r = (|| -> R<TmId> {
                                        let thi = self.rt_thi(a2[6])?;
                                        let bs = self.rt_bsub(&lv, l14, f, thi)?;
                                        ();
                                        Ok(bs)
                                    })();
                                    if let Err(e) = r { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG L2301: {}", e.chars().take(1500).collect::<String>()); } }
                                }
                            }
                            Err(e) => { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG L2304: {}", e.chars().take(1500).collect::<String>()); } }
                        }
                    }
                    for x in &lv {
                        let (_, l, rr) = self.eq_ends(*x)?;
                        let Tm::Coh(_, la) = self.st.tmd(l).clone() else { (); continue };
                        let (s1, _, _) = (la[la.len() - 1], la[la.len() - 5], la[la.len() - 2]);
                        let mut a = String::new(); self.pp_into_pub(s1, &mut a);
                        let mut b = String::new(); self.pp_into_pub(rr, &mut b);
                        ();
                    }
                    Ok(())
                })();
                if let Err(e) = r { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG L2299: {}", e.chars().take(1500).collect::<String>()); } }
            }
            {
                let bf0 = lp.ends[0].2.iter().flatten().next().copied().ok_or("KA: no B_f")?;
                let mut f = vec![]; self.abc_etr_factors(bf0, &mut f);
                ();
                for _ in &f { (); }
                ();
                let mut af = vec![]; self.abc_etr_factors(an, &mut af);
                // hq = mk⁻¹ ; hp from XS's first step vwr(hq⁻¹, |kb⁻¹|)
                let Tm::Coh(_, x1a) = self.st.tmd(f[2]).clone() else { return Err("KA x1".into()) };
                let hq = { let s_ = x1a[6]; let a_ = self.esym_arg_pub(s_)?; a_ };
                let (_, hp) = self.etr_parts(hq)?;
                // leaves of a right-nested KCOMP: (mvmv⁻¹ ; cong(ks)) ; rest
                let leaves = |ck: &mut Checker, t: TmId| -> R<Vec<TmId>> { ck.abc_kcomp_leaves(t) };
                let la = leaves(self, an)?;
                let lb = leaves(self, hp)?;
                ();
                for _ in 0..la.len().min(lb.len()) {
                    ();
                }
                // the last leaf: L1A(za ; un⁻¹) against L1A(za)
                let Tm::Coh(_, l7) = self.st.tmd(la[7]).clone() else { return Err("KA l7".into()) };
                let n7 = l7.len();
                let (kap, pig) = (l7[n7 - 5], l7[n7 - 1]);
                let (za, uns) = self.etr_parts(kap)?;
                let Tm::Coh(_, _) = self.st.tmd(lb[7]).clone() else { return Err("KA l7b".into()) };
                ();
                {
                    let (_, xsb) = self.etr_parts(bf0)?;
                    let (x12b, _) = self.etr_parts(xsb)?;
                    let (x1b, _) = self.etr_parts(x12b)?;
                    let Tm::Coh(_, x1ba) = self.st.tmd(x1b).clone() else { return Err("x".into()) };
                    let hqs = x1ba[6];
                    let hq_ = self.esym_arg_pub(hqs)?;
                    let (_, ml, _) = self.eq_ends(hq_)?;
                    let Tm::Coh(_, ma) = self.st.tmd(ml).clone() else { return Err("x".into()) };
                    let (kf, kb) = (ma[ma.len() - 5], ma[ma.len() - 2]);
                    let e = self.esym_arg_pub(kf)?;
                    {
                        let (mks, _) = self.etr_parts(hq_)?;
                        let mk = self.esym_arg_pub(mks)?;
                        let Tm::Coh(_, mka) = self.st.tmd(mk).clone() else { return Err("x".into()) };
                        let cy = mka[mka.len() - 7];
                        let (ika0, _) = self.etr_parts(cy)?;
                        let (ika, kfb) = self.etr_parts(kfid)?;
                        let Tm::Coh(_, ia) = self.st.tmd(ika).clone() else { return Err("x".into()) };
                        let Tm::Coh(_, ib) = self.st.tmd(ika0).clone() else { return Err("x".into()) };
                        ();
                        let mut fa = vec![]; self.abc_etr_factors(*ia.last().unwrap(), &mut fa);
                        let mut fb = vec![]; self.abc_etr_factors(*ib.last().unwrap(), &mut fb);
                        ();
                        for _ in fa.iter().chain(fb.iter()) { (); }
                        ();
                        {
                            let cxm = mka[mka.len() - 2];
                            let (ikg0, kgb0) = self.etr_parts(cxm)?;
                            let (ikg, kgb) = self.etr_parts(kmid_out)?;
                            let Tm::Coh(_, ia) = self.st.tmd(ikg).clone() else { return Err("x".into()) };
                            let Tm::Coh(_, ib) = self.st.tmd(ikg0).clone() else { return Err("x".into()) };
                            ();
                            let mut fa = vec![]; self.abc_etr_factors(*ia.last().unwrap(), &mut fa);
                            let mut fb = vec![]; self.abc_etr_factors(*ib.last().unwrap(), &mut fb);
                            ();
                            for _ in fa.iter().chain(fb.iter()) { (); }
                            let Tm::Coh(_, _) = self.st.tmd(kgb).clone() else { return Err("x".into()) };
                            let Tm::Coh(_, _) = self.st.tmd(kgb0).clone() else { return Err("x".into()) };
                            ();
                            match self.rt_kgbr(kgb) { Ok(x) => { let (_, _, _) = self.eq_ends(x)?; () }, Err(_) => () }
                        }
                        match self.rt_kfbr(kfb) { Ok(x) => { let (_, _, _) = self.eq_ends(x)?; () }, Err(_) => () }
                    }
                    match self.rt_xsxc(e, kb, hq_) {
                        Ok(x) => { let (_, _, _) = self.eq_ends(x)?; (); }
                        Err(e) => { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG L2391: {}", e.chars().take(1500).collect::<String>()); } }
                    }
                }
                {
                    let (_xi, yi, _) = self.ac_arrow_ends(b, g)?;
                    let mut sg1 = vec![w]; sg1.extend_from_slice(c);
                    let (k0, e0, bfs0, _) = lp.ends[0].clone();
                    let lk0 = self.ac_lk(b, &sg1, k0, &e0, &bfs0, yi)?;
                    let (_, _, hm) = self.ac_uniq_parts(b, &sg1, k0, &e0, &bfs0)?;
                    let (cj, base) = self.ac_lk_fam(b, &sg1, yi)?;
                    let mut a = sg1.clone(); a.extend(hm.iter().copied()); a.push(base);
                    let jy = self.st.tm(Tm::Sg(SgK::Unit(cj), b, a));
                    let (_, l2) = self.etr_parts(lk0)?;
                    ();
                    let c0 = self.ac_c0(b, &sg1)?;
                    let lifts0 = self.st.tm(Tm::Sg(SgK::Lift(0), b, sg1.clone()));
                    let rl = self.refl_any(lifts0)?;
                    let mut ua = sg1.clone(); ua.extend(hm.iter().copied()); ua.push(rl);
                    let uh = self.st.tm(Tm::Sg(SgK::Unit(c0), b, ua));
                    ();
                    {
                        let (xi, _, th) = self.ac_arrow_ends(b, g)?;
                        let ups = self.sig_upsilon(b)?;
                        let lkx = self.ac_lk(b, &sg1, k0, &e0, &bfs0, xi)?;
                        let (rawx, l2x) = self.etr_parts(lkx)?;
                        let mut nm: Vec<(String, TmId)> = vec![("U".into(), uh), ("Jy".into(), jy), ("Jx".into(), rawx), ("L2y".into(), l2), ("L2x".into(), l2x), ("k0".into(), k0), ("l1".into(), lifts0), ("uy".into(), ups[yi]), ("ux".into(), ups[xi]), ("ug".into(), ups[g]), ("th".into(), th), ("cy".into(), sg1[yi]), ("cx".into(), sg1[xi]), ("cg".into(), sg1[g])];
                        if let Some(e) = e0[yi - 1] { nm.push(("ey0".into(), e)); }
                        if let Some(e) = e0[xi - 1] { nm.push(("ex0".into(), e)); }
                        for (i, h) in hm.iter().enumerate().skip(1) { nm.push((format!("h{}", i), *h)); }
                        for i in 1..ups.len() { let l = self.st.tm(Tm::Sg(SgK::Lift(i as u32), b, sg1.clone())); nm.push((format!("lift{}", i), l)); }
                        let rw = self.abc_rw(b, &sg1, &hm, g)?;
                        for (n, t) in &nm { self.fold.insert(*t, (n.clone(), vec![])); }
                        let show = |ck: &mut Checker, _: &str, x: TmId| {
                            let Ok(_) = ck.infer(x) else { return };
                            ();
                        };
                        let (jyl, jyr) = { let (_, l, r) = self.eq_ends(jy)?; (l, r) };
                        let (jxl, jxr) = { let (_, l, r) = self.eq_ends(rawx)?; (l, r) };
                        let (uys, eyl) = self.etr_parts(jyl)?;
                        let (uxs, exl) = self.etr_parts(jxl)?;
                        let uyw = self.esym_arg_pub(uys)?; let uxw = self.esym_arg_pub(uxs)?;
                        for (n, t) in [("!eyL", eyl), ("!exL", exl), ("eyP", jyr), ("exP", jxr), ("Uy", uyw), ("Ux", uxw)] { nm.push((n.into(), t)); self.fold.insert(t, (n.into(), vec![])); }
                        {
                            let (_, xsb) = self.etr_parts(bf0)?;
                            let (x12b, _) = self.etr_parts(xsb)?;
                            let (x1b, _) = self.etr_parts(x12b)?;
                            let Tm::Coh(_, x1ba) = self.st.tmd(x1b).clone() else { return Err("x".into()) };
                            let hq_ = self.esym_arg_pub(x1ba[6])?;
                            let (mks, _) = self.etr_parts(hq_)?;
                            let mk = self.esym_arg_pub(mks)?;
                            let Tm::Coh(_, mka) = self.st.tmd(mk).clone() else { return Err("x".into()) };
                            let (cym, cxm) = (mka[mka.len() - 7], mka[mka.len() - 2]);
                            for (n, t) in [("kfA", kfid), ("kmA", kmid_out), ("kf0", cym), ("km0", cxm)] { let (_, l, _) = self.eq_ends(t)?; self.fold.insert(l, (n.into(), vec![])); }
                            nm.push(("CYM".into(), cym)); nm.push(("CXM".into(), cxm)); nm.push(("KF".into(), kfid)); nm.push(("KM".into(), kmid_out));
                        }
                        {
                            // XREL : K₀ ≡ KL ; (U ▹ (υ_x ; θ)) from LK_x, by GEN
                            let (_, xsb) = self.etr_parts(bf0)?;
                            let (x12b, _) = self.etr_parts(xsb)?;
                            let (x1b, _) = self.etr_parts(x12b)?;
                            let Tm::Coh(_, x1ba) = self.st.tmd(x1b).clone() else { return Err("x".into()) };
                            let hq_ = self.esym_arg_pub(x1ba[6])?;
                            let (mks, _) = self.etr_parts(hq_)?;
                            let mk = self.esym_arg_pub(mks)?;
                            let Tm::Coh(_, mka) = self.st.tmd(mk).clone() else { return Err("x".into()) };
                            let cxm = mka[mka.len() - 2];
                            let (_, _, k0r) = self.eq_ends(cxm)?;
                            let (_, _, klr) = self.eq_ends(kmid_out)?;
                            let ugt = self.infer(ups[g])?;
                            let (_, _, gg) = self.arr_parts(ugt, "x")?;
                            let ug2 = self.mf_wr(uh, gg)?;
                            let rhs = self.mf_etr(klr, ug2)?;
                            let tt = { let t = self.infer(lifts0)?; let (_, _, x) = self.arr_parts(t, "x")?; x };
                            let (aa, bb) = { let t = self.infer(ups[xi])?; let (_, _, a) = self.arr_parts(t, "x")?; let t = self.infer(th)?; let (_, _, b) = self.arr_parts(t, "x")?; (a, b) };
                            let ex0 = e0[xi - 1].unwrap();
                            let atoms = [("W", w), ("T", tt), ("l1", lifts0), ("!k0", k0), ("U", uh), ("A", aa), ("ux", ups[xi]), ("cx", sg1[xi]), ("!exL", exl), ("!ex0", ex0), ("!LKx", lkx), ("B", bb), ("th", th)];
                        }
                        for (n, t) in nm.clone() { show(self, &n, t); }
                        show(self, "LKy", lk0); show(self, "LKx", lkx); show(self, "RW", rw);
                    }
                }
                match self.rt_l1ac(za, uns, pig) {
                    Ok(x) => {
                        ();
                        match self.rt_kα1(&la, x) {
                            Ok(k1) => {
                                let (_, _, r) = self.eq_ends(k1)?;
                                let (_, rest) = self.etr_parts(r)?;
                                ();
                                let (ab, _kc) = self.etr_parts(rest)?;
                                let (_, cg) = self.etr_parts(ab)?;
                                let Tm::Coh(_, _) = self.st.tmd(cg).clone() else { return Err("x".into()) };
                                ();
                                // X1 at step 1's MVK
                                let (mkp, _) = self.etr_parts(r)?;
                                let Tm::Coh(_, mka) = self.st.tmd(mkp).clone() else { return Err("x".into()) };
                                let (pp, qq) = (mka[mka.len() - 7], mka[mka.len() - 2]);
                                let (_, kcr) = self.etr_parts(r)?;
                                let lc = self.etr_parts(kcr)?.1;
                                let r2 = (|| -> R<TmId> {
                                    let a = self.rt_xcc(k1).map_err(|x| format!("[XCC] {}", x))?;
                                    let b = self.rt_x1(pp, qq, kcr).map_err(|x| format!("[X1] {}", x))?;
                                    self.mf_etr(a, b)
                                })();
                                {
                                    let xl = self.rt_xc(lc)?;
                                    {
                                        // GEN test: XC(L1A(U⁻¹)) is the interchange coherence over its atoms
                                        let (_, xll, xlr) = self.eq_ends(xl)?;
                                        let (_xi, yi, _) = self.ac_arrow_ends(b, g)?;
                                        let ups = self.sig_upsilon(b)?;
                                        let mut sg1 = vec![w]; sg1.extend_from_slice(c);
                                        let l1 = self.st.tm(Tm::Sg(SgK::Lift(0), b, sg1.clone()));
                                        let k0 = lp.ends[0].0;
                                        let tt = { let t = self.infer(l1)?; let (_, _, x) = self.arr_parts(t, "x")?; x };
                                        let (uy, ug) = (ups[yi], ups[g]);
                                        let gg = { let (_, _, x) = { let t = self.infer(ug)?; self.arr_parts(t, "x")? }; x };
                                        let (_, uns) = self.etr_parts(lp.ends[0].3)?;
                                        let un = self.esym_arg_pub(uns)?;
                                        let (bb, ww) = { let t = self.infer(uy)?; let (_, _, x) = self.arr_parts(t, "x")?; (x, w) };
                                        let atoms = [("W", ww), ("T", tt), ("l1", l1), ("!k0", k0), ("U", un), ("B", bb), ("uy", uy), ("!G", gg), ("ug", ug)];
                                    }
                                    {
                                        // YR: PA against KF, cy and the leg's Lk term
                                        let (_, xsb) = self.etr_parts(bf0)?;
                                        let (x12b, _) = self.etr_parts(xsb)?;
                                        let (x1b, _) = self.etr_parts(x12b)?;
                                        let Tm::Coh(_, x1ba) = self.st.tmd(x1b).clone() else { return Err("x".into()) };
                                        let hq_ = self.esym_arg_pub(x1ba[6])?;
                                        let (mks, _) = self.etr_parts(hq_)?;
                                        let mk = self.esym_arg_pub(mks)?;
                                        let Tm::Coh(_, mka) = self.st.tmd(mk).clone() else { return Err("x".into()) };
                                        let cym = mka[mka.len() - 7];
                                        let (_xi, yi, _) = self.ac_arrow_ends(b, g)?;
                                        let ups = self.sig_upsilon(b)?;
                                        let mut sg1 = vec![w]; sg1.extend_from_slice(c);
                                        let l1 = self.st.tm(Tm::Sg(SgK::Lift(0), b, sg1.clone()));
                                        let (k0, e0, bfs0, _) = lp.ends[0].clone();
                                        let lk0 = self.ac_lk(b, &sg1, k0, &e0, &bfs0, yi)?;
                                        let (jy, l2y) = self.etr_parts(lk0)?;
                                        let (_, jyl, eyp) = self.eq_ends(jy)?;
                                        let (_, eyl) = self.etr_parts(jyl)?;
                                        let ey0 = e0[yi - 1].unwrap();
                                        let (_, kfa, _) = self.eq_ends(kfid)?;
                                        let (_, kf0, _) = self.eq_ends(cym)?;
                                        let (_, _, parhs) = self.eq_ends(pp)?;
                                        let tt = { let t = self.infer(l1)?; let (_, _, x) = self.arr_parts(t, "x")?; x };
                                        let bb = { let t = self.infer(ups[yi])?; let (_, _, x) = self.arr_parts(t, "x")?; x };
                                        let (_, uns) = self.etr_parts(lp.ends[0].3)?;
                                        let un = self.esym_arg_pub(uns)?;
                                        let facts = [("W", w), ("T", tt), ("l1", l1), ("!k0", k0), ("U", un), ("B", bb), ("uy", ups[yi]), ("cy", sg1[yi]), ("!eyL", eyl), ("!eyP", eyp), ("!Jy", jy), ("!ey0", ey0), ("!L2y", l2y), ("!kfA", kfa), ("!KF", kfid), ("!kf0", kf0), ("!CYM", cym)];
                                        match self.rt_gen_k(Some("yr_r"), kfa, parhs, &facts) {
                                            Ok(rr) => {
                                                ();
                                                let (ika, kfb) = self.etr_parts(kfid)?;
                                                let (ika0, kfb0) = self.etr_parts(cym)?;
                                                let mut deep: Vec<(String, TmId)> = facts.iter().filter(|(n, _)| !["!kfA", "!KF", "!kf0", "!CYM"].contains(n)).map(|(n, t)| (n.to_string(), *t)).collect();
                                                for (_, x) in la.iter().enumerate().take(la.len() - 1) {
                                                    let (_, l, _) = self.eq_ends(*x)?;
                                                    let Tm::Coh(_, _) = self.st.tmd(l).clone() else { return Err("x".into()) };
                                                }
                                                let (_, zs, _) = self.eq_ends(za)?;
                                                deep.push(("!zs".into(), zs));
                                                deep.push(("!za".into(), za));
                                                let iky = match self.rt_ika_y(ika, ika0) { Ok(x) => x, Err(e) => { (); return Err(e) } };
                                                let kfr = match self.rt_kfbr(kfb) { Ok(x) => x, Err(e) => { (); return Err(e) } };
                                                for (n, t) in [("!IKA", ika), ("!IKA0", ika0), ("!KFB0", kfb0), ("!KFB", kfb), ("!IKY", iky), ("!KFBR", kfr)] { deep.push((n.into(), t)); }
                                                let _: Vec<(&str, TmId)> = deep.iter().map(|(n, t)| (n.as_str(), *t)).collect();
                                                {
                                                    let Tm::Coh(_, fa) = self.st.tmd(kfb).clone() else { return Err("x".into()) };
                                                    let lkk = *fa.last().unwrap();
                                                    match self.rt_kfp(pp, cym, lkk) {
                                                        Ok(k) => { let (_, _, _) = self.eq_ends(k)?; let (_, _, _) = self.eq_ends(kfid)?; (); }
                                                        Err(e) => { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG L2564: {}", e.chars().take(1500).collect::<String>()); } }
                                                    }
                                                }
                                                {
                                                    let cxm = mka[mka.len() - 2];
                                                    let (_, kgb) = self.etr_parts(kmid_out)?;
                                                    let Tm::Coh(_, ga) = self.st.tmd(kgb).clone() else { return Err("x".into()) };
                                                    let ltk = self.abc_hname(kgb).map(|h| h.starts_with("abc_kgb_lt")).unwrap_or(false);
                                                    let ng = ga.len() - if ltk { 30 } else { 26 };
                                                    let lkx = ga[ng + if ltk { 23 } else { 19 }];
                                                    let th = ga[ng + 8];
                                                    if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG KMX start"); }
                                                    match self.rt_kmx(qq, cxm, lkx, th) {
                                                        Ok(k) => {
                                                            if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG KMX ok"); }
 ();
                                                            {
                                                                let r = (|| -> R<()> {
                                                                    self.abc_kmn_at(k, kmid_out, qq, cxm, lkx, th, b, g, m, c, c2, "KMN")
                                                                })();
                                                                if let Err(e) = r { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG L2854: {}", e.chars().take(1500).collect::<String>()); } }
                                                            }
                                                            if let Ok(spec) = Err::<String, std::env::VarError>(std::env::VarError::NotPresent) {
                                                                // spec: "f:3,13,14;g:4-19;b:..." forced KM″ args, IKM args, KGB args
                                                                let (x1, x2) = self.etr_parts(kmid_out)?;
                                                                let Tm::Coh(_, ka) = self.st.tmd(k).clone() else { return Err("x".into()) };
                                                                let Tm::Coh(_, ia) = self.st.tmd(x1).clone() else { return Err("x".into()) };
                                                                let Tm::Coh(_, ga) = self.st.tmd(x2).clone() else { return Err("x".into()) };
                                                                let parse = |s: &str| -> Vec<usize> { s.split(',').flat_map(|x| { if let Some((a, b)) = x.split_once('-') { let a: usize = a.parse().unwrap_or(0); let b: usize = b.parse().unwrap_or(0); (a..=b).collect::<Vec<_>>() } else { x.parse().ok().into_iter().collect() } }).collect() };
                                                                let mut ex: Vec<(String, TmId)> = vec![];
                                                                for part in spec.split(';') {
                                                                    let Some((tag, lst)) = part.split_once(':') else { continue };
                                                                    let (yi1, yi2) = self.etr_parts(ka[12])?;
                                                                    let ia0 = match self.st.tmd(yi1).clone() { Tm::Coh(_, a) => a, _ => vec![] };
                                                                    let ga0 = match self.st.tmd(yi2).clone() { Tm::Coh(_, a) => a, _ => vec![] };
                                                                    let src = match tag { "f" => &ka, "g" => &ia, "b" => &ga, "i" => &ia0, "c" => &ga0, _ => continue };
                                                                    for i in parse(lst) { if i < src.len() && !ex.iter().any(|e| e.1 == src[i]) { let ty = self.infer(src[i])?; if matches!(self.st.tyd(ty), Ty::Star) { continue; } ex.push((format!("!{}{}", tag, i), src[i])); } }
                                                                }
                                                                // objects
                                                                let mut found: Vec<TmId> = vec![];
                                                                let mut st = vec![k, kmid_out]; let mut seen = std::collections::HashSet::new();
                                                                while let Some(t) = st.pop() {
                                                                    if !seen.insert(t) { continue; }
                                                                    if let Ok(ty) = self.infer(t) {
                                                                        if matches!(self.st.tyd(ty), Ty::Star) && !matches!(self.st.tmd(t), Tm::Var(_)) && !self.ppr(t).starts_with("lst(") && !self.is_rres(t) && !found.contains(&t) { found.push(t); }
                                                                    }
                                                                    match self.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
                                                                }
                                                                for (i, x) in found.iter().enumerate() { if !ex.iter().any(|e| e.1 == *x) { ex.push((format!("K{}", i + 10), *x)); } }
                                                                // only atoms that occur outside forced ones
                                                                {
                                                                    let forced: std::collections::HashSet<TmId> = ex.iter().filter(|x| x.0.starts_with('!')).map(|x| x.1).collect();
                                                                    let mut occ = std::collections::HashSet::new();
                                                                    let mut st = vec![k, kmid_out];
                                                                    while let Some(t) = st.pop() {
                                                                        if !occ.insert(t) { continue; }
                                                                        if forced.contains(&t) { if let Ok(ty) = self.infer(t) { let mut ws = vec![]; self.tms_in_ty_c(ty, &mut ws); st.extend(ws); } continue; }
                                                                        if let Ok(ty) = self.infer(t) { let mut ws = vec![]; self.tms_in_ty_c(ty, &mut ws); st.extend(ws); }
                                                                        match self.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
                                                                    }
                                                                    ex.retain(|x| occ.contains(&x.1) || x.0.starts_with("!AK"));
                                                                }
                                                                let exr: Vec<(&str, TmId)> = ex.iter().map(|(n, t)| (n.as_str(), *t)).collect();
                                                                match self.rt_gen_auto(k, kmid_out, &exr) {
                                                                    Ok(_) => (),
                                                                    Err(e) => { let n = e.chars().count(); { let _ = n; let _ = e.find(" of type ").unwrap_or(0); () } }
                                                                }
                                                            }
                                                            let Tm::Coh(_, fa) = self.st.tmd(kfb).clone() else { return Err("x".into()) };
                                                            let kfp = self.rt_kfp(pp, cym, *fa.last().unwrap())?;
                                                            let mut sg1 = vec![w]; sg1.extend_from_slice(c);
                                                            let bbl = self.ac_beta_arrow(b, &sg1, g)?;
                                                            let xca = self.rt_xc(an)?;
                                                            {
                                                                let (k0_, e0_, bfs0_, _) = lp.ends[0].clone();
                                                                match self.abc_kalpha(b, &sg1, g, k0_, &e0_, &bfs0_, an, k1, pp, qq, hp, lc, kcr, cym, cxm, kfp, k, lkx) {
                                                                    Ok(x) => {
 ();
                                                                        self.slots.insert("KAL", x);
                                                                        {
                                                                            match self.abc_os_glue() { Ok(o) => {
                                                                                let t = self.infer(o)?; eprintln!("OS: glued ({})", self.pp_ty(t).len());
                                                                                let (_, ol, or) = self.eq_ends(o)?;
                                                                                eprintln!("OS: type is VS ≡ Ξ_Q: {} {}", ol == gl.vs, or == gl.xiq);
                                                                                let asm = self.abc_assemble(&gl, o, ot, ty.path_a).map_err(|x| format!("[assemble OS] {}", x))?;
                                                                                let t = self.infer(asm)?;
                                                                                eprintln!("ASSEMBLY ok with OS built (OT still a hypothesis): {}", self.pp_ty(t).len());
                                                                                if crate::elab::kenv("KOT_CORE2").is_ok() {
                                                                                    if let (Some(&cur), Some(&xip)) = (self.slots.get("OTCUR"), self.slots.get("XIP")) {
                                                                                        let mut fs = vec![]; self.abc_etr_factors(cur, &mut fs);
                                                                                        let mut xs = vec![]; self.abc_etr_factors(xip, &mut xs);
                                                                                        if let Err(e) = self.abc_ot_core(&fs, &xs) { eprintln!("OT: core failed: {}", e.chars().take(1500).collect::<String>()); }
                                                                                        if let Some(&otf) = self.slots.get("OTFIN") {
                                                                                            match self.abc_assemble(&gl, o, otf, ty.path_a) {
                                                                                                Ok(asm2) => { let t2 = self.infer(asm2)?; eprintln!("ASSEMBLY ok with OS and OT built: {} (type is the goal: {})", self.pp_ty(t2).len(), t2 == t); self.slots.insert("BCA_ARROW", asm2); }
                                                                                                Err(e) => eprintln!("ASSEMBLY with OT failed: {}", e.chars().take(800).collect::<String>()),
                                                                                            }
                                                                                        }
                                                                                    }
                                                                                }
                                                                            } Err(e) => eprintln!("OS: glue failed: {}", e.chars().take(3000).collect::<String>()) }
                                                                        }
                                                                    }
                                                                    Err(e) => { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG Kα: {}", e.chars().take(1500).collect::<String>()); } }
                                                                }
                                                            }
                                                            match self.rt_ka_target(kfp, k, bbl, th) {
                                                                Ok(ra) => {
                                                                    let (_, a1, a2) = self.eq_ends(xca)?; let (_, b1, b2) = self.eq_ends(ra)?;
                                                                    ();
                                                                    if a1 != b1 { (); }
                                                                    if a2 != b2 { (); }
                                                                }
                                                                Err(e) => { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG L2934: {}", e.chars().take(1500).collect::<String>()); } }
                                                            }
                                                        }
                                                        Err(e) => { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG outer: {}", e.chars().take(1500).collect::<String>()); } }
                                                    }
                                                    match self.rt_kmp(qq, cxm, lkx, th) {
                                                        Ok(k) => { let (_, _, _) = self.eq_ends(k)?; let (_, _, _) = self.eq_ends(kmid_out)?; (); }
                                                        Err(e) => { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG L2941: {}", e.chars().take(1500).collect::<String>()); } }
                                                    }
                                                }
                                                // retry, unforcing an atom that the abstraction shows to be recomputed
                                                let mut dv: Vec<(String, TmId)> = deep.clone();
                                                let mut res = Err("none".to_string());
                                                for _round in 0..40 {
                                                    let dr: Vec<(&str, TmId)> = dv.iter().map(|(n, t)| (n.as_str(), *t)).collect();
                                                    res = self.rt_gen_k(None, pp, rr, &dr);
                                                    let Err(e) = &res else { break };
                                                    let Some(ex) = e.split(", expected ").last() else { break };
                                                    if !e.contains("abstracted lhs") { break; }
                                                    let find = |x: &str| -> Option<String> { x.split(|c: char| !(c.is_alphanumeric() || c == '!' || c == '_')).find(|w| w.starts_with('!') && w.len() > 1).map(|w| w.to_string()) };
                                                    let tok: Option<String> = find(ex).or_else(|| find(e));
                                                    let Some(tok) = tok else { break };
                                                    let before = dv.len();
                                                    dv.retain(|(n, _)| *n != tok);
                                                    if dv.len() == before { break; }
                                                    ();
                                                }
                                            }
                                            Err(e) => { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG L2962: {}", e.chars().take(1500).collect::<String>()); } }
                                        }
                                    }
                                    for (_, _) in [("XC(L1A(un))", xl), ("PA", pp), ("QA", qq), ("XC(A)", self.rt_xc(an)?)] {
 ();
                                    }
                                }
                            }
                            Err(e) => { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG L2970: {}", e.chars().take(1500).collect::<String>()); } }
                        }
                    }
                    Err(e) => { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG L2973: {}", e.chars().take(1500).collect::<String>()); } }
                }
            }
            ();
        }
        if inner_last != m[g - 1] { return Err(format!("collapse did not reach m_f: {}", self.ppr(inner_last).chars().take(300).collect::<String>())); }
        let tc = self.infer(c1)?;
        let out0 = out0 + &format!(" MV2MV2 {}", self.pp_ty(tc).len());
        let t = self.infer(s12i)?;
        let out = out0 + &format!("s1 {} s2 {} SQE {} links: {} {}", self.ppr(s1).len(), self.ppr(s2).len(), self.pp_ty(t).len(), { let Tm::Coh(_, a) = self.st.tmd(sqer).clone() else { return Err("x".into()) }; *a.last().unwrap() == sq2l }, { let (_, _, r) = self.eq_ends(sqe2)?; let Tm::Coh(_, a) = self.st.tmd(r).clone() else { return Err("x".into()) }; *a.last().unwrap() == s12l });
        Ok(out)
    }
}

impl Checker {
    /// AS : (υ ; l) ◃ π ≡ υ ◃ (l ◃ π) for υ : (W⃗ ▸ T), l : T → L, π : p → q : L → B
    pub(crate) fn abc_as(&mut self, um: TmId, l: TmId, pi: TmId) -> R<TmId> {
        let umt = self.infer(um)?;
        let (ins, t) = self.io(umt)?;
        let n = ins.len();
        let h = self.mf_head(&format!("abc_as{}", n), &mut |ck, gn| {
            let st = ck.st.star;
            let ws = ck.objs_n(gn, n, "W");
            let t = gn.v(ck, "T", st);
            let ut = ck.st.multi(ws, t);
            let um = gn.v(ck, "um", ut);
            let ll = gn.v(ck, "L", st);
            let lt = ck.st.arr(st, t, ll);
            let l = gn.v(ck, "l", lt);
            let b = gn.v(ck, "B", st);
            let pt = ck.st.arr(st, ll, b);
            let p = gn.v(ck, "p", pt);
            let q = gn.v(ck, "q", pt);
            let pit = ck.st.arr(pt, p, q);
            let pi = gn.v(ck, "pi", pit);
            let sg = ck.mcomp_canon(vec![l, um])?;
            let x1 = ck.mcomp_canon(vec![pi, sg])?;
            let lp = ck.whisk_l(l, pi)?;
            let x2 = ck.whisk_l(um, lp)?;
            let ap = ck.abc_masc(um, l, p)?;
            let aq = ck.abc_masc(um, l, q)?;
            let x1m = ck.mv(x1, ap, aq)?;
            ck.eqv_of(x1m, x2)
        })?;
        let (_, ll) = self.ends3(l)?;
        let (pt, p, q) = self.cell_of(pi)?;
        let (_, _, b) = self.arr_parts(pt, "AS")?;
        let mut a = ins;
        a.extend([t, um, ll, l, b, p, q, pi]);
        self.coh_at(h, a)
    }

    /// WLE : υ ◃ x ≡ υ ◃ y from E : x ≡ y (cells between maps T → B)
    pub(crate) fn abc_wle(&mut self, um: TmId, e: TmId) -> R<TmId> {
        let umt = self.infer(um)?;
        let (ins, t) = self.io(umt)?;
        let n = ins.len();
        let h = self.mf_head(&format!("abc_wle{}", n), &mut |ck, gn| {
            let st = ck.st.star;
            let ws = ck.objs_n(gn, n, "W");
            let t = gn.v(ck, "T", st);
            let ut = ck.st.multi(ws, t);
            let um = gn.v(ck, "um", ut);
            let b = gn.v(ck, "B", st);
            let pt = ck.st.arr(st, t, b);
            let p = gn.v(ck, "p", pt);
            let q = gn.v(ck, "q", pt);
            let xt = ck.st.arr(pt, p, q);
            let x = gn.v(ck, "x", xt);
            let y = gn.v(ck, "y", xt);
            let et = ck.st.ty(Ty::Eqv(xt, x, y));
            gn.v(ck, "E", et);
            let l = ck.whisk_l(um, x)?;
            let r = ck.whisk_l(um, y)?;
            ck.eqv_of(l, r)
        })?;
        let (xt, x, y) = self.eq_ends(e)?;
        let (pt, p, q) = self.arr_parts(xt, "WLE")?;
        let (_, _, b) = self.arr_parts(pt, "WLE")?;
        let mut a = ins;
        a.extend([t, um, b, p, q, x, y, e]);
        self.coh_at(h, a)
    }

    /// CM : conj(e, m, e2) ≡ mv(m, e, e2) (maps)
    pub(crate) fn abc_cm(&mut self, e: TmId, m: TmId, e2: TmId) -> R<TmId> {
        let h = self.mf_head("abc_cm", &mut |ck, gn| {
            let s = ck.st.star;
            let p = gn.v(ck, "P", s);
            let nn = gn.v(ck, "N", s);
            let mt = ck.st.arr(s, p, nn);
            let f = gn.v(ck, "f", mt);
            let g = gn.v(ck, "g", mt);
            let et = ck.st.ty(Ty::Eqv(mt, f, g));
            let e = gn.v(ck, "e", et);
            let f2 = gn.v(ck, "f2", mt);
            let g2 = gn.v(ck, "g2", mt);
            let et2 = ck.st.ty(Ty::Eqv(mt, f2, g2));
            let e2 = gn.v(ck, "e2", et2);
            let mty = ck.st.arr(mt, f, f2);
            let m = gn.v(ck, "m", mty);
            let l = ck.mf_conj(e, m, e2)?;
            let r = ck.mv(m, e, e2)?;
            ck.eqv_of(l, r)
        })?;
        let (mt, f, g) = self.eq_ends(e)?;
        let (_, f2, g2) = self.eq_ends(e2)?;
        let (_, p, nn) = self.arr_parts(mt, "CM")?;
        self.coh_at(h, vec![p, nn, f, g, e, f2, g2, e2, m])
    }
}

impl Checker {
    /// (υ ; l) ; p ≡ υ ; (l ; p) for υ : (W⃗ ▸ T), l : T → L, p : L → B
    pub(crate) fn abc_masc(&mut self, um: TmId, l: TmId, p: TmId) -> R<TmId> {
        let umt = self.infer(um)?;
        let (ins, t) = self.io(umt)?;
        let n = ins.len();
        let h = self.mf_head(&format!("abc_masc{}", n), &mut |ck, gn| {
            let st = ck.st.star;
            let ws = ck.objs_n(gn, n, "W");
            let t = gn.v(ck, "T", st);
            let ut = ck.st.multi(ws, t);
            let um = gn.v(ck, "um", ut);
            let ll = gn.v(ck, "L", st);
            let lt = ck.st.arr(st, t, ll);
            let l = gn.v(ck, "l", lt);
            let b = gn.v(ck, "B", st);
            let pt = ck.st.arr(st, ll, b);
            let p = gn.v(ck, "p", pt);
            let sg = ck.mcomp_canon(vec![l, um])?;
            let x = ck.mcomp_canon(vec![p, sg])?;
            let lp = ck.comp(l, p)?;
            let y = ck.mcomp_canon(vec![lp, um])?;
            ck.eqv_of(x, y)
        })?;
        let (_, ll) = self.ends3(l)?;
        let (_, b) = self.ends3(p)?;
        let mut a = ins;
        a.extend([t, um, ll, l, b, p]);
        self.coh_at(h, a)
    }
}

impl Checker {
    /// UL : mv(1 ◃ x, λ, λ) ≡ x for a cell x : f → g between maps T → B
    pub(crate) fn abc_ul(&mut self, x: TmId) -> R<TmId> {
        let h = self.mf_head("abc_ul", &mut |ck, gn| {
            let s = ck.st.star;
            let t = gn.v(ck, "T", s);
            let b = gn.v(ck, "B", s);
            let mt = ck.st.arr(s, t, b);
            let f = gn.v(ck, "f", mt);
            let g = gn.v(ck, "g", mt);
            let xt = ck.st.arr(mt, f, g);
            let x = gn.v(ck, "x", xt);
            let it = ck.id(t)?;
            let wx = ck.whisk_l(it, x)?;
            let lf = ck.cone_lueq(f)?;
            let lg = ck.cone_lueq(g)?;
            let l = ck.mv(wx, lf, lg)?;
            ck.eqv_of(l, x)
        })?;
        let (mt, f, g) = self.cell_of(x)?;
        let (_, t, b) = self.arr_parts(mt, "UL")?;
        self.coh_at(h, vec![t, b, f, g, x])
    }
}

impl Checker {
    /// SQE's context: y : s2 → t2, ka : s2 ≡ s, kb : t2 ≡ t, x : s → t and
    /// E : x ≡ mv(y, ka, kb) in the last gap of (W⃗, J ▸ C), e : p₀ → p₁ in J;
    /// returns W⃗ and [J, C, s2, t2, y, s, ka, t, kb, x, E, p₀, p₁, e]
    fn abc_sqe_ctx(&mut self, gn: &mut crate::grpd::Gen, n: usize) -> R<(Vec<TmId>, Vec<TmId>)> {
        let (ws, j, c, _, mj) = self.gmaps_j(gn, n);
        let s2 = gn.v(self, "s2", mj);
        let t2 = gn.v(self, "t2", mj);
        let yt = self.st.arr(mj, s2, t2);
        let y = gn.v(self, "y", yt);
        let s = gn.v(self, "s", mj);
        let t = self.st.ty(Ty::Eqv(mj, s2, s));
        let ka = gn.v(self, "ka", t);
        let tt = gn.v(self, "t", mj);
        let t = self.st.ty(Ty::Eqv(mj, t2, tt));
        let kb = gn.v(self, "kb", t);
        let xt = self.st.arr(mj, s, tt);
        let x = gn.v(self, "x", xt);
        let my = self.mv(y, ka, kb)?;
        let et = self.eqv_of(x, my)?;
        let e = gn.v(self, "E", et);
        let (p0, p1, pe) = self.points(gn, j, "p");
        Ok((ws, vec![j, c, s2, t2, y, s, ka, tt, kb, x, e, p0, p1, pe]))
    }

    /// KS (src) : mv(y[p₀] ; t2[e], ka[p₀], kb[p₁]) ≡ x[p₀] ; t[e], or
    /// KT : mv(s2[e] ; y[p₁], …) ≡ s[e] ; x[p₁]
    fn abc_sqe_k(&mut self, ws: &[TmId], v: &[TmId], src: bool) -> R<TmId> {
        let n = ws.len();
        let h = self.mf_head(&format!("abc_sqe_k{}{}", n, if src { "s" } else { "t" }), &mut |ck, gn| {
            let (ws, v) = ck.abc_sqe_ctx(gn, n)?;
            let (l, r) = ck.abc_sqe_k_sides(&ws, &v, src)?;
            ck.eqv_of(l, r)
        })?;
        let mut a = ws.to_vec();
        a.extend_from_slice(v);
        self.coh_at(h, a)
    }

    fn abc_sqe_k_sides(&mut self, ws: &[TmId], v: &[TmId], src: bool) -> R<(TmId, TmId)> {
        let (s2, t2, y, s, ka, t, kb, x, p0, p1, pe) = (v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9], v[11], v[12], v[13]);
        let kf = self.ept_at(ka, p0)?;
        let kg = self.ept_at(kb, p1)?;
        let (l0, r) = if src {
            let a = self.plug(y, ws, &[p0])?;
            let b = self.plug(t2, ws, &[pe])?;
            let c = self.plug(x, ws, &[p0])?;
            let d = self.plug(t, ws, &[pe])?;
            (self.vc(a, b)?, self.vc(c, d)?)
        } else {
            let a = self.plug(s2, ws, &[pe])?;
            let b = self.plug(y, ws, &[p1])?;
            let c = self.plug(s, ws, &[pe])?;
            let d = self.plug(x, ws, &[p1])?;
            (self.vc(a, b)?, self.vc(c, d)?)
        };
        let l = self.mv(l0, kf, kg)?;
        Ok((l, r))
    }

    /// SQE : sqa(x, e) ≡ mv2(ka[p₀], kb[p₁], KS, KT; sqa(y, e)) from E : x ≡ mv(y, ka, kb)
    pub(crate) fn abc_sqe(&mut self, ws: &[TmId], j: TmId, ee: TmId, p0: TmId, p1: TmId, pe: TmId) -> R<TmId> {
        let n = ws.len();
        let h = self.mf_head(&format!("abc_sqe{}", n), &mut |ck, gn| {
            let (ws, v) = ck.abc_sqe_ctx(gn, n)?;
            let (j, c, s2, t2, y, s, ka, t, kb, x, p0, p1, pe) = (v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9], v[11], v[12], v[13]);
            let l = ck.sqa_at(&ws, j, c, s, t, x, p0, p1, pe)?;
            let r0 = ck.sqa_at(&ws, j, c, s2, t2, y, p0, p1, pe)?;
            let kf = ck.ept_at(ka, p0)?;
            let kg = ck.ept_at(kb, p1)?;
            let ks = ck.abc_sqe_k(&ws, &v, true)?;
            let kt = ck.abc_sqe_k(&ws, &v, false)?;
            let r = ck.mv2_at(kf, kg, ks, kt, r0)?;
            ck.eqv_of(l, r)
        })?;
        let (_, x, my) = self.eq_ends(ee)?;
        let Tm::Coh(_, ma) = self.st.tmd(my).clone() else { return Err("SQE: E's right end is mv(y, ka, kb)".into()) };
        let (y, ka, kb) = (ma[ma.len() - 1], ma[ma.len() - 5], ma[ma.len() - 2]);
        let (mj, s2, s) = self.eq_ends(ka)?;
        let (_, t2, t) = self.eq_ends(kb)?;
        let (_, c) = self.io(mj)?;
        let mut a = ws.to_vec();
        a.extend([j, c, s2, t2, y, s, ka, t, kb, x, ee, p0, p1, pe]);
        self.coh_at(h, a)
    }
}

impl Checker {
    /// MVINV : mv(s2, kf⁻¹, kg⁻¹) ≡ s from ks : mv(s, kf, kg) ≡ s2 (cells between maps
    /// or multimaps over n inputs)
    pub(crate) fn abc_mvinv(&mut self, ks: TmId) -> R<TmId> {
        let (_, l, s2) = self.eq_ends(ks)?;
        let Tm::Coh(_, la) = self.st.tmd(l).clone() else { return Err("MVINV: ks's left end is mv(s, kf, kg)".into()) };
        let (s, kf, kg) = (la[la.len() - 1], la[la.len() - 5], la[la.len() - 2]);
        let (mt, f, f2) = self.eq_ends(kf)?;
        let (_, g, g2) = self.eq_ends(kg)?;
        let (ins, out) = self.io(mt)?;
        let n = ins.len();
        let h = self.mf_head(&format!("abc_mvinv{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let f = gn.v(ck, "f", mt);
            let f2 = gn.v(ck, "f2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f, f2));
            let kf = gn.v(ck, "kf", t);
            let g = gn.v(ck, "g", mt);
            let g2 = gn.v(ck, "g2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, g, g2));
            let kg = gn.v(ck, "kg", t);
            let ct = ck.st.arr(mt, f, g);
            let s = gn.v(ck, "s", ct);
            let ct2 = ck.st.arr(mt, f2, g2);
            let s2 = gn.v(ck, "s2", ct2);
            let ms = ck.mv(s, kf, kg)?;
            let t = ck.eqv_of(ms, s2)?;
            gn.v(ck, "ks", t);
            let a = ck.esym1(kf)?;
            let b = ck.esym1(kg)?;
            let l = ck.mv(s2, a, b)?;
            ck.eqv_of(l, s)
        })?;
        let mut a = ins;
        a.extend([out, f, f2, kf, g, g2, kg, s, s2, ks]);
        self.coh_at(h, a)
    }

    /// MV2I : m ≡ mv2(kf⁻¹, kg⁻¹, MVINV(ks), MVINV(kt); b) from K : mv2(kf, kg, ks, kt; m) ≡ b
    pub(crate) fn abc_mv2i(&mut self, k: TmId) -> R<TmId> {
        let (_, l, b) = self.eq_ends(k)?;
        let Tm::Coh(_, la) = self.st.tmd(l).clone() else { return Err("MV2I: K's left end is mv2(…)".into()) };
        let nn = la.len() - 14;
        let (kf, kg, ks, kt, m) = (la[nn + 3], la[nn + 6], la[nn + 9], la[nn + 12], la[nn + 13]);
        let args0 = self.mv2_args(kf, kg, ks, kt, m)?;
        let n = args0.len() - 14;
        let h = self.mf_head(&format!("abc_mv2i{}", n), &mut |ck, gn| {
            let v = ck.mv2_ctx(gn, n)?;
            let (kf, kg, ks, kt, m, s2, t2) = (v[0], v[1], v[2], v[3], v[4], v[5], v[6]);
            let l = ck.mv2_at(kf, kg, ks, kt, m)?;
            let ts2 = ck.infer(s2)?;
            let bt = ck.st.arr(ts2, s2, t2);
            let b = gn.v(ck, "b", bt);
            let t = ck.eqv_of(l, b)?;
            gn.v(ck, "K", t);
            let a = ck.esym1(kf)?;
            let c = ck.esym1(kg)?;
            let ks2 = ck.abc_mvinv(ks)?;
            let kt2 = ck.abc_mvinv(kt)?;
            let r = ck.mv2_at(a, c, ks2, kt2, b)?;
            ck.eqv_of(m, r)
        })?;
        let mut a = args0;
        a.extend([b, k]);
        self.coh_at(h, a)
    }
}

impl Checker {
    /// MVHI : m ≡ mvh(ks⁻¹, kt⁻¹; y) from K : mvh(ks, kt; m) ≡ y
    pub(crate) fn abc_mvhi(&mut self, k: TmId) -> R<TmId> {
        let (_, l, y) = self.eq_ends(k)?;
        let Tm::Coh(_, la) = self.st.tmd(l).clone() else { return Err("MVHI: K's left end is mvh(…)".into()) };
        let nn = la.len() - 10;
        let (out, f, g, s, s2, ks, t, t2, kt, m) = (la[nn], la[nn + 1], la[nn + 2], la[nn + 3], la[nn + 4], la[nn + 5], la[nn + 6], la[nn + 7], la[nn + 8], la[nn + 9]);
        let ins = la[..nn].to_vec();
        let n = ins.len();
        let h = self.mf_head(&format!("abc_mvhi{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let f = gn.v(ck, "f", mt);
            let g = gn.v(ck, "g", mt);
            let ct = ck.st.arr(mt, f, g);
            let s = gn.v(ck, "s", ct);
            let s2 = gn.v(ck, "s2", ct);
            let tt = ck.st.ty(Ty::Eqv(ct, s, s2));
            let ks = gn.v(ck, "ks", tt);
            let t = gn.v(ck, "t", ct);
            let t2 = gn.v(ck, "t2", ct);
            let tt = ck.st.ty(Ty::Eqv(ct, t, t2));
            let kt = gn.v(ck, "kt", tt);
            let mty = ck.st.arr(ct, s, t);
            let m = gn.v(ck, "m", mty);
            let l = ck.mvh_pub(ks, kt, m)?;
            let yt = ck.st.arr(ct, s2, t2);
            let y = gn.v(ck, "y", yt);
            let tt = ck.eqv_of(l, y)?;
            gn.v(ck, "K", tt);
            let a = ck.mf_esym(ks)?;
            let b = ck.mf_esym(kt)?;
            let r = ck.mvh_pub(a, b, y)?;
            ck.eqv_of(m, r)
        })?;
        let mut a = ins;
        a.extend([out, f, g, s, s2, ks, t, t2, kt, m, y, k]);
        self.coh_at(h, a)
    }
}

impl Checker {
    /// MV2C : mv2(kf, kg, ks, kt; m) ≡ mv2(kf, kg, ks, kt; m′) from E : m ≡ m′
    pub(crate) fn abc_mv2c(&mut self, kf: TmId, kg: TmId, ks: TmId, kt: TmId, e: TmId) -> R<TmId> {
        let (_, m, m2) = self.eq_ends(e)?;
        let args0 = self.mv2_args(kf, kg, ks, kt, m)?;
        let n = args0.len() - 14;
        let h = self.mf_head(&format!("abc_mv2c{}", n), &mut |ck, gn| {
            let v = ck.mv2_ctx(gn, n)?;
            let (kf, kg, ks, kt, m) = (v[0], v[1], v[2], v[3], v[4]);
            let mt = ck.infer(m)?;
            let m2 = gn.v(ck, "m2", mt);
            let t = ck.eqv_of(m, m2)?;
            gn.v(ck, "E", t);
            let l = ck.mv2_at(kf, kg, ks, kt, m)?;
            let r = ck.mv2_at(kf, kg, ks, kt, m2)?;
            ck.eqv_of(l, r)
        })?;
        let mut a = args0;
        a.extend([m2, e]);
        self.coh_at(h, a)
    }

    /// MVHC : mvh(ks, kt; m) ≡ mvh(ks, kt; m′) from E : m ≡ m′
    pub(crate) fn abc_mvhc(&mut self, ks: TmId, kt: TmId, e: TmId) -> R<TmId> {
        let (_, m, m2) = self.eq_ends(e)?;
        let l0 = self.mvh_pub(ks, kt, m)?;
        let Tm::Coh(_, la) = self.st.tmd(l0).clone() else { return Err("internal: MVHC".into()) };
        let n = la.len() - 10;
        let h = self.mf_head(&format!("abc_mvhc{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let f = gn.v(ck, "f", mt);
            let g = gn.v(ck, "g", mt);
            let ct = ck.st.arr(mt, f, g);
            let s = gn.v(ck, "s", ct);
            let s2 = gn.v(ck, "s2", ct);
            let tt = ck.st.ty(Ty::Eqv(ct, s, s2));
            let ks = gn.v(ck, "ks", tt);
            let t = gn.v(ck, "t", ct);
            let t2 = gn.v(ck, "t2", ct);
            let tt = ck.st.ty(Ty::Eqv(ct, t, t2));
            let kt = gn.v(ck, "kt", tt);
            let mty = ck.st.arr(ct, s, t);
            let m = gn.v(ck, "m", mty);
            let m2 = gn.v(ck, "m2", mty);
            let tt = ck.eqv_of(m, m2)?;
            gn.v(ck, "E", tt);
            let l = ck.mvh_pub(ks, kt, m)?;
            let r = ck.mvh_pub(ks, kt, m2)?;
            ck.eqv_of(l, r)
        })?;
        let mut a = la.clone();
        a.extend([m2, e]);
        self.coh_at(h, a)
    }

    /// fold A ≡ mv2(K; B) with B ≡ C into A ≡ mv2(K; C)
    pub(crate) fn abc_fold(&mut self, a: TmId, b: TmId) -> R<TmId> {
        let (_, _, r) = self.eq_ends(a)?;
        let Tm::Coh(_, la) = self.st.tmd(r).clone() else { return Err("fold: not a move".into()) };
        let nn = la.len() - 14;
        let c = self.abc_mv2c(la[nn + 3], la[nn + 6], la[nn + 9], la[nn + 12], b)?;
        self.mf_etr(a, c)
    }
}

impl Checker {
    /// the composite move: KS : mv(s, kf ; kf2, kg ; kg2) ≡ s3 from
    /// ks : mv(s, kf, kg) ≡ s2 and ks2 : mv(s2, kf2, kg2) ≡ s3
    pub(crate) fn abc_kcomp(&mut self, ks: TmId, ks2: TmId) -> R<TmId> {
        let (_, l, _) = self.eq_ends(ks)?;
        let Tm::Coh(_, la) = self.st.tmd(l).clone() else { return Err("KCOMP: not a move".into()) };
        let (s, kf, kg) = (la[la.len() - 1], la[la.len() - 5], la[la.len() - 2]);
        let (_, l2, _) = self.eq_ends(ks2)?;
        let Tm::Coh(_, lb) = self.st.tmd(l2).clone() else { return Err("KCOMP: not a move".into()) };
        let (kf2, kg2) = (lb[lb.len() - 5], lb[lb.len() - 2]);
        let a = self.acc_mvmv(s, kf, kg, kf2, kg2)?;
        let a = self.mf_esym(a)?;
        let b = self.acs_mvcong_pub(ks, kf2, kg2)?;
        self.mf_chain(vec![a, b, ks2])
    }

    /// MV2MV2 : mv2(kf2, kg2, ks2, kt2; mv2(kf, kg, ks, kt; m)) ≡ mv2(kf ; kf2, kg ; kg2, KS, KT; m)
    pub(crate) fn abc_mv2mv2(&mut self, outer: TmId) -> R<TmId> {
        let Tm::Coh(_, oa) = self.st.tmd(outer).clone() else { return Err("MV2MV2: not mv2".into()) };
        if oa.len() < 14 { return Err("MV2MV2: not mv2".into()) }
        let no = oa.len() - 14;
        let (kf2, kg2, ks2, kt2, inner) = (oa[no + 3], oa[no + 6], oa[no + 9], oa[no + 12], oa[no + 13]);
        let Tm::Coh(_, ia) = self.st.tmd(inner).clone() else { return Err("MV2MV2: inner not mv2".into()) };
        if ia.len() < 14 { return Err("MV2MV2: inner not mv2".into()) }
        let ni = ia.len() - 14;
        let (kf, kg, ks, kt, m) = (ia[ni + 3], ia[ni + 6], ia[ni + 9], ia[ni + 12], ia[ni + 13]);
        let n = ni;
        let h = self.mf_head(&format!("abc_mv2mv2{}", n), &mut |ck, gn| {
            let v = ck.mv2_ctx(gn, n)?;
            let (kf, kg, ks, kt, m, s2, t2) = (v[0], v[1], v[2], v[3], v[4], v[5], v[6]);
            let (mt, _, f2) = ck.eq_ends(kf)?;
            let (_, _, g2) = ck.eq_ends(kg)?;
            let f3 = gn.v(ck, "f3", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f2, f3));
            let kf2 = gn.v(ck, "kf2", t);
            let g3 = gn.v(ck, "g3", mt);
            let t = ck.st.ty(Ty::Eqv(mt, g2, g3));
            let kg2 = gn.v(ck, "kg2", t);
            let ct3 = ck.st.arr(mt, f3, g3);
            let s3 = gn.v(ck, "s3", ct3);
            let ms = ck.mv(s2, kf2, kg2)?;
            let t = ck.eqv_of(ms, s3)?;
            let ks2 = gn.v(ck, "ks2", t);
            let t3 = gn.v(ck, "t3", ct3);
            let mtt = ck.mv(t2, kf2, kg2)?;
            let t = ck.eqv_of(mtt, t3)?;
            let kt2 = gn.v(ck, "kt2", t);
            let inner = ck.mv2_at(kf, kg, ks, kt, m)?;
            let l = ck.mv2_at(kf2, kg2, ks2, kt2, inner)?;
            let kff = ck.etr_any(kf, kf2)?;
            let kgg = ck.etr_any(kg, kg2)?;
            let kss = ck.abc_kcomp(ks, ks2)?;
            let ktt = ck.abc_kcomp(kt, kt2)?;
            let r = ck.mv2_at(kff, kgg, kss, ktt, m)?;
            ck.eqv_of(l, r)
        })?;
        let mut a = self.mv2_args(kf, kg, ks, kt, m)?;
        let (_, _, f3) = self.eq_ends(kf2)?;
        let (_, _, g3) = self.eq_ends(kg2)?;
        let (_, _, s3) = self.eq_ends(ks2)?;
        let (_, _, t3) = self.eq_ends(kt2)?;
        a.extend([f3, kf2, g3, kg2, s3, ks2, t3, kt2]);
        self.coh_at(h, a)
    }
}

impl Checker {
    /// MVH2 : mvh(ks, kt; m) ≡ mv2(refl, refl, MVR(s) ; ks, MVR(t) ; kt; m), MVR(s) : mv(s, refl, refl) ≡ s
    pub(crate) fn abc_mvh2(&mut self, x: TmId) -> R<TmId> {
        let Tm::Coh(_, la) = self.st.tmd(x).clone() else { return Err("MVH2: not mvh".into()) };
        if la.len() < 10 {
            return Err("MVH2: not mvh".into());
        }
        let n = la.len() - 10;
        let h = self.mf_head(&format!("abc_mvh2{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let f = gn.v(ck, "f", mt);
            let g = gn.v(ck, "g", mt);
            let ct = ck.st.arr(mt, f, g);
            let s = gn.v(ck, "s", ct);
            let s2 = gn.v(ck, "s2", ct);
            let tt = ck.st.ty(Ty::Eqv(ct, s, s2));
            let ks = gn.v(ck, "ks", tt);
            let t = gn.v(ck, "t", ct);
            let t2 = gn.v(ck, "t2", ct);
            let tt = ck.st.ty(Ty::Eqv(ct, t, t2));
            let kt = gn.v(ck, "kt", tt);
            let mty = ck.st.arr(ct, s, t);
            let m = gn.v(ck, "m", mty);
            let l = ck.mvh_pub(ks, kt, m)?;
            let rf = ck.refl_any(f)?;
            let rg = ck.refl_any(g)?;
            let a = ck.abc_mvr(s, rf, rg)?;
            let b = ck.abc_mvr(t, rf, rg)?;
            let ks2 = ck.mf_etr(a, ks)?;
            let kt2 = ck.mf_etr(b, kt)?;
            let r = ck.mv2_at(rf, rg, ks2, kt2, m)?;
            ck.eqv_of(l, r)
        })?;
        self.coh_at(h, la)
    }

    /// MVR : mv(s, refl, refl) ≡ s
    pub(crate) fn abc_mvr(&mut self, s: TmId, rf: TmId, rg: TmId) -> R<TmId> {
        let (mt, f, g) = self.cell_of(s)?;
        let (ins, out) = self.io(mt)?;
        let n = ins.len();
        let h = self.mf_head(&format!("abc_mvr{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let f = gn.v(ck, "f", mt);
            let g = gn.v(ck, "g", mt);
            let ct = ck.st.arr(mt, f, g);
            let s = gn.v(ck, "s", ct);
            let rf = ck.refl_any(f)?;
            let rg = ck.refl_any(g)?;
            let l = ck.mv(s, rf, rg)?;
            ck.eqv_of(l, s)
        })?;
        let _ = (rf, rg);
        let mut a = ins;
        a.extend([out, f, g, s]);
        self.coh_at(h, a)
    }

    /// collapse a nest of mv2 (and mvh) moves on the right of K into one mv2
    pub(crate) fn abc_collapse(&mut self, k: TmId) -> R<TmId> {
        let mut cur = k;
        loop {
            let (_, _, r) = self.eq_ends(cur)?;
            let Tm::Coh(_, oa) = self.st.tmd(r).clone() else { return Ok(cur) };
            if oa.len() < 14 { return Ok(cur) }
            let inner = oa[oa.len() - 1];
            let no = oa.len() - 14;
            let mvh_inner = self.abc_mvh2(inner).ok();
            if let Some(e) = mvh_inner {
                let (_, il, _) = self.eq_ends(e)?;
                if il == inner {
                    let c = self.abc_mv2c(oa[no + 3], oa[no + 6], oa[no + 9], oa[no + 12], e)?;
                    cur = self.mf_etr(cur, c)?;
                    continue;
                }
            }
            match self.abc_mv2mv2(r) {
                Ok(e) => cur = self.mf_etr(cur, e)?,
                Err(_) => return Ok(cur),
            }
        }
    }
}

impl Checker {
    /// the factors of a right- or left-nested etr chain
    pub(crate) fn abc_etr_factors(&mut self, k: TmId, out: &mut Vec<TmId>) {
        let is_etr = self.ppr(k).starts_with("etr");
        if !is_etr { out.push(k); return; }
        if let Ok((a, b)) = self.etr_parts(k) {
            self.abc_etr_factors(a, out);
            self.abc_etr_factors(b, out);
        } else {
            out.push(k);
        }
    }
}

impl Checker {
    /// IKA : κ₀(P)⁻¹ ; refl ; ept(κ₀(M), q)⁻¹ ; reo⁻¹ ; ept(ky⁻¹, p) ; REST ≡ k⁻¹ ; REST
    /// from AK : k ≡ ept(ky, p) ; xc ; w₀ ; κ₀(P) (the Ak half of kf's identification)
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn abc_ika(&mut self, ws: &[TmId], jj: TmId, kk: TmId, c: TmId, m: TmId, p: TmId, q: TmId, k0m: TmId, kp: TmId, ky: TmId, k: TmId, ak: TmId, rest: TmId) -> R<TmId> {
        let n = ws.len();
        let h = self.mf_head(&format!("abc_ika{}", n), &mut |ck, gn| {
            let v = ck.abc_ika_ctx(gn, n)?;
            let (ws, jj, kk, c, m, p, q, k0m, kp, ky, k, rest) = (v.ws.clone(), v.jj, v.kk, v.c, v.m, v.p, v.q, v.k0m, v.kp, v.ky, v.k, v.rest);
            let (l, r) = ck.abc_ika_sides(&ws, jj, kk, c, m, p, q, k0m, kp, ky, k, rest)?;
            ck.eqv_of(l, r)
        })?;
        let (_, mp, pp) = self.eq_ends(k0m)?;
        let _ = mp;
        let (_, _, cy) = self.eq_ends(kp)?;
        let (_, py, _) = self.eq_ends(ky)?;
        let (_, _, ff) = self.eq_ends(rest)?;
        let mut a = ws.to_vec();
        a.extend([jj, kk, c, m, p, q, pp, k0m, cy, kp, py, ky, k, ak, ff, rest]);
        self.coh_at(h, a)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn abc_ika_sides(&mut self, ws: &[TmId], jj: TmId, kk: TmId, c: TmId, m: TmId, p: TmId, q: TmId, k0m: TmId, kp: TmId, ky: TmId, k: TmId, rest: TmId) -> R<(TmId, TmId)> {
        let kys = self.esym1(ky)?;
        let kf4 = self.ept_at(kys, p)?;
        let reo = self.reo_pub(ws, [jj, kk, c], p, q, m)?;
        let kf5 = self.esym1(reo)?;
        let e6 = self.ept_at(k0m, q)?;
        let kf6 = self.esym1(e6)?;
        let (_, ppq, _) = self.eq_ends(kp)?;
        let rf = self.refl_any(ppq)?;
        let kfr = self.esym1(kp)?;
        let x = self.etr_any(kf4, rest)?;
        let x = self.etr_any(kf5, x)?;
        let x = self.etr_any(kf6, x)?;
        let x = self.etr_any(rf, x)?;
        let l = self.etr_any(kfr, x)?;
        let ks = self.esym1(k)?;
        let r = self.etr_any(ks, rest)?;
        Ok((l, r))
    }
}

impl Checker {
    /// debug: the etr tree of an ≡, leaves by head name
    /// debug: an ≡'s tree, looking through evcl/evcr (k-arg) and esym/etr, to depth d
    pub(crate) fn abc_dtree(&mut self, k: TmId, d: usize) -> String {
        let s = self.ppr(k);
        let head: String = s.chars().take_while(|c| *c != '[' && *c != '(').collect();
        if d == 0 { return head; }
        if head.starts_with("etr") { if let Ok((a, b)) = self.etr_parts(k) { return format!("({} ; {})", self.abc_dtree(a, d), self.abc_dtree(b, d)); } }
        if head.starts_with("esym") { if let Ok(a) = self.esym_arg_pub(k) { return format!("{}⁻¹", self.abc_dtree(a, d)); } }
        let Tm::Coh(_, fa) = self.st.tmd(k).clone() else { return head };
        if head == "evcr" { let w = fa[fa.len() - 5]; let ws: String = self.ppr(w).chars().take(40).collect(); return format!("[{} ◃ {}]", ws, self.abc_dtree(fa[fa.len() - 1], d - 1)); }
        if head == "evcl" { let w = fa[fa.len() - 1]; let ws: String = self.ppr(w).chars().take(40).collect(); return format!("[{} ▹ {}]", self.abc_dtree(fa[fa.len() - 3], d - 1), ws); }
        // other heads: show ≡-typed args
        let mut parts = vec![];
        for x in fa.iter() { if matches!(self.infer(*x).map(|t| self.st.tyd(t).clone()), Ok(Ty::Eqv(..))) { parts.push(self.abc_dtree(*x, d - 1)); } }
        if parts.is_empty() { head } else { format!("{}{{{}}}", head, parts.join(", ")) }
    }

    pub(crate) fn abc_tree(&mut self, k: TmId, depth: usize) -> String {
        let s = self.ppr(k);
        let head: String = s.chars().take_while(|c| *c != '[' && *c != '(').collect();
        if head.starts_with("etr") {
            if let Ok((a, b)) = self.etr_parts(k) {
                return format!("({} ; {})", self.abc_tree(a, depth + 1), self.abc_tree(b, depth + 1));
            }
        }
        if head.starts_with("esym") {
            if let Ok(a) = self.esym_arg_pub(k) {
                return format!("{}⁻¹", self.abc_tree(a, depth + 1));
            }
        }
        head
    }
}

impl Checker {
    /// kf's left end after IKA, from the parts: kap⁻¹ ; (ept(KA, z) ; (za(υ;l, p) ; ((za(υ, l) ; U⁻¹) ▹ p)))
    /// with KA = (β⁻¹ ; (wl(υ, refl â) ; wl(υ, E))) ; masc⁻¹ and E = v₃⁻¹ ; (v₂⁻¹ ; v₁)
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn abc_kfb_lhs(&mut self, um: TmId, l: TmId, p: TmId, ws: &[TmId], z: TmId, v: [TmId; 3], ah: TmId, beta: TmId, kap: TmId, uu: TmId) -> R<TmId> {
        let v3s = self.esym1(v[2])?;
        let v2s = self.esym1(v[1])?;
        let x = self.etr_any(v2s, v[0])?;
        let ee = self.etr_any(v3s, x)?;
        let bs = self.esym1(beta)?;
        let ra = self.refl_any(ah)?;
        let w1 = self.mf_wl(um, ra)?;
        let w2 = self.mf_wl(um, ee)?;
        let w = self.etr_any(w1, w2)?;
        let x = self.etr_any(bs, w)?;
        let ms = self.abc_masc(um, l, p)?;
        let mss = self.esym1(ms)?;
        let ka = self.etr_any(x, mss)?;
        let kf3 = self.ept_at(ka, z)?;
        let sig = self.mcomp_canon(vec![l, um])?;
        let kf2 = self.adf_za(sig, p, ws, z)?;
        let za = self.adf_za(um, l, ws, z)?;
        let us = self.esym1(uu)?;
        let k0 = self.etr_any(za, us)?;
        let kf1 = self.mf_wr(k0, p)?;
        let x = self.etr_any(kf2, kf1)?;
        let x = self.etr_any(kf3, x)?;
        let ks = self.esym1(kap)?;
        self.etr_any(ks, x)
    }
}

impl Checker {
    /// KFB : kf (after IKA) ≡ e_y(c)⁻¹, from LK : e_y(c) ≡ (U ▹ π) ; e_y(k), as acl_yb
    /// with e_L = v₁⁻¹ ; (v₂ ; v₃) split so that E = v₃⁻¹ ; (v₂⁻¹ ; v₁) is its formal inverse
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn abc_kfb(&mut self, um: TmId, l: TmId, p: TmId, ws: &[TmId], z: TmId, v: [TmId; 3], beta: TmId, kap: TmId, uu: TmId, ej: TmId, lk: TmId) -> R<TmId> {
        let n = ws.len();
        let h = self.mf_head(&format!("abc_kfb{}", n), &mut |ck, gn| {
            let st = ck.st.star;
            let ws = ck.objs_n(gn, n, "W");
            let kk = gn.v(ck, "K", st);
            let t = gn.v(ck, "T", st);
            let ut = ck.st.multi([ws.clone(), vec![kk]].concat(), t);
            let um = gn.v(ck, "um", ut);
            let ll = gn.v(ck, "L", st);
            let lt = ck.st.arr(st, t, ll);
            let l = gn.v(ck, "l", lt);
            let a = gn.v(ck, "A", st);
            let pt = ck.st.arr(st, ll, a);
            let p = gn.v(ck, "p", pt);
            let pk = ck.st.multi(vec![], kk);
            let z = gn.v(ck, "z", pk);
            let at = ck.st.arr(st, t, a);
            let lp = ck.comp(l, p)?;
            let n1 = gn.v(ck, "N1", at);
            let tt = ck.st.ty(Ty::Eqv(at, n1, lp));
            let v1 = gn.v(ck, "v1", tt);
            let n2 = gn.v(ck, "N2", at);
            let tt = ck.st.ty(Ty::Eqv(at, n1, n2));
            let v2 = gn.v(ck, "v2", tt);
            let ah = gn.v(ck, "ah", at);
            let tt = ck.st.ty(Ty::Eqv(at, n2, ah));
            let v3 = gn.v(ck, "v3", tt);
            let v1s = ck.esym1(v1)?;
            let x = ck.etr_any(v2, v3)?;
            let el = ck.etr_any(v1s, x)?;
            let mta = ck.st.multi([ws.clone(), vec![kk]].concat(), a);
            let pp = gn.v(ck, "pp", mta);
            let ua = ck.comp(um, ah)?;
            let tt = ck.st.ty(Ty::Eqv(mta, ua, pp));
            let beta = gn.v(ck, "beta", tt);
            let mt = ck.st.multi(ws.clone(), a);
            let c = gn.v(ck, "c", mt);
            let ppz = ck.plug(pp, &ws, &[z])?;
            let tt = ck.st.ty(Ty::Eqv(mt, ppz, c));
            let kap = gn.v(ck, "kap", tt);
            let mtl = ck.st.multi(ws.clone(), ll);
            let s = gn.v(ck, "S", mtl);
            let u = ck.plug(um, &ws, &[z])?;
            let ul = ck.comp(u, l)?;
            let tt = ck.st.ty(Ty::Eqv(mtl, s, ul));
            let uu = gn.v(ck, "U", tt);
            let sp = ck.comp(s, p)?;
            let tt = ck.st.ty(Ty::Eqv(mt, sp, c));
            let ej = gn.v(ck, "ej", tt);
            let s1 = ck.mf_as(u, l, p)?;
            let s2 = ck.mf_wl(u, el)?;
            let g = ck.adf_g(um, ah, beta, &ws, z, kap)?;
            let ek = ck.mf_chain(vec![s1, s2, g])?;
            let up = ck.cone_apl_pub(uu, p)?;
            let r = ck.etr_any(up, ek)?;
            let tt = ck.eqv_of(ej, r)?;
            gn.v(ck, "LK", tt);
            let lhs = ck.abc_kfb_lhs(um, l, p, &ws, z, [v1, v2, v3], ah, beta, kap, uu)?;
            let rhs = ck.esym1(ej)?;
            ck.eqv_of(lhs, rhs)
        })?;
        let ut = self.infer(um)?;
        let (ins, t) = self.io(ut)?;
        let (_, ll) = self.ends3(l)?;
        let (_, a) = self.ends3(p)?;
        let (_, n1, _) = self.eq_ends(v[0])?;
        let (_, _, n2) = self.eq_ends(v[1])?;
        let (_, _, ah) = self.eq_ends(v[2])?;
        let (_, _, pp) = self.eq_ends(beta)?;
        let (_, _, c) = self.eq_ends(kap)?;
        let (_, s, _) = self.eq_ends(uu)?;
        let mut args = ws.to_vec();
        args.extend([ins[n], t, um, ll, l, a, p, z, n1, v[0], n2, v[1], ah, v[2], pp, beta, c, kap, s, uu, ej, lk]);
        self.coh_at(h, args)
    }
}

impl Checker {
    /// KFB₀ : kf₀ (after IKA) ≡ e_y(k₀)⁻¹, KFB at k₀ (no uniq transport)
    /// with e_L = v₁⁻¹ ; (v₂ ; v₃) split so that E = v₃⁻¹ ; (v₂⁻¹ ; v₁) is its formal inverse
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn abc_kfb0(&mut self, um: TmId, l: TmId, p: TmId, ws: &[TmId], z: TmId, v: [TmId; 3], beta: TmId, kap: TmId) -> R<TmId> {
        let n = ws.len();
        let h = self.mf_head(&format!("abc_kfb0{}", n), &mut |ck, gn| {
            let st = ck.st.star;
            let ws = ck.objs_n(gn, n, "W");
            let kk = gn.v(ck, "K", st);
            let t = gn.v(ck, "T", st);
            let ut = ck.st.multi([ws.clone(), vec![kk]].concat(), t);
            let um = gn.v(ck, "um", ut);
            let ll = gn.v(ck, "L", st);
            let lt = ck.st.arr(st, t, ll);
            let l = gn.v(ck, "l", lt);
            let a = gn.v(ck, "A", st);
            let pt = ck.st.arr(st, ll, a);
            let p = gn.v(ck, "p", pt);
            let pk = ck.st.multi(vec![], kk);
            let z = gn.v(ck, "z", pk);
            let at = ck.st.arr(st, t, a);
            let lp = ck.comp(l, p)?;
            let n1 = gn.v(ck, "N1", at);
            let tt = ck.st.ty(Ty::Eqv(at, n1, lp));
            let v1 = gn.v(ck, "v1", tt);
            let n2 = gn.v(ck, "N2", at);
            let tt = ck.st.ty(Ty::Eqv(at, n1, n2));
            let v2 = gn.v(ck, "v2", tt);
            let ah = gn.v(ck, "ah", at);
            let tt = ck.st.ty(Ty::Eqv(at, n2, ah));
            let v3 = gn.v(ck, "v3", tt);
            let v1s = ck.esym1(v1)?;
            let x = ck.etr_any(v2, v3)?;
            let el = ck.etr_any(v1s, x)?;
            let mta = ck.st.multi([ws.clone(), vec![kk]].concat(), a);
            let pp = gn.v(ck, "pp", mta);
            let ua = ck.comp(um, ah)?;
            let tt = ck.st.ty(Ty::Eqv(mta, ua, pp));
            let beta = gn.v(ck, "beta", tt);
            let mt = ck.st.multi(ws.clone(), a);
            let c = gn.v(ck, "c", mt);
            let ppz = ck.plug(pp, &ws, &[z])?;
            let tt = ck.st.ty(Ty::Eqv(mt, ppz, c));
            let kap = gn.v(ck, "kap", tt);
            let u = ck.plug(um, &ws, &[z])?;
            let s1 = ck.mf_as(u, l, p)?;
            let s2 = ck.mf_wl(u, el)?;
            let g = ck.adf_g(um, ah, beta, &ws, z, kap)?;
            let ek = ck.mf_chain(vec![s1, s2, g])?;
            let lhs = ck.abc_kfb0_lhs(um, l, p, &ws, z, [v1, v2, v3], ah, beta, kap)?;
            let rhs = ck.esym1(ek)?;
            ck.eqv_of(lhs, rhs)
        })?;
        let ut = self.infer(um)?;
        let (ins, t) = self.io(ut)?;
        let (_, ll) = self.ends3(l)?;
        let (_, a) = self.ends3(p)?;
        let (_, n1, _) = self.eq_ends(v[0])?;
        let (_, _, n2) = self.eq_ends(v[1])?;
        let (_, _, ah) = self.eq_ends(v[2])?;
        let (_, _, pp) = self.eq_ends(beta)?;
        let (_, _, c) = self.eq_ends(kap)?;
        let mut args = ws.to_vec();
        args.extend([ins[n], t, um, ll, l, a, p, z, n1, v[0], n2, v[1], ah, v[2], pp, beta, c, kap]);
        self.coh_at(h, args)
    }
}

impl Checker {
    /// KFB₀'s left end: kap⁻¹ ; (ept(KA, z) ; (za(υ ; l, p) ; (za(υ, l) ▹ p)))
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn abc_kfb0_lhs(&mut self, um: TmId, l: TmId, p: TmId, ws: &[TmId], z: TmId, v: [TmId; 3], ah: TmId, beta: TmId, kap: TmId) -> R<TmId> {
        let v3s = self.esym1(v[2])?;
        let v2s = self.esym1(v[1])?;
        let x = self.etr_any(v2s, v[0])?;
        let ee = self.etr_any(v3s, x)?;
        let bs = self.esym1(beta)?;
        let ra = self.refl_any(ah)?;
        let w1 = self.mf_wl(um, ra)?;
        let w2 = self.mf_wl(um, ee)?;
        let w = self.etr_any(w1, w2)?;
        let x = self.etr_any(bs, w)?;
        let ms = self.abc_masc(um, l, p)?;
        let mss = self.esym1(ms)?;
        let ka = self.etr_any(x, mss)?;
        let kf3 = self.ept_at(ka, z)?;
        let sig = self.mcomp_canon(vec![l, um])?;
        let kf2 = self.adf_za(sig, p, ws, z)?;
        let za = self.adf_za(um, l, ws, z)?;
        let kf1 = self.mf_wr(za, p)?;
        let x = self.etr_any(kf2, kf1)?;
        let x = self.etr_any(kf3, x)?;
        let ks = self.esym1(kap)?;
        self.etr_any(ks, x)
    }
}

impl Checker {
    /// MVL : t ≡ e⁻¹ ; k from A : k ≡ e ; t (≡'s between multimaps W⃗ ▸ C)
    pub(crate) fn abc_mvl(&mut self, a: TmId) -> R<TmId> {
        let (_, k, et) = self.eq_ends(a)?;
        let (e, t) = self.etr_parts(et)?;
        let (mt, x, y) = self.eq_ends(e)?;
        let (_, _, z) = self.eq_ends(t)?;
        let (ws, c) = self.io(mt)?;
        let n = ws.len();
        let h = self.mf_head(&format!("abc_mvl{}", n), &mut |ck, gn| {
            let st = ck.st.star;
            let ws = ck.objs_n(gn, n, "W");
            let c = gn.v(ck, "C", st);
            let mt = ck.st.multi(ws.clone(), c);
            let x = gn.v(ck, "X", mt);
            let y = gn.v(ck, "Y", mt);
            let t = ck.st.ty(Ty::Eqv(mt, x, y));
            let e = gn.v(ck, "e", t);
            let z = gn.v(ck, "Z", mt);
            let t = ck.st.ty(Ty::Eqv(mt, y, z));
            let tt = gn.v(ck, "t", t);
            let t = ck.st.ty(Ty::Eqv(mt, x, z));
            let k = gn.v(ck, "k", t);
            let r = ck.etr_any(e, tt)?;
            let t = ck.eqv_of(k, r)?;
            gn.v(ck, "A", t);
            let es = ck.esym1(e)?;
            let r = ck.etr_any(es, k)?;
            ck.eqv_of(tt, r)
        })?;
        let mut args = ws;
        args.extend([c, x, y, e, z, t, k, a]);
        self.coh_at(h, args)
    }

    /// IKG : κ(Q)⁻¹ ; refl ; ept(κ(M), q)⁻¹ ; reo⁻¹ ; ept(ky⁻¹ ; uθ, p) ; REST ≡ t⁻¹ ; REST
    /// from AK : k ≡ ept(ky, p) ; xc ; w ; κ(Q) and AKθ′ : t ≡ ept(uθ, p)⁻¹ ; k
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn abc_ikg(&mut self, ws: &[TmId], jj: TmId, kk: TmId, c: TmId, m: TmId, p: TmId, q: TmId, k0m: TmId, kp: TmId, ky: TmId, k: TmId, ak: TmId, uth: TmId, t1: TmId, akt: TmId, rest: TmId) -> R<TmId> {
        let n = ws.len();
        let h = self.mf_head(&format!("abc_ikg{}", n), &mut |ck, gn| {
            let v = ck.abc_ikg_ctx(gn, n)?;
            let (ws, jj, kk, c, m, p, q, k0m, kp, ky, uth, t1, rest) = (v.ws.clone(), v.jj, v.kk, v.c, v.m, v.p, v.q, v.k0m, v.kp, v.ky, v.uth, v.t1, v.rest);
            let (l, r) = ck.abc_ikg_sides(&ws, jj, kk, c, m, p, q, k0m, kp, ky, uth, t1, rest)?;
            ck.eqv_of(l, r)
        })?;
        let (_, _, pp) = self.eq_ends(k0m)?;
        let (_, _, cy) = self.eq_ends(kp)?;
        let (_, py, _) = self.eq_ends(ky)?;
        let (_, _, tp) = self.eq_ends(uth)?;
        let (_, _, ff) = self.eq_ends(rest)?;
        let mut a = ws.to_vec();
        a.extend([jj, kk, c, m, p, q, pp, k0m, cy, kp, py, ky, k, ak, tp, uth, t1, akt, ff, rest]);
        self.coh_at(h, a)
    }

    /// IKY : A ≡ t₁⁻¹, IKG's statement without REST (the core of the move
    /// identity: A := kP⁻¹ ; refl ; (k0M at q)⁻¹ ; reo⁻¹ ; (ky⁻¹ ; uth at p)),
    /// one head over IKG's generic context
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn abc_iky(&mut self, ws: &[TmId], jj: TmId, kk: TmId, c: TmId, m: TmId, p: TmId, q: TmId, k0m: TmId, kp: TmId, ky: TmId, k: TmId, ak: TmId, uth: TmId, t1: TmId, akt: TmId) -> R<TmId> {
        let n = ws.len();
        let h = self.mf_head(&format!("abc_iky{}", n), &mut |ck, gn| {
            let v = ck.abc_ikg_ctx_core(gn, n)?;
            let (l, r) = ck.abc_iky_sides(&v.ws, v.jj, v.kk, v.c, v.m, v.p, v.q, v.k0m, v.kp, v.ky, v.uth, v.t1)?;
            ck.eqv_of(l, r)
        })?;
        let (_, _, pp) = self.eq_ends(k0m)?;
        let (_, _, cy) = self.eq_ends(kp)?;
        let (_, py, _) = self.eq_ends(ky)?;
        let (_, _, tp) = self.eq_ends(uth)?;
        let mut a = ws.to_vec();
        a.extend([jj, kk, c, m, p, q, pp, k0m, cy, kp, py, ky, k, ak, tp, uth, t1, akt]);
        self.coh_at(h, a)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn abc_iky_sides(&mut self, ws: &[TmId], jj: TmId, kk: TmId, c: TmId, m: TmId, p: TmId, q: TmId, k0m: TmId, kp: TmId, ky: TmId, uth: TmId, t1: TmId) -> R<(TmId, TmId)> {
        let kys = self.esym1(ky)?;
        let x4 = self.etr_any(kys, uth)?;
        let kf4 = self.ept_at(x4, p)?;
        let reo = self.reo_pub(ws, [jj, kk, c], p, q, m)?;
        let kf5 = self.esym1(reo)?;
        let e6 = self.ept_at(k0m, q)?;
        let kf6 = self.esym1(e6)?;
        let (_, ppq, _) = self.eq_ends(kp)?;
        let rf = self.refl_any(ppq)?;
        let kfr = self.esym1(kp)?;
        let x = self.etr_any(kf5, kf4)?;
        let x = self.etr_any(kf6, x)?;
        let x = self.etr_any(rf, x)?;
        let l = self.etr_any(kfr, x)?;
        let r = self.esym1(t1)?;
        Ok((l, r))
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn abc_ikg_sides(&mut self, ws: &[TmId], jj: TmId, kk: TmId, c: TmId, m: TmId, p: TmId, q: TmId, k0m: TmId, kp: TmId, ky: TmId, uth: TmId, t1: TmId, rest: TmId) -> R<(TmId, TmId)> {
        let kys = self.esym1(ky)?;
        let x4 = self.etr_any(kys, uth)?;
        let kf4 = self.ept_at(x4, p)?;
        let reo = self.reo_pub(ws, [jj, kk, c], p, q, m)?;
        let kf5 = self.esym1(reo)?;
        let e6 = self.ept_at(k0m, q)?;
        let kf6 = self.esym1(e6)?;
        let (_, ppq, _) = self.eq_ends(kp)?;
        let rf = self.refl_any(ppq)?;
        let kfr = self.esym1(kp)?;
        let x = self.etr_any(kf4, rest)?;
        let x = self.etr_any(kf5, x)?;
        let x = self.etr_any(kf6, x)?;
        let x = self.etr_any(rf, x)?;
        let l = self.etr_any(kfr, x)?;
        let ts = self.esym1(t1)?;
        let r = self.etr_any(ts, rest)?;
        Ok((l, r))
    }
}

impl Checker {
    /// GE : v₂⁻¹ ; v₁ ≡ v₃ ; (v₁⁻¹ ; (v₂ ; v₃))⁻¹ (≡'s between arrows)
    pub(crate) fn abc_ge(&mut self, v1: TmId, v2: TmId, v3: TmId) -> R<TmId> {
        let h = self.mf_head("abc_ge", &mut |ck, gn| {
            let s = ck.st.star;
            let x = gn.v(ck, "x", s);
            let y = gn.v(ck, "y", s);
            let at = ck.st.arr(s, x, y);
            let pp = gn.v(ck, "P", at);
            let n1 = gn.v(ck, "N1", at);
            let t = ck.st.ty(Ty::Eqv(at, n1, pp));
            let v1 = gn.v(ck, "v1", t);
            let n2 = gn.v(ck, "N2", at);
            let t = ck.st.ty(Ty::Eqv(at, n1, n2));
            let v2 = gn.v(ck, "v2", t);
            let a = gn.v(ck, "a", at);
            let t = ck.st.ty(Ty::Eqv(at, n2, a));
            let v3 = gn.v(ck, "v3", t);
            let v2s = ck.esym1(v2)?;
            let l = ck.etr_any(v2s, v1)?;
            let v1s = ck.esym1(v1)?;
            let x = ck.etr_any(v2, v3)?;
            let el = ck.etr_any(v1s, x)?;
            let els = ck.esym1(el)?;
            let r = ck.etr_any(v3, els)?;
            ck.eqv_of(l, r)
        })?;
        let (at, n1, pp) = self.eq_ends(v1)?;
        let (_, x, y) = self.arr_parts(at, "GE")?;
        let (_, _, n2) = self.eq_ends(v2)?;
        let (_, _, a) = self.eq_ends(v3)?;
        self.coh_at(h, vec![x, y, pp, n1, v1, n2, v2, a, v3])
    }

    /// CG : p₁ ; ((p₂ ; (Z ▹ θ)) ; q) ≡ p₁ ; ((p₂ ; (Z′ ▹ θ)) ; q) from G : Z ≡ Z′
    pub(crate) fn abc_cg(&mut self, p1: TmId, p2: TmId, th: TmId, q: TmId, g: TmId) -> R<TmId> {
        let h = self.mf_head("abc_cg", &mut |ck, gn| {
            let s = ck.st.star;
            let t = gn.v(ck, "T", s);
            let a = gn.v(ck, "A", s);
            let ft = ck.st.arr(s, t, a);
            let f = gn.v(ck, "f", ft);
            let b = gn.v(ck, "B", s);
            let tht = ck.st.arr(s, a, b);
            let th = gn.v(ck, "th", tht);
            let g = gn.v(ck, "g", ft);
            let zt = ck.st.ty(Ty::Eqv(ft, f, g));
            let z = gn.v(ck, "Z", zt);
            let z2 = gn.v(ck, "Z2", zt);
            let gt = ck.eqv_of(z, z2)?;
            gn.v(ck, "G", gt);
            let bt = ck.st.arr(s, t, b);
            let fth = ck.comp(f, th)?;
            let gth = ck.comp(g, th)?;
            let x1 = gn.v(ck, "x1", bt);
            let t2 = ck.st.ty(Ty::Eqv(bt, x1, fth));
            let p2 = gn.v(ck, "p2", t2);
            let x0 = gn.v(ck, "x0", bt);
            let t1 = ck.st.ty(Ty::Eqv(bt, x0, x1));
            let p1 = gn.v(ck, "p1", t1);
            let x3 = gn.v(ck, "x3", bt);
            let t3 = ck.st.ty(Ty::Eqv(bt, gth, x3));
            let q = gn.v(ck, "q", t3);
            let side = |ck: &mut Checker, zz: TmId| -> R<TmId> {
                let w = ck.mf_wr(zz, th)?;
                let x = ck.etr_any(p2, w)?;
                let x = ck.etr_any(x, q)?;
                ck.etr_any(p1, x)
            };
            let l = side(ck, z)?;
            let r = side(ck, z2)?;
            ck.eqv_of(l, r)
        })?;
        let (ft, f, gg) = self.eq_ends(g).and_then(|(_, z, _)| self.eq_ends(z))?;
        let (_, t, a) = self.arr_parts(ft, "CG")?;
        let (_, b) = self.ends3(th)?;
        let (_, z, z2) = self.eq_ends(g)?;
        let (_, x1, _) = self.eq_ends(p2)?;
        let (_, x0, _) = self.eq_ends(p1)?;
        let (_, _, x3) = self.eq_ends(q)?;
        self.coh_at(h, vec![t, a, f, b, th, gg, z, z2, g, x1, p2, x0, p1, x3, q])
    }
}

impl Checker {
    /// E″ := λ(â ; θ)⁻¹ ; ((as(1, â, θ)⁻¹ ; ((λ(â) ; e_L⁻¹) ▹ θ)) ; as(l, p, θ))
    pub(crate) fn abc_e2(&mut self, ah: TmId, th: TmId, el: TmId, l: TmId, p: TmId) -> R<TmId> {
        let ath = self.comp(ah, th)?;
        let lt = self.cone_lueq(ath)?;
        let lts = self.esym1(lt)?;
        let (t, _) = self.ends3(ah)?;
        let it = self.id(t)?;
        let a1 = self.mf_as(it, ah, th)?;
        let a1s = self.esym1(a1)?;
        let la = self.cone_lueq(ah)?;
        let els = self.esym1(el)?;
        let z = self.etr_any(la, els)?;
        let w = self.mf_wr(z, th)?;
        let a2 = self.mf_as(l, p, th)?;
        let x = self.etr_any(a1s, w)?;
        let x = self.etr_any(x, a2)?;
        self.etr_any(lts, x)
    }

    /// kg's left end after IKG, from the parts:
    /// thz(κ)⁻¹ ; (ept(KA′, z) ; (za(υ;l, p;θ) ; ((za(υ, l) ; U⁻¹) ▹ (p;θ))))
    /// with KA′ = (β′⁻¹ ; (wl(υ, unit) ; wl(υ, E))) ; masc(υ, l, p;θ)⁻¹
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn abc_kgb_lhs(&mut self, um: TmId, l: TmId, p: TmId, th: TmId, ws: &[TmId], z: TmId, ppx: TmId, kap: TmId, unit: TmId, betap: TmId, ev: TmId, uu: TmId) -> R<TmId> {
        let pth = self.comp(p, th)?;
        let bs = self.esym1(betap)?;
        let w1 = self.mf_wl(um, unit)?;
        let w2 = self.mf_wl(um, ev)?;
        let w = self.etr_any(w1, w2)?;
        let x = self.etr_any(bs, w)?;
        let ms = self.abc_masc(um, l, pth)?;
        let mss = self.esym1(ms)?;
        let ka = self.etr_any(x, mss)?;
        let kf3 = self.ept_at(ka, z)?;
        let sig = self.mcomp_canon(vec![l, um])?;
        let kf2 = self.adf_za(sig, pth, ws, z)?;
        let za = self.adf_za(um, l, ws, z)?;
        let us = self.esym1(uu)?;
        let k0 = self.etr_any(za, us)?;
        let kf1 = self.mf_wr(k0, pth)?;
        let x = self.etr_any(kf2, kf1)?;
        let x = self.etr_any(kf3, x)?;
        let t1 = self.acs_thz(th, ppx, z, kap)?;
        let ts = self.esym1(t1)?;
        self.etr_any(ts, x)
    }
}

impl Checker {
    /// MVL2 : b ≡ e ; h from A : e⁻¹ ; b ≡ h (≡'s between multimaps W⃗ ▸ C)
    pub(crate) fn abc_mvl2(&mut self, a: TmId) -> R<TmId> {
        let (_, eb, hh) = self.eq_ends(a)?;
        let (es, bb) = self.etr_parts(eb)?;
        let e = self.esym_arg_pub(es)?;
        let (mt, x, y) = self.eq_ends(e)?;
        let (_, _, z) = self.eq_ends(bb)?;
        let (ws, c) = self.io(mt)?;
        let n = ws.len();
        let h = self.mf_head(&format!("abc_mvl2_{}", n), &mut |ck, gn| {
            let st = ck.st.star;
            let ws = ck.objs_n(gn, n, "W");
            let c = gn.v(ck, "C", st);
            let mt = ck.st.multi(ws.clone(), c);
            let x = gn.v(ck, "X", mt);
            let y = gn.v(ck, "Y", mt);
            let t = ck.st.ty(Ty::Eqv(mt, x, y));
            let e = gn.v(ck, "e", t);
            let z = gn.v(ck, "Z", mt);
            let t = ck.st.ty(Ty::Eqv(mt, x, z));
            let bb = gn.v(ck, "b", t);
            let t = ck.st.ty(Ty::Eqv(mt, y, z));
            let hh = gn.v(ck, "h", t);
            let es = ck.esym1(e)?;
            let l = ck.etr_any(es, bb)?;
            let t = ck.eqv_of(l, hh)?;
            gn.v(ck, "A", t);
            let r = ck.etr_any(e, hh)?;
            ck.eqv_of(bb, r)
        })?;
        let mut args = ws;
        args.extend([c, x, y, e, z, bb, hh, a]);
        self.coh_at(h, args)
    }

    /// KGB : kg (after IKG) ≡ (e_x(c′) ▹ θ)⁻¹ ; as(S, π, θ), from LK at x, T's Tk′ at the
    /// unit and HE : E ≡ E″
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn abc_kgb(&mut self, um: TmId, l: TmId, p: TmId, th: TmId, ws: &[TmId], z: TmId, el: TmId, beta: TmId, kap: TmId, uu: TmId, ej: TmId, lk: TmId, unit: TmId, betap: TmId, tk: TmId, ev: TmId, he: TmId) -> R<TmId> {
        let n = ws.len();
        let h = self.mf_head(&format!("abc_kgb{}", n), &mut |ck, gn| {
            let st = ck.st.star;
            let ws = ck.objs_n(gn, n, "W");
            let kk = gn.v(ck, "K", st);
            let t = gn.v(ck, "T", st);
            let ut = ck.st.multi([ws.clone(), vec![kk]].concat(), t);
            let um = gn.v(ck, "um", ut);
            let ll = gn.v(ck, "L", st);
            let lt = ck.st.arr(st, t, ll);
            let l = gn.v(ck, "l", lt);
            let a = gn.v(ck, "A", st);
            let pt = ck.st.arr(st, ll, a);
            let p = gn.v(ck, "p", pt);
            let bb = gn.v(ck, "B", st);
            let tht = ck.st.arr(st, a, bb);
            let th = gn.v(ck, "th", tht);
            let pk = ck.st.multi(vec![], kk);
            let z = gn.v(ck, "z", pk);
            let at = ck.st.arr(st, t, a);
            let ah = gn.v(ck, "ah", at);
            let lp = ck.comp(l, p)?;
            let tt = ck.st.ty(Ty::Eqv(at, lp, ah));
            let el = gn.v(ck, "eL", tt);
            let mta = ck.st.multi([ws.clone(), vec![kk]].concat(), a);
            let pp = gn.v(ck, "pp", mta);
            let ua = ck.comp(um, ah)?;
            let tt = ck.st.ty(Ty::Eqv(mta, ua, pp));
            let beta = gn.v(ck, "beta", tt);
            let mt = ck.st.multi(ws.clone(), a);
            let c = gn.v(ck, "c", mt);
            let ppz = ck.plug(pp, &ws, &[z])?;
            let tt = ck.st.ty(Ty::Eqv(mt, ppz, c));
            let kap = gn.v(ck, "kap", tt);
            let mtl = ck.st.multi(ws.clone(), ll);
            let s = gn.v(ck, "S", mtl);
            let u = ck.plug(um, &ws, &[z])?;
            let ul = ck.comp(u, l)?;
            let tt = ck.st.ty(Ty::Eqv(mtl, s, ul));
            let uu = gn.v(ck, "U", tt);
            let sp = ck.comp(s, p)?;
            let tt = ck.st.ty(Ty::Eqv(mt, sp, c));
            let ej = gn.v(ck, "ej", tt);
            let s1 = ck.mf_as(u, l, p)?;
            let s2 = ck.mf_wl(u, el)?;
            let g = ck.adf_g(um, ah, beta, &ws, z, kap)?;
            let ek = ck.mf_chain(vec![s1, s2, g])?;
            let up = ck.cone_apl_pub(uu, p)?;
            let r = ck.etr_any(up, ek)?;
            let tt = ck.eqv_of(ej, r)?;
            gn.v(ck, "LK", tt);
            let bt = ck.st.arr(st, t, bb);
            let ap = gn.v(ck, "ap", bt);
            let ath = ck.comp(ah, th)?;
            let tt = ck.st.ty(Ty::Eqv(bt, ap, ath));
            let unit = gn.v(ck, "unit", tt);
            let mtb = ck.st.multi([ws.clone(), vec![kk]].concat(), bb);
            let uap = ck.comp(um, ap)?;
            let thp = ck.mcomp_canon(vec![th, pp])?;
            let tt = ck.st.ty(Ty::Eqv(mtb, uap, thp));
            let betap = gn.v(ck, "betap", tt);
            let wu = ck.mf_wl(um, unit)?;
            let tas = ck.acs_tas(um, ah, th, beta)?;
            let r = ck.etr_any(wu, tas)?;
            let tt = ck.eqv_of(betap, r)?;
            gn.v(ck, "Tk", tt);
            let pth = ck.comp(p, th)?;
            let lpt = ck.comp(l, pth)?;
            let tt = ck.st.ty(Ty::Eqv(bt, ath, lpt));
            let ev = gn.v(ck, "Ev", tt);
            let e2 = ck.abc_e2(ah, th, el, l, p)?;
            let tt = ck.eqv_of(ev, e2)?;
            gn.v(ck, "HE", tt);
            let lhs = ck.abc_kgb_lhs(um, l, p, th, &ws, z, pp, kap, unit, betap, ev, uu)?;
            let wj = ck.mf_wr(ej, th)?;
            let wjs = ck.esym1(wj)?;
            let asp = ck.mf_as(s, p, th)?;
            let rhs = ck.etr_any(wjs, asp)?;
            ck.eqv_of(lhs, rhs)
        })?;
        let ut = self.infer(um)?;
        let (ins, t) = self.io(ut)?;
        let (_, ll) = self.ends3(l)?;
        let (_, a) = self.ends3(p)?;
        let (_, bb) = self.ends3(th)?;
        let (_, _, ah) = self.eq_ends(el)?;
        let (_, _, pp) = self.eq_ends(beta)?;
        let (_, _, c) = self.eq_ends(kap)?;
        let (_, s, _) = self.eq_ends(uu)?;
        let (_, ap, _) = self.eq_ends(unit)?;
        let mut args = ws.to_vec();
        args.extend([ins[n], t, um, ll, l, a, p, bb, th, z, ah, el, pp, beta, c, kap, s, uu, ej, lk, ap, unit, betap, tk, ev, he]);
        self.coh_at(h, args)
    }

    pub(crate) fn abc_kgb_lt(&mut self, um: TmId, l: TmId, p: TmId, th: TmId, ws: &[TmId], z: TmId, el: TmId, beta: TmId, kap: TmId, uu: TmId, ej: TmId, lk: TmId, ut_: TmId, kk_: TmId, ak_: TmId, unit: TmId, betap: TmId, tk: TmId, ev: TmId, he: TmId) -> R<TmId> {
        let n = ws.len();
        let h = self.mf_head(&format!("abc_kgb_lt{}", n), &mut |ck, gn| {
            let st = ck.st.star;
            let ws = ck.objs_n(gn, n, "W");
            let kk = gn.v(ck, "K", st);
            let t = gn.v(ck, "T", st);
            let ut = ck.st.multi([ws.clone(), vec![kk]].concat(), t);
            let um = gn.v(ck, "um", ut);
            let ll = gn.v(ck, "L", st);
            let lt = ck.st.arr(st, t, ll);
            let l = gn.v(ck, "l", lt);
            let a = gn.v(ck, "A", st);
            let pt = ck.st.arr(st, ll, a);
            let p = gn.v(ck, "p", pt);
            let bb = gn.v(ck, "B", st);
            let tht = ck.st.arr(st, a, bb);
            let th = gn.v(ck, "th", tht);
            let pk = ck.st.multi(vec![], kk);
            let z = gn.v(ck, "z", pk);
            let at = ck.st.arr(st, t, a);
            let ah = gn.v(ck, "ah", at);
            let lp = ck.comp(l, p)?;
            let tt = ck.st.ty(Ty::Eqv(at, lp, ah));
            let el = gn.v(ck, "eL", tt);
            let mta = ck.st.multi([ws.clone(), vec![kk]].concat(), a);
            let pp = gn.v(ck, "pp", mta);
            let ua = ck.comp(um, ah)?;
            let tt = ck.st.ty(Ty::Eqv(mta, ua, pp));
            let beta = gn.v(ck, "beta", tt);
            let mt = ck.st.multi(ws.clone(), a);
            let c = gn.v(ck, "c", mt);
            let ppz = ck.plug(pp, &ws, &[z])?;
            let tt = ck.st.ty(Ty::Eqv(mt, ppz, c));
            let kap = gn.v(ck, "kap", tt);
            let mtb0 = ck.st.multi([ws.clone(), vec![kk]].concat(), bb);
            let thp0 = ck.mcomp_canon(vec![th, pp])?;
            let lv = gn.v(ck, "Lt", mtb0);
            let tt = ck.st.ty(Ty::Eqv(mtb0, lv, thp0));
            let uvar = gn.v(ck, "Ut", tt);
            let mtw = ck.st.multi(ws.clone(), bb);
            let lz = ck.plug(lv, &ws, &[z])?;
            let thc = ck.mcomp_canon(vec![th, c])?;
            let tt = ck.st.ty(Ty::Eqv(mtw, lz, thc));
            let kv = gn.v(ck, "k", tt);
            let wz = ck.acs_wz(uvar, &ws, z)?;
            let tz = ck.acs_thz(th, pp, z, kap)?;
            let r = ck.etr_any(wz, tz)?;
            let tt = ck.eqv_of(kv, r)?;
            gn.v(ck, "AK", tt);
            let mtl = ck.st.multi(ws.clone(), ll);
            let s = gn.v(ck, "S", mtl);
            let u = ck.plug(um, &ws, &[z])?;
            let ul = ck.comp(u, l)?;
            let tt = ck.st.ty(Ty::Eqv(mtl, s, ul));
            let uu = gn.v(ck, "U", tt);
            let sp = ck.comp(s, p)?;
            let tt = ck.st.ty(Ty::Eqv(mt, sp, c));
            let ej = gn.v(ck, "ej", tt);
            let s1 = ck.mf_as(u, l, p)?;
            let s2 = ck.mf_wl(u, el)?;
            let g = ck.adf_g(um, ah, beta, &ws, z, kap)?;
            let ek = ck.mf_chain(vec![s1, s2, g])?;
            let up = ck.cone_apl_pub(uu, p)?;
            let r = ck.etr_any(up, ek)?;
            let tt = ck.eqv_of(ej, r)?;
            gn.v(ck, "LK", tt);
            let bt = ck.st.arr(st, t, bb);
            let ap = gn.v(ck, "ap", bt);
            let ath = ck.comp(ah, th)?;
            let tt = ck.st.ty(Ty::Eqv(bt, ap, ath));
            let unit = gn.v(ck, "unit", tt);
            let mtb = ck.st.multi([ws.clone(), vec![kk]].concat(), bb);
            let uap = ck.comp(um, ap)?;
            let tt = ck.st.ty(Ty::Eqv(mtb, uap, lv));
            let betap = gn.v(ck, "betap", tt);
            let wu = ck.mf_wl(um, unit)?;
            let tas = ck.acs_tas(um, ah, th, beta)?;
            let us0 = ck.esym1(uvar)?;
            let tas = ck.etr_any(tas, us0)?;
            let r = ck.etr_any(wu, tas)?;
            let tt = ck.eqv_of(betap, r)?;
            gn.v(ck, "Tk", tt);
            let pth = ck.comp(p, th)?;
            let lpt = ck.comp(l, pth)?;
            let tt = ck.st.ty(Ty::Eqv(bt, ath, lpt));
            let ev = gn.v(ck, "Ev", tt);
            let e2 = ck.abc_e2(ah, th, el, l, p)?;
            let tt = ck.eqv_of(ev, e2)?;
            gn.v(ck, "HE", tt);
            let lhs = ck.abc_kgb_lhs_k(um, l, p, th, &ws, z, kv, unit, betap, ev, uu)?;
            let wj = ck.mf_wr(ej, th)?;
            let wjs = ck.esym1(wj)?;
            let asp = ck.mf_as(s, p, th)?;
            let rhs = ck.etr_any(wjs, asp)?;
            ck.eqv_of(lhs, rhs)
        })?;
        let ut = self.infer(um)?;
        let (ins, t) = self.io(ut)?;
        let (_, ll) = self.ends3(l)?;
        let (_, a) = self.ends3(p)?;
        let (_, bb) = self.ends3(th)?;
        let (_, _, ah) = self.eq_ends(el)?;
        let (_, _, pp) = self.eq_ends(beta)?;
        let (_, _, c) = self.eq_ends(kap)?;
        let (_, s, _) = self.eq_ends(uu)?;
        let (_, ap, _) = self.eq_ends(unit)?;
        let mut args = ws.to_vec();
        let (_, lv, _) = self.eq_ends(ut_)?;
        args.extend([ins[n], t, um, ll, l, a, p, bb, th, z, ah, el, pp, beta, c, kap, lv, ut_, kk_, ak_, s, uu, ej, lk, ap, unit, betap, tk, ev, he]);
        self.coh_at(h, args)
    }

    /// kg's left end at L_θ: k⁻¹ ; (ept(KA′, z) ; (za(υ;l, p;θ) ; ((za(υ, l) ; U⁻¹) ▹ (p;θ))))
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn abc_kgb_lhs_k(&mut self, um: TmId, l: TmId, p: TmId, th: TmId, ws: &[TmId], z: TmId, k: TmId, unit: TmId, betap: TmId, ev: TmId, uu: TmId) -> R<TmId> {
        let pth = self.comp(p, th)?;
        let bs = self.esym1(betap)?;
        let w1 = self.mf_wl(um, unit)?;
        let w2 = self.mf_wl(um, ev)?;
        let w = self.etr_any(w1, w2)?;
        let x = self.etr_any(bs, w)?;
        let ms = self.abc_masc(um, l, pth)?;
        let mss = self.esym1(ms)?;
        let ka = self.etr_any(x, mss)?;
        let kf3 = self.ept_at(ka, z)?;
        let sig = self.mcomp_canon(vec![l, um])?;
        let kf2 = self.adf_za(sig, pth, ws, z)?;
        let za = self.adf_za(um, l, ws, z)?;
        let us = self.esym1(uu)?;
        let k0 = self.etr_any(za, us)?;
        let kf1 = self.mf_wr(k0, pth)?;
        let x = self.etr_any(kf2, kf1)?;
        let x = self.etr_any(kf3, x)?;
        let ks = self.esym1(k)?;
        self.etr_any(ks, x)
    }
}

impl Checker {
    /// KGB₀ : KGB at k₀ = υ(z) ; l (no uniq transport): … ≡ (e_x(k₀) ▹ θ)⁻¹ ; as(k₀, π, θ)
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn abc_kgb0(&mut self, um: TmId, l: TmId, p: TmId, th: TmId, ws: &[TmId], z: TmId, el: TmId, beta: TmId, kap: TmId, unit: TmId, betap: TmId, tk: TmId, ev: TmId, he: TmId) -> R<TmId> {
        let n = ws.len();
        let h = self.mf_head(&format!("abc_kgb0{}", n), &mut |ck, gn| {
            let st = ck.st.star;
            let ws = ck.objs_n(gn, n, "W");
            let kk = gn.v(ck, "K", st);
            let t = gn.v(ck, "T", st);
            let ut = ck.st.multi([ws.clone(), vec![kk]].concat(), t);
            let um = gn.v(ck, "um", ut);
            let ll = gn.v(ck, "L", st);
            let lt = ck.st.arr(st, t, ll);
            let l = gn.v(ck, "l", lt);
            let a = gn.v(ck, "A", st);
            let pt = ck.st.arr(st, ll, a);
            let p = gn.v(ck, "p", pt);
            let bb = gn.v(ck, "B", st);
            let tht = ck.st.arr(st, a, bb);
            let th = gn.v(ck, "th", tht);
            let pk = ck.st.multi(vec![], kk);
            let z = gn.v(ck, "z", pk);
            let at = ck.st.arr(st, t, a);
            let ah = gn.v(ck, "ah", at);
            let lp = ck.comp(l, p)?;
            let tt = ck.st.ty(Ty::Eqv(at, lp, ah));
            let el = gn.v(ck, "eL", tt);
            let mta = ck.st.multi([ws.clone(), vec![kk]].concat(), a);
            let pp = gn.v(ck, "pp", mta);
            let ua = ck.comp(um, ah)?;
            let tt = ck.st.ty(Ty::Eqv(mta, ua, pp));
            let beta = gn.v(ck, "beta", tt);
            let mt = ck.st.multi(ws.clone(), a);
            let c = gn.v(ck, "c", mt);
            let ppz = ck.plug(pp, &ws, &[z])?;
            let tt = ck.st.ty(Ty::Eqv(mt, ppz, c));
            let kap = gn.v(ck, "kap", tt);
            let u = ck.plug(um, &ws, &[z])?;
            let s = ck.comp(u, l)?;
            let s1 = ck.mf_as(u, l, p)?;
            let s2 = ck.mf_wl(u, el)?;
            let g = ck.adf_g(um, ah, beta, &ws, z, kap)?;
            let ej = ck.mf_chain(vec![s1, s2, g])?;
            let bt = ck.st.arr(st, t, bb);
            let ap = gn.v(ck, "ap", bt);
            let ath = ck.comp(ah, th)?;
            let tt = ck.st.ty(Ty::Eqv(bt, ap, ath));
            let unit = gn.v(ck, "unit", tt);
            let mtb = ck.st.multi([ws.clone(), vec![kk]].concat(), bb);
            let uap = ck.comp(um, ap)?;
            let thp = ck.mcomp_canon(vec![th, pp])?;
            let tt = ck.st.ty(Ty::Eqv(mtb, uap, thp));
            let betap = gn.v(ck, "betap", tt);
            let wu = ck.mf_wl(um, unit)?;
            let tas = ck.acs_tas(um, ah, th, beta)?;
            let r = ck.etr_any(wu, tas)?;
            let tt = ck.eqv_of(betap, r)?;
            gn.v(ck, "Tk", tt);
            let pth = ck.comp(p, th)?;
            let lpt = ck.comp(l, pth)?;
            let tt = ck.st.ty(Ty::Eqv(bt, ath, lpt));
            let ev = gn.v(ck, "Ev", tt);
            let e2 = ck.abc_e2(ah, th, el, l, p)?;
            let tt = ck.eqv_of(ev, e2)?;
            gn.v(ck, "HE", tt);
            let lhs = ck.abc_kgb0_lhs(um, l, p, th, &ws, z, pp, kap, unit, betap, ev)?;
            let wj = ck.mf_wr(ej, th)?;
            let wjs = ck.esym1(wj)?;
            let asp = ck.mf_as(s, p, th)?;
            let rhs = ck.etr_any(wjs, asp)?;
            ck.eqv_of(lhs, rhs)
        })?;
        let ut = self.infer(um)?;
        let (ins, t) = self.io(ut)?;
        let (_, ll) = self.ends3(l)?;
        let (_, a) = self.ends3(p)?;
        let (_, bb) = self.ends3(th)?;
        let (_, _, ah) = self.eq_ends(el)?;
        let (_, _, pp) = self.eq_ends(beta)?;
        let (_, _, c) = self.eq_ends(kap)?;
        let (_, ap, _) = self.eq_ends(unit)?;
        let mut args = ws.to_vec();
        args.extend([ins[n], t, um, ll, l, a, p, bb, th, z, ah, el, pp, beta, c, kap, ap, unit, betap, tk, ev, he]);
        self.coh_at(h, args)
    }
}

impl Checker {
    /// with KAC_LT, U_θ's Ak's at L_θ's κ₀, κ₁, κᵢ in solved form (atoms !UTS*, !UTT*)
    pub(crate) fn abc_uth_solved(&mut self, b: BrepId, g: usize, m: &[TmId], c: &[TmId], c2: &[TmId]) -> R<Vec<(String, TmId)>> {
        let mut uts: Vec<(String, TmId)> = vec![];
        if std::env::var("KAC_LT").is_err() { return Ok(uts); }
        let (xi_, yi_, th_) = self.ac_arrow_ends(b, g)?;
        let sgm_ = self.ac_sigma(th_, m[xi_ - 1], m[yi_ - 1], c[g - 1], c2[g - 1], m[g - 1])?;
        let a2 = sgm_.aks[2].clone();
        for e in 0..2 {
            let ak = self.arr_ak_at(a2[0], a2[1], a2[2], a2[3], a2[4], a2[5], a2[6], e)?;
            let (sx, stt) = self.rt_aks(ak)?;
            uts.push((format!("!UTS{}", e), sx)); uts.push((format!("!UTT{}", e), stt));
        }
        let ai = self.rt_ai_at(a2[0], a2[1], a2[2], a2[3], a2[4], a2[5], a2[6])?;
        let (sx, stt) = self.rt_aks(ai)?;
        uts.push(("!UTSi".into(), sx)); uts.push(("!UTTi".into(), stt));
        Ok(uts)
    }

    /// with KAC_LT, every arrow-unit cell [p, q, r] ≡ c occurring in l, r
    /// (or in their types) with its Ak's at κ₀, κ₁, κᵢ in solved form
    pub(crate) fn abc_arru_solved(&mut self, roots: &[TmId]) -> R<Vec<(String, TmId)>> { self.abc_arru_solved_at(roots, None) }
    pub(crate) fn abc_arru_solved_at(&mut self, roots: &[TmId], only: Option<TmId>) -> R<Vec<(String, TmId)>> {
        let mut out: Vec<(String, TmId)> = vec![];
        if std::env::var("KAC_LT").is_err() && std::env::var("KARRU_DBG").is_err() { return Ok(out); }
        let mut seen = std::collections::HashSet::new();
        let mut st: Vec<TmId> = roots.to_vec();
        let mut us: Vec<Vec<TmId>> = vec![];
        let mut tus: Vec<(BrepId, TmId)> = vec![];
        let mut kgbs: Vec<(String, TmId)> = vec![];
        while let Some(t) = st.pop() {
            if !seen.insert(t) { continue; }
            if let Ok(ty) = self.infer(t) { let mut ws = vec![]; self.tms_in_ty_c(ty, &mut ws); st.extend(ws); }
            match self.st.tmd(t).clone() {
                Tm::Coh(_, a) if std::env::var("KKGB_AT").is_ok() && self.abc_hname(t).map(|h| h.starts_with("abc_kgb0_lt") || h.starts_with("abc_kgb_lt")).unwrap_or(false) => {
                    let n_ = a.len(); let is0 = self.abc_hname(t).map(|h| h.starts_with("abc_kgb0_lt")).unwrap_or(false);
                    let j = kgbs.len();
                    match self.rt_aks(a[n_ - 3]) { Ok((sx, stt)) if std::env::var("KKT_RAW").is_err() => { kgbs.push((format!("!KTS{}", j), sx)); kgbs.push((format!("!KTT{}", j), stt)); }
                        Ok(_) => kgbs.push((format!("!KT{}", j), a[n_ - 3])),
                        Err(e) => { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG KT aks: {}", e.chars().take(300).collect::<String>()); } kgbs.push((format!("!KT{}", j), a[n_ - 3])); } }
                    kgbs.push((format!("!KA{}", j), a[n_ - if is0 { 7 } else { 11 }]));
                    st.extend(a);
                }
                Tm::Sg(SgK::ArrU(_), _, a) if a.len() >= 7 => { if !us.contains(&a[..7].to_vec()) { us.push(a[..7].to_vec()); } st.extend(a); }
                Tm::Sg(SgK::Unit(_), tb, a) if a.len() > 1 && matches!(self.st.tmd(a[1]), Tm::Sg(SgK::ArrL, _, _)) && only.map(|o| o == a[1]).unwrap_or(true) => { if !tus.iter().any(|x: &(BrepId, TmId)| x.1 == t) { tus.push((tb, t)); } st.extend(a); }
                Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a),
                _ => {}
            }
        }
        if std::env::var("KARRU_DBG").is_ok() { for a in us.iter() { eprintln!("ARRU c={} | p={}", self.ppr(a[3]).chars().take(150).collect::<String>(), self.ppr(a[0]).chars().take(60).collect::<String>()); } }
        if std::env::var("KAC_LT").is_err() { return Ok(out); }
        if std::env::var("KKGB_DBG").is_ok() { eprintln!("KGBAT {}", kgbs.len()); }
        out.extend(kgbs.iter().cloned());
        if std::env::var("KTLK_OFF").is_err() {
            for (j, (tb, tu)) in tus.iter().enumerate() {
                let r = (|| -> R<(TmId, TmId)> { let tk = self.ac_tlk(*tb, *tu)?; self.rt_aks(tk) })();
                match r { Ok((sx, stt)) => { out.push((format!("!UTKS{}", j), sx)); out.push((format!("!UTKT{}", j), stt)); }
                          Err(e) => if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG tlk {}: {} || {}", j, { let Tm::Sg(_, _, a_) = self.st.tmd(*tu).clone() else { unreachable!() }; a_.iter().map(|x| self.ppr(*x).chars().take(150).collect::<String>()).collect::<Vec<_>>().join(" ¦ ") }, e.chars().take(if std::env::var("KTLK_LONG").is_ok() { 20000 } else { 1200 }).collect::<String>()); } }
            }
        }
        if std::env::var("KARRU_OFF").is_ok() { us.clear(); }
        if std::env::var("KARRU_FACE").is_ok() { us.retain(|a| matches!(self.st.tmd(a[3]), Tm::MM(..))); if std::env::var("KARRU_DBG").is_ok() { eprintln!("ARRU face {}", us.len()); } }
        let us0 = us.clone();
        if std::env::var("KARRU_FACE").is_err() { us.retain(|a| us0.iter().filter(|b| b[..3] == a[..3]).count() >= 2); }
        for (j, a2) in us.iter().enumerate() {
            let r = (|| -> R<Vec<(String, TmId)>> {
                let mut v = vec![];
                for e in 0..2 {
                    let ak = self.arr_ak_at(a2[0], a2[1], a2[2], a2[3], a2[4], a2[5], a2[6], e)?;
                    let (sx, stt) = self.rt_aks(ak)?;
                    v.push((format!("!UTS{}_{}", j, e), sx)); v.push((format!("!UTT{}_{}", j, e), stt));
                }
                let ai = self.rt_ai_at(a2[0], a2[1], a2[2], a2[3], a2[4], a2[5], a2[6])?;
                let (sx, stt) = self.rt_aks(ai)?;
                v.push((format!("!UTS{}_i", j), sx)); v.push((format!("!UTT{}_i", j), stt));
                Ok(v)
            })();
            match r { Ok(v) => out.extend(v), Err(e) => if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG arru {}: {}", j, e.chars().take(300).collect::<String>()); } }
        }
        Ok(out)
    }

    /// KGB₀ at L_θ (σ_f ends at the lift L of θ's arrow): k⁻¹ ; ept(KA′, z) ; za ; za ▹ (p;θ) ≡
    /// (e_x ▹ θ)⁻¹ ; as, where T's (unit) has witness tas ; U⁻¹ for U : L ≡ θ ∘ p̂ and
    /// AK : k ≡ wz(U, z) ; thz(κ) is U's Ak at z
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn abc_kgb0_lt(&mut self, um: TmId, l: TmId, p: TmId, th: TmId, ws: &[TmId], z: TmId, el: TmId, beta: TmId, kap: TmId, uu: TmId, kk_: TmId, ak: TmId, unit: TmId, betap: TmId, tk: TmId, ev: TmId, he: TmId) -> R<TmId> {
        let n = ws.len();
        let h = self.mf_head(&format!("abc_kgb0_lt{}", n), &mut |ck, gn| {
            let st = ck.st.star;
            let ws = ck.objs_n(gn, n, "W");
            let kk = gn.v(ck, "K", st);
            let t = gn.v(ck, "T", st);
            let ut = ck.st.multi([ws.clone(), vec![kk]].concat(), t);
            let um = gn.v(ck, "um", ut);
            let ll = gn.v(ck, "L", st);
            let lt = ck.st.arr(st, t, ll);
            let l = gn.v(ck, "l", lt);
            let a = gn.v(ck, "A", st);
            let pt = ck.st.arr(st, ll, a);
            let p = gn.v(ck, "p", pt);
            let bb = gn.v(ck, "B", st);
            let tht = ck.st.arr(st, a, bb);
            let th = gn.v(ck, "th", tht);
            let pk = ck.st.multi(vec![], kk);
            let z = gn.v(ck, "z", pk);
            let at = ck.st.arr(st, t, a);
            let ah = gn.v(ck, "ah", at);
            let lp = ck.comp(l, p)?;
            let tt = ck.st.ty(Ty::Eqv(at, lp, ah));
            let el = gn.v(ck, "eL", tt);
            let mta = ck.st.multi([ws.clone(), vec![kk]].concat(), a);
            let pp = gn.v(ck, "pp", mta);
            let ua = ck.comp(um, ah)?;
            let tt = ck.st.ty(Ty::Eqv(mta, ua, pp));
            let beta = gn.v(ck, "beta", tt);
            let mt = ck.st.multi(ws.clone(), a);
            let c = gn.v(ck, "c", mt);
            let ppz = ck.plug(pp, &ws, &[z])?;
            let tt = ck.st.ty(Ty::Eqv(mt, ppz, c));
            let kap = gn.v(ck, "kap", tt);
            let mtb = ck.st.multi([ws.clone(), vec![kk]].concat(), bb);
            let thp = ck.mcomp_canon(vec![th, pp])?;
            let lv = gn.v(ck, "Lt", mtb);
            let tt = ck.st.ty(Ty::Eqv(mtb, lv, thp));
            let uvar = gn.v(ck, "U", tt);
            let mtw = ck.st.multi(ws.clone(), bb);
            let lz = ck.plug(lv, &ws, &[z])?;
            let thc = ck.mcomp_canon(vec![th, c])?;
            let tt = ck.st.ty(Ty::Eqv(mtw, lz, thc));
            let kv = gn.v(ck, "k", tt);
            let wz = ck.acs_wz(uvar, &ws, z)?;
            let tz = ck.acs_thz(th, pp, z, kap)?;
            let r = ck.etr_any(wz, tz)?;
            let tt = ck.eqv_of(kv, r)?;
            gn.v(ck, "AK", tt);
            let u = ck.plug(um, &ws, &[z])?;
            let s = ck.comp(u, l)?;
            let s1 = ck.mf_as(u, l, p)?;
            let s2 = ck.mf_wl(u, el)?;
            let g = ck.adf_g(um, ah, beta, &ws, z, kap)?;
            let ej = ck.mf_chain(vec![s1, s2, g])?;
            let bt = ck.st.arr(st, t, bb);
            let ap = gn.v(ck, "ap", bt);
            let ath = ck.comp(ah, th)?;
            let tt = ck.st.ty(Ty::Eqv(bt, ap, ath));
            let unit = gn.v(ck, "unit", tt);
            let uap = ck.comp(um, ap)?;
            let tt = ck.st.ty(Ty::Eqv(mtb, uap, lv));
            let betap = gn.v(ck, "betap", tt);
            let wu = ck.mf_wl(um, unit)?;
            let tas = ck.acs_tas(um, ah, th, beta)?;
            let us = ck.esym1(uvar)?;
            let tu = ck.etr_any(tas, us)?;
            let r = ck.etr_any(wu, tu)?;
            let tt = ck.eqv_of(betap, r)?;
            gn.v(ck, "Tk", tt);
            let pth = ck.comp(p, th)?;
            let lpt = ck.comp(l, pth)?;
            let tt = ck.st.ty(Ty::Eqv(bt, ath, lpt));
            let ev = gn.v(ck, "Ev", tt);
            let e2 = ck.abc_e2(ah, th, el, l, p)?;
            let tt = ck.eqv_of(ev, e2)?;
            gn.v(ck, "HE", tt);
            let lhs = ck.abc_kgb0_lhs_k(um, l, p, th, &ws, z, kv, unit, betap, ev)?;
            let wj = ck.mf_wr(ej, th)?;
            let wjs = ck.esym1(wj)?;
            let asp = ck.mf_as(s, p, th)?;
            let rhs = ck.etr_any(wjs, asp)?;
            ck.eqv_of(lhs, rhs)
        })?;
        let ut = self.infer(um)?;
        let (ins, t) = self.io(ut)?;
        let (_, ll) = self.ends3(l)?;
        let (_, a) = self.ends3(p)?;
        let (_, bb) = self.ends3(th)?;
        let (_, _, ah) = self.eq_ends(el)?;
        let (_, _, pp) = self.eq_ends(beta)?;
        let (_, _, c) = self.eq_ends(kap)?;
        let (_, lv, _) = self.eq_ends(uu)?;
        let (_, ap, _) = self.eq_ends(unit)?;
        let mut args = ws.to_vec();
        args.extend([ins[n], t, um, ll, l, a, p, bb, th, z, ah, el, pp, beta, c, kap, lv, uu, kk_, ak, ap, unit, betap, tk, ev, he]);
        self.coh_at(h, args)
    }

    /// KGB₀ at L_θ's left end: k⁻¹ ; (ept(KA′, z) ; (za(υ;l, p;θ) ; (za(υ, l) ▹ (p;θ))))
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn abc_kgb0_lhs_k(&mut self, um: TmId, l: TmId, p: TmId, th: TmId, ws: &[TmId], z: TmId, k: TmId, unit: TmId, betap: TmId, ev: TmId) -> R<TmId> {
        let pth = self.comp(p, th)?;
        let bs = self.esym1(betap)?;
        let w1 = self.mf_wl(um, unit)?;
        let w2 = self.mf_wl(um, ev)?;
        let w = self.etr_any(w1, w2)?;
        let x = self.etr_any(bs, w)?;
        let ms = self.abc_masc(um, l, pth)?;
        let mss = self.esym1(ms)?;
        let ka = self.etr_any(x, mss)?;
        let kf3 = self.ept_at(ka, z)?;
        let sig = self.mcomp_canon(vec![l, um])?;
        let kf2 = self.adf_za(sig, pth, ws, z)?;
        let za = self.adf_za(um, l, ws, z)?;
        let kf1 = self.mf_wr(za, pth)?;
        let x = self.etr_any(kf2, kf1)?;
        let x = self.etr_any(kf3, x)?;
        let ks = self.esym1(k)?;
        self.etr_any(ks, x)
    }

    /// KGB₀'s left end: thz(κ)⁻¹ ; (ept(KA′, z) ; (za(υ;l, p;θ) ; (za(υ, l) ▹ (p;θ))))
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn abc_kgb0_lhs(&mut self, um: TmId, l: TmId, p: TmId, th: TmId, ws: &[TmId], z: TmId, ppx: TmId, kap: TmId, unit: TmId, betap: TmId, ev: TmId) -> R<TmId> {
        let pth = self.comp(p, th)?;
        let bs = self.esym1(betap)?;
        let w1 = self.mf_wl(um, unit)?;
        let w2 = self.mf_wl(um, ev)?;
        let w = self.etr_any(w1, w2)?;
        let x = self.etr_any(bs, w)?;
        let ms = self.abc_masc(um, l, pth)?;
        let mss = self.esym1(ms)?;
        let ka = self.etr_any(x, mss)?;
        let kf3 = self.ept_at(ka, z)?;
        let sig = self.mcomp_canon(vec![l, um])?;
        let kf2 = self.adf_za(sig, pth, ws, z)?;
        let za = self.adf_za(um, l, ws, z)?;
        let kf1 = self.mf_wr(za, pth)?;
        let x = self.etr_any(kf2, kf1)?;
        let x = self.etr_any(kf3, x)?;
        let t1 = self.acs_thz(th, ppx, z, kap)?;
        let ts = self.esym1(t1)?;
        self.etr_any(ts, x)
    }
}

impl Checker {
    /// debug: the comp-factors of a cell, by head
    pub(crate) fn abc_cfactors(&mut self, x: TmId, out: &mut Vec<String>) {
        let s = self.ppr(x);
        let hd: String = s.chars().take_while(|c| *c != '[' && *c != '(').collect();
        if hd == "comp" {
            if let Tm::Coh(_, a) = self.st.tmd(x).clone() {
                let (f, g) = (a[a.len() - 2], a[a.len() - 1]);
                self.abc_cfactors(f, out);
                self.abc_cfactors(g, out);
                return;
            }
        }
        out.push(if hd == "lift0" || hd == "mv" || hd == "mv2" { format!("{}<{}>", hd, s.len()) } else { s.chars().take(60).collect() });
    }
}

impl Checker {
    /// debug: the Sg atoms (by kind and brep) under a term, with the heads seen
    pub(crate) fn abc_atoms(&mut self, x: TmId, seen: &mut std::collections::HashSet<TmId>, out: &mut std::collections::BTreeMap<String, usize>) {
        if !seen.insert(x) { return; }
        match self.st.tmd(x).clone() {
            Tm::Coh(_, a) => { for y in a { self.abc_atoms(y, seen, out); } }
            Tm::Sg(k, b, a) => {
                let key = format!("{:?}@{:?}", k, b).chars().take(40).collect::<String>();
                *out.entry(key).or_insert(0) += 1;
                for y in a { self.abc_atoms(y, seen, out); }
            }
            Tm::MM(_, a) => { for y in a { self.abc_atoms(y, seen, out); } }
            _ => {}
        }
    }
}

impl Checker {
    /// SOLVE : γ ≡ |e⁻¹| ; A from Y : A ≡ |e| ; γ (2-cells between arrows)
    pub(crate) fn abc_solve(&mut self, y: TmId) -> R<TmId> {
        let h = self.mf_head("abc_solve", &mut |ck, gn| {
            let s = ck.st.star;
            let x = gn.v(ck, "x", s);
            let z = gn.v(ck, "z", s);
            let at = ck.st.arr(s, x, z);
            let g = gn.v(ck, "g", at);
            let hh = gn.v(ck, "h", at);
            let gt = ck.st.arr(at, g, hh);
            let gm = gn.v(ck, "gm", gt);
            let f = gn.v(ck, "f", at);
            let et = ck.st.ty(Ty::Eqv(at, f, g));
            let e = gn.v(ck, "e", et);
            let ft = ck.st.arr(at, f, hh);
            let a = gn.v(ck, "A", ft);
            let ae = ck.coh_abs(e)?;
            let r = ck.comp(ae, gm)?;
            let yt = ck.st.ty(Ty::Eqv(ft, a, r));
            gn.v(ck, "Y", yt);
            let es = ck.esym1(e)?;
            let aes = ck.coh_abs(es)?;
            let r = ck.comp(aes, a)?;
            Ok(ck.st.ty(Ty::Eqv(gt, gm, r)))
        })?;
        let yt = self.infer(y)?;
        let Ty::Eqv(ft, a, r) = self.st.tyd(yt).clone() else { return Err("SOLVE: not an ≡".into()) };
        let (_, f, hh) = self.arr_parts(ft, "SOLVE")?;
        let (_, x, z) = { let t = self.infer(f)?; self.arr_parts(t, "SOLVE")? };
        let Tm::Coh(_, ra) = self.st.tmd(r).clone() else { return Err("SOLVE: |e| ; γ".into()) };
        let (ae, gm) = (ra[ra.len() - 3], ra[ra.len() - 1]);
        let Tm::Coh(_, aa) = self.st.tmd(ae).clone() else { return Err("SOLVE: |e|".into()) };
        let e = *aa.last().unwrap();
        let (_, _, g) = self.eq_ends(e)?;
        self.coh_at(h, vec![x, z, g, hh, gm, f, e, a, y])
    }
}

impl Checker {
    /// FL : a ; comp3(b, c, d) ≡ ((a ; b) ; c) ; d
    pub(crate) fn abc_fl(&mut self, a: TmId, b: TmId, c: TmId, d: TmId) -> R<TmId> {
        let h = self.mf_head("abc_fl", &mut |ck, gn| {
            let (_, v) = Self::ac_2cells(ck, gn, 4);
            let (a, b, c, d) = (v[1], v[3], v[5], v[7]);
            let c3 = ck.comp3(b, c, d)?;
            let l = ck.comp(a, c3)?;
            let r = ck.lnest(&[a, b, c, d])?;
            ck.eqv_of(l, r)
        })?;
        let args = self.ac_2args(&[a, b, c, d])?;
        self.coh_at(h, args)
    }

    /// ABSY : |e⁻¹| ≡ |b⁻¹| ; |a| from J : a⁻¹ ; b ≡ e; with th, ABSX :
    /// |e| ▹ θ ≡ (|a⁻¹| ▹ θ) ; (|b| ▹ θ)
    pub(crate) fn abc_absj(&mut self, j: TmId, th: Option<TmId>) -> R<TmId> {
        let (_, ab, e) = self.eq_ends(j)?;
        let (asy, b) = self.etr_parts(ab)?;
        let a = self.esym_arg_pub(asy)?;
        let (mt, f, g) = self.eq_ends(a)?;
        let (_, _, c) = self.eq_ends(b)?;
        let (_, p, q) = self.arr_parts(mt, "ABSJ")?;
        let x = th.is_some();
        let h = self.mf_head(if x { "abc_absx" } else { "abc_absy" }, &mut |ck, gn| {
            let s = ck.st.star;
            let p = gn.v(ck, "P", s);
            let q = gn.v(ck, "Q", s);
            let mt = ck.st.arr(s, p, q);
            let f = gn.v(ck, "f", mt);
            let g = gn.v(ck, "g", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f, g));
            let a = gn.v(ck, "a", t);
            let c = gn.v(ck, "c", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f, c));
            let b = gn.v(ck, "b", t);
            let t = ck.st.ty(Ty::Eqv(mt, g, c));
            let e = gn.v(ck, "e", t);
            let asy = ck.esym1(a)?;
            let l = ck.etr_any(asy, b)?;
            let t = ck.eqv_of(l, e)?;
            gn.v(ck, "J", t);
            if x {
                let r = gn.v(ck, "R", s);
                let tt = ck.st.arr(s, q, r);
                let th = gn.v(ck, "th", tt);
                let ae = ck.coh_abs(e)?;
                let l = ck.whisk_r(ae, th)?;
                let aas = ck.coh_abs(asy)?;
                let x1 = ck.whisk_r(aas, th)?;
                let ab = ck.coh_abs(b)?;
                let x2 = ck.whisk_r(ab, th)?;
                let r = ck.comp(x1, x2)?;
                ck.eqv_of(l, r)
            } else {
                let es = ck.esym1(e)?;
                let l = ck.coh_abs(es)?;
                let bs = ck.esym1(b)?;
                let x1 = ck.coh_abs(bs)?;
                let x2 = ck.coh_abs(a)?;
                let r = ck.comp(x1, x2)?;
                ck.eqv_of(l, r)
            }
        })?;
        let mut args = vec![p, q, f, g, a, c, b, e, j];
        if let Some(th) = th {
            let (_, r) = self.ends3(th)?;
            args.extend([r, th]);
        }
        self.coh_at(h, args)
    }

    /// N1 : |U ▹ υ| ; (h₀ ◃ α) ≡ (S ◃ α) ; |U ▹ q| for U : S ≡ h₀, α : υ → q
    pub(crate) fn abc_n1(&mut self, u: TmId, al: TmId) -> R<TmId> {
        let h = self.mf_head("abc_n1", &mut |ck, gn| {
            let s = ck.st.star;
            let w = gn.v(ck, "W", s);
            let l = gn.v(ck, "L", s);
            let wl = ck.st.arr(s, w, l);
            let ss = gn.v(ck, "S", wl);
            let h0 = gn.v(ck, "h0", wl);
            let t = ck.st.ty(Ty::Eqv(wl, ss, h0));
            let u = gn.v(ck, "U", t);
            let b = gn.v(ck, "B", s);
            let lb = ck.st.arr(s, l, b);
            let up = gn.v(ck, "up", lb);
            let q = gn.v(ck, "q", lb);
            let at = ck.st.arr(lb, up, q);
            let al = gn.v(ck, "al", at);
            let a1 = ck.cone_apl_pub(u, up)?;
            let a1 = ck.coh_abs(a1)?;
            let w1 = ck.whisk_l(h0, al)?;
            let l = ck.comp(a1, w1)?;
            let w2 = ck.whisk_l(ss, al)?;
            let a2 = ck.cone_apl_pub(u, q)?;
            let a2 = ck.coh_abs(a2)?;
            let r = ck.comp(w2, a2)?;
            ck.eqv_of(l, r)
        })?;
        let (wl, ss, h0) = self.eq_ends(u)?;
        let (_, w, l) = self.arr_parts(wl, "N1")?;
        let (at, up, q) = { let t = self.infer(al)?; self.arr_parts(t, "N1")? };
        let (_, _, b) = self.arr_parts(at, "N1")?;
        self.coh_at(h, vec![w, l, ss, h0, u, b, up, q, al])
    }

    /// N2 : |U ▹ (υ ; θ)| ; assoc(h₀, υ, θ) ; (|(U ▹ υ)⁻¹| ▹ θ) ≡ assoc(S, υ, θ)
    pub(crate) fn abc_n2(&mut self, u: TmId, up: TmId, th: TmId) -> R<TmId> {
        let h = self.mf_head("abc_n2", &mut |ck, gn| {
            let s = ck.st.star;
            let w = gn.v(ck, "W", s);
            let l = gn.v(ck, "L", s);
            let wl = ck.st.arr(s, w, l);
            let ss = gn.v(ck, "S", wl);
            let h0 = gn.v(ck, "h0", wl);
            let t = ck.st.ty(Ty::Eqv(wl, ss, h0));
            let u = gn.v(ck, "U", t);
            let a = gn.v(ck, "A", s);
            let la = ck.st.arr(s, l, a);
            let up = gn.v(ck, "up", la);
            let b = gn.v(ck, "B", s);
            let ab = ck.st.arr(s, a, b);
            let th = gn.v(ck, "th", ab);
            let q = ck.comp(up, th)?;
            let a1 = ck.cone_apl_pub(u, q)?;
            let a1 = ck.coh_abs(a1)?;
            let a2 = ck.assoc_r(h0, up, th)?;
            let a3 = ck.cone_apl_pub(u, up)?;
            let a3 = ck.esym1(a3)?;
            let a3 = ck.coh_abs(a3)?;
            let a3 = ck.whisk_r(a3, th)?;
            let l = ck.lnest(&[a1, a2, a3])?;
            let r = ck.assoc_r(ss, up, th)?;
            ck.eqv_of(l, r)
        })?;
        let (wl, ss, h0) = self.eq_ends(u)?;
        let (_, w, l) = self.arr_parts(wl, "N2")?;
        let (_, a) = self.ends3(up)?;
        let (_, b) = self.ends3(th)?;
        self.coh_at(h, vec![w, l, ss, h0, u, a, up, b, th])
    }
}

impl Checker {
    /// RW(h⃗) : |e_y(h⃗)⁻¹| ; comp3(h₀ ◃ υ_g, assoc, |e_x(h⃗)| ▹ θ) ≡ the same at the
    /// lifts, from U(h⃗) and the legs' Lk J-terms at h⃗ (h⃗ terms or variables)
    pub(crate) fn abc_rw(&mut self, b: BrepId, sg: &[TmId], ht: &[TmId], g: usize) -> R<TmId> {
        let (ix, iy, th) = self.ac_arrow_ends(b, g)?;
        let ups = self.sig_upsilon(b)?;
        let n = ups.len();
        let lifts: Vec<TmId> = (0..n).map(|q| self.st.tm(Tm::Sg(SgK::Lift(q as u32), b, sg.to_vec()))).collect();
        let c0 = self.ac_c0(b, sg)?;
        let rl = self.refl_any(lifts[0])?;
        let mut ua = sg.to_vec();
        ua.extend(ht.iter().copied());
        ua.push(rl);
        let u = self.st.tm(Tm::Sg(SgK::Unit(c0), b, ua));
        self.infer(u)?;
        let jv = |ck: &mut Checker, v: usize| -> R<TmId> {
            let (cj, base) = ck.ac_lk_fam(b, sg, v)?;
            let mut a = sg.to_vec();
            a.extend(ht.iter().copied());
            a.push(base);
            let t = ck.st.tm(Tm::Sg(SgK::Unit(cj), b, a));
            ck.infer(t)?;
            Ok(t)
        };
        let jx = jv(self, ix)?;
        let jy = jv(self, iy)?;
        let (_, _, ey) = self.eq_ends(jy)?;
        let (_, _, ex) = self.eq_ends(jx)?;
        let (_, axb, _) = self.eq_ends(jx)?;
        let (_, bx) = self.etr_parts(axb)?;
        let (_, ayb, _) = self.eq_ends(jy)?;
        let (_, by) = self.etr_parts(ayb)?;
        let h0 = ht[0];
        let wh = self.whisk_l(h0, ups[g])?;
        let ash = self.assoc_r(h0, ups[ix], th)?;
        let aex = self.coh_abs(ex)?;
        let bxh = self.whisk_r(aex, th)?;
        let eys = self.esym1(ey)?;
        let ah = self.coh_abs(eys)?;
        let fl = self.abc_fl(ah, wh, ash, bxh).map_err(|x| format!("[FL] {}", x))?;
        let xs0 = vec![ah, wh, ash, bxh];
        let absy = self.abc_absj(jy, None).map_err(|x| format!("[ABSY] {}", x))?;
        let (_, _, ar) = self.eq_ends(absy)?;
        let (y1, y2) = { let Tm::Coh(_, a) = self.st.tmd(ar).clone() else { return Err("internal: ABSY".into()) }; (a[a.len() - 3], a[a.len() - 1]) };
        let (r1, xs1) = self.ch_rw(&xs0, 0, 1, &[y1, y2], absy).map_err(|x| format!("[rw1] {}", x))?;
        let absx = self.abc_absj(jx, Some(th)).map_err(|x| format!("[ABSX] {}", x))?;
        let (_, _, xr) = self.eq_ends(absx)?;
        let (z1, z2) = { let Tm::Coh(_, a) = self.st.tmd(xr).clone() else { return Err("internal: ABSX".into()) }; (a[a.len() - 3], a[a.len() - 1]) };
        let (r2, xs2) = self.ch_rw(&xs1, 4, 5, &[z1, z2], absx).map_err(|x| format!("[rw2] {}", x))?;
        let n1 = self.abc_n1(u, ups[g]).map_err(|x| format!("[N1] {}", x))?;
        let (_, _, nr) = self.eq_ends(n1)?;
        let (w1, w2) = { let Tm::Coh(_, a) = self.st.tmd(nr).clone() else { return Err("internal: N1".into()) }; (a[a.len() - 3], a[a.len() - 1]) };
        let (r3, xs3) = self.ch_rw(&xs2, 1, 3, &[w1, w2], n1).map_err(|x| format!("[rw3] {}", x))?;
        let n2 = self.abc_n2(u, ups[ix], th).map_err(|x| format!("[N2] {}", x))?;
        let (_, _, asg) = self.eq_ends(n2)?;
        let (r4, xs4) = self.ch_rw(&xs3, 2, 5, &[asg], n2).map_err(|x| format!("[rw4] {}", x))?;
        let fl2 = self.abc_fl(xs4[0], xs4[1], xs4[2], xs4[3])?;
        let fl2s = self.mf_esym(fl2)?;
        let _ = (bx, by);
        self.mf_chain(vec![fl, r1, r2, r3, r4, fl2s])
    }
}

impl Checker {
    /// LKF, Lk at an arrow entry g, by (unit) as J over the morphisms h⃗ : σ → υ:
    /// SY(lifts) ; RW(lifts) ≡ SY(h⃗) ; RW(h⃗) at the given h⃗, with SY := βB solved
    /// for σ_g and RW the transport along U(h⃗) (the base at the lifts is refl)
    pub(crate) fn abc_lkf(&mut self, b: BrepId, sg: &[TmId], hm: &[TmId], g: usize) -> R<TmId> {
        let ups = self.sig_upsilon(b)?;
        let n = ups.len();
        let lifts: Vec<TmId> = (0..n).map(|q| self.st.tm(Tm::Sg(SgK::Lift(q as u32), b, sg.to_vec()))).collect();
        let side = |ck: &mut Checker, h: &[TmId]| -> R<TmId> {
            let bb = ck.ac_beta_arrow_at(b, sg, h, g)?;
            let sy = ck.abc_solve(bb)?;
            let rw = ck.abc_rw(b, sg, h, g)?;
            ck.mf_etr(sy, rw)
        };
        let l0 = side(self, &lifts)?;
        let mut hv: Vec<VarId> = vec![];
        let mut ht: Vec<TmId> = vec![];
        for i in 0..n {
            let ty = self.sig_mor_ty(b, sg, &ups, &ht, i)?;
            let v = self.st.fresh_var(&format!("h{}", i), ty, Marks::default());
            hv.push(v);
            ht.push(self.st.var(v));
        }
        let r = side(self, &ht).map_err(|x| format!("[LKF family] {}", x))?;
        let t = self.infer(l0)?;
        let body = self.st.ty(Ty::Eqv(t, l0, r));
        let cg = self.st.close_ty(body, &hv);
        let base = self.refl_any(l0)?;
        let mut a = sg.to_vec();
        a.extend_from_slice(hm);
        a.push(base);
        let raw = self.st.tm(Tm::Sg(SgK::Unit(cg), b, a));
        self.infer(raw).map_err(|x| format!("[LKF (con) at (lift)] {}", x))?;
        Ok(raw)
    }
}

impl Checker {
    /// 1 ; w ≡ w for a 2-cell w
    pub(crate) fn abc_lu2(&mut self, w: TmId) -> R<TmId> {
        let hd = self.mf_head("abc_lu2", &mut |ck, gn| {
            let s = ck.st.star;
            let p = gn.v(ck, "P", s);
            let q = gn.v(ck, "Q", s);
            let mt = ck.st.arr(s, p, q);
            let x = gn.v(ck, "x", mt);
            let y = gn.v(ck, "y", mt);
            let wt = ck.st.arr(mt, x, y);
            let w = gn.v(ck, "w", wt);
            let ix = ck.id(x)?;
            let l = ck.comp(ix, w)?;
            Ok(ck.st.ty(Ty::Eqv(wt, l, w)))
        })?;
        let wt = self.infer(w)?;
        let (mt, x, y) = self.arr_parts(wt, "lu2")?;
        let (_, p, q) = self.arr_parts(mt, "lu2")?;
        self.coh_at(hd, vec![p, q, x, y, w])
    }

    /// TRIV : |U ▹ p| ≡ 1 from UB : U ≡ refl (U : S ≡ S); with θ, TRIV3 :
    /// |(U ▹ p)⁻¹| ▹ θ ≡ 1
    pub(crate) fn abc_triv(&mut self, u: TmId, ub: TmId, p: TmId, th: Option<TmId>) -> R<TmId> {
        let x3 = th.is_some();
        let h = self.mf_head(if x3 { "abc_triv3" } else { "abc_triv" }, &mut |ck, gn| {
            let s = ck.st.star;
            let w = gn.v(ck, "W", s);
            let l = gn.v(ck, "L", s);
            let wl = ck.st.arr(s, w, l);
            let ss = gn.v(ck, "S", wl);
            let t = ck.st.ty(Ty::Eqv(wl, ss, ss));
            let u = gn.v(ck, "U", t);
            let rs = ck.refl_any(ss)?;
            let t = ck.eqv_of(u, rs)?;
            gn.v(ck, "UB", t);
            let b = gn.v(ck, "B", s);
            let lb = ck.st.arr(s, l, b);
            let p = gn.v(ck, "p", lb);
            let a = ck.cone_apl_pub(u, p)?;
            if x3 {
                let c = gn.v(ck, "C", s);
                let bc = ck.st.arr(s, b, c);
                let th = gn.v(ck, "th", bc);
                let a = ck.esym1(a)?;
                let a = ck.coh_abs(a)?;
                let l = ck.whisk_r(a, th)?;
                let sp = ck.comp(ss, p)?;
                let spt = ck.comp(sp, th)?;
                let r = ck.id(spt)?;
                ck.eqv_of(l, r)
            } else {
                let l = ck.coh_abs(a)?;
                let sp = ck.comp(ss, p)?;
                let r = ck.id(sp)?;
                ck.eqv_of(l, r)
            }
        })?;
        let (wl, ss, _) = self.eq_ends(u)?;
        let (_, w, l) = self.arr_parts(wl, "TRIV")?;
        let (_, b) = self.ends3(p)?;
        let mut a = vec![w, l, ss, u, ub, b, p];
        if let Some(th) = th {
            let (_, c) = self.ends3(th)?;
            a.extend([c, th]);
        }
        self.coh_at(h, a)
    }

    /// the canonical forms of RW's steps at the lifts, from the TRIV's
    pub(crate) fn abc_ca1(&mut self, y: TmId, t1: TmId) -> R<TmId> {
        let v = self.mf_vwl(y, t1)?;
        let r = self.ac_ru2(y)?;
        let x = self.mf_etr(v, r)?;
        self.mf_esym(x)
    }
    pub(crate) fn abc_ca2(&mut self, bx: TmId, t3: TmId) -> R<TmId> {
        let v = self.ac_vwr(t3, bx)?;
        let l = self.abc_lu2(bx)?;
        let x = self.mf_etr(v, l)?;
        self.mf_esym(x)
    }
    pub(crate) fn abc_cn1(&mut self, w: TmId, t1: TmId, t2: TmId) -> R<TmId> {
        let a = self.ac_vwr(t1, w)?;
        let b = self.abc_lu2(w)?;
        let c = self.ac_ru2(w)?;
        let c = self.mf_esym(c)?;
        let d = self.mf_vwl(w, t2)?;
        let d = self.mf_esym(d)?;
        self.mf_chain(vec![a, b, c, d])
    }
    pub(crate) fn abc_cn2(&mut self, a: TmId, u3: TmId, t2: TmId, t3: TmId) -> R<TmId> {
        let x = self.ac_vwr(t2, a)?;
        let x = self.ac_vwr(x, u3)?;
        let l = self.abc_lu2(a)?;
        let y = self.ac_vwr(l, u3)?;
        let z = self.mf_vwl(a, t3)?;
        let r = self.ac_ru2(a)?;
        self.mf_chain(vec![x, y, z, r])
    }
}

impl Checker {
    /// A1B / A2B : ABSY(J) ≡ CA1(|β⁻¹|, TRIV) (ABSX(J, θ) ≡ CA2(|β| ▹ θ, TRIV3)) for
    /// J the legs' Lk J-term at the lifts, from JB : J ≡ L1b(U, UB) (its unit-β)
    pub(crate) fn abc_ab(&mut self, u: TmId, ub: TmId, p: TmId, beta: TmId, j: TmId, jb: TmId, th: Option<TmId>) -> R<TmId> {
        let x = th.is_some();
        let h = self.mf_head(if x { "abc_a2b" } else { "abc_a1b" }, &mut |ck, gn| {
            let s = ck.st.star;
            let w = gn.v(ck, "W", s);
            let l = gn.v(ck, "L", s);
            let wl = ck.st.arr(s, w, l);
            let ss = gn.v(ck, "S", wl);
            let t = ck.st.ty(Ty::Eqv(wl, ss, ss));
            let u = gn.v(ck, "U", t);
            let rs = ck.refl_any(ss)?;
            let t = ck.eqv_of(u, rs)?;
            let ub = gn.v(ck, "UB", t);
            let a = gn.v(ck, "A", s);
            let la = ck.st.arr(s, l, a);
            let p = gn.v(ck, "p", la);
            let wa = ck.st.arr(s, w, a);
            let c = gn.v(ck, "c", wa);
            let sp = ck.comp(ss, p)?;
            let t = ck.st.ty(Ty::Eqv(wa, sp, c));
            let beta = gn.v(ck, "beta", t);
            let au = ck.cone_apl_pub(u, p)?;
            let aus = ck.esym1(au)?;
            let jl = ck.etr_any(aus, beta)?;
            let t = ck.eqv_of(jl, beta)?;
            let j = gn.v(ck, "J", t);
            let lb = ck.cone_l1b(ss, p, beta, u, ub)?;
            let t = ck.eqv_of(j, lb)?;
            gn.v(ck, "JB", t);
            if x {
                let r = gn.v(ck, "R", s);
                let ar = ck.st.arr(s, a, r);
                let th = gn.v(ck, "th", ar);
                let l = ck.abc_absj(j, Some(th))?;
                let ab = ck.coh_abs(beta)?;
                let bx = ck.whisk_r(ab, th)?;
                let t3 = ck.abc_triv(u, ub, p, Some(th))?;
                let r = ck.abc_ca2(bx, t3)?;
                ck.eqv_of(l, r)
            } else {
                let l = ck.abc_absj(j, None)?;
                let bs = ck.esym1(beta)?;
                let y = ck.coh_abs(bs)?;
                let t1 = ck.abc_triv(u, ub, p, None)?;
                let r = ck.abc_ca1(y, t1)?;
                ck.eqv_of(l, r)
            }
        })?;
        let (wl, ss, _) = self.eq_ends(u)?;
        let (_, w, l) = self.arr_parts(wl, "AB")?;
        let (_, a) = self.ends3(p)?;
        let (_, _, c) = self.eq_ends(beta)?;
        let mut args = vec![w, l, ss, u, ub, a, p, c, beta, j, jb];
        if let Some(th) = th {
            let (_, r) = self.ends3(th)?;
            args.extend([r, th]);
        }
        self.coh_at(h, args)
    }

    /// N1B : N1(U, α) ≡ CN1(S ◃ α, TRIV, TRIV)
    pub(crate) fn abc_n1b(&mut self, u: TmId, ub: TmId, al: TmId) -> R<TmId> {
        let h = self.mf_head("abc_n1b", &mut |ck, gn| {
            let s = ck.st.star;
            let w = gn.v(ck, "W", s);
            let l = gn.v(ck, "L", s);
            let wl = ck.st.arr(s, w, l);
            let ss = gn.v(ck, "S", wl);
            let t = ck.st.ty(Ty::Eqv(wl, ss, ss));
            let u = gn.v(ck, "U", t);
            let rs = ck.refl_any(ss)?;
            let t = ck.eqv_of(u, rs)?;
            let ub = gn.v(ck, "UB", t);
            let b = gn.v(ck, "B", s);
            let lb = ck.st.arr(s, l, b);
            let up = gn.v(ck, "up", lb);
            let q = gn.v(ck, "q", lb);
            let at = ck.st.arr(lb, up, q);
            let al = gn.v(ck, "al", at);
            let n1 = ck.abc_n1(u, al)?;
            let w1 = ck.whisk_l(ss, al)?;
            let t1 = ck.abc_triv(u, ub, up, None)?;
            let t2 = ck.abc_triv(u, ub, q, None)?;
            let r = ck.abc_cn1(w1, t1, t2)?;
            ck.eqv_of(n1, r)
        })?;
        let (wl, ss, _) = self.eq_ends(u)?;
        let (_, w, l) = self.arr_parts(wl, "N1B")?;
        let (at, up, q) = { let t = self.infer(al)?; self.arr_parts(t, "N1B")? };
        let (_, _, b) = self.arr_parts(at, "N1B")?;
        self.coh_at(h, vec![w, l, ss, u, ub, b, up, q, al])
    }

    /// N2B : N2(U, υ, θ) ≡ CN2(assoc(S, υ, θ), u₃, TRIV, TRIV3)
    pub(crate) fn abc_n2b(&mut self, u: TmId, ub: TmId, up: TmId, th: TmId) -> R<TmId> {
        let h = self.mf_head("abc_n2b", &mut |ck, gn| {
            let s = ck.st.star;
            let w = gn.v(ck, "W", s);
            let l = gn.v(ck, "L", s);
            let wl = ck.st.arr(s, w, l);
            let ss = gn.v(ck, "S", wl);
            let t = ck.st.ty(Ty::Eqv(wl, ss, ss));
            let u = gn.v(ck, "U", t);
            let rs = ck.refl_any(ss)?;
            let t = ck.eqv_of(u, rs)?;
            let ub = gn.v(ck, "UB", t);
            let a = gn.v(ck, "A", s);
            let la = ck.st.arr(s, l, a);
            let up = gn.v(ck, "up", la);
            let b = gn.v(ck, "B", s);
            let ab = ck.st.arr(s, a, b);
            let th = gn.v(ck, "th", ab);
            let n2 = ck.abc_n2(u, up, th)?;
            let asg = ck.assoc_r(ss, up, th)?;
            let a3 = ck.cone_apl_pub(u, up)?;
            let a3 = ck.esym1(a3)?;
            let a3 = ck.coh_abs(a3)?;
            let u3 = ck.whisk_r(a3, th)?;
            let q = ck.comp(up, th)?;
            let t2 = ck.abc_triv(u, ub, q, None)?;
            let t3 = ck.abc_triv(u, ub, up, Some(th))?;
            let r = ck.abc_cn2(asg, u3, t2, t3)?;
            ck.eqv_of(n2, r)
        })?;
        let (wl, ss, _) = self.eq_ends(u)?;
        let (_, w, l) = self.arr_parts(wl, "N2B")?;
        let (_, a) = self.ends3(up)?;
        let (_, b) = self.ends3(th)?;
        self.coh_at(h, vec![w, l, ss, u, ub, a, up, b, th])
    }

    /// the RW chain over its parts (as `abc_rw` builds it)
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn abc_rw_parts(&mut self, y: TmId, w: TmId, a: TmId, bx: TmId, absy: TmId, absx: TmId, n1: TmId, n2: TmId) -> R<TmId> {
        let fl = self.abc_fl(y, w, a, bx)?;
        let xs0 = vec![y, w, a, bx];
        let rhs = |ck: &mut Checker, e: TmId| -> R<(TmId, TmId)> { let (_, _, r) = ck.eq_ends(e)?; let Tm::Coh(_, aa) = ck.st.tmd(r).clone() else { return Err("internal: RW parts".into()) }; Ok((aa[aa.len() - 3], aa[aa.len() - 1])) };
        let (y1, y2) = rhs(self, absy)?;
        let (r1, xs1) = self.ch_rw(&xs0, 0, 1, &[y1, y2], absy)?;
        let (z1, z2) = rhs(self, absx)?;
        let (r2, xs2) = self.ch_rw(&xs1, 4, 5, &[z1, z2], absx)?;
        let (w1, w2) = rhs(self, n1)?;
        let (r3, xs3) = self.ch_rw(&xs2, 1, 3, &[w1, w2], n1)?;
        let (_, _, asg) = self.eq_ends(n2)?;
        let (r4, xs4) = self.ch_rw(&xs3, 2, 5, &[asg], n2)?;
        let fl2 = self.abc_fl(xs4[0], xs4[1], xs4[2], xs4[3])?;
        let fl2s = self.mf_esym(fl2)?;
        self.mf_chain(vec![fl, r1, r2, r3, r4, fl2s])
    }

    /// RWB-abstract : RW ≡ refl over opaque cells, from the TRIV's and the steps'
    /// canonical forms
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn abc_rwb_abs(&mut self, cells: [TmId; 4], us: [TmId; 3], ts: [TmId; 3], steps: [TmId; 4], bs: [TmId; 4]) -> R<TmId> {
        let h = self.mf_head("abc_rwb", &mut |ck, gn| {
            let (_, v) = Self::ac_2cells(ck, gn, 4);
            let (y, w, a, bx) = (v[1], v[3], v[5], v[7]);
            let (f1, f2, f3) = (v[2], v[4], v[6]);
            let mut u = vec![];
            let mut t = vec![];
            for (i, f) in [f1, f2, f3].iter().enumerate() {
                let ft = ck.infer(*f)?;
                let et = ck.st.arr(ft, *f, *f);
                let ui = gn.v(ck, &format!("u{}", i + 1), et);
                let idf = ck.id(*f)?;
                let tt = ck.eqv_of(ui, idf)?;
                t.push(gn.v(ck, &format!("T{}", i + 1), tt));
                u.push(ui);
            }
            let ya = ck.comp(y, u[0])?;
            let tt = ck.eqv_of(y, ya)?;
            let a1 = gn.v(ck, "A1", tt);
            let c = ck.abc_ca1(y, t[0])?;
            let tt = ck.eqv_of(a1, c)?;
            gn.v(ck, "A1B", tt);
            let xb = ck.comp(u[2], bx)?;
            let tt = ck.eqv_of(bx, xb)?;
            let a2 = gn.v(ck, "A2", tt);
            let c = ck.abc_ca2(bx, t[2])?;
            let tt = ck.eqv_of(a2, c)?;
            gn.v(ck, "A2B", tt);
            let l = ck.comp(u[0], w)?;
            let r = ck.comp(w, u[1])?;
            let tt = ck.eqv_of(l, r)?;
            let n1 = gn.v(ck, "N1", tt);
            let c = ck.abc_cn1(w, t[0], t[1])?;
            let tt = ck.eqv_of(n1, c)?;
            gn.v(ck, "N1B", tt);
            let l = ck.lnest(&[u[1], a, u[2]])?;
            let tt = ck.eqv_of(l, a)?;
            let n2 = gn.v(ck, "N2", tt);
            let c = ck.abc_cn2(a, u[2], t[1], t[2])?;
            let tt = ck.eqv_of(n2, c)?;
            gn.v(ck, "N2B", tt);
            let rw = ck.abc_rw_parts(y, w, a, bx, a1, a2, n1, n2)?;
            let c3 = ck.comp3(w, a, bx)?;
            let g = ck.comp(y, c3)?;
            let rg = ck.refl_any(g)?;
            ck.eqv_of(rw, rg)
        })?;
        let mut args = self.ac_2args(&cells)?;
        for i in 0..3 {
            args.push(us[i]);
            args.push(ts[i]);
        }
        for i in 0..4 {
            args.push(steps[i]);
            args.push(bs[i]);
        }
        self.coh_at(h, args)
    }

    /// RWB : RW(lifts) ≡ refl
    pub(crate) fn abc_rwb(&mut self, b: BrepId, sg: &[TmId], g: usize) -> R<TmId> {
        let (ix, iy, th) = self.ac_arrow_ends(b, g)?;
        let ups = self.sig_upsilon(b)?;
        let n = ups.len();
        let lifts: Vec<TmId> = (0..n).map(|q| self.st.tm(Tm::Sg(SgK::Lift(q as u32), b, sg.to_vec()))).collect();
        let c0 = self.ac_c0(b, sg)?;
        let rl = self.refl_any(lifts[0])?;
        let mut ua = sg.to_vec();
        ua.extend(lifts.iter().copied());
        ua.push(rl);
        let u = self.st.tm(Tm::Sg(SgK::Unit(c0), b, ua));
        let mut uba = sg.to_vec();
        uba.push(rl);
        let ub = self.st.tm(Tm::Sg(SgK::UnitB(c0), b, uba));
        self.infer(ub)?;
        let jv = |ck: &mut Checker, v: usize| -> R<(TmId, TmId)> {
            let (cj, base) = ck.ac_lk_fam(b, sg, v)?;
            let mut a = sg.to_vec();
            a.extend(lifts.iter().copied());
            a.push(base);
            let t = ck.st.tm(Tm::Sg(SgK::Unit(cj), b, a));
            ck.infer(t)?;
            let mut a2 = sg.to_vec();
            a2.push(base);
            let tb = ck.st.tm(Tm::Sg(SgK::UnitB(cj), b, a2));
            ck.infer(tb)?;
            Ok((t, tb))
        };
        let (jx, jbx) = jv(self, ix)?;
        let (jy, jby) = jv(self, iy)?;
        let bx_ = self.cone_beta_eq(b, sg, ix)?;
        let by_ = self.cone_beta_eq(b, sg, iy)?;
        let s = lifts[0];
        let absy = self.abc_absj(jy, None)?;
        let absx = self.abc_absj(jx, Some(th))?;
        let n1 = self.abc_n1(u, ups[g])?;
        let n2 = self.abc_n2(u, ups[ix], th)?;
        let a1b = self.abc_ab(u, ub, ups[iy], by_, jy, jby, None).map_err(|x| format!("[A1B] {}", x))?;
        let a2b = self.abc_ab(u, ub, ups[ix], bx_, jx, jbx, Some(th)).map_err(|x| format!("[A2B] {}", x))?;
        let n1b = self.abc_n1b(u, ub, ups[g]).map_err(|x| format!("[N1B] {}", x))?;
        let n2b = self.abc_n2b(u, ub, ups[ix], th).map_err(|x| format!("[N2B] {}", x))?;
        let t1 = self.abc_triv(u, ub, ups[iy], None)?;
        let q = self.comp(ups[ix], th)?;
        let t2 = self.abc_triv(u, ub, q, None)?;
        let t3 = self.abc_triv(u, ub, ups[ix], Some(th))?;
        let bys = self.esym1(by_)?;
        let y = self.coh_abs(bys)?;
        let w = self.whisk_l(s, ups[g])?;
        let a = self.assoc_r(s, ups[ix], th)?;
        let abx = self.coh_abs(bx_)?;
        let bxx = self.whisk_r(abx, th)?;
        let (_, u1, _) = self.eq_ends(t1)?;
        let (_, u2, _) = self.eq_ends(t2)?;
        let (_, u3, _) = self.eq_ends(t3)?;
        self.abc_rwb_abs([y, w, a, bxx], [u1, u2, u3], [t1, t2, t3], [absy, absx, n1, n2], [a1b, a2b, n1b, n2b]).map_err(|x| format!("[RWB] {}", x))
    }
}

impl Checker {
    pub(crate) fn ac_lifts_pub(&mut self, b: BrepId, sg: &[TmId]) -> R<Vec<TmId>> {
        let n = self.sig_entries(b)?.1.len();
        Ok((0..n).map(|q| self.st.tm(Tm::Sg(SgK::Lift(q as u32), b, sg.to_vec()))).collect())
    }
}

impl Checker {
    /// debug printer: heads with their non-object arguments, named subterms
    pub(crate) fn abc_pn(&mut self, t: TmId, names: &mut Vec<(TmId, String)>, defs: &mut Vec<String>, depth: usize) -> String {
        if let Some((_, n)) = names.iter().find(|(x, _)| *x == t) {
            return n.clone();
        }
        if depth > 40 {
            return "…".into();
        }
        match self.st.tmd(t).clone() {
            Tm::Coh(h, a) => {
                let hn = self.st.head_names.get(&h).cloned().unwrap_or_else(|| "coh".into());
                let mut parts = vec![];
                for x in a.iter() {
                    let keep = match self.infer(*x) { Ok(ty) => !matches!(self.st.tyd(ty), Ty::Star), Err(_) => true };
                    if keep {
                        parts.push(self.abc_pn(*x, names, defs, depth + 1));
                    }
                }
                format!("{}({})", hn, parts.join(", "))
            }
            Tm::Sg(..) | Tm::Lam(..) | Tm::Pi(..) | Tm::LamC(..) => {
                let s = self.ppr(t);
                let hd: String = s.chars().take_while(|c| *c != '[' && *c != '(').collect();
                let n = format!("{}#{}", hd, names.len());
                names.push((t, n.clone()));
                let body = if let Tm::Sg(_, _, a) = self.st.tmd(t).clone() {
                    let mut ps: Vec<String> = vec![];
                    for x in a.iter() {
                        let keep = match self.infer(*x) { Ok(ty) => !matches!(self.st.tyd(ty), Ty::Star), Err(_) => true };
                        if keep { ps.push(self.abc_pn(*x, names, defs, depth + 1)); }
                    }
                    format!("{}({})", hd, ps.join(", "))
                } else {
                    s.chars().take(200).collect()
                };
                defs.push(format!("{} := {}", n, body));
                n
            }
            _ => {
                let s = self.ppr(t);
                s.chars().take(80).collect()
            }
        }
    }
}

impl Checker {
    /// MVK : mv(x; ka, kb) ≡ mv(x; ka′, kb′) from A : ka ≡ ka′, B : kb ≡ kb′
    pub(crate) fn abc_mvk(&mut self, x: TmId, a: TmId, b: TmId) -> R<TmId> {
        let (_, ka, ka2) = self.eq_ends(a)?;
        let (_, kb, kb2) = self.eq_ends(b)?;
        let (mt, f, f2) = self.eq_ends(ka)?;
        let (_, g, g2) = self.eq_ends(kb)?;
        let (ins, out) = self.io(mt)?;
        let n = ins.len();
        let h = self.mf_head(&format!("abc_mvk{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let f = gn.v(ck, "f", mt);
            let f2 = gn.v(ck, "f2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f, f2));
            let ka = gn.v(ck, "ka", t);
            let ka2 = gn.v(ck, "ka2", t);
            let tt = ck.eqv_of(ka, ka2)?;
            let a = gn.v(ck, "A", tt);
            let g = gn.v(ck, "g", mt);
            let g2 = gn.v(ck, "g2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, g, g2));
            let kb = gn.v(ck, "kb", t);
            let kb2 = gn.v(ck, "kb2", t);
            let tt = ck.eqv_of(kb, kb2)?;
            let b = gn.v(ck, "B", tt);
            let _ = (a, b);
            let xt = ck.st.arr(mt, f, g);
            let x = gn.v(ck, "x", xt);
            let l = ck.mv(x, ka, kb)?;
            let r = ck.mv(x, ka2, kb2)?;
            ck.eqv_of(l, r)
        })?;
        let mut args = ins;
        args.extend([out, f, f2, ka, ka2, a, g, g2, kb, kb2, b, x]);
        self.coh_at(h, args)
    }

    /// MV2K : mv2(kf, kg, ks, kt; m) ≡ mv2(kf′, kg′, MVK_s⁻¹ ; ks, MVK_t⁻¹ ; kt; m)
    /// from A : kf ≡ kf′, B : kg ≡ kg′
    pub(crate) fn abc_mv2k(&mut self, kf: TmId, kg: TmId, ks: TmId, kt: TmId, m: TmId, a: TmId, b: TmId) -> R<TmId> {
        let args0 = self.mv2_args(kf, kg, ks, kt, m)?;
        let n = args0.len() - 14;
        let h = self.mf_head(&format!("abc_mv2k{}", n), &mut |ck, gn| {
            let v = ck.mv2_ctx(gn, n)?;
            let (kf, kg, ks, kt, m) = (v[0], v[1], v[2], v[3], v[4]);
            let kft = ck.infer(kf)?;
            let kf2 = gn.v(ck, "kf2", kft);
            let tt = ck.eqv_of(kf, kf2)?;
            let a = gn.v(ck, "A", tt);
            let kgt = ck.infer(kg)?;
            let kg2 = gn.v(ck, "kg2", kgt);
            let tt = ck.eqv_of(kg, kg2)?;
            let b = gn.v(ck, "B", tt);
            let l = ck.mv2_at(kf, kg, ks, kt, m)?;
            let (_, s, t) = ck.cell_of(m)?;
            let ms = ck.abc_mvk(s, a, b)?;
            let mt_ = ck.abc_mvk(t, a, b)?;
            let ms = ck.mf_esym(ms)?;
            let mt_ = ck.mf_esym(mt_)?;
            let ks2 = ck.mf_etr(ms, ks)?;
            let kt2 = ck.mf_etr(mt_, kt)?;
            let r = ck.mv2_at(kf2, kg2, ks2, kt2, m)?;
            ck.eqv_of(l, r)
        })?;
        let (_, _, kf2) = self.eq_ends(a)?;
        let (_, _, kg2) = self.eq_ends(b)?;
        let mut args = args0;
        args.extend([kf2, a, kg2, b]);
        self.coh_at(h, args)
    }
}

impl Checker {
    /// MVE : mv(s; e⁻¹, kb) ≡ comp3(|e|, s, |kb|) for e : f₂ ≡ f, kb : g ≡ g₂, s : f → g
    pub(crate) fn abc_mve(&mut self, s: TmId, e: TmId, kb: TmId) -> R<TmId> {
        let (mt, f2, f) = self.eq_ends(e)?;
        let (_, g, g2) = self.eq_ends(kb)?;
        let (ins, out) = self.io(mt)?;
        let n = ins.len();
        let h = self.mf_head(&format!("abc_mve{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let f2 = gn.v(ck, "f2", mt);
            let f = gn.v(ck, "f", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f2, f));
            let e = gn.v(ck, "e", t);
            let g = gn.v(ck, "g", mt);
            let g2 = gn.v(ck, "g2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, g, g2));
            let kb = gn.v(ck, "kb", t);
            let st = ck.st.arr(mt, f, g);
            let s = gn.v(ck, "s", st);
            let es = ck.esym1(e)?;
            let l = ck.mv(s, es, kb)?;
            let ae = ck.coh_abs(e)?;
            let ak = ck.coh_abs(kb)?;
            let r = ck.comp3(ae, s, ak)?;
            ck.eqv_of(l, r)
        })?;
        let mut args = ins;
        args.extend([out, f2, f, e, g, g2, kb, s]);
        self.coh_at(h, args)
    }

    /// GC : comp3(a, s, |kb|) ; |kb⁻¹| ≡ a ; s
    pub(crate) fn abc_gc(&mut self, a: TmId, s: TmId, kb: TmId) -> R<TmId> {
        let (_, f2, f) = { let t = self.infer(a)?; self.arr_parts(t, "GC")? };
        let (mt, g, g2) = self.eq_ends(kb)?;
        let (ins, out) = self.io(mt)?;
        let n = ins.len();
        let h = self.mf_head(&format!("abc_gc{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let f2 = gn.v(ck, "f2", mt);
            let f = gn.v(ck, "f", mt);
            let at = ck.st.arr(mt, f2, f);
            let a = gn.v(ck, "a", at);
            let g = gn.v(ck, "g", mt);
            let g2 = gn.v(ck, "g2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, g, g2));
            let kb = gn.v(ck, "kb", t);
            let st = ck.st.arr(mt, f, g);
            let s = gn.v(ck, "s", st);
            let ak = ck.coh_abs(kb)?;
            let x = ck.comp3(a, s, ak)?;
            let ks = ck.esym1(kb)?;
            let aks = ck.coh_abs(ks)?;
            let l = ck.comp(x, aks)?;
            let r = ck.comp(a, s)?;
            ck.eqv_of(l, r)
        })?;
        let mut args = ins;
        args.extend([out, f2, f, a, g, g2, kb, s]);
        self.coh_at(h, args)
    }

    /// XS : s₂ ; |kb⁻¹| ≡ |e| ; s from ks : mv(s; e⁻¹, kb) ≡ s₂
    pub(crate) fn abc_xs(&mut self, e: TmId, kb: TmId, ks: TmId) -> R<TmId> {
        let (_, ml, _) = self.eq_ends(ks)?;
        let Tm::Coh(_, ma) = self.st.tmd(ml).clone() else { return Err("XS: ks's left end".into()) };
        let s = *ma.last().unwrap();
        let kbs = self.esym1(kb)?;
        let akbs = self.coh_abs(kbs)?;
        let kss = self.mf_esym(ks)?;
        let x1 = self.ac_vwr(kss, akbs)?;
        let mve = self.abc_mve(s, e, kb)?;
        let x2 = self.ac_vwr(mve, akbs)?;
        let ae = self.coh_abs(e)?;
        let x3 = self.abc_gc(ae, s, kb)?;
        self.mf_chain(vec![x1, x2, x3])
    }

    /// XT : |e| ; t ≡ t₂ ; |kb⁻¹| from kt : mv(t; e⁻¹, kb) ≡ t₂
    pub(crate) fn abc_xt(&mut self, e: TmId, kb: TmId, kt: TmId) -> R<TmId> {
        let (_, ml, _) = self.eq_ends(kt)?;
        let Tm::Coh(_, ma) = self.st.tmd(ml).clone() else { return Err("XT: kt's left end".into()) };
        let t = *ma.last().unwrap();
        let kbs = self.esym1(kb)?;
        let akbs = self.coh_abs(kbs)?;
        let ae = self.coh_abs(e)?;
        let x3 = self.abc_gc(ae, t, kb)?;
        let x3 = self.mf_esym(x3)?;
        let mve = self.abc_mve(t, e, kb)?;
        let x2 = self.ac_vwr(mve, akbs)?;
        let x2 = self.mf_esym(x2)?;
        let x1 = self.ac_vwr(kt, akbs)?;
        self.mf_chain(vec![x3, x2, x1])
    }

    /// MV2X : wr3v(mv2(kf, kb, ks, kt; m), |kb⁻¹|) ≡ |XS| ; (wl3(|kf⁻¹|, m) ; |XT|)
    /// (XS, XT at e := kf⁻¹)
    pub(crate) fn abc_mv2x(&mut self, kf: TmId, kb: TmId, ks: TmId, kt: TmId, m: TmId) -> R<TmId> {
        self.betacl_lib()?;
        let args0 = self.mv2_args(kf, kb, ks, kt, m)?;
        let n = args0.len() - 14;
        let h = self.mf_head(&format!("abc_mv2x{}", n), &mut |ck, gn| {
            let v = ck.mv2_ctx(gn, n)?;
            let (kf, kb, ks, kt, m) = (v[0], v[1], v[2], v[3], v[4]);
            let x = ck.mv2_at(kf, kb, ks, kt, m)?;
            let kbs = ck.esym1(kb)?;
            let akbs = ck.coh_abs(kbs)?;
            let l = ck.lib_app("bcl_wr3v", &[x, akbs])?;
            let e = ck.esym1(kf)?;
            let (ks2, kt2) = ck.abc_kss(e, kb, ks, kt)?;
            let xs = ck.abc_xs(e, kb, ks2)?;
            let xt = ck.abc_xt(e, kb, kt2)?;
            let axs = ck.coh_abs(xs)?;
            let axt = ck.coh_abs(xt)?;
            let ae = ck.coh_abs(e)?;
            let w = ck.lib_app("bcl_wl3", &[ae, m])?;
            let r1 = ck.comp(w, axt)?;
            let r = ck.comp(axs, r1)?;
            ck.eqv_of(l, r)
        })?;
        self.coh_at(h, args0)
    }

    /// ks, kt restated over e⁻¹ for e := kf⁻¹: mv(s; kf, kb) ≡ mv(s; e⁻¹, kb) by
    /// MVK along kf ≡ e⁻¹⁻¹
    pub(crate) fn abc_kss(&mut self, e: TmId, kb: TmId, ks: TmId, kt: TmId) -> R<(TmId, TmId)> {
        let (_, kf, _) = self.eq_ends(e).map(|(a, _, _)| (a, 0, 0)).and_then(|_| { let kf = self.esym_arg_pub(e)?; Ok((0, kf, 0)) })?;
        let es = self.esym1(e)?;
        let a = self.abc_ess(kf)?;
        let rb = self.refl_any(kb)?;
        let (_, ml, _) = self.eq_ends(ks)?;
        let Tm::Coh(_, ma) = self.st.tmd(ml).clone() else { return Err("KSS".into()) };
        let s = *ma.last().unwrap();
        let (_, ml, _) = self.eq_ends(kt)?;
        let Tm::Coh(_, ma) = self.st.tmd(ml).clone() else { return Err("KSS".into()) };
        let t = *ma.last().unwrap();
        let _ = es;
        let ms = self.abc_mvk(s, a, rb)?;
        let mt = self.abc_mvk(t, a, rb)?;
        let ms = self.mf_esym(ms)?;
        let mt = self.mf_esym(mt)?;
        Ok((self.mf_etr(ms, ks)?, self.mf_etr(mt, kt)?))
    }

    /// ESS : k ≡ (k⁻¹)⁻¹ for k : f ≡ g between maps
    pub(crate) fn abc_ess(&mut self, k: TmId) -> R<TmId> {
        let (mt, f, g) = self.eq_ends(k)?;
        let (ins, out) = self.io(mt)?;
        let n = ins.len();
        let h = self.mf_head(&format!("abc_ess{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let f = gn.v(ck, "f", mt);
            let g = gn.v(ck, "g", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f, g));
            let k = gn.v(ck, "k", t);
            let a = ck.esym1(k)?;
            let b = ck.esym1(a)?;
            ck.eqv_of(k, b)
        })?;
        let mut args = ins;
        args.extend([out, f, g, k]);
        self.coh_at(h, args)
    }
}

/// heads that turn ≡'s between 2-cells into 3-cells and back (path_A's prefix
/// and path_B's suffix as ≡ forms)
impl Checker {
    /// objects P, Q and 1-cells u, v : P → Q; returns the type of 2-cells u ⇒ v
    fn abc_h2(&mut self, gn: &mut crate::grpd::Gen) -> TyId {
        let s = self.st.star;
        let p = gn.v(self, "P", s);
        let q = gn.v(self, "Q", s);
        let mt = self.st.arr(s, p, q);
        let u = gn.v(self, "u", mt);
        let v = gn.v(self, "v", mt);
        self.st.arr(mt, u, v)
    }
    fn abc_h2_args(&mut self, x: TmId) -> R<Vec<TmId>> {
        let t = self.infer(x)?;
        let (mt, u, v) = self.arr_parts(t, "2-cell")?;
        let (_, p, q) = self.arr_parts(mt, "2-cell")?;
        Ok(vec![p, q, u, v])
    }

    /// |a ; b| ≡ |a| ; |b| for a : f ≡ g, b : g ≡ h between 2-cells
    pub(crate) fn abc_abs_etr2(&mut self, a: TmId, b: TmId) -> R<TmId> {
        let hd = self.mf_head("abc_abs_etr2", &mut |ck, gn| {
            let ct = ck.abc_h2(gn);
            let f = gn.v(ck, "f", ct);
            let g = gn.v(ck, "g", ct);
            let t = ck.st.ty(Ty::Eqv(ct, f, g));
            let a = gn.v(ck, "a", t);
            let h = gn.v(ck, "h", ct);
            let t = ck.st.ty(Ty::Eqv(ct, g, h));
            let b = gn.v(ck, "b", t);
            let ab = ck.etr_any(a, b)?;
            let l = ck.coh_abs(ab)?;
            let aa = ck.coh_abs(a)?;
            let ba = ck.coh_abs(b)?;
            let r = ck.comp(aa, ba)?;
            ck.eqv_of(l, r)
        })?;
        let (_, f, g) = self.eq_ends(a)?;
        let (_, _, h) = self.eq_ends(b)?;
        let mut args = self.abc_h2_args(f)?;
        args.extend([f, g, a, h, b]);
        self.coh_at(hd, args)
    }

    /// x ; y ≡ x′ ; y′ for 3-cells, from X : x ≡ x′ and Y : y ≡ y′
    pub(crate) fn abc_cong3(&mut self, xe: TmId, ye: TmId) -> R<TmId> {
        let hd = self.mf_head("abc_cong3", &mut |ck, gn| {
            let ct = ck.abc_h2(gn);
            let f = gn.v(ck, "f", ct);
            let g = gn.v(ck, "g", ct);
            let fg = ck.st.arr(ct, f, g);
            let x = gn.v(ck, "x", fg);
            let x2 = gn.v(ck, "x2", fg);
            let t = ck.st.ty(Ty::Eqv(fg, x, x2));
            gn.v(ck, "X", t);
            let h = gn.v(ck, "h", ct);
            let gh = ck.st.arr(ct, g, h);
            let y = gn.v(ck, "y", gh);
            let y2 = gn.v(ck, "y2", gh);
            let t = ck.st.ty(Ty::Eqv(gh, y, y2));
            gn.v(ck, "Y", t);
            let l = ck.comp(x, y)?;
            let r = ck.comp(x2, y2)?;
            ck.eqv_of(l, r)
        })?;
        let (_, x, x2) = self.eq_ends(xe)?;
        let (_, y, y2) = self.eq_ends(ye)?;
        let (_, f, g) = self.cell_of(x)?;
        let (_, _, h) = self.cell_of(y)?;
        let mut args = self.abc_h2_args(f)?;
        args.extend([f, g, x, x2, xe, h, y, y2, ye]);
        self.coh_at(hd, args)
    }

    /// the right-nested ≡ chain etr(a₁, etr(a₂, …)) and |it| ≡ |a₁| ; (|a₂| ; …)
    pub(crate) fn abc_rchain_abs(&mut self, parts: &[TmId]) -> R<(TmId, TmId)> {
        if parts.len() == 1 {
            let a = self.coh_abs(parts[0])?;
            return Ok((parts[0], self.refl_any(a)?));
        }
        let (rest, rabs) = self.abc_rchain_abs(&parts[1..])?;
        let e = self.etr_any(parts[0], rest)?;
        let s1 = self.abc_abs_etr2(parts[0], rest)?;
        let a0 = self.coh_abs(parts[0])?;
        let r0 = self.refl_any(a0)?;
        let s2 = self.abc_cong3(r0, rabs)?;
        Ok((e, self.mf_etr(s1, s2)?))
    }

    /// right-nested composite of 3-cells
    pub(crate) fn abc_rnest(&mut self, xs: &[TmId]) -> R<TmId> {
        let mut acc = *xs.last().ok_or("rnest of nothing")?;
        for x in xs[..xs.len() - 1].iter().rev() {
            acc = self.comp(*x, acc)?;
        }
        Ok(acc)
    }

    /// rnest(xs) ≡ rnest(ys) from Eᵢ : xᵢ ≡ yᵢ
    pub(crate) fn abc_rnest_cong(&mut self, es: &[TmId]) -> R<TmId> {
        if es.len() == 1 {
            return Ok(es[0]);
        }
        let r = self.abc_rnest_cong(&es[1..])?;
        self.abc_cong3(es[0], r)
    }
}

/// generic companions of the betaC library heads: the ≡ form of a coherence
/// (E), |E| ≡ the 3-cell (A), the ≡ congruence that replaces the 3-cell
/// argument m : u ⇛ v by X : u ≡ v (C), |C(X)| ≡ the head at m := |X| (CA), and
/// congruence of the head in m (M)
impl Checker {
    /// mode 0: the lib context; mode 1: m replaced by X : u ≡ v; mode 2: m, m′, M : m ≡ m′
    fn abc_lib_vars(&mut self, gn: &mut crate::grpd::Gen, name: &'static str, mode: u8) -> R<(Vec<TmId>, Option<usize>, Option<TmId>)> {
        let h = self.canon[name];
        let hd = self.st.heads.get(h).clone();
        let es = self.st.ctxs.get(hd.ctx).clone();
        let mut vars: Vec<TmId> = vec![];
        let mut midx = None;
        let mut extra = None;
        for (i, en) in es.iter().enumerate() {
            let ty = self.st.inst_ty(en.ty, &vars);
            let is_m = self.st.ty_dim(ty) == 3;
            if is_m {
                midx = Some(i);
            }
            let ty = if is_m && mode == 1 {
                let Ty::Arr(b, u, v) = self.st.tyd(ty).clone() else { return Err("lib: m".into()) };
                self.st.ty(Ty::Eqv(b, u, v))
            } else {
                ty
            };
            let x = gn.v(self, &format!("e{}", i), ty);
            vars.push(x);
            if is_m && mode == 2 {
                let m2 = gn.v(self, "m2", ty);
                let t = self.st.ty(Ty::Eqv(ty, x, m2));
                gn.v(self, "M", t);
                extra = Some(m2);
            }
        }
        Ok((vars, midx, extra))
    }

    fn abc_lib_ty(&mut self, name: &'static str, vars: &[TmId]) -> R<(TmId, TmId)> {
        let h = self.canon[name];
        let hd = self.st.heads.get(h).clone();
        let ty = self.st.inst_ty(hd.ty, vars);
        let Ty::Arr(_, l, r) = self.st.tyd(ty).clone() else { return Err("lib type".into()) };
        Ok((l, r))
    }

    fn abc_lib_args(&mut self, t: TmId) -> R<Vec<TmId>> {
        let Tm::Coh(_, a) = self.st.tmd(t).clone() else { return Err("lib instance".into()) };
        Ok(a)
    }

    /// E : l ≡ r for the library coherence instance t
    pub(crate) fn abc_lib_e(&mut self, name: &'static str, t: TmId) -> R<TmId> {
        let hn = format!("abc_libE_{}", name);
        let hd = self.mf_head(&hn, &mut |ck, gn| {
            let (vars, _, _) = ck.abc_lib_vars(gn, name, 0)?;
            let (l, r) = ck.abc_lib_ty(name, &vars)?;
            ck.eqv_of(l, r)
        })?;
        let a = self.abc_lib_args(t)?;
        self.coh_at(hd, a)
    }

    /// A : |E(t)| ≡ t
    pub(crate) fn abc_lib_a(&mut self, name: &'static str, t: TmId) -> R<TmId> {
        let hn = format!("abc_libA_{}", name);
        let hd = self.mf_head(&hn, &mut |ck, gn| {
            let (vars, _, _) = ck.abc_lib_vars(gn, name, 0)?;
            let h = ck.canon[name];
            let lt = ck.st.tm(Tm::Coh(h, vars.clone()));
            let e = ck.abc_lib_e(name, lt)?;
            let ae = ck.coh_abs(e)?;
            ck.eqv_of(ae, lt)
        })?;
        let a = self.abc_lib_args(t)?;
        self.coh_at(hd, a)
    }

    /// C(X) : l ≡ r of the instance t with its m replaced by X : u ≡ v
    pub(crate) fn abc_lib_c(&mut self, name: &'static str, t: TmId, x: TmId) -> R<TmId> {
        let hn = format!("abc_libC_{}", name);
        let hd = self.mf_head(&hn, &mut |ck, gn| {
            let (vars, _, _) = ck.abc_lib_vars(gn, name, 1)?;
            let (l, r) = ck.abc_lib_ty(name, &vars)?;
            ck.eqv_of(l, r)
        })?;
        let mut a = self.abc_lib_args(t)?;
        let mi = self.abc_lib_midx(name)?;
        a[mi] = x;
        self.coh_at(hd, a)
    }

    fn abc_lib_midx(&mut self, name: &'static str) -> R<usize> {
        let h = self.canon[name];
        let hd = self.st.heads.get(h).clone();
        let es = self.st.ctxs.get(hd.ctx).clone();
        let mut vars: Vec<TmId> = vec![];
        let g = self.head_gens_pub(h);
        let _ = &mut vars;
        for (i, en) in es.iter().enumerate() {
            let ty = self.st.inst_ty(en.ty, &g);
            if self.st.ty_dim(ty) == 3 {
                return Ok(i);
            }
        }
        Err("lib: no 3-cell argument".into())
    }

    /// CA : |C(X)| ≡ t at m := |X|
    pub(crate) fn abc_lib_ca(&mut self, name: &'static str, t: TmId, x: TmId) -> R<TmId> {
        let hn = format!("abc_libCA_{}", name);
        let hd = self.mf_head(&hn, &mut |ck, gn| {
            let (vars, mi, _) = ck.abc_lib_vars(gn, name, 1)?;
            let mi = mi.ok_or("lib CA")?;
            let h = ck.canon[name];
            let xv = vars[mi];
            let mut v2 = vars.clone();
            v2[mi] = ck.coh_abs(xv)?;
            let lt = ck.st.tm(Tm::Coh(h, v2.clone()));
            ck.infer(lt)?;
            let lt0 = ck.st.tm(Tm::Coh(h, v2));
            let c = ck.abc_lib_c(name, lt0, xv)?;
            let ac = ck.coh_abs(c)?;
            ck.eqv_of(ac, lt)
        })?;
        let mut a = self.abc_lib_args(t)?;
        let mi = self.abc_lib_midx(name)?;
        a[mi] = x;
        self.coh_at(hd, a)
    }

    /// M : t ≡ t[m := m′] from M : m ≡ m′
    pub(crate) fn abc_lib_m(&mut self, name: &'static str, t: TmId, me: TmId) -> R<TmId> {
        let hn = format!("abc_libM_{}", name);
        let hd = self.mf_head(&hn, &mut |ck, gn| {
            let (vars, mi, m2) = ck.abc_lib_vars(gn, name, 2)?;
            let (mi, m2) = (mi.ok_or("lib M")?, m2.ok_or("lib M")?);
            let h = ck.canon[name];
            let l = ck.st.tm(Tm::Coh(h, vars.clone()));
            let mut v2 = vars.clone();
            v2[mi] = m2;
            let r = ck.st.tm(Tm::Coh(h, v2));
            ck.eqv_of(l, r)
        })?;
        let a0 = self.abc_lib_args(t)?;
        let mi = self.abc_lib_midx(name)?;
        let (_, _, m2) = self.eq_ends(me)?;
        let mut a = a0[..=mi].to_vec();
        a.extend([m2, me]);
        a.extend_from_slice(&a0[mi + 1..]);
        self.coh_at(hd, a)
    }
}

impl Checker {
    /// Ξ_Q : Z ≡ β_c(y) ; (c_g ; (m_x ▹ θ)) (right-nested ≡ chain) and |Ξ_Q| ≡ Q,
    /// Q := q₁ ; (q₂ ; … ; q₇), path_A without its last factor
    pub(crate) fn abc_xiq(&mut self, b: BrepId, w: TmId, c: &[TmId], c2: &[TmId], m: &[TmId], g: usize) -> R<(TmId, TmId, TmId)> {
        self.betacl_lib()?;
        let (xi, yi, theta) = self.ac_arrow_ends(b, g)?;
        let bu = self.sig_upsilon(b)?;
        let (pif, pix) = (bu[g], bu[xi]);
        let mut sg1 = vec![w];
        sg1.extend_from_slice(c);
        let mut sg2 = vec![w];
        sg2.extend_from_slice(c2);
        let l1 = self.st.tm(Tm::Sg(SgK::Lift(0), b, sg1.clone()));
        let l2 = self.st.tm(Tm::Sg(SgK::Lift(0), b, sg2.clone()));
        let aa = self.ac_lamc(b, w, c, c2, m)?;
        let e = self.cone_beta_eq(b, &sg2, xi)?; self.slots.insert("BX2", e);
        let b2x = self.coh_abs(e)?;
        let e = self.cone_beta_eq(b, &sg1, xi)?; self.slots.insert("BX1", e);
        let b1x = self.coh_abs(e)?;
        let e = self.cone_beta_eq(b, &sg1, yi)?; self.slots.insert("BY1", e);
        let b1y = self.coh_abs(e)?;
        let bb = self.ac_beta_arrow(b, &sg1, g)?;
        let b1f = self.coh_abs(bb)?;
        let chx = self.ac_betac_leg(b, w, c, c2, m, xi)?;
        let bcx = self.coh_abs(chx)?;
        let mx = m[xi - 1];
        let c1f = c[g - 1];
        let l1pif = self.whisk_l(l1, pif)?;
        let a2 = self.assoc_r(l2, pix, theta)?;
        let a1 = self.assoc_r(l1, pix, theta)?;
        let b2xt = self.whisk_r(b2x, theta)?;
        let b1xt = self.whisk_r(b1x, theta)?;
        let mxt = self.whisk_r(mx, theta)?;
        let pxt = self.comp(pix, theta)?;
        let aapxt = self.whisk_r(aa, pxt)?;
        let q1 = self.lib_app("bcl_brk2", &[l1pif, aapxt, a2, b2xt])?;
        let an = self.lib_app("bcl_anat", &[aa, pix, theta])?;
        let q2 = self.lib_app("bcl_mid3", &[l1pif, an, b2xt])?;
        let aapx = self.whisk_r(aa, pix)?;
        let aapxt2 = self.whisk_r(aapx, theta)?;
        let q3 = self.lib_app("bcl_brk3", &[l1pif, a1, aapxt2, b2xt])?;
        let w1 = self.lib_app("bcl_wrv'", &[aapx, b2x, theta])?;
        let w2 = self.lib_app("bcl_wr3", &[bcx, theta])?;
        let w3 = self.lib_app("bcl_wrv", &[b1x, mx, theta])?;
        let ww = self.abc_rnest(&[w1, w2, w3])?;
        let q4 = self.lib_app("bcl_lst3", &[l1pif, a1, ww])?;
        let q5 = self.lib_app("bcl_brk4", &[l1pif, a1, b1xt, mxt])?;
        let q6 = self.lib_app("bcl_wr3v", &[b1f, mxt])?;
        let q7 = self.lib_app("bcl_va'", &[b1y, c1f, mxt])?;
        let qq = self.abc_rnest(&[q1, q2, q3, q4, q5, q6, q7])?;
        // the ≡ form
        let x1 = self.abc_lib_e("bcl_brk2", q1)?;
        let a1e = self.abc_lib_a("bcl_brk2", q1)?;
        let ane = self.abc_lib_e("bcl_anat", an)?;
        let x2 = self.abc_lib_c("bcl_mid3", q2, ane)?;
        let a2e = {
            let ca = self.abc_lib_ca("bcl_mid3", q2, ane)?;
            let (_, _, r) = self.eq_ends(ca)?;
            let aa_ = self.abc_lib_a("bcl_anat", an)?;
            let mm = self.abc_lib_m("bcl_mid3", r, aa_)?;
            self.mf_etr(ca, mm)?
        };
        let x3 = self.abc_lib_e("bcl_brk3", q3)?;
        let a3e = self.abc_lib_a("bcl_brk3", q3)?;
        let we1 = self.abc_lib_e("bcl_wrv'", w1)?;
        let we2 = self.abc_lib_c("bcl_wr3", w2, chx)?;
        let we3 = self.abc_lib_e("bcl_wrv", w3)?;
        let (wwe, wwa) = self.abc_rchain_abs(&[we1, we2, we3])?;
        let wa1 = self.abc_lib_a("bcl_wrv'", w1)?;
        let wa2 = self.abc_lib_ca("bcl_wr3", w2, chx)?;
        let wa3 = self.abc_lib_a("bcl_wrv", w3)?;
        let wc = self.abc_rnest_cong(&[wa1, wa2, wa3])?;
        let wwa = self.mf_etr(wwa, wc)?;
        let x4 = self.abc_lib_c("bcl_lst3", q4, wwe)?;
        let a4e = {
            let ca = self.abc_lib_ca("bcl_lst3", q4, wwe)?;
            let (_, _, r) = self.eq_ends(ca)?;
            let mm = self.abc_lib_m("bcl_lst3", r, wwa)?;
            self.mf_etr(ca, mm)?
        };
        let x5 = self.abc_lib_e("bcl_brk4", q5)?;
        let a5e = self.abc_lib_a("bcl_brk4", q5)?;
        let x6 = self.abc_lib_c("bcl_wr3v", q6, bb)?;
        let a6e = self.abc_lib_ca("bcl_wr3v", q6, bb)?;
        let x7 = self.abc_lib_e("bcl_va'", q7)?;
        let a7e = self.abc_lib_a("bcl_va'", q7)?;
        let (xiq, ra) = self.abc_rchain_abs(&[x1, x2, x3, x4, x5, x6, x7])?;
        let rc = self.abc_rnest_cong(&[a1e, a2e, a3e, a4e, a5e, a6e, a7e])?;
        let pf = self.mf_etr(ra, rc)?;
        Ok((xiq, pf, qq))
    }
}

#[derive(Clone, Debug)]
pub(crate) enum Br {
    L(usize),
    C(Box<Br>, Box<Br>),
}

impl Br {
    pub(crate) fn rn(lo: usize, hi: usize) -> Br {
        if hi - lo == 1 { Br::L(lo) } else { Br::C(Box::new(Br::L(lo)), Box::new(Br::rn(lo + 1, hi))) }
    }
    pub(crate) fn c(a: Br, b: Br) -> Br {
        Br::C(Box::new(a), Box::new(b))
    }
}

impl Checker {
    fn abc_br_build(&mut self, xs: &[TmId], t: &Br) -> R<TmId> {
        match t {
            Br::L(i) => Ok(xs[*i]),
            Br::C(a, b) => {
                let x = self.abc_br_build(xs, a)?;
                let y = self.abc_br_build(xs, b)?;
                self.comp(x, y)
            }
        }
    }

    /// t₁(xs) ≡ t₂(xs) for a chain of 3-cells xs and two bracketings
    pub(crate) fn abc_assoc3(&mut self, xs: &[TmId], t1: &Br, t2: &Br) -> R<TmId> {
        let n = xs.len();
        let key = format!("abc_assoc3_{}_{:?}_{:?}", n, t1, t2);
        let (t1c, t2c) = (t1.clone(), t2.clone());
        let hd = self.mf_head(&key, &mut |ck, gn| {
            let ct = ck.abc_h2(gn);
            let mut cur = gn.v(ck, "f0", ct);
            let mut cells = vec![];
            for i in 0..n {
                let nx = gn.v(ck, &format!("f{}", i + 1), ct);
                let t = ck.st.arr(ct, cur, nx);
                cells.push(gn.v(ck, &format!("a{}", i), t));
                cur = nx;
            }
            let l = ck.abc_br_build(&cells, &t1c)?;
            let r = ck.abc_br_build(&cells, &t2c)?;
            ck.eqv_of(l, r)
        })?;
        let (_, f0, _) = self.cell_of(xs[0])?;
        let mut args = self.abc_h2_args(f0)?;
        args.push(f0);
        for &x in xs {
            let (_, _, y) = self.cell_of(x)?;
            args.push(y);
            args.push(x);
        }
        self.coh_at(hd, args)
    }

    fn abc_ebr_build(&mut self, xs: &[TmId], t: &Br) -> R<TmId> {
        match t {
            Br::L(i) => Ok(xs[*i]),
            Br::C(a, b) => {
                let x = self.abc_ebr_build(xs, a)?;
                let y = self.abc_ebr_build(xs, b)?;
                self.mf_etr(x, y)
            }
        }
    }

    /// t₁(xs) ≡ t₂(xs) for a chain of ≡'s between 2-cells and two bracketings
    pub(crate) fn abc_eassoc(&mut self, xs: &[TmId], t1: &Br, t2: &Br) -> R<TmId> {
        let n = xs.len();
        let key = format!("abc_eassoc_{}_{:?}_{:?}", n, t1, t2);
        let (t1c, t2c) = (t1.clone(), t2.clone());
        let hd = self.mf_head(&key, &mut |ck, gn| {
            let ct = ck.abc_h2(gn);
            let mut cur = gn.v(ck, "f0", ct);
            let mut es = vec![];
            for i in 0..n {
                let nx = gn.v(ck, &format!("f{}", i + 1), ct);
                let t = ck.st.ty(Ty::Eqv(ct, cur, nx));
                es.push(gn.v(ck, &format!("e{}", i), t));
                cur = nx;
            }
            let l = ck.abc_ebr_build(&es, &t1c)?;
            let r = ck.abc_ebr_build(&es, &t2c)?;
            ck.eqv_of(l, r)
        })?;
        let (_, f0, _) = self.eq_ends(xs[0])?;
        let mut args = self.abc_h2_args(f0)?;
        args.push(f0);
        for &x in xs {
            let (_, _, y) = self.eq_ends(x)?;
            args.push(y);
            args.push(x);
        }
        self.coh_at(hd, args)
    }

    /// ABSC : |k| ≡ |k′| from K : k ≡ k′ (k between 2-cells)
    pub(crate) fn abc_absc(&mut self, ke: TmId) -> R<TmId> {
        let hd = self.mf_head("abc_absc", &mut |ck, gn| {
            let ct = ck.abc_h2(gn);
            let f = gn.v(ck, "f", ct);
            let g = gn.v(ck, "g", ct);
            let t = ck.st.ty(Ty::Eqv(ct, f, g));
            let k = gn.v(ck, "k", t);
            let k2 = gn.v(ck, "k2", t);
            let tt = ck.eqv_of(k, k2)?;
            gn.v(ck, "K", tt);
            let l = ck.coh_abs(k)?;
            let r = ck.coh_abs(k2)?;
            ck.eqv_of(l, r)
        })?;
        let (_, k, k2) = self.eq_ends(ke)?;
        let (_, f, g) = self.eq_ends(k)?;
        let mut args = self.abc_h2_args(f)?;
        args.extend([f, g, k, k2, ke]);
        self.coh_at(hd, args)
    }

    /// ABSC for k between 1-cells (maps): |k| ≡ |k′| from K : k ≡ k′
    pub(crate) fn abc_absc1(&mut self, ke: TmId) -> R<TmId> {
        let (_, k, k2) = self.eq_ends(ke)?;
        let (mt, f, g) = self.eq_ends(k)?;
        let (ins, out) = self.io(mt)?;
        let n = ins.len();
        let hd = self.mf_head(&format!("abc_absc1_{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let f = gn.v(ck, "f", mt);
            let g = gn.v(ck, "g", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f, g));
            let k = gn.v(ck, "k", t);
            let k2 = gn.v(ck, "k2", t);
            let tt = ck.eqv_of(k, k2)?;
            gn.v(ck, "K", tt);
            let l = ck.coh_abs(k)?;
            let r = ck.coh_abs(k2)?;
            ck.eqv_of(l, r)
        })?;
        let mut args = ins;
        args.extend([out, f, g, k, k2, ke]);
        self.coh_at(hd, args)
    }

    /// WLC : wl3(a, m) ≡ |a;s ≡ a′;s| ; (wl3(a′, m) ; |a′;t ≡ a;t|) from A : a ≡ a′
    /// (the whiskering ≡'s are ac_vwr(A, s) and its inverse at t)
    pub(crate) fn abc_wlc(&mut self, ae: TmId, m: TmId) -> R<TmId> {
        self.betacl_lib()?;
        let hd = self.mf_head("abc_wlc", &mut |ck, gn| {
            let s = ck.st.star;
            let x = gn.v(ck, "x", s);
            let y = gn.v(ck, "y", s);
            let xy = ck.st.arr(s, x, y);
            let f = gn.v(ck, "f", xy);
            let g = gn.v(ck, "g", xy);
            let fg = ck.st.arr(xy, f, g);
            let a = gn.v(ck, "a", fg);
            let a2 = gn.v(ck, "a2", fg);
            let t = ck.st.ty(Ty::Eqv(fg, a, a2));
            let ae = gn.v(ck, "A", t);
            let h = gn.v(ck, "h", xy);
            let gh = ck.st.arr(xy, g, h);
            let b = gn.v(ck, "b", gh);
            let c = gn.v(ck, "c", gh);
            let bc = ck.st.arr(gh, b, c);
            let m = gn.v(ck, "m", bc);
            let l = ck.lib_app("bcl_wl3", &[a, m])?;
            let w2 = ck.lib_app("bcl_wl3", &[a2, m])?;
            let v1 = ck.ac_vwr(ae, b)?;
            let v2 = ck.ac_vwr(ae, c)?;
            let v2 = ck.mf_esym(v2)?;
            let x1 = ck.coh_abs(v1)?;
            let x2 = ck.coh_abs(v2)?;
            let r = ck.comp(w2, x2)?;
            let r = ck.comp(x1, r)?;
            ck.eqv_of(l, r)
        })?;
        let (_, a, a2) = self.eq_ends(ae)?;
        let (fg, f, gg) = self.cell_of(a)?;
        let (_, x, y) = self.arr_parts(fg, "WLC")?;
        let _ = fg;
        let (_, b, c) = self.cell_of(m)?;
        let (_, _, h) = self.cell_of(b)?;
        self.coh_at(hd, vec![x, y, f, gg, a, a2, ae, h, b, c, m])
    }

    /// WRVC : wr3v(m, c) ≡ |s;c ≡ s;c′| ; (wr3v(m, c′) ; |t;c′ ≡ t;c|) from C : c ≡ c′
    pub(crate) fn abc_wrvc(&mut self, m: TmId, ce: TmId) -> R<TmId> {
        self.betacl_lib()?;
        let hd = self.mf_head("abc_wrvc", &mut |ck, gn| {
            let s = ck.st.star;
            let x = gn.v(ck, "x", s);
            let y = gn.v(ck, "y", s);
            let xy = ck.st.arr(s, x, y);
            let f = gn.v(ck, "f", xy);
            let g = gn.v(ck, "g", xy);
            let fg = ck.st.arr(xy, f, g);
            let a = gn.v(ck, "a", fg);
            let b = gn.v(ck, "b", fg);
            let ab = ck.st.arr(fg, a, b);
            let m = gn.v(ck, "m", ab);
            let h = gn.v(ck, "h", xy);
            let gh = ck.st.arr(xy, g, h);
            let c = gn.v(ck, "c", gh);
            let c2 = gn.v(ck, "c2", gh);
            let t = ck.st.ty(Ty::Eqv(gh, c, c2));
            let ce = gn.v(ck, "C", t);
            let l = ck.lib_app("bcl_wr3v", &[m, c])?;
            let w2 = ck.lib_app("bcl_wr3v", &[m, c2])?;
            let v1 = ck.mf_vwl(a, ce)?;
            let v2 = ck.mf_vwl(b, ce)?;
            let v2 = ck.mf_esym(v2)?;
            let x1 = ck.coh_abs(v1)?;
            let x2 = ck.coh_abs(v2)?;
            let r = ck.comp(w2, x2)?;
            let r = ck.comp(x1, r)?;
            ck.eqv_of(l, r)
        })?;
        let (_, a, b2) = self.cell_of(m)?;
        let (fg, f, gg) = self.cell_of(a)?;
        let (_, x, y) = self.arr_parts(fg, "WRVC")?;
        let (_, c, c2) = self.eq_ends(ce)?;
        let (_, _, h) = self.cell_of(c)?;
        self.coh_at(hd, vec![x, y, f, gg, a, b2, m, h, c, c2, ce])
    }
}

impl Checker {
    /// RK : assoc_r(S, p, θ) ; (|e| ▹ θ) ≡ |(e ▹ θ)⁻¹ ; as(S, p, θ)|⁻¹ (as |esym1(…)|)
    pub(crate) fn abc_rk(&mut self, s: TmId, p: TmId, th: TmId, e: TmId) -> R<TmId> {
        let hd = self.mf_head("abc_rk", &mut |ck, gn| {
            let st = ck.st.star;
            let w = gn.v(ck, "W", st);
            let l = gn.v(ck, "L", st);
            let wl = ck.st.arr(st, w, l);
            let s = gn.v(ck, "S", wl);
            let a = gn.v(ck, "A", st);
            let la = ck.st.arr(st, l, a);
            let p = gn.v(ck, "p", la);
            let b = gn.v(ck, "B", st);
            let ab = ck.st.arr(st, a, b);
            let th = gn.v(ck, "th", ab);
            let wa = ck.st.arr(st, w, a);
            let c = gn.v(ck, "c", wa);
            let sp = ck.comp(s, p)?;
            let t = ck.st.ty(Ty::Eqv(wa, sp, c));
            let e = gn.v(ck, "e", t);
            let a0 = ck.assoc_r(s, p, th)?;
            let ae = ck.coh_abs(e)?;
            let b0 = ck.whisk_r(ae, th)?;
            let l = ck.comp(a0, b0)?;
            let wj = ck.mf_wr(e, th)?;
            let wjs = ck.esym1(wj)?;
            let asp = ck.mf_as(s, p, th)?;
            let kg = ck.etr_any(wjs, asp)?;
            let kgs = ck.esym1(kg)?;
            let r = ck.coh_abs(kgs)?;
            ck.eqv_of(l, r)
        })?;
        let (w, l) = self.ends3(s)?;
        let (_, a) = self.ends3(p)?;
        let (_, b) = self.ends3(th)?;
        let (_, _, c) = self.eq_ends(e)?;
        self.coh_at(hd, vec![w, l, s, a, p, b, th, c, e])
    }

    /// ABSREFL : |refl(x)| ≡ id(x) for a 2-cell x
    pub(crate) fn abc_absrefl(&mut self, x: TmId) -> R<TmId> {
        let hd = self.mf_head("abc_absrefl", &mut |ck, gn| {
            let ct = ck.abc_h2(gn);
            let x = gn.v(ck, "x", ct);
            let r = ck.refl_any(x)?;
            let l = ck.coh_abs(r)?;
            let i = ck.id(x)?;
            ck.eqv_of(l, i)
        })?;
        let mut args = self.abc_h2_args(x)?;
        args.push(x);
        self.coh_at(hd, args)
    }

    /// RU3 : a ; (b ; id) ≡ a ; b for 3-cells
    pub(crate) fn abc_ru3(&mut self, a: TmId, b: TmId) -> R<TmId> {
        let hd = self.mf_head("abc_ru3", &mut |ck, gn| {
            let ct = ck.abc_h2(gn);
            let f = gn.v(ck, "f", ct);
            let g = gn.v(ck, "g", ct);
            let fg = ck.st.arr(ct, f, g);
            let a = gn.v(ck, "a", fg);
            let h = gn.v(ck, "h", ct);
            let gh = ck.st.arr(ct, g, h);
            let b = gn.v(ck, "b", gh);
            let ih = ck.id(h)?;
            let bi = ck.comp(b, ih)?;
            let l = ck.comp(a, bi)?;
            let r = ck.comp(a, b)?;
            ck.eqv_of(l, r)
        })?;
        let (_, f, g) = self.cell_of(a)?;
        let (_, _, h) = self.cell_of(b)?;
        let mut args = self.abc_h2_args(f)?;
        args.extend([f, g, a, h, b]);
        self.coh_at(hd, args)
    }

    /// Ξ_P : T₂ ; rest ≡ β_c(y) ; (m_y ; c′_g) and |Ξ_P| ≡ P := p₂ ; (… ; p₆)
    pub(crate) fn abc_xip(&mut self, b: BrepId, w: TmId, c: &[TmId], c2: &[TmId], m: &[TmId], g: usize) -> R<(TmId, TmId, TmId)> {
        self.betacl_lib()?;
        let (xi, yi, theta) = self.ac_arrow_ends(b, g)?;
        let bu = self.sig_upsilon(b)?;
        let (pif, pix, piy) = (bu[g], bu[xi], bu[yi]);
        let mut sg1 = vec![w];
        sg1.extend_from_slice(c);
        let mut sg2 = vec![w];
        sg2.extend_from_slice(c2);
        let l2 = self.st.tm(Tm::Sg(SgK::Lift(0), b, sg2.clone()));
        let aa = self.ac_lamc(b, w, c, c2, m)?;
        let e = self.cone_beta_eq(b, &sg2, xi)?;
        let b2x = self.coh_abs(e)?;
        let e = self.cone_beta_eq(b, &sg2, yi)?;
        let b2y = self.coh_abs(e)?;
        let e = self.cone_beta_eq(b, &sg1, yi)?;
        let b1y = self.coh_abs(e)?;
        let bb2 = self.ac_beta_arrow(b, &sg2, g)?;
        let b2f = self.coh_abs(bb2)?;
        let chy = self.ac_betac_leg(b, w, c, c2, m, yi)?;
        let bcy = self.coh_abs(chy)?;
        let my = m[yi - 1];
        let c2f = c2[g - 1];
        let l2pif = self.whisk_l(l2, pif)?;
        let a2 = self.assoc_r(l2, pix, theta)?;
        let b2xt = self.whisk_r(b2x, theta)?;
        let aapy = self.whisk_r(aa, piy)?;
        let p2 = self.lib_app("bcl_brk1", &[aapy, l2pif, a2, b2xt])?;
        let p3 = self.lib_app("bcl_wl3", &[aapy, b2f])?;
        let p4 = self.lib_app("bcl_va", &[aapy, b2y, c2f])?;
        let p5 = self.lib_app("bcl_wr3v", &[bcy, c2f])?;
        let p6 = self.lib_app("bcl_va'", &[b1y, my, c2f])?;
        let pp = self.abc_rnest(&[p2, p3, p4, p5, p6])?;
        let x2 = self.abc_lib_e("bcl_brk1", p2)?;
        let a2e = self.abc_lib_a("bcl_brk1", p2)?;
        let x3 = self.abc_lib_c("bcl_wl3", p3, bb2)?;
        let a3e = self.abc_lib_ca("bcl_wl3", p3, bb2)?;
        let x4 = self.abc_lib_e("bcl_va", p4)?;
        let a4e = self.abc_lib_a("bcl_va", p4)?;
        let x5 = self.abc_lib_c("bcl_wr3v", p5, chy)?;
        let a5e = self.abc_lib_ca("bcl_wr3v", p5, chy)?;
        let x6 = self.abc_lib_e("bcl_va'", p6)?;
        let a6e = self.abc_lib_a("bcl_va'", p6)?;
        let (xip, ra) = self.abc_rchain_abs(&[x2, x3, x4, x5, x6])?;
        let rc = self.abc_rnest_cong(&[a2e, a3e, a4e, a5e, a6e])?;
        let pf = self.mf_etr(ra, rc)?;
        Ok((xip, pf, pp))
    }
}

impl Checker {
    /// The pieces the identification has to prove, and the assembly from them.
    /// From X′ : ich(Φ, π_g) ≡ mv2(kf, kg, ks, kt; m_g) returns (VS, Ξ_Q, VT′, …)
    /// where the two goals are OS : VS ≡ Ξ_Q and OT : VT′ ≡ refl, and, given
    /// them, the ≡ path_B ≡ path_A.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn abc_goals(&mut self, b: BrepId, w: TmId, c: &[TmId], c2: &[TmId], m: &[TmId], g: usize, xp: TmId) -> R<AbcGoals> {
        self.betacl_lib()?;
        let (xi, yi, theta) = self.ac_arrow_ends(b, g)?;
        let bu = self.sig_upsilon(b)?;
        let pix = bu[xi];
        let mut sg1 = vec![w];
        sg1.extend_from_slice(c);
        let mut sg2 = vec![w];
        sg2.extend_from_slice(c2);
        let l2 = self.st.tm(Tm::Sg(SgK::Lift(0), b, sg2.clone()));
        let (_, ich, xr) = self.eq_ends(xp)?;
        let Tm::Coh(_, xa) = self.st.tmd(xr).clone() else { return Err("goals: X′".into()) };
        let k = xa.len() - 14;
        let (kf, kg, ks, kt) = (xa[k + 3], xa[k + 6], xa[k + 9], xa[k + 12]);
        let mg = m[g - 1];
        let ej = self.esym_arg_pub(kf)?;
        let e2x = self.cone_beta_eq(b, &sg2, xi)?;
        let rk = self.abc_rk(l2, pix, theta, e2x)?;
        let (_, rest, akgs) = self.eq_ends(rk)?;
        let (_, s2, t2) = self.cell_of(ich)?;
        let (_, s, t) = self.cell_of(mg)?;
        // E1 : p₁ ≡ |s₂ ; rest ≡ s₂ ; |kg⁻¹|| ; (wr3v(ich, |kg⁻¹|) ; |…|⁻¹)
        let p1 = self.lib_app("bcl_wr3v", &[ich, rest])?;
        let e1 = self.abc_wrvc(ich, rk)?;
        let v1 = self.mf_vwl(s2, rk)?;
        let v1t = { let x = self.mf_vwl(t2, rk)?; self.mf_esym(x)? };
        // E2 : wr3v(ich, |kg⁻¹|) ≡ wr3v(mv2(…), |kg⁻¹|) ≡ |XS| ; (wl3(|e|, m) ; |XT|)
        let wi = self.lib_app("bcl_wr3v", &[ich, akgs])?;
        let e2a = self.abc_lib_m("bcl_wr3v", wi, xp)?;
        let e2b = self.abc_mv2x(kf, kg, ks, kt, mg)?;
        let e2 = self.mf_etr(e2a, e2b)?;
        let e = self.esym1(kf)?;
        let (ks2, kt2) = self.abc_kss(e, kg, ks, kt)?;
        let xs = self.abc_xs(e, kg, ks2)?;
        let xt = self.abc_xt(e, kg, kt2)?;
        // E3 : wl3(|e|, m) ≡ |vA_s| ; (wl3(β_c(y), m) ; |vA_t⁻¹|)
        let ess = self.abc_ess(ej)?;
        let esss = self.mf_esym(ess)?;
        let ae = self.abc_absc1(esss)?;
        let e3 = self.abc_wlc(ae, mg)?;
        let vas = self.ac_vwr(ae, s)?;
        let vat = { let x = self.ac_vwr(ae, t)?; self.mf_esym(x)? };
        let b1y = self.coh_abs(ej)?;
        let wl = self.lib_app("bcl_wl3", &[b1y, mg])?;
        // p₁ ≡ the 7-factor composite, then path_B
        let (axs, axt) = (self.coh_abs(xs)?, self.coh_abs(xt)?);
        let (av1, av1t) = (self.coh_abs(v1)?, self.coh_abs(v1t)?);
        let (avas, avat) = (self.coh_abs(vas)?, self.coh_abs(vat)?);
        let ae0 = self.coh_abs(e)?;
        let wl0 = self.lib_app("bcl_wl3", &[ae0, mg])?;
        // wl0 ≡ avas ; (wl ; avat)   (E3)
        // XS-block: axs ; (wl0 ; axt) ≡ axs ; ((avas ; (wl ; avat)) ; axt)
        let rx = self.refl_any(axs)?;
        let rt = self.refl_any(axt)?;
        let c1 = self.abc_cong3(e3, rt)?;
        let c2_ = self.abc_cong3(rx, c1)?;
        let e2 = self.mf_etr(e2, c2_)?;
        // p₁ ≡ av1 ; (W ; av1t) with W ≡ (by e2) …
        let (_, _, e1r) = self.eq_ends(e1)?;
        let _ = e1r;
        let r1 = self.refl_any(av1)?;
        let r2 = self.refl_any(av1t)?;
        let c3 = self.abc_cong3(e2, r2)?;
        let c4 = self.abc_cong3(r1, c3)?;
        let pb1 = self.mf_etr(e1, c4)?; // p₁ ≡ av1 ; ((axs ; ((avas ; (wl ; avat)) ; axt)) ; av1t)
        let (xip, xipf, pp) = self.abc_xip(b, w, c, c2, m, g)?;
        let (xiq, xiqf, qq) = self.abc_xiq(b, w, c, c2, m, g)?;
        // path_B = p₁ ; P
        let rp = self.refl_any(pp)?;
        let pb2 = self.abc_cong3(pb1, rp)?;
        let leaves = [av1, axs, avas, wl, avat, axt, av1t, pp];
        let t1 = Br::c(Br::c(Br::L(0), Br::c(Br::c(Br::L(1), Br::c(Br::c(Br::L(2), Br::c(Br::L(3), Br::L(4))), Br::L(5))), Br::L(6))), Br::L(7));
        let t2_ = Br::c(Br::rn(0, 3), Br::c(Br::L(3), Br::rn(4, 8)));
        let ra = self.abc_assoc3(&leaves, &t1, &t2_)?;
        let pb3 = self.mf_etr(pb2, ra)?;
        // the goals
        let (vs, vsa) = self.abc_rchain_abs(&[v1, xs, vas])?;
        let (vt, vta) = self.abc_rchain_abs(&[vat, xt, v1t, xip])?;
        let _ = (s, t, ks2, kt2);
        Ok(AbcGoals { vs, vsa, xiq, xiqf, qq, vt, vta, xipf, pb3, wl, leaves: leaves.to_vec(), p1 })
    }

    /// the assembly from OS : VS ≡ Ξ_Q and OT : VT ≡ refl
    pub(crate) fn abc_assemble(&mut self, gl: &AbcGoals, os: TmId, ot: TmId, path_a: TmId) -> R<TmId> {
        // prefix: av1 ; (axs ; avas) ≡ |VS| ≡ |Ξ_Q| ≡ Q
        let s1 = self.mf_esym(gl.vsa)?;
        let s2 = self.abc_absc(os)?;
        let pre = self.mf_chain(vec![s1, s2, gl.xiqf])?;
        // suffix: avat ; (axt ; (av1t ; P)) ≡ |VT| (with P ≡ |Ξ_P|) ≡ |refl| ≡ id
        let lv = &gl.leaves;
        let (ra4, ra5, ra6) = (self.refl_any(lv[4])?, self.refl_any(lv[5])?, self.refl_any(lv[6])?);
        let xps = self.mf_esym(gl.xipf)?;
        let a = self.abc_cong3(ra6, xps)?;
        let a = self.abc_cong3(ra5, a)?;
        let a = self.abc_cong3(ra4, a)?;
        let vtas = self.mf_esym(gl.vta)?;
        let ot2 = self.abc_absc(ot)?;
        let (_, _, rf) = self.eq_ends(ot)?;
        let (_, _, x) = self.eq_ends(rf).map(|(a, b, _)| (a, b, b)).or_else(|_| -> R<(TyId, TmId, TmId)> { let rf_t = self.infer(rf)?; let Ty::Eqv(t, x, _) = self.st.tyd(rf_t).clone() else { return Err("x".into()) }; Ok((t, x, x)) })?;
        let ar = self.abc_absrefl(x)?;
        let suf = self.mf_chain(vec![a, vtas, ot2, ar])?;
        // path_B ≡ pre-part ; (wl ; suf-part) ≡ Q ; (wl ; id) ≡ Q ; wl ≡ path_A
        let rw = self.refl_any(gl.wl)?;
        let c1 = self.abc_cong3(rw, suf)?;
        let c2 = self.abc_cong3(pre, c1)?;
        let ru = self.abc_ru3(gl.qq, gl.wl)?;
        let Tm::Coh(_, _) = self.st.tmd(gl.qq).clone() else { return Err("Q".into()) };
        // Q ; wl is (q₁ ; (… ; q₇)) ; wl; path_A is q₁ ; (… ; (q₇ ; wl))
        let mut qs = vec![];
        let mut cur = gl.qq;
        for _ in 0..6 {
            let Tm::Coh(_, a) = self.st.tmd(cur).clone() else { return Err("Q's factors".into()) };
            let n = a.len();
            qs.push(a[n - 3]);
            cur = a[n - 1];
        }
        qs.push(cur);
        qs.push(gl.wl);
        let t1 = Br::c(Br::rn(0, 7), Br::L(7));
        let t2 = Br::rn(0, 8);
        let fin = self.abc_assoc3(&qs, &t1, &t2)?;
        let all = self.mf_chain(vec![gl.pb3, c2, ru, fin])?;
        let (_, _, r) = self.eq_ends(all)?;
        if r != path_a {
            return Err("assembly: the right end is not path_A".into());
        }
        Ok(all)
    }
}

pub(crate) struct AbcGoals {
    pub vs: TmId,
    pub vsa: TmId,
    pub xiq: TmId,
    pub xiqf: TmId,
    pub qq: TmId,
    pub vt: TmId,
    pub vta: TmId,
    pub xipf: TmId,
    pub pb3: TmId,
    pub wl: TmId,
    pub leaves: Vec<TmId>,
    pub p1: TmId,
}

/// splitting a step's ks at its middle move: ks ≡ VCMV(a, b)
impl Checker {
    /// VCMV : mv(s₁ ; s₂; kf, kg) ≡ s₁′ ; s₂′ from a : mv(s₁; kf, km) ≡ s₁′, b : mv(s₂; km, kg) ≡ s₂′
    pub(crate) fn abc_vcmv(&mut self, a: TmId, b: TmId) -> R<TmId> {
        let (_, al, s1p) = self.eq_ends(a)?;
        let (_, bl, s2p) = self.eq_ends(b)?;
        let Tm::Coh(_, aa) = self.st.tmd(al).clone() else { return Err("VCMV: a".into()) };
        let Tm::Coh(_, ba) = self.st.tmd(bl).clone() else { return Err("VCMV: b".into()) };
        let (s1, kf, km) = (aa[aa.len() - 1], aa[aa.len() - 5], aa[aa.len() - 2]);
        let (s2, kg) = (ba[ba.len() - 1], ba[ba.len() - 2]);
        let (mt, f, f2) = self.eq_ends(kf)?;
        let (_, h, h2) = self.eq_ends(km)?;
        let (_, g, g2) = self.eq_ends(kg)?;
        let (ins, out) = self.io(mt)?;
        let n = ins.len();
        let hd = self.mf_head(&format!("abc_vcmv{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let f = gn.v(ck, "f", mt);
            let f2 = gn.v(ck, "f2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f, f2));
            let kf = gn.v(ck, "kf", t);
            let h = gn.v(ck, "h", mt);
            let h2 = gn.v(ck, "h2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, h, h2));
            let km = gn.v(ck, "km", t);
            let t1 = ck.st.arr(mt, f, h);
            let s1 = gn.v(ck, "s1", t1);
            let t1p = ck.st.arr(mt, f2, h2);
            let s1p = gn.v(ck, "s1p", t1p);
            let m1 = ck.mv(s1, kf, km)?;
            let tt = ck.eqv_of(m1, s1p)?;
            gn.v(ck, "a", tt);
            let g = gn.v(ck, "g", mt);
            let g2 = gn.v(ck, "g2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, g, g2));
            let kg = gn.v(ck, "kg", t);
            let t2 = ck.st.arr(mt, h, g);
            let s2 = gn.v(ck, "s2", t2);
            let t2p = ck.st.arr(mt, h2, g2);
            let s2p = gn.v(ck, "s2p", t2p);
            let m2 = ck.mv(s2, km, kg)?;
            let tt = ck.eqv_of(m2, s2p)?;
            gn.v(ck, "b", tt);
            let v = ck.vc(s1, s2)?;
            let l = ck.mv(v, kf, kg)?;
            let r = ck.vc(s1p, s2p)?;
            ck.eqv_of(l, r)
        })?;
        let mut args = ins;
        args.extend([out, f, f2, kf, h, h2, km, s1, s1p, a, g, g2, kg, s2, s2p, b]);
        self.coh_at(hd, args)
    }

    fn abc_head_vars(&mut self, gn: &mut crate::grpd::Gen, h: HeadId) -> Vec<TmId> {
        let hd = self.st.heads.get(h).clone();
        let es = self.st.ctxs.get(hd.ctx).clone();
        let mut vars: Vec<TmId> = vec![];
        for (i, en) in es.iter().enumerate() {
            let ty = self.st.inst_ty(en.ty, &vars);
            let x = gn.v(self, &format!("v{}", i), ty);
            vars.push(x);
        }
        vars
    }

    /// (S₁, S₂, KF, KG, S₁′, S₂′) of a step statement mv(S₁ ; S₂; KF, KG) ≡ S₁′ ; S₂′
    fn abc_step_parts(&mut self, h: HeadId, vars: &[TmId]) -> R<[TmId; 6]> {
        let hd = self.st.heads.get(h).clone();
        let ty = self.st.inst_ty(hd.ty, vars);
        let Ty::Eqv(_, l, r) = self.st.tyd(ty).clone() else { return Err("step: not ≡".into()) };
        let Tm::Coh(_, la) = self.st.tmd(l).clone() else { return Err("step: lhs".into()) };
        let (x, kf, kg) = (la[la.len() - 1], la[la.len() - 5], la[la.len() - 2]);
        let Tm::Coh(_, xa) = self.st.tmd(x).clone() else { return Err("step: vc".into()) };
        let (s1, s2) = (xa[xa.len() - 3], xa[xa.len() - 1]);
        let Tm::Coh(_, ra) = self.st.tmd(r).clone() else { return Err("step: rhs".into()) };
        let (s1p, s2p) = (ra[ra.len() - 3], ra[ra.len() - 1]);
        Ok([s1, s2, kf, kg, s1p, s2p])
    }

    /// the entries of h's context that a statement built by `f` over them uses
    fn abc_used(&mut self, h: HeadId, f: &dyn Fn(&mut Checker, &[TmId]) -> R<TyId>) -> R<Vec<usize>> {
        let mut gn = crate::grpd::Gen { vs: vec![] };
        let vars = self.abc_head_vars(&mut gn, h);
        let ty = f(self, &vars)?;
        let mut vs = vec![];
        self.st.vars_in_ty(ty, &mut vs);
        let ids: Vec<VarId> = vars.iter().map(|&t| match self.st.tmd(t) { Tm::Var(v) => *v, _ => unreachable!() }).collect();
        let mut used = vec![false; ids.len()];
        for v in vs {
            if let Some(p) = ids.iter().position(|w| *w == v) {
                used[p] = true;
            }
        }
        // close under types
        for k in (0..ids.len()).rev() {
            if used[k] {
                let t = self.st.vars[ids[k] as usize].ty;
                let mut ws = vec![];
                self.st.vars_in_ty(t, &mut ws);
                for w in ws {
                    if let Some(p) = ids.iter().position(|x| *x == w) {
                        used[p] = true;
                    }
                }
            }
        }
        // add ≡-hypotheses over used entries
        loop {
            let mut ch = false;
            for k in 0..ids.len() {
                if used[k] { continue }
                let t = self.st.vars[ids[k] as usize].ty;
                if !matches!(self.st.tyd(t), Ty::Eqv(..)) { continue }
                let mut ws = vec![];
                self.st.vars_in_ty(t, &mut ws);
                if ws.iter().all(|w| ids.iter().position(|x| x == w).is_none_or(|p| used[p])) {
                    used[k] = true;
                    ch = true;
                }
            }
            if !ch { break }
        }
        Ok((0..ids.len()).filter(|&k| used[k]).collect())
    }

    /// a head over the entries `keep` of h's context (others filled by a
    /// placeholder that the statement must not use)
    fn abc_pruned_head(&mut self, name: &str, h: HeadId, keep: &[usize], f: &dyn Fn(&mut Checker, &[TmId]) -> R<TyId>) -> R<HeadId> {
        let keep = keep.to_vec();
        self.mf_head(name, &mut |ck, gn| {
            let hd = ck.st.heads.get(h).clone();
            let es = ck.st.ctxs.get(hd.ctx).clone();
            let mut vars: Vec<TmId> = vec![];
            for (i, en) in es.iter().enumerate() {
                if keep.contains(&i) {
                    let ty = ck.st.inst_ty(en.ty, &vars);
                    let x = gn.v(ck, &format!("v{}", i), ty);
                    vars.push(x);
                } else {
                    let ph = *vars.first().unwrap_or(&ck.st.lvl(0));
                    vars.push(ph);
                }
            }
            f(ck, &vars)
        })
    }

    /// split the step instance ks (a coherence over its head's context) at the
    /// middle move km(vars): returns (a, b, ks ≡ VCMV(a, b))
    pub(crate) fn abc_split(&mut self, ks: TmId, tag: &str, km: &dyn Fn(&mut Checker, &[TmId]) -> R<TmId>) -> R<(TmId, TmId, TmId)> {
        let Tm::Coh(h, args) = self.st.tmd(ks).clone() else { return Err("split: not a coherence".into()) };
        let fa = |ck: &mut Checker, vars: &[TmId]| -> R<TyId> {
            let [s1, _, kf, _, s1p, _] = ck.abc_step_parts(h, vars)?;
            let k = km(ck, vars)?;
            let l = ck.mv(s1, kf, k)?;
            ck.eqv_of(l, s1p)
        };
        let fb = |ck: &mut Checker, vars: &[TmId]| -> R<TyId> {
            let [_, s2, _, kg, _, s2p] = ck.abc_step_parts(h, vars)?;
            let k = km(ck, vars)?;
            let l = ck.mv(s2, k, kg)?;
            ck.eqv_of(l, s2p)
        };
        let ka = self.abc_used(h, &fa)?;
        let kb = self.abc_used(h, &fb)?;
        let ha = self.abc_pruned_head(&format!("abc_spA_{}", tag), h, &ka, &fa)?;
        let hb = self.abc_pruned_head(&format!("abc_spB_{}", tag), h, &kb, &fb)?;
        let (ka2, kb2) = (ka.clone(), kb.clone());
        let hs = self.mf_head(&format!("abc_spS_{}", tag), &mut |ck, gn| {
            let vars = ck.abc_head_vars(gn, h);
            let va: Vec<TmId> = ka2.iter().map(|&i| vars[i]).collect();
            let vb: Vec<TmId> = kb2.iter().map(|&i| vars[i]).collect();
            let a = ck.coh_at(ha, va)?;
            let b = ck.coh_at(hb, vb)?;
            let v = ck.abc_vcmv(a, b)?;
            let k = ck.st.tm(Tm::Coh(h, vars.clone()));
            ck.eqv_of(k, v)
        })?;
        let aa: Vec<TmId> = ka.iter().map(|&i| args[i]).collect();
        let ba: Vec<TmId> = kb.iter().map(|&i| args[i]).collect();
        let a = self.coh_at(ha, aa)?;
        let b = self.coh_at(hb, ba)?;
        let s = self.coh_at(hs, args)?;
        Ok((a, b, s))
    }
}

/// composing splits along ksN's KCOMP nest
impl Checker {
    /// the ≡-variables f, f2, kf over a map type
    pub(crate) fn abc_kv(&mut self, gn: &mut crate::grpd::Gen, mt: TyId, a: TmId, nm: &str) -> (TmId, TmId) {
        let b = gn.v(self, &format!("{}2", nm), mt);
        let t = self.st.ty(Ty::Eqv(mt, a, b));
        let k = gn.v(self, &format!("k{}", nm), t);
        (b, k)
    }

    pub(crate) fn abc_mvv(&mut self, gn: &mut crate::grpd::Gen, s: TmId, kf: TmId, kg: TmId, tgt: TyId, nm: &str) -> R<(TmId, TmId)> {
        let s2 = gn.v(self, &format!("{}p", nm), tgt);
        let m = self.mv(s, kf, kg)?;
        let t = self.eqv_of(m, s2)?;
        let k = gn.v(self, &format!("K{}", nm), t);
        Ok((s2, k))
    }

    /// KCOMPC : KCOMP(ks, ks2) ≡ KCOMP(ks′, ks2′) from S : ks ≡ ks′, S2 : ks2 ≡ ks2′
    pub(crate) fn abc_kcompc(&mut self, sa: TmId, sb: TmId) -> R<TmId> {
        let (_, ks, ksp) = self.eq_ends(sa)?;
        let (_, ks2, ks2p) = self.eq_ends(sb)?;
        let (_, l, s2) = self.eq_ends(ks)?;
        let Tm::Coh(_, la) = self.st.tmd(l).clone() else { return Err("KCOMPC".into()) };
        let (s, kf, kg) = (la[la.len() - 1], la[la.len() - 5], la[la.len() - 2]);
        let (_, l2, s3) = self.eq_ends(ks2)?;
        let Tm::Coh(_, lb) = self.st.tmd(l2).clone() else { return Err("KCOMPC".into()) };
        let (kf2, kg2) = (lb[lb.len() - 5], lb[lb.len() - 2]);
        let (mt, f, f2) = self.eq_ends(kf)?;
        let (_, g, g2) = self.eq_ends(kg)?;
        let (_, _, f3) = self.eq_ends(kf2)?;
        let (_, _, g3) = self.eq_ends(kg2)?;
        let (ins, out) = self.io(mt)?;
        let n = ins.len();
        let hd = self.mf_head(&format!("abc_kcompc{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let f = gn.v(ck, "f", mt);
            let (f2, kf) = ck.abc_kv(gn, mt, f, "f");
            let g = gn.v(ck, "g", mt);
            let (g2, kg) = ck.abc_kv(gn, mt, g, "g");
            let ct = ck.st.arr(mt, f, g);
            let s = gn.v(ck, "s", ct);
            let ct2 = ck.st.arr(mt, f2, g2);
            let (s2, ks) = ck.abc_mvv(gn, s, kf, kg, ct2, "s")?;
            let tks = ck.infer(ks)?;
            let ksp = gn.v(ck, "ksp", tks);
            let t = ck.st.ty(Ty::Eqv(tks, ks, ksp));
            let sa = gn.v(ck, "S", t);
            let (f3, kf2) = ck.abc_kv(gn, mt, f2, "f3");
            let (g3, kg2) = ck.abc_kv(gn, mt, g2, "g3");
            let ct3 = ck.st.arr(mt, f3, g3);
            let (_, ks2) = ck.abc_mvv(gn, s2, kf2, kg2, ct3, "s3")?;
            let tks2 = ck.infer(ks2)?;
            let ks2p = gn.v(ck, "ks2p", tks2);
            let t = ck.st.ty(Ty::Eqv(tks2, ks2, ks2p));
            let _sb = gn.v(ck, "S2", t);
            let _ = sa;
            let l = ck.abc_kcomp(ks, ks2)?;
            let r = ck.abc_kcomp(ksp, ks2p)?;
            ck.eqv_of(l, r)
        })?;
        let mut a = ins;
        a.extend([out, f, f2, kf, g, g2, kg, s, s2, ks, ksp, sa, f3, kf2, g3, kg2, s3, ks2, ks2p, sb]);
        self.coh_at(hd, a)
    }

    /// VCMVC : KCOMP(VCMV(a, b), VCMV(a2, b2)) ≡ VCMV(KCOMP(a, a2), KCOMP(b, b2))
    pub(crate) fn abc_vcmvc(&mut self, a: TmId, b: TmId, a2: TmId, b2: TmId) -> R<TmId> {
        let (_, al, s1p) = self.eq_ends(a)?;
        let (_, bl, s2p) = self.eq_ends(b)?;
        let (_, a2l, s1pp) = self.eq_ends(a2)?;
        let (_, _, s2pp) = self.eq_ends(b2)?;
        let Tm::Coh(_, aa) = self.st.tmd(al).clone() else { return Err("VCMVC".into()) };
        let Tm::Coh(_, ba) = self.st.tmd(bl).clone() else { return Err("VCMVC".into()) };
        let Tm::Coh(_, a2a) = self.st.tmd(a2l).clone() else { return Err("VCMVC".into()) };
        let (s1, kf, km) = (aa[aa.len() - 1], aa[aa.len() - 5], aa[aa.len() - 2]);
        let (s2, kg) = (ba[ba.len() - 1], ba[ba.len() - 2]);
        let (kf2, km2) = (a2a[a2a.len() - 5], a2a[a2a.len() - 2]);
        let Tm::Coh(_, b2a) = ({ let (_, x, _) = self.eq_ends(b2)?; self.st.tmd(x).clone() }) else { return Err("VCMVC".into()) };
        let kg2 = b2a[b2a.len() - 2];
        let (mt, f, f2) = self.eq_ends(kf)?;
        let (_, h, h2) = self.eq_ends(km)?;
        let (_, g, g2) = self.eq_ends(kg)?;
        let (_, _, f3) = self.eq_ends(kf2)?;
        let (_, _, h3) = self.eq_ends(km2)?;
        let (_, _, g3) = self.eq_ends(kg2)?;
        let (ins, out) = self.io(mt)?;
        let n = ins.len();
        let hd = self.mf_head(&format!("abc_vcmvc{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let f = gn.v(ck, "f", mt);
            let (f2, kf) = ck.abc_kv(gn, mt, f, "f");
            let h = gn.v(ck, "h", mt);
            let (h2, km) = ck.abc_kv(gn, mt, h, "h");
            let t = ck.st.arr(mt, f, h);
            let s1 = gn.v(ck, "s1", t);
            let t = ck.st.arr(mt, f2, h2);
            let (s1p, a) = ck.abc_mvv(gn, s1, kf, km, t, "s1")?;
            let g = gn.v(ck, "g", mt);
            let (g2, kg) = ck.abc_kv(gn, mt, g, "g");
            let t = ck.st.arr(mt, h, g);
            let s2 = gn.v(ck, "s2", t);
            let t = ck.st.arr(mt, h2, g2);
            let (s2p, b) = ck.abc_mvv(gn, s2, km, kg, t, "s2")?;
            let (f3, kf2) = ck.abc_kv(gn, mt, f2, "f3");
            let (h3, km2) = ck.abc_kv(gn, mt, h2, "h3");
            let t = ck.st.arr(mt, f3, h3);
            let (_, a2) = ck.abc_mvv(gn, s1p, kf2, km2, t, "s1q")?;
            let (g3, kg2) = ck.abc_kv(gn, mt, g2, "g3");
            let t = ck.st.arr(mt, h3, g3);
            let (_, b2) = ck.abc_mvv(gn, s2p, km2, kg2, t, "s2q")?;
            let v1 = ck.abc_vcmv(a, b)?;
            let v2 = ck.abc_vcmv(a2, b2)?;
            let l = ck.abc_kcomp(v1, v2)?;
            let c1 = ck.abc_kcomp(a, a2)?;
            let c2 = ck.abc_kcomp(b, b2)?;
            let r = ck.abc_vcmv(c1, c2)?;
            ck.eqv_of(l, r)
        })?;
        let mut args = ins;
        args.extend([out, f, f2, kf, h, h2, km, s1, s1p, a, g, g2, kg, s2, s2p, b, f3, kf2, h3, km2, s1pp, a2, g3, kg2, s2pp, b2]);
        self.coh_at(hd, args)
    }

    /// MVINVC : MVINV(ks) ≡ MVINV(ks′) from S : ks ≡ ks′
    pub(crate) fn abc_mvinvc(&mut self, sa: TmId) -> R<TmId> {
        let (_, ks, ksp) = self.eq_ends(sa)?;
        let (_, l, s2) = self.eq_ends(ks)?;
        let Tm::Coh(_, la) = self.st.tmd(l).clone() else { return Err("MVINVC".into()) };
        let (s, kf, kg) = (la[la.len() - 1], la[la.len() - 5], la[la.len() - 2]);
        let (mt, f, f2) = self.eq_ends(kf)?;
        let (_, g, g2) = self.eq_ends(kg)?;
        let (ins, out) = self.io(mt)?;
        let n = ins.len();
        let hd = self.mf_head(&format!("abc_mvinvc{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let f = gn.v(ck, "f", mt);
            let (f2, kf) = ck.abc_kv(gn, mt, f, "f");
            let g = gn.v(ck, "g", mt);
            let (g2, kg) = ck.abc_kv(gn, mt, g, "g");
            let ct = ck.st.arr(mt, f, g);
            let s = gn.v(ck, "s", ct);
            let ct2 = ck.st.arr(mt, f2, g2);
            let (_, ks) = ck.abc_mvv(gn, s, kf, kg, ct2, "s")?;
            let tks = ck.infer(ks)?;
            let ksp = gn.v(ck, "ksp", tks);
            let t = ck.st.ty(Ty::Eqv(tks, ks, ksp));
            gn.v(ck, "S", t);
            let l = ck.abc_mvinv(ks)?;
            let r = ck.abc_mvinv(ksp)?;
            ck.eqv_of(l, r)
        })?;
        let mut a = ins;
        a.extend([out, f, f2, kf, g, g2, kg, s, s2, ks, ksp, sa]);
        self.coh_at(hd, a)
    }

    /// MVINVV : MVINV(VCMV(a, b)) ≡ VCMV(MVINV(a), MVINV(b))
    pub(crate) fn abc_mvinvv(&mut self, a: TmId, b: TmId) -> R<TmId> {
        let (_, al, s1p) = self.eq_ends(a)?;
        let (_, bl, s2p) = self.eq_ends(b)?;
        let Tm::Coh(_, aa) = self.st.tmd(al).clone() else { return Err("MVINVV".into()) };
        let Tm::Coh(_, ba) = self.st.tmd(bl).clone() else { return Err("MVINVV".into()) };
        let (s1, kf, km) = (aa[aa.len() - 1], aa[aa.len() - 5], aa[aa.len() - 2]);
        let (s2, kg) = (ba[ba.len() - 1], ba[ba.len() - 2]);
        let (mt, f, f2) = self.eq_ends(kf)?;
        let (_, h, h2) = self.eq_ends(km)?;
        let (_, g, g2) = self.eq_ends(kg)?;
        let (ins, out) = self.io(mt)?;
        let n = ins.len();
        let hd = self.mf_head(&format!("abc_mvinvv{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let f = gn.v(ck, "f", mt);
            let (f2, kf) = ck.abc_kv(gn, mt, f, "f");
            let h = gn.v(ck, "h", mt);
            let (h2, km) = ck.abc_kv(gn, mt, h, "h");
            let t = ck.st.arr(mt, f, h);
            let s1 = gn.v(ck, "s1", t);
            let t = ck.st.arr(mt, f2, h2);
            let (_, a) = ck.abc_mvv(gn, s1, kf, km, t, "s1")?;
            let g = gn.v(ck, "g", mt);
            let (g2, kg) = ck.abc_kv(gn, mt, g, "g");
            let t = ck.st.arr(mt, h, g);
            let s2 = gn.v(ck, "s2", t);
            let t = ck.st.arr(mt, h2, g2);
            let (_, b) = ck.abc_mvv(gn, s2, km, kg, t, "s2")?;
            let v = ck.abc_vcmv(a, b)?;
            let l = ck.abc_mvinv(v)?;
            let ia = ck.abc_mvinv(a)?;
            let ib = ck.abc_mvinv(b)?;
            let r = ck.abc_vcmv(ia, ib)?;
            ck.eqv_of(l, r)
        })?;
        let mut args = ins;
        args.extend([out, f, f2, kf, h, h2, km, s1, s1p, a, g, g2, kg, s2, s2p, b]);
        self.coh_at(hd, args)
    }

    /// a unit at a cone whose fourth argument is comp(lift(…) at that cone, θ): the Tk's GEN K5 names
    pub(crate) fn abc_tu_lifted(&mut self, tu: TmId) -> bool {
        let Tm::Sg(_, tb, a) = self.st.tmd(tu).clone() else { return false };
        if a.len() < 4 { return false; }
        let Tm::Coh(_, ca) = self.st.tmd(a[3]).clone() else { return false };
        if !self.ppr(a[3]).starts_with("comp(") || ca.len() < 3 { return false; }
        matches!(self.st.tmd(ca[ca.len() - 3]), Tm::Sg(SgK::Lift(0), b2, _) if *b2 == tb)
    }

    /// a right residual (θ / X): such objects stay inside the atoms around them
    pub(crate) fn is_rres(&self, t: TmId) -> bool { matches!(self.st.tmd(t), Tm::MM(Mm::RRes, _)) }
    pub(crate) fn has_rres(&self, t: TmId) -> bool {
        match self.st.tmd(t) {
            Tm::MM(Mm::RRes, _) => true,
            Tm::Coh(_, a) | Tm::Sg(_, _, a) | Tm::MM(_, a) => a.iter().any(|&x| self.has_rres(x)),
            _ => false,
        }
    }

    /// pp without the fold table (names from lets and rewrite lemmas), for tests on a term's shape
    pub(crate) fn ppr(&mut self, t: TmId) -> String {
        let f = std::mem::take(&mut self.fold);
        let s = self.pp(t);
        self.fold = f;
        s
    }

    pub(crate) fn abc_hname(&self, k: TmId) -> Option<String> {
        let Tm::Coh(h, _) = self.st.tmd(k) else { return None };
        self.st.head_names.get(h).cloned()
    }

    /// split a forward ks (a KCOMP nest of step moves) as (A, B, ks ≡ VCMV(A, B))
    pub(crate) fn abc_split_rec(&mut self, k: TmId) -> R<(TmId, TmId, TmId)> {
        thread_local! { static DEPTH: std::cell::Cell<usize> = std::cell::Cell::new(0); static CALLS: std::cell::Cell<usize> = std::cell::Cell::new(0); }
        let d = DEPTH.with(|c| { c.set(c.get() + 1); c.get() });
        let n = CALLS.with(|c| { c.set(c.get() + 1); c.get() });
        if false && (d > 40 || n % 1000 == 0) {
            eprintln!("SPLIT depth {} calls {} k = {}", d, n, self.abc_tree(k, 0));
        }
        if d > 200 {
            DEPTH.with(|c| c.set(c.get() - 1));
            return Err("split: too deep".into());
        }
        let r = self.abc_split_rec0(k);
        DEPTH.with(|c| c.set(c.get() - 1));
        r
    }

    fn abc_split_rec0(&mut self, k: TmId) -> R<(TmId, TmId, TmId)> {
        // KCOMP(ks1, ks2) = (mvmv⁻¹ ; mvcong(ks1)) ; ks2
        if let Ok((x, ks2)) = self.etr_parts(k) {
            if let Ok((_, cong)) = self.etr_parts(x) {
                if let Tm::Coh(_, ca) = self.st.tmd(cong).clone() {
                    // the congruence is acs_mvcong, or the cone's C7 where
                    // acs_mvcong builds that (C7's r is at len − 5 too)
                    if self.abc_hname(cong).is_some_and(|s| s.starts_with("acs_mvcong") || s.starts_with("C7_")) {
                        let ks1 = ca[ca.len() - 5];
                        if self.abc_kcomp(ks1, ks2)? == k {
                            let (a1, b1, s1) = self.abc_split_rec(ks1)?;
                            let (a2, b2, s2) = self.abc_split_rec(ks2)?;
                            let e1 = self.abc_kcompc(s1, s2)?;
                            let e2 = self.abc_vcmvc(a1, b1, a2, b2)?;
                            let a = self.abc_kcomp(a1, a2)?;
                            let b = self.abc_kcomp(b1, b2)?;
                            let e = self.mf_etr(e1, e2)?;
                            return Ok((a, b, e));
                        }
                    }
                }
            }
        }
        // MVR(a ; g) ; vwl(a, e)⁻¹ (an mvh step collapsed)
        if let Ok((m, inv)) = self.etr_parts(k) {
            if self.abc_hname(m).is_some_and(|s| s.starts_with("abc_mvr")) {
                if let Ok(v) = self.esym_arg_pub(inv) {
                    if self.abc_hname(v).as_deref() == Some("mf_vwl") && self.mf_esym(v)? == inv {
                        return self.abc_mvrvwl(v);
                    }
                    if self.abc_hname(v).as_deref() == Some("ac_vwr") && self.mf_esym(v)? == inv {
                        return self.abc_mvrvwr(v);
                    }
                    if (self.abc_hname(v).as_deref() == Some("evcr") || self.abc_hname(v).as_deref() == Some("evcl")) && self.mf_esym(v)? == inv {
                        return self.abc_mvrevc(v);
                    }
                }
            }
        }
        let nm = self.abc_hname(k).ok_or_else(|| format!("split: not a step: {}", self.ppr(k).chars().take(200).collect::<String>()))?;
        if nm.starts_with("abc_mvinv") {
            let Tm::Coh(_, a) = self.st.tmd(k).clone() else { unreachable!() };
            let inner = *a.last().unwrap();
            let (a, b, s) = self.abc_split_rec(inner)?;
            let c1 = self.abc_mvinvc(s)?;
            let c2 = self.abc_mvinvv(a, b)?;
            let ia = self.abc_mvinv(a)?;
            let ib = self.abc_mvinv(b)?;
            let e = self.mf_etr(c1, c2)?;
            return Ok((ia, ib, e));
        }
        type Km = fn(&mut Checker, &[TmId]) -> R<TmId>;
        let km: Km = if nm.starts_with("abc_l1k") && nm.ends_with('s') {
            |ck, v| { let n = v.len() - 12; ck.cone_apl_pub(v[n + 3], v[n + 10]) }
        } else if nm.starts_with("abc_l1k") && nm.ends_with('t') {
            |ck, v| { let n = v.len() - 12; ck.cone_apl_pub(v[n + 6], v[n + 9]) }
        } else if nm.starts_with("abc_pa") && nm.ends_with('s') {
            |ck, v| { let n = v.len() - 10; ck.adf_za(v[n + 5], v[n + 8], &v[..n], v[n + 1]) }
        } else if nm.starts_with("abc_pa") && nm.ends_with('t') {
            |ck, v| { let n = v.len() - 10; ck.adf_za(v[n + 5], v[n + 7], &v[..n], v[n + 2]) }
        } else if nm.starts_with("abc_sqe_k") && nm.ends_with('s') {
            |ck, v| { let n = v.len() - 14; ck.ept_at(v[n + 8], v[n + 11]) }
        } else if nm.starts_with("abc_sqe_k") && nm.ends_with('t') {
            |ck, v| { let n = v.len() - 14; ck.ept_at(v[n + 6], v[n + 12]) }
        } else if nm == "rvs" {
            |ck, v| { let n = v.len() - 10; ck.reo_pub(&v[..n].to_vec(), [v[n], v[n + 1], v[n + 2]], v[n + 3], v[n + 7], v[n + 9]) }
        } else if nm == "rvt" {
            |ck, v| { let n = v.len() - 10; ck.reo_pub(&v[..n].to_vec(), [v[n], v[n + 1], v[n + 2]], v[n + 4], v[n + 6], v[n + 9]) }
        } else if nm == "Kc1" {
            |ck, v| { let n = v.len() - 14; ck.ept_at(v[n + 6], v[n + 12]) }
        } else if nm == "Kc2" {
            |ck, v| { let n = v.len() - 14; ck.ept_at(v[n + 8], v[n + 11]) }
        } else if nm == "Ks" {
            |ck, v| { let b = v.len() - 13; ck.esym1(v[b + 6]) }
        } else if nm == "Kt" {
            |ck, v| { let b = v.len() - 13; ck.esym1(v[b + 5]) }
        } else {
            return Err(format!("split: unknown step {} = {}", nm, self.abc_tree(k, 0)));
        };
        let tag = format!("{}_{:?}", nm, match self.st.tmd(k) { Tm::Coh(h, _) => *h, _ => unreachable!() });
        let r = self.abc_split(k, &tag, &km).map_err(|e| format!("[split {}] {}", nm, e))?;
        Ok(r)
    }
}

impl Checker {
    /// for V = vwl(a, e) : a ; f ≡ a ; g: (MVR(a), MVR(g) ; e⁻¹, MVR(a ; g) ; V⁻¹ ≡ VCMV(…))
    pub(crate) fn abc_mvrvwl(&mut self, v: TmId) -> R<(TmId, TmId, TmId)> {
        let Tm::Coh(_, va) = self.st.tmd(v).clone() else { return Err("MVRVWL".into()) };
        let hd = self.mf_head("abc_mvrvwl", &mut |ck, gn| {
            let s = ck.st.star;
            let p = gn.v(ck, "P", s);
            let q = gn.v(ck, "Q", s);
            let mt = ck.st.arr(s, p, q);
            let x = gn.v(ck, "x", mt);
            let y = gn.v(ck, "y", mt);
            let at = ck.st.arr(mt, x, y);
            let a = gn.v(ck, "a", at);
            let z = gn.v(ck, "z", mt);
            let ft = ck.st.arr(mt, y, z);
            let f = gn.v(ck, "f", ft);
            let g = gn.v(ck, "g", ft);
            let et = ck.st.ty(Ty::Eqv(ft, f, g));
            let e = gn.v(ck, "e", et);
            let (l, r) = ck.abc_mvrvwl_sides(x, y, z, a, g, e)?;
            ck.eqv_of(l, r)
        })?;
        let (x, y, z, a, g, e) = (va[2], va[3], va[5], va[4], va[7], va[8]);
        let (l, _) = self.abc_mvrvwl_sides(x, y, z, a, g, e)?;
        let (_, ra, rb) = self.abc_mvrvwl_parts(x, y, z, a, g, e)?;
        let _ = l;
        let s = self.coh_at(hd, va)?;
        Ok((ra, rb, s))
    }

    fn abc_mvrvwl_parts(&mut self, x: TmId, y: TmId, z: TmId, a: TmId, g: TmId, e: TmId) -> R<(TmId, TmId, TmId)> {
        let rx = self.refl_any(x)?;
        let ry = self.refl_any(y)?;
        let rz = self.refl_any(z)?;
        let ma = self.abc_mvr(a, rx, ry)?;
        let mg = self.abc_mvr(g, ry, rz)?;
        let ei = self.mf_esym(e)?;
        let b = self.mf_etr(mg, ei)?;
        let ag = self.vc(a, g)?;
        let mag = self.abc_mvr(ag, rx, rz)?;
        Ok((mag, ma, b))
    }

    fn abc_mvrvwl_sides(&mut self, x: TmId, y: TmId, z: TmId, a: TmId, g: TmId, e: TmId) -> R<(TmId, TmId)> {
        let (mag, ma, b) = self.abc_mvrvwl_parts(x, y, z, a, g, e)?;
        let v = self.mf_vwl(a, e)?;
        let vi = self.mf_esym(v)?;
        let l = self.mf_etr(mag, vi)?;
        let r = self.abc_vcmv(ma, b)?;
        Ok((l, r))
    }
}

impl Checker {
    /// for V = vwr(e, a) : f ; a ≡ g ; a: (MVR(g) ; e⁻¹, MVR(a), MVR(g ; a) ; V⁻¹ ≡ VCMV(…))
    pub(crate) fn abc_mvrvwr(&mut self, v: TmId) -> R<(TmId, TmId, TmId)> {
        let Tm::Coh(_, va) = self.st.tmd(v).clone() else { return Err("MVRVWR".into()) };
        let hd = self.mf_head("abc_mvrvwr", &mut |ck, gn| {
            let s = ck.st.star;
            let p = gn.v(ck, "P", s);
            let q = gn.v(ck, "Q", s);
            let mt = ck.st.arr(s, p, q);
            let x = gn.v(ck, "x", mt);
            let y = gn.v(ck, "y", mt);
            let ft = ck.st.arr(mt, x, y);
            let f = gn.v(ck, "f", ft);
            let g = gn.v(ck, "g", ft);
            let et = ck.st.ty(Ty::Eqv(ft, f, g));
            let e = gn.v(ck, "e", et);
            let z = gn.v(ck, "z", mt);
            let at = ck.st.arr(mt, y, z);
            let a = gn.v(ck, "a", at);
            let (l, r, _, _) = ck.abc_mvrvwr_sides(x, y, z, g, e, a)?;
            ck.eqv_of(l, r)
        })?;
        let (x, y, g, e, z, a) = (va[2], va[3], va[5], va[6], va[7], va[8]);
        let (_, _, pa, pb) = self.abc_mvrvwr_sides(x, y, z, g, e, a)?;
        let s = self.coh_at(hd, va)?;
        Ok((pa, pb, s))
    }

    fn abc_mvrvwr_sides(&mut self, x: TmId, y: TmId, z: TmId, g: TmId, e: TmId, a: TmId) -> R<(TmId, TmId, TmId, TmId)> {
        let rx = self.refl_any(x)?;
        let ry = self.refl_any(y)?;
        let rz = self.refl_any(z)?;
        let mg = self.abc_mvr(g, rx, ry)?;
        let ei = self.mf_esym(e)?;
        let pa = self.mf_etr(mg, ei)?;
        let pb = self.abc_mvr(a, ry, rz)?;
        let ga = self.vc(g, a)?;
        let mga = self.abc_mvr(ga, rx, rz)?;
        let v = self.ac_vwr(e, a)?;
        let vi = self.mf_esym(v)?;
        let l = self.mf_etr(mga, vi)?;
        let r = self.abc_vcmv(pa, pb)?;
        Ok((l, r, pa, pb))
    }
}

impl Checker {
    /// the step moves of a KCOMP nest, in order
    pub(crate) fn abc_leaves(&mut self, k: TmId, out: &mut Vec<TmId>) -> R<()> {
        if let Ok((x, ks2)) = self.etr_parts(k) {
            if let Ok((_, cong)) = self.etr_parts(x) {
                if let Tm::Coh(_, ca) = self.st.tmd(cong).clone() {
                    // the congruence is acs_mvcong, or the cone's C7 where
                    // acs_mvcong builds that (C7's r is at len − 5 too)
                    if self.abc_hname(cong).is_some_and(|s| s.starts_with("acs_mvcong") || s.starts_with("C7_")) {
                        let ks1 = ca[ca.len() - 5];
                        if self.abc_kcomp(ks1, ks2)? == k {
                            self.abc_leaves(ks1, out)?;
                            return self.abc_leaves(ks2, out);
                        }
                    }
                }
            }
        }
        out.push(k);
        Ok(())
    }

    /// right-nested KCOMP of moves
    pub(crate) fn abc_kcomp_n(&mut self, ks: &[TmId]) -> R<TmId> {
        let mut cur = *ks.last().ok_or("KCOMP of nothing")?;
        for &k in ks[..ks.len() - 1].iter().rev() {
            cur = self.abc_kcomp(k, cur)?;
        }
        Ok(cur)
    }
}

impl Checker {
    /// L1A : mv(f ◃ π; ka ▹ p, ka ▹ q) ≡ f2 ◃ π, for ka : f ≡ f2 and π : p → q
    pub(crate) fn abc_l1a(&mut self, ka: TmId, pi: TmId) -> R<TmId> {
        let (mt, f, f2) = self.eq_ends(ka)?;
        let (ins, ll) = self.io(mt)?;
        let n = ins.len();
        let (pt, p, q) = self.cell_of(pi)?;
        let (_, _, b) = self.arr_parts(pt, "L1A")?;
        let h = self.mf_head(&format!("abc_l1a{}", n), &mut |ck, gn| {
            let st = ck.st.star;
            let ws = ck.objs_n(gn, n, "W");
            let ll = gn.v(ck, "L", st);
            let mt = ck.st.multi(ws, ll);
            let f = gn.v(ck, "f", mt);
            let f2 = gn.v(ck, "f2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f, f2));
            let ka = gn.v(ck, "ka", t);
            let b = gn.v(ck, "B", st);
            let pt = ck.st.arr(st, ll, b);
            let p = gn.v(ck, "p", pt);
            let q = gn.v(ck, "q", pt);
            let pit = ck.st.arr(pt, p, q);
            let pi = gn.v(ck, "pi", pit);
            let w = ck.whisk_l(f, pi)?;
            let kp = ck.cone_apl_pub(ka, p)?;
            let kq = ck.cone_apl_pub(ka, q)?;
            let l = ck.mv(w, kp, kq)?;
            let r = ck.whisk_l(f2, pi)?;
            ck.eqv_of(l, r)
        })?;
        let mut a = ins;
        a.extend([ll, f, f2, ka, b, p, q, pi]);
        self.coh_at(h, a)
    }
}

impl Checker {
    /// ABSK : |((e_x ▹ θ)⁻¹ ; as(k, u_x, θ))⁻¹| ≡ assoc_r(k, u_x, θ) ; (|e_x| ▹ θ), for e_x : k ; u_x ≡ c_x
    pub(crate) fn abc_absk(&mut self, ex: TmId, th: TmId) -> R<TmId> {
        let hd = self.mf_head("abc_absk", &mut |ck, gn| {
            let s = ck.st.star;
            let v = gn.v(ck, "V", s);
            let l = gn.v(ck, "L", s);
            let kt = ck.st.arr(s, v, l);
            let k = gn.v(ck, "k", kt);
            let ax = gn.v(ck, "Ax", s);
            let uxt = ck.st.arr(s, l, ax);
            let ux = gn.v(ck, "ux", uxt);
            let ay = gn.v(ck, "Ay", s);
            let tht = ck.st.arr(s, ax, ay);
            let th = gn.v(ck, "th", tht);
            let vx = ck.st.arr(s, v, ax);
            let cx = gn.v(ck, "cx", vx);
            let kux = ck.comp(k, ux)?;
            let ext = ck.st.ty(Ty::Eqv(vx, kux, cx));
            let ex = gn.v(ck, "ex", ext);
            let (l, r) = ck.abc_absk_sides(k, ux, th, ex)?;
            ck.eqv_of(l, r)
        })?;
        let ext = self.infer(ex)?;
        let Ty::Eqv(vx, kux, cx) = self.st.tyd(ext).clone() else { return Err("ABSK".into()) };
        let Tm::Coh(_, ka) = self.st.tmd(kux).clone() else { return Err("ABSK".into()) };
        let (k, ux) = (ka[ka.len() - 3], ka[ka.len() - 1]);
        let (_, v, ax) = self.arr_parts(vx, "ABSK")?;
        let (_, l) = self.ends3(k)?;
        let (_, ay) = self.ends3(th)?;
        self.coh_at(hd, vec![v, l, k, ax, ux, ay, th, cx, ex])
    }

    fn abc_absk_sides(&mut self, k: TmId, ux: TmId, th: TmId, ex: TmId) -> R<(TmId, TmId)> {
        let wx = self.mf_wr(ex, th)?;
        let wxs = self.esym1(wx)?;
        let asx = self.mf_as(k, ux, th)?;
        let want = self.etr_any(wxs, asx)?;
        let ws = self.esym1(want)?;
        let l = self.coh_abs(ws)?;
        let a = self.assoc_r(k, ux, th)?;
        let aex = self.coh_abs(ex)?;
        let bx = self.whisk_r(aex, th)?;
        let r = self.comp(a, bx)?;
        Ok((l, r))
    }
}

/// the forward chain after L1 (it uses only the T-level data, never κ_ε or Φ)
pub(crate) struct Fwd0 {
    pub x2: TmId,
    pub s2: TmId,
    pub sqe: TmId,
    pub sgm: crate::acsig::AcSigma,
    pub cc: TmId,
}

impl Checker {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn abc_fwd0(&mut self, b: BrepId, c: &[TmId], c2: &[TmId], m: &[TmId], g: usize, sgtp: &[TmId], l2p: TmId, ump: TmId, ws: &[TmId]) -> R<Fwd0> {
        let bi = self.interval()?;
        let icar = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        let ups: Vec<TmId> = (1..=3).map(|x| self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]))).collect();
        let bu = self.sig_upsilon(b)?;
        let pig = bu[g];
        let ws = ws.to_vec();
        let sig = self.mcomp_canon(vec![l2p, ump])?;
        let s2 = self.abc_ich_sqa(&ws, icar, ups[0], ups[1], ups[2], sig, pig)?;
        let x1 = self.mcomp_canon(vec![pig, sig])?;
        let lpg = self.whisk_l(l2p, pig)?;
        let x2 = self.mcomp_canon(vec![lpg, ump])?;
        let _ = (x1, x2);
        let xp = self.ac_det_conj(b, &sgtp, g)?;
        let t = self.infer(xp)?;
        let _ = t;
        let e1 = self.abc_as(ump, l2p, pig)?;
        let (_, _, cj) = self.eq_ends(xp)?;
        let (ke, ag, ke2) = self.ac_conj_parts(cj)?;
        let cm = self.abc_cm(ke, ag, ke2)?;
        let xpm = self.mf_etr(xp, cm)?;
        // â_g = mv(Cut(σ_f), refl, u), then Cut-β
        // 1 ◃ â_g ≡ mv(â_g, λ⁻¹, λ⁻¹)
        let ag1 = ag;
        let Tm::Coh(_, wa) = self.st.tmd(ag1).clone() else { return Err("internal: 1 ◃ â_g".into()) };
        let ag = *wa.last().unwrap();
        if ag != sgtp[g] { return Err(format!("â_g differs: {}", self.ppr(ag))); }
        let ul = self.abc_ul(ag)?;
        let uli = self.acc_mvi(ul)?;
        let (_, _, ulr) = self.eq_ends(uli)?;
        let Tm::Coh(_, ula) = self.st.tmd(ulr).clone() else { return Err("internal: UL".into()) };
        let (l0, l1) = (ula[ula.len() - 5], ula[ula.len() - 2]);
        let u2 = self.acs_mvcong_pub(uli, ke, ke2)?;
        let u3 = self.acc_mvmv(ag, l0, l1, ke, ke2)?;
        let xpm = self.mf_chain(vec![xpm, u2, u3])?;
        let (_, _, xr) = self.eq_ends(xpm)?;
        let Tm::Coh(_, xa) = self.st.tmd(xr).clone() else { return Err("internal: X".into()) };
        let (ke, ke2) = (xa[xa.len() - 5], xa[xa.len() - 2]);
        let e2 = self.abc_wle(ump, xpm)?;
        let e3 = self.acc_wmv(ump, ag, ke, ke2)?;
        let Tm::Coh(_, aa) = self.st.tmd(ag).clone() else { return Err("internal: â_g".into()) };
        let (cut, rf, uu) = (aa[aa.len() - 1], aa[aa.len() - 5], aa[aa.len() - 2]);
        let (_, _, e3r) = self.eq_ends(e3)?;
        let Tm::Coh(_, e3a) = self.st.tmd(e3r).clone() else { return Err("internal: E3".into()) };
        let (w0, w1) = (e3a[e3a.len() - 5], e3a[e3a.len() - 2]);
        let e4a = self.acc_wmv(ump, cut, rf, uu).map_err(|x| format!("[e4a] {}", x))?;
        let e4 = self.acs_mvcong_pub(e4a, w0, w1).map_err(|x| format!("[e4] {}", x))?;
        let (_, _, e4ar) = self.eq_ends(e4a)?;
        let Tm::Coh(_, e4aa) = self.st.tmd(e4ar).clone() else { return Err("internal: E4".into()) };
        let (v0, v1, wcut) = (e4aa[e4aa.len() - 5], e4aa[e4aa.len() - 2], e4aa[e4aa.len() - 1]);
        let e5 = self.acc_mvmv(wcut, v0, v1, w0, w1).map_err(|x| format!("[e5] {}", x))?;
        let mut wsi = ws.clone();
        wsi.push(icar);
        let (tb, _, _) = self.ac_tsig(&wsi)?;
        let (xi, yi, th) = self.ac_arrow_ends(b, g)?;
        let sgm = self.ac_sigma(th, m[xi - 1], m[yi - 1], c[g - 1], c2[g - 1], m[g - 1])?;
        let cb = self.acc_cutbeta(tb, sgm.cell).map_err(|x| format!("[cb] {}", x))?;
        let (_, _, e5r) = self.eq_ends(e5)?;
        let Tm::Coh(_, e5a) = self.st.tmd(e5r).clone() else { return Err("internal: E5".into()) };
        let (y0, y1) = (e5a[e5a.len() - 5], e5a[e5a.len() - 2]);
        let e6 = self.acs_mvcong_pub(cb, y0, y1).map_err(|x| format!("[e6] {}", x))?;
        let (_, _, cbr) = self.eq_ends(cb)?;
        let Tm::Coh(_, cba) = self.st.tmd(cbr).clone() else { return Err("internal: Cut-β".into()) };
        let (sf, z0, z1) = (cba[cba.len() - 1], cba[cba.len() - 5], cba[cba.len() - 2]);
        let e7 = self.acc_mvmv(sf, z0, z1, y0, y1).map_err(|x| format!("[e7] {}", x))?;
        let ee = self.mf_chain(vec![e1, e2, e3, e4, e5, e6, e7])?;
        let t = self.infer(ee)?;
        // x1 ≡ mv(σ_f, Ka ; ap⁻¹, Kb ; aq⁻¹)
        let _ = t;
        let ei = self.acc_mvi(ee).map_err(|x| format!("[mvi] {}", x))?;
        let (_, _, eir) = self.eq_ends(ei)?;
        let Tm::Coh(_, eia) = self.st.tmd(eir).clone() else { return Err("internal: E′".into()) };
        let (inner, q0, q1) = (eia[eia.len() - 1], eia[eia.len() - 5], eia[eia.len() - 2]);
        let Tm::Coh(_, ina) = self.st.tmd(inner).clone() else { return Err("internal: E′".into()) };
        let (ka0, kb0) = (ina[ina.len() - 5], ina[ina.len() - 2]);
        let mm = self.acc_mvmv(sgm.cell, ka0, kb0, q0, q1)?;
        let ef = self.mf_etr(ei, mm)?;
        let sqe = self.abc_sqe(&ws, icar, ef, ups[0], ups[1], ups[2]).map_err(|x| format!("[SQE] {}", x))?;
        // σ_f = mv(N, κ_y⁻¹, κ_x), N := M[–, i]: SQE along refl
        let rf = self.refl_any(sgm.cell)?;
        let sqe2 = self.abc_sqe(&ws, icar, rf, ups[0], ups[1], ups[2]).map_err(|x| format!("[SQE2] {}", x))?;
        // S12 : mv2(reo, reo, rvs, rvt; sqa(N, i)) ≡ M[i, –][i]
        let mm = sgm.ev[0];
        let (_, _, cc) = { let t = self.infer(mm)?; let (ins, c) = self.io(t)?; (ins, 0, c) };
        let jkc = [icar, icar, cc];
        let v = vec![ups[0], ups[1], ups[2], ups[0], ups[1], ups[2], mm];
        let hs12 = self.h_s12(ws.len())?;
        let s12 = self.coh_at(hs12, Self::gm2_args(&ws, jkc, &v)).map_err(|x| format!("[S12] {}", x))?;
        let s12i = self.abc_mv2i(s12).map_err(|x| format!("[S12 inv] {}", x))?;
        let (_, sq2l, _) = self.eq_ends(sqe2)?;
        let (_, _, sqer) = self.eq_ends(sqe)?;
        let (_, s12l, _) = self.eq_ends(s12i)?;
        // CYLMV, MVI, κᵢ(R)
        let rp = sgm.rparts.clone();
        let ev = sgm.ev.clone();
        let (cy, mi) = self.g2_cyl_mvi(&ws, icar, cc, ups[0], ups[1], ups[2], mm, ev[2], ev[1], ev[9], ev[8], rp[0], rp[6], rp[4], rp[1], rp[5], rp[2]).map_err(|x| format!("[CYLMV/MVI] {}", x))?;
        let cyi = self.abc_mv2i(cy).map_err(|x| format!("[CYLMV inv] {}", x))?;
        let mvi_r = self.mf_etr(mi, rp[3]).map_err(|x| format!("[MVI;κᵢ] {}", x))?;
        let mhi = self.abc_mvhi(mvi_r).map_err(|x| format!("[MVH inv] {}", x))?;
        let lk = |ck: &mut Checker, a: TmId, b: TmId| -> R<bool> { let (_, _, r) = ck.eq_ends(a)?; let Tm::Coh(_, aa) = ck.st.tmd(r).clone() else { return Ok(false) }; let (_, l, _) = ck.eq_ends(b)?; Ok(*aa.last().unwrap() == l) };
        let l1 = lk(self, s12i, cyi)?;
        let l2 = lk(self, cyi, mhi)?;
        let t = self.infer(mhi)?;
        let out0 = format!("CY/MVI links {} {} rr {}", l1, l2, self.pp_ty(t).len());
        let (_, _, mr) = self.eq_ends(cyi)?;
        let _ = mr;
        let x6 = self.abc_fold(cyi, mhi).map_err(|x| format!("[fold 6] {}", x))?;
        let x5 = self.abc_fold(s12i, x6).map_err(|x| format!("[fold 5] {}", x))?;
        let x4 = self.abc_fold(sqe2, x5).map_err(|x| format!("[fold 4] {}", x))?;
        let x3 = self.abc_fold(sqe, x4).map_err(|x| format!("[fold 3] {}", x))?;
        let x2 = self.abc_fold(s2, x3).map_err(|x| format!("[fold 2] {}", x))?;
        let _ = (out0, sq2l, sqer, s12l, ef);
        Ok(Fwd0 { x2, s2, sqe, sgm, cc })
    }
}

/// the T-level data B_f's rebuild needs (W2)
pub(crate) struct W2Ctx {
    pub b: BrepId,
    pub sgt: Vec<TmId>,
    pub l2: TmId,
    pub um: TmId,
    pub ws: Vec<TmId>,
    pub tl: Vec<Option<(TmId, TmId)>>,
    pub tb: BrepId,
    pub g: usize,
}

impl Checker {
    /// a move chain (5 factors from Ks … SQE, then SQE's, PA's and Z ▹ π) ≡ e_y(k_ε)⁻¹:
    /// IKA at end ε, then KFB₀
    pub(crate) fn abc_conv_y(&mut self, cx: &W2Ctx, f0: &Fwd0, chain: TmId, eps: usize) -> R<TmId> {
        let bi = self.interval()?;
        let icar = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        let ups: Vec<TmId> = (1..=3).map(|x| self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]))).collect();
        let bu = self.sig_upsilon(cx.b)?;
        let (_, yi, _) = self.ac_arrow_ends(cx.b, cx.g)?;
        let mut fs = vec![];
        self.abc_etr_factors(chain, &mut fs);
        if fs.len() != 8 { return Err(format!("W2: a y-move with {} factors: {}", fs.len(), self.ppr(chain).chars().take(300).collect::<String>())) }
        let rest = { let x = self.etr_any(fs[6], fs[7])?; self.etr_any(fs[5], x)? };
        let sgm = &f0.sgm;
        let ev = sgm.ev.clone();
        let mm = ev[0];
        let a = sgm.aks[0].clone();
        let ak = self.arr_ak_at(a[0], a[1], a[2], a[3], a[4], a[5], a[6], eps)?;
        let ak0 = self.adf_sl(ak)?;
        let (_, k, _) = self.eq_ends(ak0)?;
        let (p, k0m, kp) = if eps == 0 { (ups[0], ev[1], ev[3]) } else { (ups[1], ev[8], ev[10]) };
        let ika = self.abc_ika(&cx.ws, icar, icar, f0.cc, mm, p, ups[0], k0m, kp, sgm.ky, k, ak0, rest).map_err(|x| format!("[IKA{}] {}", eps, x))?;
        let (_, il, ir) = self.eq_ends(ika)?;
        if il != chain { return Err(format!("W2: IKA{}'s left end is not the y-move", eps)) }
        let el = self.cone_beta_eq(cx.b, &cx.sgt, yi)?;
        let beta = cx.tl[yi].ok_or("internal: β_y")?.1;
        let mut lv = vec![];
        self.abc_etr_factors(el, &mut lv);
        let v1 = self.esym_arg_pub(lv[0])?;
        let kfb0 = self.abc_kfb0(cx.um, cx.l2, bu[yi], &cx.ws, ups[eps], [v1, lv[1], lv[2]], beta, k).map_err(|x| format!("[KFB0 {}] {}", eps, x))?;
        let (_, bl, _) = self.eq_ends(kfb0)?;
        if bl != ir {
            return Err(format!("W2: KFB0 at {} does not continue IKA", eps))
        }
        self.mf_etr(ika, kfb0)
    }

    /// a move chain at x ≡ (e_x(k_ε) ▹ θ)⁻¹ ; as: IKG at end ε, then KGB₀
    pub(crate) fn abc_conv_x(&mut self, cx: &W2Ctx, f0: &Fwd0, chain: TmId, eps: usize) -> R<TmId> {
        let bi = self.interval()?;
        let icar = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        let ups: Vec<TmId> = (1..=3).map(|x| self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]))).collect();
        let bu = self.sig_upsilon(cx.b)?;
        let (xi, _, th) = self.ac_arrow_ends(cx.b, cx.g)?;
        let mut kmf = vec![];
        self.abc_etr_factors(chain, &mut kmf);
        if kmf.len() != 8 { return Err(format!("W2: an x-move with {} factors", kmf.len())) }
        let rest = { let x = self.etr_any(kmf[6], kmf[7])?; self.etr_any(kmf[5], x)? };
        let sgm = &f0.sgm;
        let ev = sgm.ev.clone();
        let (cc, mm) = (f0.cc, ev[0]);
        let ws = cx.ws.clone();
        let a = sgm.aks[1].clone();
        let ak = self.arr_ak_at(a[0], a[1], a[2], a[3], a[4], a[5], a[6], eps)?;
        let ak1 = self.adf_sl(ak)?;
        let (_, k, _) = self.eq_ends(ak1)?;
        let a = sgm.aks[2].clone();
        let ak = self.arr_ak_at(a[0], a[1], a[2], a[3], a[4], a[5], a[6], eps)?;
        let akt = self.adf_sl(ak)?;
        let (_, kt0, akr) = self.eq_ends(akt)?;
        if kt0 != k { return Err("internal: the two Ak's at x₁ are about different κ's".into()) }
        let (_, t1) = self.etr_parts(akr)?;
        let akt2 = self.abc_mvl(akt)?;
        let (p, k0m, kp) = if eps == 0 { (ups[0], ev[1], ev[4]) } else { (ups[1], ev[8], ev[11]) };
        if std::env::var("KAC_LT").is_ok() {
            // σ_f ends at L_θ: the x-move is IKA-shaped, κ(Q)⁻¹ ; refl ; ept(κ(M), q)⁻¹ ; reo⁻¹ ; ept(kx⁻¹, p) ; REST ≡ k⁻¹ ; REST
            let ikx = self.abc_ika(&ws, icar, icar, cc, mm, p, ups[1], k0m, kp, sgm.kx, k, ak1, rest).map_err(|x| format!("[IKX{}] {}", eps, x))?;
            let (_, il, ir) = self.eq_ends(ikx)?;
            if il != chain { return Err(format!("W2: IKX{}'s left end is not the x-move", eps)) }
            let Tm::Coh(_, a) = self.st.tmd(kmf[5]).clone() else { return Err("internal: SQE's move".into()) };
            let x3 = a[a.len() - 2];
            let mut lv = vec![];
            self.abc_etr_factors(x3, &mut lv);
            for (i, f) in lv.iter().enumerate() { eprintln!("KLT: KA′ factor {} = {}", i, self.abc_dtree(*f, 2).chars().take(300).collect::<String>()); }
            eprintln!("KLT: IKX ok; right end {}", self.abc_dtree(ir, 2).chars().take(400).collect::<String>());
            eprintln!("KLT: AKθ = {}", self.abc_dtree(akt, 3).chars().take(400).collect::<String>());
            let betap = self.esym_arg_pub(lv[0])?;
            let Tm::Coh(_, a) = self.st.tmd(lv[1]).clone() else { return Err("internal: unit".into()) };
            let unit = *a.last().unwrap();
            let Tm::Coh(_, a) = self.st.tmd(lv[2]).clone() else { return Err("internal: E′".into()) };
            let ev2 = *a.last().unwrap();
            let elx = self.cone_beta_eq(cx.b, &cx.sgt, xi)?;
            let mut ef = vec![];
            self.abc_etr_factors(ev2, &mut ef);
            let mut xf = vec![];
            self.abc_etr_factors(elx, &mut xf);
            if ef.len() != 4 || xf.len() != 3 { return Err("internal: E′ / e_Lx shapes".into()) }
            let v1 = self.esym_arg_pub(xf[0])?;
            let ge = self.abc_ge(v1, xf[1], xf[2])?;
            let cg = self.abc_cg(ef[0], ef[1], th, ef[3], ge)?;
            let tk0 = self.ac_tlk(cx.tb, unit)?;
            let tk = self.abc_mvl2(tk0)?;
            eprintln!("KLT: Tk = {}", self.abc_dtree(tk, 3).chars().take(400).collect::<String>());
            let betax = cx.tl[xi].ok_or("internal: β_x")?.1;
            let a2 = sgm.aks[2].clone();
            let uth = self.arr_uniq0(a2[0], a2[1], a2[2], a2[3], a2[4], a2[5], a2[6])?;
            let kap = { let Tm::Coh(_, ta) = self.st.tmd(t1).clone() else { return Err("internal: thz".into()) }; ta[ta.len() - 1] };
            let kgb = self.abc_kgb0_lt(cx.um, cx.l2, bu[xi], th, &ws, ups[eps], elx, betax, kap, uth, k, akt, unit, betap, tk, ev2, cg).map_err(|x| format!("[KGB0lt {}] {}", eps, x))?;
            let (_, kl, _) = self.eq_ends(kgb)?;
            if kl != ir { return Err(format!("W2: KGB0lt at {}'s left end: {} vs {}", eps, self.abc_dtree(kl, 2).chars().take(300).collect::<String>(), self.abc_dtree(ir, 2).chars().take(300).collect::<String>())) }
            return self.mf_etr(ikx, kgb);
        }
        let ikg = self.abc_ikg(&ws, icar, icar, cc, mm, p, ups[1], k0m, kp, sgm.kx, k, ak1, ev[7], t1, akt2, rest).map_err(|x| format!("[IKG{}] {}", eps, x))?;
        let (_, il, ir) = self.eq_ends(ikg)?;
        if il != chain { return Err(format!("W2: IKG{}'s left end is not the x-move", eps)) }
        let (t1s, _) = self.etr_parts(ir)?;
        let t1 = self.esym_arg_pub(t1s)?;
        let Tm::Coh(_, ta) = self.st.tmd(t1).clone() else { return Err("internal: thz".into()) };
        let (ppx, kap) = (ta[ta.len() - 4], ta[ta.len() - 1]);
        let Tm::Coh(_, a) = self.st.tmd(kmf[5]).clone() else { return Err("internal: SQE's move".into()) };
        let x3 = a[a.len() - 2];
        let mut lv = vec![];
        self.abc_etr_factors(x3, &mut lv);
        if lv.len() != 4 { return Err("internal: KA′'s shape".into()) }
        let betap = self.esym_arg_pub(lv[0])?;
        let Tm::Coh(_, a) = self.st.tmd(lv[1]).clone() else { return Err("internal: unit".into()) };
        let unit = *a.last().unwrap();
        let Tm::Coh(_, a) = self.st.tmd(lv[2]).clone() else { return Err("internal: E′".into()) };
        let ev2 = *a.last().unwrap();
        let lhs = self.abc_kgb0_lhs(cx.um, cx.l2, bu[xi], th, &ws, ups[eps], ppx, kap, unit, betap, ev2)?;
        if lhs != ir { return Err(format!("W2: KGB0 at {}'s left end", eps)) }
        let elx = self.cone_beta_eq(cx.b, &cx.sgt, xi)?;
        let mut ef = vec![];
        self.abc_etr_factors(ev2, &mut ef);
        let mut xf = vec![];
        self.abc_etr_factors(elx, &mut xf);
        if ef.len() != 4 || xf.len() != 3 { return Err("internal: E′ / e_Lx shapes".into()) }
        let v1 = self.esym_arg_pub(xf[0])?;
        let ge = self.abc_ge(v1, xf[1], xf[2])?;
        let cg = self.abc_cg(ef[0], ef[1], th, ef[3], ge)?;
        let tk0 = self.ac_tlk(cx.tb, unit)?;
        let tk = self.abc_mvl2(tk0)?;
        let betax = cx.tl[xi].ok_or("internal: β_x")?.1;
        let kgb = self.abc_kgb0(cx.um, cx.l2, bu[xi], th, &ws, ups[eps], elx, betax, kap, unit, betap, tk, ev2, cg).map_err(|x| format!("[KGB0 {}] {}", eps, x))?;
        self.mf_etr(ikg, kgb)
    }

    /// B_f at end ε rebuilt from the forward chain (W2): the c_g half (ε = 0, from
    /// the ks split) or the c′_g half (ε = 1, from the kt split), moved to k_ε by
    /// Z, its moves identified with uniq's e_v(k_ε), then put in β shape
    pub(crate) fn abc_bf_w2(&mut self, cx: &W2Ctx, c: &[TmId], c2: &[TmId], m: &[TmId], e: &[Option<TmId>], eps: usize) -> R<TmId> {
        let g = cx.g;
        let f0 = self.abc_fwd0(cx.b, c, c2, m, g, &cx.sgt, cx.l2, cx.um, &cx.ws)?;
        let bi = self.interval()?;
        let ups: Vec<TmId> = (1..=3).map(|x| self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]))).collect();
        let bu = self.sig_upsilon(cx.b)?;
        let (xi, yi, th) = self.ac_arrow_ends(cx.b, g)?;
        let col = self.abc_collapse(f0.x2)?;
        let (_, _, cr) = self.eq_ends(col)?;
        let Tm::Coh(_, ca) = self.st.tmd(cr).clone() else { return Err("W2: the collapsed chain".into()) };
        let nn = ca.len() - 14;
        let k = if eps == 0 { ca[nn + 9] } else { ca[nn + 12] };
        let mut lv = vec![];
        self.abc_leaves(k, &mut lv)?;
        let mut hs = vec![];
        for &l in &lv {
            let (a, bb, _) = self.abc_split_rec(l)?;
            hs.push(if eps == 0 { a } else { bb });
        }
        let za = self.adf_za(cx.um, cx.l2, &cx.ws, ups[eps])?;
        let l1a = self.abc_l1a(za, bu[g])?;
        hs.push(l1a);
        let hp = self.abc_kcomp_n(&hs)?;
        let (_, l, w0) = self.eq_ends(hp)?;
        let Tm::Coh(_, la) = self.st.tmd(l).clone() else { return Err("W2: the half's left end".into()) };
        let (s, ky, kx) = (*la.last().unwrap(), la[la.len() - 5], la[la.len() - 2]);
        let cy = self.abc_conv_y(cx, &f0, ky, eps)?;
        let cxm = self.abc_conv_x(cx, &f0, kx, eps)?;
        let ey = e[yi - 1].ok_or("W2: e_y")?;
        let ex = e[xi - 1].ok_or("W2: e_x")?;
        let (_, _, want) = self.eq_ends(cxm)?;
        let mk = self.abc_mvk(s, cy, cxm)?;
        let mks = self.mf_esym(mk)?;
        let hq = self.mf_etr(mks, hp)?;
        let xs = self.abc_xs(ey, want, hq)?;
        let absk = self.abc_absk(ex, th)?;
        let absks = self.mf_esym(absk)?;
        let vw = self.mf_vwl(w0, absks)?;
        let u = self.plug(cx.um, &cx.ws, &[ups[eps]])?;
        let k0 = self.comp(u, cx.l2)?;
        let a = self.assoc_r(k0, bu[xi], th)?;
        let aex = self.coh_abs(ex)?;
        let bx = self.whisk_r(aex, th)?;
        let v3 = self.ac_v3(w0, a, bx)?;
        self.mf_chain(vec![v3, vw, xs])
    }
}

impl Checker {
    /// for V = evcr(a, k) : a ; b ≡ a ; b₂ (or evcl(k, b) : a ; b ≡ a₂ ; b), over n inputs:
    /// the halves of MVR(V's right end) ; V⁻¹ and its ≡ to their VCMV
    pub(crate) fn abc_mvrevc(&mut self, v: TmId) -> R<(TmId, TmId, TmId)> {
        let right = self.abc_hname(v).as_deref() == Some("evcr");
        let Tm::Coh(_, va) = self.st.tmd(v).clone() else { return Err("MVREVC".into()) };
        let n = va.len() - 8;
        let hd = self.mf_head(&format!("abc_mvrevc{}{}", n, if right { "r" } else { "l" }), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let f = gn.v(ck, "f", mt);
            let gg = gn.v(ck, "g", mt);
            let fg = ck.st.arr(mt, f, gg);
            let vv = if right {
                let a = gn.v(ck, "a", fg);
                let h = gn.v(ck, "h", mt);
                let gh = ck.st.arr(mt, gg, h);
                let _b = gn.v(ck, "b", gh);
                let b2 = gn.v(ck, "b2", gh);
                let t = ck.eqv_of(_b, b2)?;
                let k = gn.v(ck, "k", t);
                ck.evcr_at(a, k)?
            } else {
                let a = gn.v(ck, "a", fg);
                let a2 = gn.v(ck, "a2", fg);
                let t = ck.eqv_of(a, a2)?;
                let k = gn.v(ck, "k", t);
                let h = gn.v(ck, "h", mt);
                let gh = ck.st.arr(mt, gg, h);
                let b = gn.v(ck, "b", gh);
                ck.evcl_at(k, b)?
            };
            let (l, r, _, _) = ck.abc_mvrevc_sides(vv, right)?;
            ck.eqv_of(l, r)
        })?;
        let (_, _, pa, pb) = self.abc_mvrevc_sides(v, right)?;
        let s = self.coh_at(hd, va)?;
        Ok((pa, pb, s))
    }

    fn abc_mvrevc_sides(&mut self, v: TmId, right: bool) -> R<(TmId, TmId, TmId, TmId)> {
        let Tm::Coh(_, va) = self.st.tmd(v).clone() else { return Err("MVREVC".into()) };
        let n = va.len() - 8;
        let (f, gg, h) = (va[n + 1], va[n + 2], if right { va[n + 4] } else { va[n + 6] });
        let rf = self.refl_any(f)?;
        let rg = self.refl_any(gg)?;
        let rh = self.refl_any(h)?;
        let k = if right { va[n + 7] } else { va[n + 5] };
        let ks = self.mf_esym(k)?;
        let (pa, pb, whole) = if right {
            let (a, b2) = (va[n + 3], va[n + 6]);
            let pa = self.abc_mvr(a, rf, rg)?;
            let mb = self.abc_mvr(b2, rg, rh)?;
            let pb = self.mf_etr(mb, ks)?;
            (pa, pb, self.vc(a, b2)?)
        } else {
            let (a2, b) = (va[n + 4], va[n + 7]);
            let ma = self.abc_mvr(a2, rf, rg)?;
            let pa = self.mf_etr(ma, ks)?;
            let pb = self.abc_mvr(b, rg, rh)?;
            (pa, pb, self.vc(a2, b)?)
        };
        let mw = self.abc_mvr(whole, rf, rh)?;
        let vi = self.mf_esym(v)?;
        let l = self.mf_etr(mw, vi)?;
        let r = self.abc_vcmv(pa, pb)?;
        Ok((l, r, pa, pb))
    }
}

impl Checker {
    /// x ; rest ≡ x₂ ; rest from E : x ≡ x₂ (x, x₂ : A ≡ B, rest : B ≡ C, cells between maps)
    pub(crate) fn abc_etrl(&mut self, e: TmId, rest: TmId) -> R<TmId> {
        let (_, x, x2) = self.eq_ends(e)?;
        let (ct, a, b) = self.eq_ends(x)?;
        let (_, _, c) = self.eq_ends(rest)?;
        let (mt, f, g) = self.cell_of_ty(ct)?;
        let (ins, out) = self.io(mt)?;
        let n = ins.len();
        let hd = self.mf_head(&format!("abc_etrl_{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let f = gn.v(ck, "f", mt);
            let g = gn.v(ck, "g", mt);
            let ct = ck.st.arr(mt, f, g);
            let a = gn.v(ck, "A", ct);
            let b = gn.v(ck, "B", ct);
            let xt = ck.st.ty(Ty::Eqv(ct, a, b));
            let x = gn.v(ck, "x", xt);
            let x2 = gn.v(ck, "x2", xt);
            let et = ck.st.ty(Ty::Eqv(xt, x, x2));
            let e = gn.v(ck, "E", et);
            let _ = e;
            let c = gn.v(ck, "Cc", ct);
            let rt = ck.st.ty(Ty::Eqv(ct, b, c));
            let rest = gn.v(ck, "rest", rt);
            let l = ck.mf_etr(x, rest)?;
            let r = ck.mf_etr(x2, rest)?;
            ck.eqv_of(l, r)
        })?;
        let mut args = ins;
        args.extend([out, f, g, a, b, x, x2, e, c, rest]);
        self.coh_at(hd, args)
    }

    fn cell_of_ty(&mut self, ct: TyId) -> R<(TyId, TmId, TmId)> {
        match self.st.tyd(ct).clone() {
            Ty::Arr(mt, f, g) => Ok((mt, f, g)),
            _ => Err("not a cell type between maps".into()),
        }
    }
}

impl Checker {
    /// debug: the first places where two terms differ (KBCA_DIFF)
    pub(crate) fn abc_diff(&mut self, a: TmId, b: TmId, d: usize) {
        if a == b || d > 12 { return }
        match (self.st.tmd(a).clone(), self.st.tmd(b).clone()) {
            (Tm::Coh(h1, x), Tm::Coh(h2, y)) if h1 == h2 && x.len() == y.len() => {
                for (i, (u, v)) in x.iter().zip(y.iter()).enumerate() {
                    if u != v {
                        eprintln!("{}arg {} of {}", " ".repeat(d), i, self.abc_hname(a).unwrap_or_default());
                        self.abc_diff(*u, *v, d + 1);
                        return;
                    }
                }
            }
            _ => {
                eprintln!("{}A = {}", " ".repeat(d), self.ppr(a).chars().take(400).collect::<String>());
                eprintln!("{}B = {}", " ".repeat(d), self.ppr(b).chars().take(400).collect::<String>());
            }
        }
    }
}

impl Checker {
    /// IKA at its generic context, with REST replaced
    pub(crate) fn abc_ika_inst(&mut self, v: &IkaCtx, rest: TmId) -> R<TmId> {
        let n = v.ws.len();
        let _ = n;
        // AK is the entry after k: rebuild its type's instance by name
        self.abc_ika(&v.ws, v.jj, v.kk, v.c, v.m, v.p, v.q, v.k0m, v.kp, v.ky, v.k, v.ak, rest)
    }
}

pub(crate) struct IkaCtx {
    pub ws: Vec<TmId>,
    pub jj: TmId, pub kk: TmId, pub c: TmId, pub m: TmId, pub p: TmId, pub q: TmId,
    pub k0m: TmId, pub kp: TmId, pub ky: TmId, pub k: TmId, pub rest: TmId, pub ff: TmId, pub ak: TmId,
}

impl Checker {
    /// IKA's generic context (shared with the RT/Kα heads over it)
    pub(crate) fn abc_ika_ctx(&mut self, gn: &mut crate::grpd::Gen, n: usize) -> R<IkaCtx> {
        let ck = self;
        let st = ck.st.star;
        let ws = ck.objs_n(gn, n, "W");
        let jj = gn.v(ck, "J", st);
        let kk = gn.v(ck, "K", st);
        let c = gn.v(ck, "C", st);
        let mt3 = ck.st.multi([ws.clone(), vec![jj, kk]].concat(), c);
        let m = gn.v(ck, "M", mt3);
        let pj = ck.st.multi(vec![], jj);
        let p = gn.v(ck, "p", pj);
        let pk = ck.st.multi(vec![], kk);
        let q = gn.v(ck, "q", pk);
        let mtk = ck.st.multi([ws.clone(), vec![kk]].concat(), c);
        let mtj = ck.st.multi([ws.clone(), vec![jj]].concat(), c);
        let mt = ck.st.multi(ws.clone(), c);
        let idk = ck.id(kk)?;
        let idj = ck.id(jj)?;
        let mp = ck.plug(m, &ws, &[p, idk])?;
        let pp = gn.v(ck, "P", mtk);
        let t = ck.st.ty(Ty::Eqv(mtk, mp, pp));
        let k0m = gn.v(ck, "k0M", t);
        let ppq = ck.plug(pp, &ws, &[q])?;
        let cy = gn.v(ck, "cy", mt);
        let t = ck.st.ty(Ty::Eqv(mt, ppq, cy));
        let kp = gn.v(ck, "kP", t);
        let py = gn.v(ck, "py", mtj);
        let mq = ck.plug(m, &ws, &[idj, q])?;
        let t = ck.st.ty(Ty::Eqv(mtj, py, mq));
        let ky = gn.v(ck, "ky", t);
        let pyp = ck.plug(py, &ws, &[p])?;
        let t = ck.st.ty(Ty::Eqv(mt, pyp, cy));
        let k = gn.v(ck, "k", t);
        let kyz = ck.acs_wz(ky, &ws, p)?;
        let xc = ck.acs_xc(&ws, m, p, q)?;
        let w0 = ck.acs_wz(k0m, &ws, q)?;
        let r3 = ck.etr_any(w0, kp)?;
        let r2 = ck.etr_any(xc, r3)?;
        let r1 = ck.etr_any(kyz, r2)?;
        let t = ck.eqv_of(k, r1)?;
        let ak = gn.v(ck, "AK", t);
        let ff = gn.v(ck, "F", mt);
        let t = ck.st.ty(Ty::Eqv(mt, pyp, ff));
        let rest = gn.v(ck, "REST", t);
        Ok(IkaCtx { ws, jj, kk, c, m, p, q, k0m, kp, ky, k, rest, ff, ak })
    }
}

pub(crate) struct KfbCtx {
    pub ws: Vec<TmId>, pub um: TmId, pub l: TmId, pub p: TmId, pub z: TmId,
    pub v: [TmId; 3], pub ah: TmId, pub beta: TmId, pub kap: TmId, pub uu: TmId, pub ej: TmId, pub lk: TmId, pub ek: TmId,
}

impl Checker {
    /// KFB's generic context (shared with the Kα heads over it)
    pub(crate) fn abc_kfb_ctx(&mut self, gn: &mut crate::grpd::Gen, n: usize) -> R<KfbCtx> {
        let ck = self;
        let st = ck.st.star;
        let ws = ck.objs_n(gn, n, "W");
        let kk = gn.v(ck, "K", st);
        let t = gn.v(ck, "T", st);
        let ut = ck.st.multi([ws.clone(), vec![kk]].concat(), t);
        let um = gn.v(ck, "um", ut);
        let ll = gn.v(ck, "L", st);
        let lt = ck.st.arr(st, t, ll);
        let l = gn.v(ck, "l", lt);
        let a = gn.v(ck, "A", st);
        let pt = ck.st.arr(st, ll, a);
        let p = gn.v(ck, "p", pt);
        let pk = ck.st.multi(vec![], kk);
        let z = gn.v(ck, "z", pk);
        let at = ck.st.arr(st, t, a);
        let lp = ck.comp(l, p)?;
        let n1 = gn.v(ck, "N1", at);
        let tt = ck.st.ty(Ty::Eqv(at, n1, lp));
        let v1 = gn.v(ck, "v1", tt);
        let n2 = gn.v(ck, "N2", at);
        let tt = ck.st.ty(Ty::Eqv(at, n1, n2));
        let v2 = gn.v(ck, "v2", tt);
        let ah = gn.v(ck, "ah", at);
        let tt = ck.st.ty(Ty::Eqv(at, n2, ah));
        let v3 = gn.v(ck, "v3", tt);
        let v1s = ck.esym1(v1)?;
        let x = ck.etr_any(v2, v3)?;
        let el = ck.etr_any(v1s, x)?;
        let mta = ck.st.multi([ws.clone(), vec![kk]].concat(), a);
        let pp = gn.v(ck, "pp", mta);
        let ua = ck.comp(um, ah)?;
        let tt = ck.st.ty(Ty::Eqv(mta, ua, pp));
        let beta = gn.v(ck, "beta", tt);
        let mt = ck.st.multi(ws.clone(), a);
        let c = gn.v(ck, "c", mt);
        let ppz = ck.plug(pp, &ws, &[z])?;
        let tt = ck.st.ty(Ty::Eqv(mt, ppz, c));
        let kap = gn.v(ck, "kap", tt);
        let mtl = ck.st.multi(ws.clone(), ll);
        let s = gn.v(ck, "S", mtl);
        let u = ck.plug(um, &ws, &[z])?;
        let ul = ck.comp(u, l)?;
        let tt = ck.st.ty(Ty::Eqv(mtl, s, ul));
        let uu = gn.v(ck, "U", tt);
        let sp = ck.comp(s, p)?;
        let tt = ck.st.ty(Ty::Eqv(mt, sp, c));
        let ej = gn.v(ck, "ej", tt);
        let s1 = ck.mf_as(u, l, p)?;
        let s2 = ck.mf_wl(u, el)?;
        let g = ck.adf_g(um, ah, beta, &ws, z, kap)?;
        let ek = ck.mf_chain(vec![s1, s2, g])?;
        let up = ck.cone_apl_pub(uu, p)?;
        let r = ck.etr_any(up, ek)?;
        let tt = ck.eqv_of(ej, r)?;
        let lk = gn.v(ck, "LK", tt);
        Ok(KfbCtx { ws, um, l, p, z, v: [v1, v2, v3], ah, beta, kap, uu, ej, lk, ek })
    }
}

pub(crate) struct IkgCtx {
    pub ws: Vec<TmId>,
    pub jj: TmId, pub kk: TmId, pub c: TmId, pub m: TmId, pub p: TmId, pub q: TmId,
    pub k0m: TmId, pub kp: TmId, pub ky: TmId, pub k: TmId, pub ak: TmId, pub uth: TmId, pub t1: TmId, pub akt: TmId, pub rest: TmId, pub ff: TmId,
}

impl Checker {
    /// IKG's generic context (shared with the Kα heads over it)
    pub(crate) fn abc_ikg_ctx_core(&mut self, gn: &mut crate::grpd::Gen, n: usize) -> R<IkgCtx> {
        let ck = self;
        let st = ck.st.star;
        let ws = ck.objs_n(gn, n, "W");
        let jj = gn.v(ck, "J", st);
        let kk = gn.v(ck, "K", st);
        let c = gn.v(ck, "C", st);
        let mt3 = ck.st.multi([ws.clone(), vec![jj, kk]].concat(), c);
        let m = gn.v(ck, "M", mt3);
        let pj = ck.st.multi(vec![], jj);
        let p = gn.v(ck, "p", pj);
        let pk = ck.st.multi(vec![], kk);
        let q = gn.v(ck, "q", pk);
        let mtk = ck.st.multi([ws.clone(), vec![kk]].concat(), c);
        let mtj = ck.st.multi([ws.clone(), vec![jj]].concat(), c);
        let mt = ck.st.multi(ws.clone(), c);
        let idk = ck.id(kk)?;
        let idj = ck.id(jj)?;
        let mp = ck.plug(m, &ws, &[p, idk])?;
        let pp = gn.v(ck, "P", mtk);
        let t = ck.st.ty(Ty::Eqv(mtk, mp, pp));
        let k0m = gn.v(ck, "k0M", t);
        let ppq = ck.plug(pp, &ws, &[q])?;
        let cy = gn.v(ck, "cy", mt);
        let t = ck.st.ty(Ty::Eqv(mt, ppq, cy));
        let kp = gn.v(ck, "kP", t);
        let py = gn.v(ck, "py", mtj);
        let mq = ck.plug(m, &ws, &[idj, q])?;
        let t = ck.st.ty(Ty::Eqv(mtj, py, mq));
        let ky = gn.v(ck, "ky", t);
        let pyp = ck.plug(py, &ws, &[p])?;
        let t = ck.st.ty(Ty::Eqv(mt, pyp, cy));
        let k = gn.v(ck, "k", t);
        let kyz = ck.acs_wz(ky, &ws, p)?;
        let xc = ck.acs_xc(&ws, m, p, q)?;
        let w0 = ck.acs_wz(k0m, &ws, q)?;
        let r3 = ck.etr_any(w0, kp)?;
        let r2 = ck.etr_any(xc, r3)?;
        let r1 = ck.etr_any(kyz, r2)?;
        let t = ck.eqv_of(k, r1)?;
        let ak = gn.v(ck, "AK", t);
        let tp = gn.v(ck, "tp", mtj);
        let t = ck.st.ty(Ty::Eqv(mtj, py, tp));
        let uth = gn.v(ck, "uth", t);
        let tpp = ck.plug(tp, &ws, &[p])?;
        let t = ck.st.ty(Ty::Eqv(mt, tpp, cy));
        let t1 = gn.v(ck, "t1", t);
        let uz = ck.acs_wz(uth, &ws, p)?;
        let uzs = ck.esym1(uz)?;
        let r = ck.etr_any(uzs, k)?;
        let t = ck.eqv_of(t1, r)?;
        let akt = gn.v(ck, "AKt", t);
        Ok(IkgCtx { ws, jj, kk, c, m, p, q, k0m, kp, ky, k, ak, uth, t1, akt, rest: t1, ff: tp })
    }

    pub(crate) fn abc_ikg_ctx(&mut self, gn: &mut crate::grpd::Gen, n: usize) -> R<IkgCtx> {
        let ck = self;
        let st = ck.st.star;
        let ws = ck.objs_n(gn, n, "W");
        let jj = gn.v(ck, "J", st);
        let kk = gn.v(ck, "K", st);
        let c = gn.v(ck, "C", st);
        let mt3 = ck.st.multi([ws.clone(), vec![jj, kk]].concat(), c);
        let m = gn.v(ck, "M", mt3);
        let pj = ck.st.multi(vec![], jj);
        let p = gn.v(ck, "p", pj);
        let pk = ck.st.multi(vec![], kk);
        let q = gn.v(ck, "q", pk);
        let mtk = ck.st.multi([ws.clone(), vec![kk]].concat(), c);
        let mtj = ck.st.multi([ws.clone(), vec![jj]].concat(), c);
        let mt = ck.st.multi(ws.clone(), c);
        let idk = ck.id(kk)?;
        let idj = ck.id(jj)?;
        let mp = ck.plug(m, &ws, &[p, idk])?;
        let pp = gn.v(ck, "P", mtk);
        let t = ck.st.ty(Ty::Eqv(mtk, mp, pp));
        let k0m = gn.v(ck, "k0M", t);
        let ppq = ck.plug(pp, &ws, &[q])?;
        let cy = gn.v(ck, "cy", mt);
        let t = ck.st.ty(Ty::Eqv(mt, ppq, cy));
        let kp = gn.v(ck, "kP", t);
        let py = gn.v(ck, "py", mtj);
        let mq = ck.plug(m, &ws, &[idj, q])?;
        let t = ck.st.ty(Ty::Eqv(mtj, py, mq));
        let ky = gn.v(ck, "ky", t);
        let pyp = ck.plug(py, &ws, &[p])?;
        let t = ck.st.ty(Ty::Eqv(mt, pyp, cy));
        let k = gn.v(ck, "k", t);
        let kyz = ck.acs_wz(ky, &ws, p)?;
        let xc = ck.acs_xc(&ws, m, p, q)?;
        let w0 = ck.acs_wz(k0m, &ws, q)?;
        let r3 = ck.etr_any(w0, kp)?;
        let r2 = ck.etr_any(xc, r3)?;
        let r1 = ck.etr_any(kyz, r2)?;
        let t = ck.eqv_of(k, r1)?;
        let ak = gn.v(ck, "AK", t);
        let tp = gn.v(ck, "tp", mtj);
        let t = ck.st.ty(Ty::Eqv(mtj, py, tp));
        let uth = gn.v(ck, "uth", t);
        let tpp = ck.plug(tp, &ws, &[p])?;
        let t = ck.st.ty(Ty::Eqv(mt, tpp, cy));
        let t1 = gn.v(ck, "t1", t);
        let uz = ck.acs_wz(uth, &ws, p)?;
        let uzs = ck.esym1(uz)?;
        let r = ck.etr_any(uzs, k)?;
        let t = ck.eqv_of(t1, r)?;
        let akt = gn.v(ck, "AKt", t);
        let ff = gn.v(ck, "F", mt);
        let t = ck.st.ty(Ty::Eqv(mt, tpp, ff));
        let rest = gn.v(ck, "REST", t);
        Ok(IkgCtx { ws, jj, kk, c, m, p, q, k0m, kp, ky, k, ak, uth, t1, akt, rest, ff })
    }

    pub(crate) fn abc_ikg_inst(&mut self, v: &IkgCtx, rest: TmId) -> R<TmId> {
        self.abc_ikg(&v.ws, v.jj, v.kk, v.c, v.m, v.p, v.q, v.k0m, v.kp, v.ky, v.k, v.ak, v.uth, v.t1, v.akt, rest)
    }
}

pub(crate) struct KgbCtx {
    pub ws: Vec<TmId>, pub um: TmId, pub l: TmId, pub p: TmId, pub th: TmId, pub z: TmId, pub el: TmId, pub beta: TmId,
    pub kap: TmId, pub s: TmId, pub uu: TmId, pub ej: TmId, pub lk: TmId, pub ek: TmId, pub unit: TmId, pub betap: TmId, pub tk: TmId, pub ev: TmId, pub he: TmId,
}

impl Checker {
    /// KGB's generic context (shared with the Kα heads over it)
    pub(crate) fn abc_kgb_ctx(&mut self, gn: &mut crate::grpd::Gen, n: usize) -> R<KgbCtx> {
        let ck = self;
        let st = ck.st.star;
        let ws = ck.objs_n(gn, n, "W");
        let kk = gn.v(ck, "K", st);
        let t = gn.v(ck, "T", st);
        let ut = ck.st.multi([ws.clone(), vec![kk]].concat(), t);
        let um = gn.v(ck, "um", ut);
        let ll = gn.v(ck, "L", st);
        let lt = ck.st.arr(st, t, ll);
        let l = gn.v(ck, "l", lt);
        let a = gn.v(ck, "A", st);
        let pt = ck.st.arr(st, ll, a);
        let p = gn.v(ck, "p", pt);
        let bb = gn.v(ck, "B", st);
        let tht = ck.st.arr(st, a, bb);
        let th = gn.v(ck, "th", tht);
        let pk = ck.st.multi(vec![], kk);
        let z = gn.v(ck, "z", pk);
        let at = ck.st.arr(st, t, a);
        let ah = gn.v(ck, "ah", at);
        let lp = ck.comp(l, p)?;
        let tt = ck.st.ty(Ty::Eqv(at, lp, ah));
        let el = gn.v(ck, "eL", tt);
        let mta = ck.st.multi([ws.clone(), vec![kk]].concat(), a);
        let pp = gn.v(ck, "pp", mta);
        let ua = ck.comp(um, ah)?;
        let tt = ck.st.ty(Ty::Eqv(mta, ua, pp));
        let beta = gn.v(ck, "beta", tt);
        let mt = ck.st.multi(ws.clone(), a);
        let c = gn.v(ck, "c", mt);
        let ppz = ck.plug(pp, &ws, &[z])?;
        let tt = ck.st.ty(Ty::Eqv(mt, ppz, c));
        let kap = gn.v(ck, "kap", tt);
        let mtl = ck.st.multi(ws.clone(), ll);
        let s = gn.v(ck, "S", mtl);
        let u = ck.plug(um, &ws, &[z])?;
        let ul = ck.comp(u, l)?;
        let tt = ck.st.ty(Ty::Eqv(mtl, s, ul));
        let uu = gn.v(ck, "U", tt);
        let sp = ck.comp(s, p)?;
        let tt = ck.st.ty(Ty::Eqv(mt, sp, c));
        let ej = gn.v(ck, "ej", tt);
        let s1 = ck.mf_as(u, l, p)?;
        let s2 = ck.mf_wl(u, el)?;
        let g = ck.adf_g(um, ah, beta, &ws, z, kap)?;
        let ek = ck.mf_chain(vec![s1, s2, g])?;
        let up = ck.cone_apl_pub(uu, p)?;
        let r = ck.etr_any(up, ek)?;
        let tt = ck.eqv_of(ej, r)?;
        let lk = gn.v(ck, "LK", tt);
        let bt = ck.st.arr(st, t, bb);
        let ap = gn.v(ck, "ap", bt);
        let ath = ck.comp(ah, th)?;
        let tt = ck.st.ty(Ty::Eqv(bt, ap, ath));
        let unit = gn.v(ck, "unit", tt);
        let mtb = ck.st.multi([ws.clone(), vec![kk]].concat(), bb);
        let uap = ck.comp(um, ap)?;
        let thp = ck.mcomp_canon(vec![th, pp])?;
        let tt = ck.st.ty(Ty::Eqv(mtb, uap, thp));
        let betap = gn.v(ck, "betap", tt);
        let wu = ck.mf_wl(um, unit)?;
        let tas = ck.acs_tas(um, ah, th, beta)?;
        let r = ck.etr_any(wu, tas)?;
        let tt = ck.eqv_of(betap, r)?;
        let tk = gn.v(ck, "Tk", tt);
        let pth = ck.comp(p, th)?;
        let lpt = ck.comp(l, pth)?;
        let tt = ck.st.ty(Ty::Eqv(bt, ath, lpt));
        let ev = gn.v(ck, "Ev", tt);
        let e2 = ck.abc_e2(ah, th, el, l, p)?;
        let tt = ck.eqv_of(ev, e2)?;
        let he = gn.v(ck, "HE", tt);
        Ok(KgbCtx { ws, um, l, p, th, z, el, beta, kap, s, uu, ej, lk, ek, unit, betap, tk, ev, he })
    }
}

impl Checker {
    /// RT at the end-0 morphism: (βB(h⃗₀), RT : βB(h⃗₀) ≡ T_left ; B_f ; T_right⁻¹)
    pub(crate) fn abc_rt_at(&mut self, b: BrepId, sg1: &[TmId], k0: TmId, e0: &[Option<TmId>], bf0: &[Option<TmId>], g: usize) -> R<(TmId, TmId)> {
        let (_, _, hm) = self.ac_uniq_parts(b, sg1, k0, e0, bf0)?;
        let bbh = self.ac_beta_arrow_at(b, sg1, &hm, g)?;
        let ups = self.sig_upsilon(b)?;
        let dc = self.ac_det_cell(b, sg1, &ups, &hm, g)?;
        let (_, xps) = self.etr_parts(hm[g])?;
        let xpa = self.esym_arg_pub(xps)?;
        let e = self.ac_rt1(dc, xpa)?;
        let (_, c6) = self.etr_parts(xpa)?;
        let Tm::Coh(_, c6a) = self.st.tmd(c6).clone() else { return Err("RT: c6".into()) };
        let (ky, kk, xx) = (c6a[4], c6a[7], *c6a.last().unwrap());
        let (_, _, p) = self.eq_ends(xx)?;
        let (c5s, _) = self.etr_parts(xpa)?;
        let c5 = self.esym_arg_pub(c5s)?;
        let Tm::Coh(_, c5a) = self.st.tmd(c5).clone() else { return Err("RT: c5".into()) };
        let w = *c5a.last().unwrap();
        let kys = self.esym1(ky)?;
        let kks = self.esym1(kk)?;
        let h4a = self.ac_h4_pub(kys, w, kks, p, xx)?;
        let rt = self.ac_rt(bbh, e, h4a)?;
        Ok((bbh, rt))
    }
}

/// the W of v3 : V ≡ W ; I
fn w0_of(ck: &mut Checker, v3: TmId) -> R<TmId> {
    let (_, _, r) = ck.eq_ends(v3)?;
    let Tm::Coh(_, a) = ck.st.tmd(r).clone() else { return Err("w0_of".into()) };
    Ok(a[a.len() - 3])
}

impl Checker {
    /// βB′(h⃗) := (W_h ◃ ABSK_h) ; (v3_h⁻¹ ; βB(h⃗)) : W_h ; |K_h⁻¹| ≡ |e_y(h⃗)| ; σ_g
    pub(crate) fn abc_bbk(&mut self, bb: TmId, th: TmId) -> R<TmId> {
        let (_, bl, _) = self.eq_ends(bb)?;
        let Tm::Coh(_, la) = self.st.tmd(bl).clone() else { return Err("βB′: lhs".into()) };
        let (wl, asl, xl) = (la[la.len() - 5], la[la.len() - 3], la[la.len() - 1]);
        let Tm::Coh(_, xa) = self.st.tmd(xl).clone() else { return Err("βB′: X".into()) };
        let Tm::Coh(_, aa) = self.st.tmd(xa[xa.len() - 3]).clone() else { return Err("βB′: |e_x|".into()) };
        let ex = *aa.last().unwrap();
        let absk = self.abc_absk(ex, th)?;
        let v3 = self.ac_v3(wl, asl, xl)?;
        let v3s = self.mf_esym(v3)?;
        let w = self.evcr_at(wl, absk)?;
        let x = self.mf_etr(v3s, bb)?;
        self.mf_etr(w, x)
    }

    /// the pieces of LKF′'s family at h⃗: (SY′(h⃗), RW′(h⃗)), RW′ a GEN over U(h⃗),
    /// J_y(h⃗) and XRELJ(h⃗)
    pub(crate) fn abc_sidek(&mut self, b: BrepId, sg: &[TmId], h: &[TmId], g: usize, key: Option<&str>) -> R<(TmId, TmId)> {
        let (ix, iy, th) = self.ac_arrow_ends(b, g)?;
        let ups = self.sig_upsilon(b)?;
        let n = ups.len();
        let lifts: Vec<TmId> = (0..n).map(|q| self.st.tm(Tm::Sg(SgK::Lift(q as u32), b, sg.to_vec()))).collect();
        let bb = self.ac_beta_arrow_at(b, sg, h, g)?;
        let bbk = self.abc_bbk(bb, th)?;
        let sy = self.abc_solve(bbk)?;
        let (_, _, lhs) = self.eq_ends(sy)?;
        let bbl = self.ac_beta_arrow(b, sg, g)?;
        let bblk = self.abc_bbk(bbl, th)?;
        let syl = self.abc_solve(bblk)?;
        let (_, _, rhs) = self.eq_ends(syl)?;
        let c0 = self.ac_c0(b, sg)?;
        let rl = self.refl_any(lifts[0])?;
        let mut ua = sg.to_vec();
        ua.extend(h.iter().copied());
        ua.push(rl);
        let u = self.st.tm(Tm::Sg(SgK::Unit(c0), b, ua));
        self.infer(u)?;
        let jv = |ck: &mut Checker, v: usize| -> R<TmId> {
            let (cj, base) = ck.ac_lk_fam(b, sg, v)?;
            let mut a = sg.to_vec();
            a.extend(h.iter().copied());
            a.push(base);
            let t = ck.st.tm(Tm::Sg(SgK::Unit(cj), b, a));
            ck.infer(t)?;
            Ok(t)
        };
        let jx = jv(self, ix)?;
        let jy = jv(self, iy)?;
        let xrj = self.rt_xrelj(jx, th).map_err(|x| format!("[XRELJ] {}", x))?;
        let (_, kh, _) = self.eq_ends(xrj)?;
        let (_, jyl, eh) = self.eq_ends(jy)?;
        let (_, eyl) = self.etr_parts(jyl)?;
        let (_, jxl, _) = self.eq_ends(jx)?;
        let (_, exl) = self.etr_parts(jxl)?;
        let kl = self.rt_kform(exl, th)?;
        let (_, cxx, _) = self.eq_ends(kl)?;
        let ugt = self.infer(ups[g])?;
        let (_, _, gg) = self.arr_parts(ugt, "LKF′")?;
        let lt = self.infer(lifts[0])?;
        let (wins, tt) = self.io(lt)?;
        let bt = { let t = self.infer(ups[iy])?; let (_, _, x) = self.arr_parts(t, "LKF′")?; x };
        let wn: Vec<String> = (0..wins.len()).map(|i| format!("W{}", i)).collect();
        let mut atoms: Vec<(&str, TmId)> = wins.iter().enumerate().map(|(i, w)| (wn[i].as_str(), *w)).collect();
        atoms.extend([("T", tt), ("l1", lifts[0]), ("%h0", h[0]), ("U", u), ("B", bt), ("uy", ups[iy]), ("!G", gg), ("ug", ups[g]), ("cy", sg[iy]), ("!eyL", eyl), ("!CX", cxx), ("!KL", kl), ("!eh", eh), ("!Jy", jy), ("!Kh", kh), ("!XRJ", xrj)]);
        let rw = self.rt_gen_k(key, lhs, rhs, &atoms).map_err(|x| format!("[RW′] {}", x))?;
        Ok((sy, rw))
    }

    /// LKF′ : SY′(lifts) ; RW′(lifts) ≡ SY′(h⃗) ; RW′(h⃗) at the given h⃗, by (unit)
    pub(crate) fn abc_lkf_k(&mut self, b: BrepId, sg: &[TmId], hm: &[TmId], g: usize) -> R<TmId> {
        let ups = self.sig_upsilon(b)?;
        let n = ups.len();
        let lifts: Vec<TmId> = (0..n).map(|q| self.st.tm(Tm::Sg(SgK::Lift(q as u32), b, sg.to_vec()))).collect();
        let mut hv: Vec<VarId> = vec![];
        let mut ht: Vec<TmId> = vec![];
        for i in 0..n {
            let ty = self.sig_mor_ty(b, sg, &ups, &ht, i)?;
            let v = self.st.fresh_var(&format!("h{}", i), ty, Marks::default());
            hv.push(v);
            ht.push(self.st.var(v));
        }
        let (s1, r1) = self.abc_sidek(b, sg, &ht, g, Some("rw_k")).map_err(|x| format!("[LKF′ family] {}", x))?;
        let r = self.mf_etr(s1, r1)?;
        let (s0, r0) = self.abc_sidek(b, sg, &lifts, g, Some("rw_k")).map_err(|x| format!("[LKF′ at the lifts] {}", x))?;
        let l0 = self.mf_etr(s0, r0)?;
        let t = self.infer(l0)?;
        let body = self.st.ty(Ty::Eqv(t, l0, r));
        let cg = self.st.close_ty(body, &hv);
        let base = self.refl_any(l0)?;
        let mut a = sg.to_vec();
        a.extend_from_slice(hm);
        a.push(base);
        let raw = self.st.tm(Tm::Sg(SgK::Unit(cg), b, a));
        self.infer(raw).map_err(|x| format!("[LKF′ (con) at (lift)] {}", x))?;
        Ok(raw)
    }
}

impl Checker {
    /// RWB′ : RW′(lifts) ≡ refl, from (unit-β) of U and of the legs' Lk
    pub(crate) fn abc_rwb_k(&mut self, b: BrepId, sg: &[TmId], g: usize) -> R<TmId> {
        let (ix, iy, th) = self.ac_arrow_ends(b, g)?;
        let ups = self.sig_upsilon(b)?;
        let n = ups.len();
        let lifts: Vec<TmId> = (0..n).map(|q| self.st.tm(Tm::Sg(SgK::Lift(q as u32), b, sg.to_vec()))).collect();
        let (_, rw) = self.abc_sidek(b, sg, &lifts, g, Some("rw_k"))?;
        let c0 = self.ac_c0(b, sg)?;
        let rl = self.refl_any(lifts[0])?;
        let mut ua = sg.to_vec();
        ua.extend(lifts.iter().copied());
        ua.push(rl);
        let u = self.st.tm(Tm::Sg(SgK::Unit(c0), b, ua));
        let mut uba = sg.to_vec();
        uba.push(rl);
        let ub = self.st.tm(Tm::Sg(SgK::UnitB(c0), b, uba));
        self.infer(ub)?;
        let jv = |ck: &mut Checker, v: usize| -> R<(TmId, TmId)> {
            let (cj, base) = ck.ac_lk_fam(b, sg, v)?;
            let mut a = sg.to_vec();
            a.extend(lifts.iter().copied());
            a.push(base);
            let t = ck.st.tm(Tm::Sg(SgK::Unit(cj), b, a));
            ck.infer(t)?;
            let mut a2 = sg.to_vec();
            a2.push(base);
            let tb = ck.st.tm(Tm::Sg(SgK::UnitB(cj), b, a2));
            ck.infer(tb)?;
            Ok((t, tb))
        };
        let (jx, jbx) = jv(self, ix)?;
        let (jy, jby) = jv(self, iy)?;
        let xrj = self.rt_xrelj(jx, th)?;
        let (_, kl, klr) = self.eq_ends(xrj)?;
        let (_, cxx, _) = self.eq_ends(kl)?;
        let ugt = self.infer(ups[g])?;
        let (_, _, gg) = self.arr_parts(ugt, "RWB′")?;
        let lt = self.infer(lifts[0])?;
        let (wins, tt) = self.io(lt)?;
        let bt = { let t = self.infer(ups[iy])?; let (_, _, x) = self.arr_parts(t, "RWB′")?; x };
        let wn: Vec<String> = (0..wins.len()).map(|i| format!("W{}", i)).collect();
        // C : KL ≡ KL ; (U ▹ G), a coherence once ub contracts U
        let mut ca: Vec<(&str, TmId)> = wins.iter().enumerate().map(|(i, w)| (wn[i].as_str(), *w)).collect();
        ca.extend([("T", tt), ("l1", lifts[0]), ("U", u), ("UB", ub), ("B", bt), ("!G", gg), ("!CX", cxx), ("!KL", kl)]);
        let cc = self.rt_gen(kl, klr, &ca).map_err(|x| format!("[C] {}", x))?;
        // BXR : XRELJ(lifts) ≡ C (θ-only)
        let (_, jxl, _) = self.eq_ends(jx)?;
        let (uxs, exl) = self.etr_parts(jxl)?;
        let _ = uxs;
        let (_, _, cx) = self.eq_ends(exl)?;
        let at = { let t = self.infer(ups[ix])?; let (_, _, x) = self.arr_parts(t, "RWB′")?; x };
        let tb = { let t = self.infer(th)?; let (_, _, x) = self.arr_parts(t, "RWB′")?; x };
        let mut xa: Vec<(&str, TmId)> = wins.iter().enumerate().map(|(i, w)| (wn[i].as_str(), *w)).collect();
        xa.extend([("L", tt), ("S", lifts[0]), ("U", u), ("UB", ub), ("A", at), ("p", ups[ix]), ("c", cx), ("!ej", exl), ("!J", jx), ("!JB", jbx), ("B", tb), ("th", th)]);
        let bxr = self.rt_gen(xrj, cc, &xa).map_err(|x| format!("[BXR] {}", x))?;
        // RWB′
        let (_, rl_, _) = self.eq_ends(rw)?;
        let rr = self.refl_any(rl_)?;
        let (_, jyl, _) = self.eq_ends(jy)?;
        let (_, eyl) = self.etr_parts(jyl)?;
        let mut atoms: Vec<(&str, TmId)> = wins.iter().enumerate().map(|(i, w)| (wn[i].as_str(), *w)).collect();
        atoms.extend([("T", tt), ("l1", lifts[0]), ("U", u), ("UB", ub), ("B", bt), ("uy", ups[iy]), ("!G", gg), ("ug", ups[g]), ("cy", sg[iy]), ("!eyL", eyl), ("!CX", cxx), ("!KL", kl), ("!Jy", jy), ("!JBy", jby), ("!XRJ", xrj), ("!BXR", bxr)]);
        self.rt_gen(rw, rr, &atoms).map_err(|x| format!("[RWB′] {}", x))
    }
}

impl Checker {
    /// Kα : XC(A) ≡ R_α, one GEN over the K-form facts (υ_g side; every θ-part
    /// inside an atom)
    #[allow(clippy::too_many_arguments)]
    /// the non-variable objects under the given terms and their atoms' types
    /// (skipping list objects and signature objects), for forcing as GEN atoms
    pub(crate) fn rt_objects_under(&mut self, roots: &[TmId]) -> Vec<TmId> {
        let mut found: Vec<TmId> = vec![];
        let mut st: Vec<TmId> = roots.to_vec();
        for &e in roots { if let Ok(t) = self.infer(e) { let mut ws = vec![]; self.tms_in_ty_c(t, &mut ws); st.extend(ws); } }
        let mut seen = std::collections::HashSet::new();
        while let Some(t) = st.pop() {
            if !seen.insert(t) { continue; }
            if let Ok(ty) = self.infer(t) {
                if matches!(self.st.tyd(ty), Ty::Star) && !matches!(self.st.tmd(t), Tm::Var(_)) && !found.contains(&t) {
                    let p_ = self.ppr(t);
                    if !p_.starts_with("lst(") && !self.is_rres(t) { found.push(t); }
                }
            }
            match self.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
        }
        found
    }

    /// the θ parts of E and Ξ_Q with the arrow cell W (their common leftmost
    /// leaf) taken out: (E′, X′), each factor stripped of W
    pub(crate) fn abc_os_core(&mut self, e: TmId, xiq: TmId) -> R<(TmId, TmId)> {
        let mut fs = vec![]; self.abc_etr_factors(e, &mut fs);
        let mut xs = vec![]; self.abc_etr_factors(xiq, &mut xs);
        let args = |ck: &Checker, t: TmId| -> R<Vec<TmId>> { match ck.st.tmd(t) { Tm::Coh(_, a) => Ok(a.clone()), _ => Err("OS core: not a coherence".into()) } };
        // a pure rebracketing factor, stripped
        let rebr = |ck: &mut Checker, f: TmId| -> R<TmId> {
            let (_, a, b) = ck.eq_ends(f)?;
            let mut la = vec![]; let ta = ck.rt_vtree(a, &mut la);
            let mut lb = vec![]; let tb = ck.rt_vtree(b, &mut lb);
            if la != lb { return Err(format!("OS core: {} is not a rebracketing", ck.abc_hname(f).unwrap_or_default())); }
            let (sa, sb) = (ta.strip0().ok_or("strip")?, tb.strip0().ok_or("strip")?);
            ck.rt_rebr(&la[1..], &sa, &sb)
        };
        {
            // the θ part unstripped: f1 … f6, evcl(s1 ; wab, q) against x1 … x5
            let mut ep: Vec<TmId> = fs[..6].to_vec();
            let a = args(self, fs[6])?;
            let (ra, q) = (a[a.len() - 3], a[a.len() - 1]);
            let (s1, rest) = self.etr_parts(ra)?;
            let (bbk, _) = self.etr_parts(rest)?;
            let (wab, ybb) = self.etr_parts(bbk)?;
            let (y, _) = self.etr_parts(ybb)?;
            let r = { let wy = self.mf_etr(wab, y)?; self.mf_etr(s1, wy)? };
            ep.push(self.evcl_at(r, q)?);
            {
                // close the bracketing gap to x5's target
                let (_, _, b1) = self.eq_ends(*ep.last().unwrap())?;
                let (_, _, b2) = self.eq_ends(xs[4])?;
                if b1 != b2 {
                    let mut l1 = vec![]; let t1 = self.rt_vtree(b1, &mut l1);
                    let mut l2 = vec![]; let t2 = self.rt_vtree(b2, &mut l2);
                    if l1 != l2 { return Err("OS θ part: targets differ beyond bracketing".into()); }
                    ep.push(self.rt_rebr(&l1, &t1, &t2)?);
                }
            }
            let el = self.mf_chain(ep)?;
            let xl = self.mf_chain(xs[..5].to_vec())?;
            let (_, a1, b1) = self.eq_ends(el)?; let (_, a2, b2) = self.eq_ends(xl)?;
            eprintln!("OS: θ part chains parallel: {} {}", a1 == a2, b1 == b2);
            { self.slots.insert("TUE", el); self.slots.insert("TUX", xl); }
        }
        let mut eqs_e: Vec<Vec<TmId>> = vec![];
        let mut eqs_x: Vec<Vec<TmId>> = vec![];
        let mut ep = vec![];
        // f1 … f3: evcr((W ; y), X) ↦ evcr(y, X)
        for i in 0..3 {
            let a = args(self, fs[i])?;
            let (p, x) = (a[a.len() - 5], a[a.len() - 1]);
            let mut lv = vec![]; let _ = self.rt_vtree(p, &mut lv);
            if lv.len() != 2 { return Err("OS core: f1–f3's whisker".into()); }
            ep.push(self.evcr_at(lv[1], x)?);
            eqs_e.push(vec![x]);
        }
        ep.push(rebr(self, fs[3])?); eqs_e.push(vec![]);
        { let a = args(self, fs[4])?; ep.push(a[a.len() - 1]); eqs_e.push(vec![a[a.len() - 1]]); }
        ep.push(rebr(self, fs[5])?); eqs_e.push(vec![]);
        {
            let a = args(self, fs[6])?;
            let (ra, q) = (a[a.len() - 3], a[a.len() - 1]);
            let (s1, rest) = self.etr_parts(ra)?;
            let (bbk, _) = self.etr_parts(rest)?;
            let (wab, _) = self.etr_parts(bbk)?;
            let acm = *args(self, s1)?.last().unwrap();
            let absk = *args(self, wab)?.last().unwrap();
            let r = self.mf_etr(acm, absk)?;
            ep.push(self.evcl_at(r, q)?);
            eqs_e.push(vec![acm, absk]);
        }
        let mut xp = vec![];
        xp.push(rebr(self, xs[0])?); eqs_x.push(vec![]);
        {
            let a = args(self, xs[1])?;
            let mi = self.abc_lib_midx("bcl_mid3")?;
            let (_, src, _) = self.eq_ends(xs[1])?;
            let mut lv = vec![]; let _ = self.rt_vtree(src, &mut lv);
            xp.push(self.evcl_at(a[mi], *lv.last().unwrap())?);
            eqs_x.push(vec![a[mi]]);
        }
        xp.push(rebr(self, xs[2])?); eqs_x.push(vec![]);
        {
            let a = args(self, xs[3])?;
            let mi = self.abc_lib_midx("bcl_lst3")?;
            let (_, src, _) = self.eq_ends(xs[3])?;
            let Tm::Coh(_, sa) = self.st.tmd(src).clone() else { return Err("x4 src".into()) };
            // vcomp3(a, b, c): b is the middle cell
            let d = { let ty = self.infer(src)?; self.st.ty_dim(ty) };
            let cells: Vec<TmId> = sa.iter().copied().filter(|x| self.infer(*x).map(|ty| self.st.ty_dim(ty) == d).unwrap_or(false)).collect();
            let b = cells[cells.len() - 2];
            xp.push(self.evcr_at(b, a[mi])?);
            eqs_x.push(vec![a[mi]]);
        }
        xp.push(rebr(self, xs[4])?); eqs_x.push(vec![]);
        for (nm, v) in [("E′", &ep), ("X′", &xp)] {
            for (i, f) in v.iter().enumerate() { if let Err(e) = self.infer(*f) { return Err(format!("OS core: {}[{}] ill typed: {}", nm, i, e.chars().take(300).collect::<String>())); } }
        }
        let (epv, xpv) = (ep.clone(), xp.clone());
        let el = self.mf_chain(ep)?;
        let xl = self.mf_chain(xp)?;
        let (_, a1, b1) = self.eq_ends(el)?; let (_, a2, b2) = self.eq_ends(xl)?;
        eprintln!("OS: core chains parallel: {} {}", a1 == a2, b1 == b2);
        {
            for (nm, full, core, eqs) in [("E", "TUE", epv.clone(), eqs_e.clone()), ("X", "TUX", xpv.clone(), eqs_x.clone())] {
                let f = self.slots.get(full).copied().ok_or("TU slot")?;
                if Err::<String, std::env::VarError>(std::env::VarError::NotPresent).map(|v| v != nm).unwrap_or(false) { continue; }
                match self.abc_os_strip_fac(f, core.clone(), &eqs) {
                    Ok(lem) => {
                        eprintln!("OS: strip {} GEN ok", nm);
                        match self.abc_os_recomb(f, &core, &lem) {
                            Ok(r) => { self.infer(r)?; eprintln!("OS: recomb {} ok", nm); self.slots.insert(if nm == "E" { "RCE" } else { "RCX" }, r); }
                            Err(e) => eprintln!("OS: recomb {} failed: {}", nm, e.chars().take(1500).collect::<String>()),
                        }
                    }
                    Err(e) => eprintln!("OS: strip {} failed: {}", nm, e.chars().take(1500).collect::<String>()),
                }
            }
        }
        Ok((el, xl))
    }

    /// strip lemma: a chain whose every 2-cell has the arrow cell W as its
    /// leftmost leaf, against its W-stripped chain: full ≡ ρs ; evcr(W, core) ; ρt⁻¹,
    /// by GEN with the leaves (and their ends) and the given ≡'s opaque
    pub(crate) fn abc_os_strip(&mut self, full: TmId, core: TmId, eqs: &[TmId]) -> R<TmId> {
        let (_, s, t) = self.eq_ends(full)?;
        let mut lv = vec![];
        let ts = self.rt_vtree(s, &mut lv);
        let tt = self.rt_vtree(t, &mut lv);
        let w = lv[0];
        let mut fs = vec![]; self.abc_etr_factors(full, &mut fs);
        let mut fc = vec![]; self.abc_etr_factors(core, &mut fc);
        for f in fs.iter().chain(fc.iter()) { let (_, a, b) = self.eq_ends(*f)?; let _ = self.rt_vtree(a, &mut lv); let _ = self.rt_vtree(b, &mut lv); }
        let (_, cs, ct) = self.eq_ends(core)?;
        let ws = self.vc(w, cs)?;
        let wt = self.vc(w, ct)?;
        let mut l2 = vec![]; let ts2 = self.rt_vtree(ws, &mut l2);
        let mut l3 = vec![]; let tt2 = self.rt_vtree(wt, &mut l3);
        let rs = if ws == s { None } else {
            let mut la = vec![]; let ta = self.rt_vtree(s, &mut la);
            if la != l2 { return Err("strip: source leaves".into()); }
            Some(self.rt_rebr(&la, &ta, &ts2)?) };
        let rt = if wt == t { None } else {
            let mut la = vec![]; let ta = self.rt_vtree(t, &mut la);
            if la != l3 { return Err("strip: target leaves".into()); }
            Some(self.rt_rebr(&la, &ta, &tt2)?) };
        let _ = (ts, tt);
        let mut ch = vec![];
        if let Some(r) = rs { ch.push(r); }
        ch.push(self.evcr_at(w, core)?);
        if let Some(r) = rt { ch.push(self.mf_esym(r)?); }
        let rhs = self.mf_chain(ch)?;
        let (_, a1, b1) = self.eq_ends(rhs)?;
        eprintln!("OS: strip rhs parallel: {} {}", a1 == s, b1 == t);
        // atoms: the objects, then per leaf its ends and itself, then the ≡'s
        let mut ex: Vec<(String, TmId)> = vec![];
        let (mt, _, _) = self.cell_of(w)?;
        let (_, p, q) = self.arr_parts(mt, "strip")?;
        ex.push(("P".into(), p)); ex.push(("Q".into(), q));
        let mut nodes: Vec<TmId> = vec![];
        for (i, &l) in lv.iter().enumerate() {
            let (_, x, y) = self.cell_of(l)?;
            for e in [x, y] { if !nodes.contains(&e) { nodes.push(e); ex.push((format!("!n{}", nodes.len() - 1), e)); } }
            ex.push((format!("!L{}", i), l));
        }
        for (i, &e) in eqs.iter().enumerate() { ex.push((format!("{}e{}", Err::<String, std::env::VarError>(std::env::VarError::NotPresent).unwrap_or("!".into()), i), e)); }
        if let Ok(d) = Err::<String, std::env::VarError>(std::env::VarError::NotPresent) { ex.retain(|x| !d.split(',').any(|q| q == x.0)); }
        let exr: Vec<(&str, TmId)> = ex.iter().map(|(n, t)| (n.as_str(), *t)).collect();
        let g = self.rt_gen_auto(full, rhs, &exr)?;
        self.infer(g)?;
        Ok(g)
    }

    /// a 2-cell's leaves under vcomp/vcomp3, stopping at the given cells
    fn abc_leaves_stop(&mut self, t: TmId, stop: &[TmId], out: &mut Vec<TmId>) {
        if !stop.contains(&t) {
            let h = self.abc_hname(t).unwrap_or_default();
            if h == "vcomp" || h == "vcomp3" {
                if let Tm::Coh(_, xs) = self.st.tmd(t).clone() {
                    let n = if h == "vcomp" { 2 } else { 3 };
                    let d = { let ty = self.infer(t).unwrap(); self.st.ty_dim(ty) };
                    let cells: Vec<TmId> = xs.iter().copied().filter(|x| self.infer(*x).map(|ty| self.st.ty_dim(ty) == d).unwrap_or(false)).collect();
                    for c in cells[cells.len() - n..].to_vec() { self.abc_leaves_stop(c, stop, out); }
                    return;
                }
            }
        }
        if !out.contains(&t) { out.push(t); }
    }

    /// a 2-cell's vcomp/vcomp3 tree, the given cells kept as leaves
    fn abc_vtree_stop(&mut self, t: TmId, stop: &[TmId], out: &mut Vec<TmId>) -> crate::acrt::VT {
        use crate::acrt::VT;
        let h = self.abc_hname(t).unwrap_or_default();
        if !stop.contains(&t) && (h == "vcomp" || h == "vcomp3") {
            if let Tm::Coh(_, xs) = self.st.tmd(t).clone() {
                let n = if h == "vcomp" { 2 } else { 3 };
                let d = { let ty = self.infer(t).unwrap(); self.st.ty_dim(ty) };
                let cells: Vec<TmId> = xs.iter().copied().filter(|x| self.infer(*x).map(|ty| self.st.ty_dim(ty) == d).unwrap_or(false)).collect();
                let cells: Vec<TmId> = cells[cells.len() - n..].to_vec();
                let mut ps: Vec<VT> = cells.iter().map(|c| self.abc_vtree_stop(*c, stop, out)).collect();
                return if n == 2 { let b = ps.pop().unwrap(); let a = ps.pop().unwrap(); VT::c2(a, b) }
                       else { let c = ps.pop().unwrap(); let b = ps.pop().unwrap(); let a = ps.pop().unwrap(); VT::C3(Box::new(a), Box::new(b), Box::new(c)) };
            }
        }
        out.push(t);
        VT::L(out.len() - 1)
    }

    /// ρ : T ≡ W ; T′ (None when literally equal); the stop cells kept whole
    fn abc_os_rho(&mut self, w: TmId, t: TmId, tp: TmId, stop: &[TmId]) -> R<Option<TmId>> {
        let wt = self.vc(w, tp)?;
        if wt == t { return Ok(None); }
        let stop: Vec<TmId> = stop.iter().copied().filter(|c| { let mut m = HashMap::new(); !self.rt_contains_pub(*c, w, &mut m) }).collect();
        let stop = &stop[..];
        let mut la = vec![]; let mut ta = self.abc_vtree_stop(t, stop, &mut la);
        let mut lb = vec![]; let mut tb = self.abc_vtree_stop(wt, stop, &mut lb);
        if la != lb {
            la.clear(); lb.clear();
            ta = self.abc_vtree_stop(t, &[], &mut la);
            tb = self.abc_vtree_stop(wt, &[], &mut lb);
        }
        if la != lb {
            return Err("OS ρ: leaves differ".into());
        }
        Ok(Some(self.rt_rebr(&la, &ta, &tb)?))
    }

    /// per factor: f ≡ ρ ; evcr(W, f′) ; ρ′⁻¹, by GEN with the factor's ≡'s,
    /// their ends, the leaves and their ends opaque
    pub(crate) fn abc_os_strip1(&mut self, w: TmId, f: TmId, fp: TmId, eqs: &[TmId], tc: bool) -> R<(TmId, Option<TmId>, Option<TmId>)> {
        let (_, s, t) = self.eq_ends(f)?;
        let (_, sp, tp) = self.eq_ends(fp)?;
        let mut stop = vec![];
        for &e in eqs { let (_, a, b) = self.eq_ends(e)?; stop.push(a); stop.push(b); }
        let ri = self.abc_os_rho(w, s, sp, &stop)?;
        let ro = self.abc_os_rho(w, t, tp, &stop)?;
        let mut ch = vec![];
        if let Some(r) = ri { ch.push(r); }
        ch.push(self.evcr_at(w, fp)?);
        if let Some(r) = ro { ch.push(self.mf_esym(r)?); }
        let rhs = self.mf_chain(ch)?;
        let mut lv = vec![];
        for x in if tc { [t, s] } else { [s, t] } { self.abc_leaves_stop(x, &stop, &mut lv); }
        let mut ex: Vec<(String, TmId)> = vec![];
        let (mt, _, _) = self.cell_of(w)?;
        let (_, p, q) = self.arr_parts(mt, "strip")?;
        ex.push(("P".into(), p)); ex.push(("Q".into(), q));
        let mut nodes: Vec<TmId> = vec![];
        let mut done: Vec<TmId> = vec![];
        let pre = Err::<String, std::env::VarError>(std::env::VarError::NotPresent).unwrap_or("!".into());
        for (i, &l) in lv.iter().enumerate() {
            let (_, x, y) = self.cell_of(l)?;
            for e in [x, y] { if !nodes.contains(&e) { nodes.push(e); done.push(e); ex.push((format!("!n{}", nodes.len() - 1), e)); } }
            if !eqs.iter().any(|e| { let mut m = HashMap::new(); self.rt_contains_pub(l, *e, &mut m) }) { ex.push((format!("!L{}", i), l)); }
            done.push(l);
            // a ≡ whose source is now complete comes next, with its target
            loop {
                let mut moved = false;
                for (j, &e) in eqs.iter().enumerate() {
                    if done.contains(&e) { continue; }
                    let (_, a, b) = self.eq_ends(e)?;
                    let cmp = tc && self.abc_hname(b).map(|h| h == "vcomp" || h == "vcomp3").unwrap_or(false);
                    let bready = !cmp || { let mut bl = vec![]; self.abc_leaves_stop(b, &[], &mut bl); bl.iter().all(|x| done.contains(x)) };
                    if done.contains(&a) && bready {
                        if !done.contains(&b) { if !cmp { ex.push((format!("!t{}", j), b)); } done.push(b); }
                        ex.push((format!("{}e{}", pre, j), e)); done.push(e);
                        moved = true;
                    }
                }
                if !moved { break; }
            }
        }
        if let Ok(d) = Err::<String, std::env::VarError>(std::env::VarError::NotPresent) { ex.retain(|x| !d.split(',').any(|q| q == x.0)); }
        let exr: Vec<(&str, TmId)> = ex.iter().map(|(n, t)| (n.as_str(), *t)).collect();
        let g = self.rt_gen_auto(f, rhs, &exr)?;
        self.infer(g)?;
        Ok((g, ri, ro))
    }

    /// a chain of θ factors, each with its strip lemma, against the W-whiskered
    /// stripped chain: full ≡ ρ̂₀ ; evcr(W, core) ; ρ̂ₙ⁻¹ (ρ̂ at the finest leaves)
    pub(crate) fn abc_os_recomb(&mut self, full: TmId, fc: &[TmId], lem: &[(TmId, Option<TmId>, Option<TmId>)]) -> R<TmId> {
        let mut fs = vec![]; self.abc_etr_factors(full, &mut fs);
        let (_, s0, _) = self.eq_ends(full)?;
        let mut lv0 = vec![]; let _ = self.rt_vtree(s0, &mut lv0);
        let w = lv0[0];
        let (mt, n0, n1) = self.cell_of(w)?;
        let (_, p, q) = self.arr_parts(mt, "recomb")?;
        // the junctions: T_i, T′_i and ρ̂_i
        let mut tj = vec![]; let mut tpj = vec![];
        { let (_, a, _) = self.eq_ends(fs[0])?; let (_, ap, _) = self.eq_ends(fc[0])?; tj.push(a); tpj.push(ap); }
        for i in 0..fs.len() { let (_, _, b) = self.eq_ends(fs[i])?; let (_, _, bp) = self.eq_ends(fc[i])?; tj.push(b); tpj.push(bp); }
        let mut rh = vec![];
        for i in 0..tj.len() { rh.push(self.abc_os_rho(w, tj[i], tpj[i], &[])?); }
        // a coarse ρ against the canonical one: both rebracketings at the finest leaves
        let fix = |ck: &mut Checker, r: TmId, rc: TmId| -> R<TmId> {
            let (_, a, b) = ck.eq_ends(rc)?;
            let mut lv = vec![]; for x in [a, b] { ck.abc_leaves_stop(x, &[], &mut lv); }
            let mut ex: Vec<(String, TmId)> = vec![("P".into(), p), ("Q".into(), q)];
            let mut nodes = vec![];
            for (i, &l) in lv.iter().enumerate() {
                let (_, x, y) = ck.cell_of(l)?;
                for e in [x, y] { if !nodes.contains(&e) { nodes.push(e); ex.push((format!("!n{}", nodes.len() - 1), e)); } }
                ex.push((format!("!L{}", i), l));
            }
            let exr: Vec<(&str, TmId)> = ex.iter().map(|(n, t)| (n.as_str(), *t)).collect();
            ck.rt_gen_auto(r, rc, &exr)
        };
        // per factor: f_i ≡ ρ̂_{i-1} ; evcr(W, f′_i) ; ρ̂_i⁻¹
        let mut cur = full;
        let mut steps = vec![];
        for i in 0..fs.len() {
            let (g, ri, ro) = lem[i];
            let mut gi = g;
            let (_, _, mut rhs) = self.eq_ends(g)?;
            for (r, rc) in [(ri, rh[i]), (ro, rh[i + 1])] {
                if let (Some(r), Some(rc)) = (r, rc) {
                    if r != rc {
                        let e = fix(self, r, rc).map_err(|e| format!("recomb ρ fix at {}: {}", i, e.chars().take(600).collect::<String>()))?;
                        let st = self.rt_rewrite(rhs, e)?;
                        rhs = self.eq_rhs_of(st)?;
                        gi = self.mf_etr(gi, st)?;
                    }
                } else if r.is_some() != rc.is_some() { return Err(format!("recomb: ρ presence differs at {}", i)); }
            }
            let st = self.rt_rewrite(cur, gi)?;
            cur = self.eq_rhs_of(st)?;
            steps.push(st);
        }
        // the R chain against ρ̂₀ ; evcr(W, core) ; ρ̂ₙ⁻¹: a generic coherence
        // over distinct T′_i (some f′_i are loops), contracting f′_i and ρ̂_i
        {
            let pat: Vec<bool> = rh.iter().map(|r| r.is_some()).collect();
            let key = format!("abc_os_recomb_{}", pat.iter().map(|b| if *b { '1' } else { '0' }).collect::<String>());
            let n = fs.len();
            let pat2 = pat.clone();
            let hd = self.mf_head(&key, &mut |ck, gn| {
                let st = ck.st.star;
                let p = gn.v(ck, "P", st); let q = gn.v(ck, "Q", st);
                let mt = ck.st.arr(st, p, q);
                let n0 = gn.v(ck, "n0", mt); let n1 = gn.v(ck, "n1", mt);
                let t = ck.st.arr(mt, n0, n1); let w = gn.v(ck, "W", t);
                let n3 = gn.v(ck, "n3", mt);
                let tpt = ck.st.arr(mt, n1, n3);
                let tt = ck.st.arr(mt, n0, n3);
                let mut tp = vec![]; let mut fv = vec![]; let mut rv: Vec<Option<TmId>> = vec![];
                for i in 0..=n {
                    let x = gn.v(ck, &format!("Tp{}", i), tpt);
                    if i > 0 { let ty = ck.eqv_of(tp[i - 1], x)?; fv.push(gn.v(ck, &format!("f{}", i), ty)); }
                    tp.push(x);
                    if pat2[i] {
                        let ti = gn.v(ck, &format!("T{}", i), tt);
                        let wt = ck.vc(w, x)?;
                        let ty = ck.eqv_of(ti, wt)?;
                        rv.push(Some(gn.v(ck, &format!("r{}", i), ty)));
                    } else { rv.push(None); }
                }
                let mut rs = vec![];
                for i in 0..n {
                    let mut c = vec![];
                    if let Some(r) = rv[i] { c.push(r); }
                    c.push(ck.evcr_at(w, fv[i])?);
                    if let Some(r) = rv[i + 1] { c.push(ck.mf_esym(r)?); }
                    rs.push(ck.mf_chain(c)?);
                }
                let l = ck.mf_chain(rs)?;
                let core = ck.mf_chain(fv.clone())?;
                let mut c = vec![];
                if let Some(r) = rv[0] { c.push(r); }
                c.push(ck.evcr_at(w, core)?);
                if let Some(r) = rv[n] { c.push(ck.mf_esym(r)?); }
                let r = ck.mf_chain(c)?;
                ck.eqv_of(l, r)
            })?;
            let (_, _, n3) = self.cell_of(tpj[0])?;
            let mut args = vec![p, q, n0, n1, w, n3];
            for i in 0..=n {
                args.push(tpj[i]);
                if i > 0 { args.push(fc[i - 1]); }
                if let Some(r) = rh[i] { args.push(tj[i]); args.push(r); }
            }
            let b = self.coh_at(hd, args)?;
            let (_, l, _) = self.eq_ends(b)?;
            if l != cur { return Err("recomb: generic lhs differs from the rewritten chain".into()); }
            steps.push(b);
            return self.mf_chain(steps);
        }
        let core = self.mf_chain(fc.to_vec())?;
        let mut ch = vec![];
        if let Some(r) = rh[0] { ch.push(r); }
        ch.push(self.evcr_at(w, core)?);
        if let Some(r) = rh[tj.len() - 1] { ch.push(self.mf_esym(r)?); }
        let target = self.mf_chain(ch)?;
        let (_, _, n3) = self.cell_of(tpj[0])?;
        let mut ex: Vec<(String, TmId)> = vec![("P".into(), p), ("Q".into(), q), ("!n0".into(), n0), ("!n1".into(), n1), ("!W".into(), w), ("!n3".into(), n3)];
        for i in 0..tj.len() {
            if i > 0 && tpj[i] == tpj[i - 1] { } else { ex.push((format!("!Tp{}", i), tpj[i])); }
            if i > 0 { ex.push((format!("!f{}", i), fc[i - 1])); }
            if let Some(r) = rh[i] { ex.push((format!("!T{}", i), tj[i])); ex.push((format!("!r{}", i), r)); }
        }
        if let Ok(d) = Err::<String, std::env::VarError>(std::env::VarError::NotPresent) { ex.retain(|x| !d.split(',').any(|q| q == x.0)); }
        let exr: Vec<(&str, TmId)> = ex.iter().map(|(n, t)| (n.as_str(), *t)).collect();
        let b = self.rt_gen_auto(cur, target, &exr).map_err(|e| format!("recomb GEN: {}", e.chars().take(1500).collect::<String>()))?;
        steps.push(b);
        self.mf_chain(steps)
    }

    /// evcr((W ; y), X) ≡ ρ ; evcr(W, evcr(y, X)) ; ρ′⁻¹, a generic coherence
    /// (X may be a loop, which GEN cannot contract)
    pub(crate) fn abc_os_strip_evcr2(&mut self, w: TmId, y: TmId, x: TmId) -> R<TmId> {
        use crate::acrt::VT;
        let hd = self.mf_head("abc_os_strip_evcr2", &mut |ck, gn| {
            let s = ck.st.star;
            let p = gn.v(ck, "P", s);
            let q = gn.v(ck, "Q", s);
            let mt = ck.st.arr(s, p, q);
            let n0 = gn.v(ck, "n0", mt); let n1 = gn.v(ck, "n1", mt);
            let t = ck.st.arr(mt, n0, n1); let w = gn.v(ck, "w", t);
            let n2 = gn.v(ck, "n2", mt);
            let t = ck.st.arr(mt, n1, n2); let y = gn.v(ck, "y", t);
            let n3 = gn.v(ck, "n3", mt);
            let t = ck.st.arr(mt, n2, n3); let b = gn.v(ck, "b", t); let b2 = gn.v(ck, "b'", t);
            let t = ck.eqv_of(b, b2)?; let x = gn.v(ck, "x", t);
            let wy = ck.vc(w, y)?;
            let l = ck.evcr_at(wy, x)?;
            let tl = VT::c2(VT::c2(VT::L(0), VT::L(1)), VT::L(2));
            let tr = VT::c2(VT::L(0), VT::c2(VT::L(1), VT::L(2)));
            let r1 = ck.rt_rebr(&[w, y, b], &tl, &tr)?;
            let r2 = ck.rt_rebr(&[w, y, b2], &tl, &tr)?;
            let yx = ck.evcr_at(y, x)?;
            let m = ck.evcr_at(w, yx)?;
            let r2i = ck.mf_esym(r2)?;
            let r = ck.mf_chain(vec![r1, m, r2i])?;
            ck.eqv_of(l, r)
        })?;
        let (mt, n0, n1) = self.cell_of(w)?;
        let (_, p, q) = self.arr_parts(mt, "evcr2")?;
        let (_, _, n2) = self.cell_of(y)?;
        let (_, b, b2) = self.eq_ends(x)?;
        let (_, _, n3) = self.cell_of(b)?;
        self.coh_at(hd, vec![p, q, n0, n1, w, n2, y, n3, b, b2, x])
    }

    pub(crate) fn abc_os_strip_fac(&mut self, full: TmId, fc: Vec<TmId>, eqs: &[Vec<TmId>]) -> R<Vec<(TmId, Option<TmId>, Option<TmId>)>> {
        let mut fs = vec![]; self.abc_etr_factors(full, &mut fs);
        if fs.len() != fc.len() || fs.len() != eqs.len() { return Err(format!("strip: {} full factors, {} core, {} eq lists", fs.len(), fc.len(), eqs.len())); }
        let (_, s, _) = self.eq_ends(full)?;
        let mut lv = vec![]; let _ = self.rt_vtree(s, &mut lv);
        let w = lv[0];
        let mut out = vec![];
        let mut bad = vec![];
        for i in 0..fs.len() {
            if Err::<String, std::env::VarError>(std::env::VarError::NotPresent).map(|v| v.split(',').all(|x| x != i.to_string())).unwrap_or(false) { continue; }
            let ev2 = if self.abc_hname(fs[i]).map(|h| h == "evcr").unwrap_or(false) {
                let Tm::Coh(_, a) = self.st.tmd(fs[i]).clone() else { unreachable!() };
                let (pp, x) = (a[a.len() - 5], a[a.len() - 1]);
                let mut lp = vec![]; let _ = self.rt_vtree(pp, &mut lp);
                if lp.len() == 2 && lp[0] == w { Some((lp[1], x)) } else { None }
            } else { None };
            let res = if let Some((y, x)) = ev2 {
                self.abc_os_strip_evcr2(w, y, x).and_then(|g| {
                    let (_, l, _) = self.eq_ends(g)?;
                    if l != fs[i] { return Err("evcr2: lhs differs".into()); }
                    let Tm::Coh(_, ga) = self.st.tmd(g).clone() else { unreachable!() };
                    let _ = ga;
                    let (_, s0, t0) = self.eq_ends(fs[i])?; let (_, sp, tp) = self.eq_ends(fc[i])?;
                    let (_, b, b2) = self.eq_ends(x)?;
                    let ri = self.abc_os_rho(w, s0, sp, &[b, b2])?; let ro = self.abc_os_rho(w, t0, tp, &[b, b2])?;
                    Ok((g, ri, ro)) })
            } else {
                // a coherence factor's ≡ arguments are opaque too
                let mut eq = eqs[i].clone();
                if eq.is_empty() { if let Tm::Coh(_, a) = self.st.tmd(fs[i]).clone() { for x in a { if matches!(self.infer(x).map(|t| self.st.tyd(t).clone()), Ok(Ty::Eqv(..))) { eq.push(x); } } } }
                self.abc_os_strip1(w, fs[i], fc[i], &eq, false).or_else(|e0| self.abc_os_strip1(w, fs[i], fc[i], &eq, true).map_err(|e1| format!("{} / composite ends: {}", e0, e1)))
            };
            match res {
                Ok(g) => { eprintln!("OS: strip factor {} ok", i); out.push(g); }
                Err(e) => { eprintln!("OS: strip factor {} failed: {}", i, e.chars().take(900).collect::<String>()); bad.push(i); }
            }
        }
        if !bad.is_empty() { return Err(format!("strip factors failed: {:?}", bad)); }
        Ok(out)
    }

    /// OS_t : VS_t ≡ Ξ_P from the end-1 pieces (slots): XS_t down to XC(A′), XC(B′)
    /// (OTXS0), Kθ′ and Kα′ at kn = IKA ; KNB (OTKTH2, OTKA2)
    pub(crate) fn abc_ot_glue(&mut self) -> R<TmId> {
        let sl = |ck: &Checker, k: &str| -> R<TmId> { ck.slots.get(k).copied().ok_or_else(|| format!("OT: slot {} missing", k)) };
        let (vs, xip) = (sl(self, "VST")?, sl(self, "XIP")?);
        let mut steps = vec![];
        let mut cur = vs;
        for k in ["OTXS0", "OTKTH2", "OTKA2"] {
            let e = sl(self, k)?;
            let st = self.rt_rewrite(cur, e).map_err(|x| format!("[{}] {}", k, x))?;
            cur = self.eq_rhs_of(st)?;
            let _ = self.infer(st)?;
            steps.push(st);
            eprintln!("OT: rewrite {} ok", k);
        }
        let ch = self.mf_chain(steps)?;
        let (_, el, er) = self.eq_ends(cur)?;
        let (_, ql, qr) = self.eq_ends(xip)?;
        eprintln!("OT: E_t parallel to Ξ_P: {} {}", el == ql, er == qr);
        let mut fs = vec![]; self.abc_etr_factors(cur, &mut fs);
        let mut xs = vec![]; self.abc_etr_factors(xip, &mut xs);
        for (i, f) in fs.iter().enumerate() { eprintln!("OT: E_t f{} = {}", i + 1, self.abc_dtree(*f, 2).chars().take(300).collect::<String>()); }
        for (i, f) in xs.iter().enumerate() { eprintln!("OT: Ξ_P x{} = {}", i + 1, self.abc_dtree(*f, 2).chars().take(300).collect::<String>()); }
        self.slots.insert("OTCUR", cur);
        self.slots.insert("OTCH", ch);
        if std::env::var("KOT_CORE").is_ok() {
            let r_ = self.abc_ot_core(&fs, &xs);
            if let Err(e) = r_ { eprintln!("OT: core failed: {}", e.chars().take(1500).collect::<String>()); }
        }
        {
            // shared intermediate 2-cells between E_t's and Ξ_P's chains
            let mut es = vec![]; for f in fs.iter() { let (_, _, b) = self.eq_ends(*f)?; es.push(b); }
            let mut xe = vec![]; for f in xs.iter() { let (_, _, b) = self.eq_ends(*f)?; xe.push(b); }
            let mut leaves = |ck: &mut Checker, t: TmId| -> Vec<String> { let mut lv = vec![]; let _ = ck.rt_vtree(t, &mut lv); lv.iter().map(|l| ck.abc_dtree(*l, 1).chars().take(50).collect::<String>()).collect() };
            for (i, b) in es.iter().enumerate() { let hit: Vec<usize> = xe.iter().enumerate().filter(|(_, c)| *c == b).map(|(j, _)| j + 1).collect(); eprintln!("OT: after f{}: = after x{:?}; leaves {:?}", i + 1, hit, leaves(self, *b)); }
            for (j, b) in xe.iter().enumerate() { eprintln!("OT: after x{}: leaves {:?}", j + 1, leaves(self, *b)); }
            // vtrees over one global leaf list
            let mut gl: Vec<TmId> = vec![];
            let mut show = |ck: &mut Checker, nm: String, f: TmId, gl: &mut Vec<TmId>| -> R<()> {
                let (_, a, b) = ck.eq_ends(f)?;
                let mut la = vec![]; let ta = ck.rt_vtree(a, &mut la);
                let mut lb = vec![]; let tb = ck.rt_vtree(b, &mut lb);
                let idx = |gl: &mut Vec<TmId>, l: &[TmId]| -> Vec<usize> { l.iter().map(|x| { if let Some(p) = gl.iter().position(|y| y == x) { p } else { gl.push(*x); gl.len() - 1 } }).collect() };
                let ia = idx(gl, &la); let ib = idx(gl, &lb);
                eprintln!("OT: {} : {} {:?}  =>  {} {:?}  [{}]", nm, ta.key(), ia, tb.key(), ib, ck.abc_hname(f).unwrap_or_default());
                Ok(())
            };
            for (i, f) in fs.iter().enumerate() { show(self, format!("f{}", i + 1), *f, &mut gl)?; }
            for (i, f) in xs.iter().enumerate() { show(self, format!("x{}", i + 1), *f, &mut gl)?; }
            for (i, l) in gl.iter().enumerate() { let (_, x, y) = self.cell_of(*l)?; eprintln!("OT: leaf {} = {} : {} -> {}", i, self.abc_dtree(*l, 1).chars().take(80).collect::<String>(), self.ppr(x).chars().take(70).collect::<String>(), self.ppr(y).chars().take(70).collect::<String>()); }
        }
        Ok(ch)
    }

    /// KM″ ≡ KM (end 0) or KG″ ≡ IKG ; KGB (end 1): the KMN split for k := rt_kmx(qq, cxm, lk, θ) against kmid
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn abc_kmn_at(&mut self, k: TmId, kmid_out: TmId, qq: TmId, cxm: TmId, lkx: TmId, th: TmId, b: BrepId, g: usize, m: &[TmId], c: &[TmId], c2: &[TmId], slot: &'static str) -> R<()> {
        let (x1, _) = self.etr_parts(kmid_out)?;
        let Tm::Coh(_, ka) = self.st.tmd(k).clone() else { return Err("x".into()) };
        let (y1, _) = self.etr_parts(ka[12])?;
        let Tm::Coh(_, ia) = self.st.tmd(x1).clone() else { return Err("x".into()) };
        let Tm::Coh(_, ib) = self.st.tmd(y1).clone() else { return Err("x".into()) };
        let nn = ia.len();
        let (ffl, _, restl, rest0) = (ia[nn - 2], ib[nn - 2], ia[nn - 1], ib[nn - 1]);
        let Tm::Coh(_, fa) = self.st.tmd(ffl).clone() else { return Err("ff".into()) };
        let gg = *fa.last().unwrap();
        let uu = ka[7];
        let e19 = self.mf_wr(uu, gg)?;
        ();
        let lhs = self.mf_etr(restl, e19)?;
        {
            let mut f1 = vec![]; self.abc_etr_factors(restl, &mut f1);
            let mut f2 = vec![]; self.abc_etr_factors(rest0, &mut f2);
            for (_, (a, b)) in f1.iter().zip(f2.iter()).enumerate() {
                ();
                if a != b {
                    let Tm::Coh(_, aa) = self.st.tmd(*a).clone() else { continue };
                    let Tm::Coh(_, bb) = self.st.tmd(*b).clone() else { continue };
                    for j in 0..aa.len().min(bb.len()) { if aa[j] != bb[j] { let _ = self.infer(aa[j])?; (); } }
                }
            }
        }
        let mut found: Vec<TmId> = vec![];
        let mut st = vec![lhs, rest0]; let mut seen = std::collections::HashSet::new();
        while let Some(t) = st.pop() {
            if !seen.insert(t) { continue; }
            if let Ok(ty) = self.infer(t) { if matches!(self.st.tyd(ty), Ty::Star) && !matches!(self.st.tmd(t), Tm::Var(_)) && !self.ppr(t).starts_with("lst(") && !self.is_rres(t) && !found.contains(&t) { found.push(t); } }
            match self.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
        }
        let names: Vec<String> = (0..found.len()).map(|i| format!("K{}", i + 10)).collect();
        let mut ex: Vec<(&str, TmId)> = found.iter().enumerate().map(|(i, x)| (names[i].as_str(), *x)).collect();
        let bi = self.interval()?;
        let u = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        let ups: Vec<TmId> = (1..=3).map(|x| self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]))).collect();
        for (n_, t) in [("K", u), ("z0", ups[0]), ("z1", ups[1]), ("zi", ups[2])] { if !ex.iter().any(|e| e.1 == t) { ex.push((n_, t)); } }
        // the ≡'s the two tails share, abstracted (forced)
        let mut s0 = std::collections::HashSet::new();
        { let mut st = vec![rest0]; while let Some(t) = st.pop() { if !s0.insert(t) { continue; } match self.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} } } }
        let mut common: Vec<TmId> = vec![];
        { let mut st = vec![restl]; let mut sn = std::collections::HashSet::new();
          while let Some(t) = st.pop() { if !sn.insert(t) { continue; }
            if t != restl && s0.contains(&t) { if let Ok(ty) = self.infer(t) { if matches!(self.st.tyd(ty), Ty::Eqv(..)) && !self.ppr(t).starts_with("etr") { if !common.contains(&t) { common.push(t); } continue; } } }
            match self.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} } } }
        ();
        let _: Vec<String> = (0..common.len()).map(|i| format!("!C{}", i)).collect();
        let mut f0v = vec![]; self.abc_etr_factors(rest0, &mut f0v);
        let za2 = { let Tm::Coh(_, bb) = self.st.tmd(f0v[2]).clone() else { return Err("wr".into()) }; bb[4] };
        let k0t = ka[3];
        {
            ex.push(("!wz", f0v[0])); ex.push(("!za", f0v[1])); ex.push(("!za2", za2)); ex.push(("!k0", k0t));
            let (_, m0, _) = self.eq_ends(f0v[0])?; let (_, _, m2) = self.eq_ends(f0v[1])?; let (_, mz, _) = self.eq_ends(za2)?;
            ex.push(("!m0", m0)); let _ = m2; ex.push(("!mz", mz)); { let (_, _, x1) = self.eq_ends(f0v[0])?; ex.push(("!x1", x1)); let tk = self.infer(k0t)?; if let Ty::Arr(_, _, lt) = self.st.tyd(tk).clone() { ex.insert(0, ("Lt", lt)); } ex.push(("!G", gg)); } ex.push(("U", uu));
            ex.retain(|x| !x.0.starts_with('K') && !x.0.starts_with('z'));
        }
        let e20 = self.rt_gen_auto(lhs, rest0, &ex).map_err(|e| format!("[E20] {}", e.chars().take(600).collect::<String>()))?;
        ();
        let nat = self.rt_nat_tail(x1, e19, e20).map_err(|e| format!("[NAT head] {}", e.chars().take(800).collect::<String>()))?;
        ();
        let Tm::Coh(_, kma) = self.st.tmd(kmid_out).clone() else { return Err("KM".into()) };
        let c1 = self.rt_hcong(kmid_out, kma.len() - 3, nat)?;
        let (_, _, kmt) = self.eq_ends(c1)?;
        ();
        {
            let r2 = (|| -> R<()> {
                let Tm::Coh(kh, ka) = self.st.tmd(k).clone() else { return Err("KM″".into()) };
                let (qa, cxm, km0) = (ka[14], ka[12], ka[11]);
                let (_, _, qr) = self.eq_ends(qa)?;
                let Tm::Coh(_, qra) = self.st.tmd(qr).clone() else { return Err("QA rhs".into()) };
                let ee = *qra.last().unwrap();
                let (_, _, k0t) = self.eq_ends(cxm)?;
                let (_, kgb0) = self.etr_parts(cxm)?;
                ();
                let (_, _, n0) = self.eq_ends(y1)?;
                // whiskering an ≡ of ≡'s by the ≡ w on the right
                let hcw = |ck: &mut Checker, x: TmId, w: TmId| -> R<TmId> {
                    let (_, s, _) = ck.eq_ends(x)?;
                    let t = ck.mf_etr(s, w)?;
                    let Tm::Coh(_, ta) = ck.st.tmd(t).clone() else { return Err("hcw".into()) };
                    ck.rt_hcong(t, ta.len() - 3, x)
                };
                // R₀: KM″'s head at km₀ := K₀ with reflexivities
                let mut a0 = ka.clone();
                a0[10] = self.mf_etr(k0t, ee)?; a0[11] = k0t; a0[12] = self.refl_any(k0t)?; a0[14] = self.refl_any(a0[10])?;
                let r0 = self.coh_at(kh, a0)?;
                ();
                let filt = |ck: &mut Checker, l: TmId, r: TmId, ex: &Vec<(String, TmId)>, deep: bool| -> R<Vec<(String, TmId)>> {
                    let mut forced: std::collections::HashSet<TmId> = std::collections::HashSet::new();
                    for x in ex.iter() { let isobj = ck.infer(x.1).map(|t| matches!(ck.st.tyd(t), Ty::Star)).unwrap_or(false); if x.0.starts_with('!') || x.0.starts_with('+') || isobj || !deep { forced.insert(x.1); } }
                    let mut occ = std::collections::HashSet::new();
                    let mut st = vec![l, r];
                    while let Some(t) = st.pop() {
                        if !occ.insert(t) { continue; }
                        if let Ok(ty) = ck.infer(t) { let mut ws = vec![]; ck.tms_in_ty_c(ty, &mut ws); st.extend(ws); }
                        if forced.contains(&t) { continue; }
                        match ck.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
                    }
                    Ok(ex.iter().filter(|x| occ.contains(&x.1) || x.0.starts_with("!UT")).cloned().collect())
                };
                let mut base: Vec<(String, TmId)> = vec![];
                for (i, x) in found.iter().enumerate() { base.push((format!("K{}", i + 10), *x)); }
                for (n_, t) in [("K", u), ("z0", ups[0]), ("z1", ups[1]), ("zi", ups[2])] { if !base.iter().any(|e| e.1 == t) { base.push((n_.to_string(), t)); } }
                let run = |ck: &mut Checker, tag: &str, l: TmId, r: TmId, ex: Vec<(String, TmId)>| -> R<TmId> {
                    let ex = filt(ck, l, r, &ex, tag.starts_with('H'))?;
                    let exr: Vec<(&str, TmId)> = ex.iter().map(|(n, t)| (n.as_str(), *t)).collect();
                    if std::env::var("KH1_MARK").is_ok() { eprintln!("RUNMARK {}", tag); }
                    if std::env::var("KH1_DBG").is_ok() && tag.starts_with("H1 ") { crate::check::PP_FULL.store(true, std::sync::atomic::Ordering::Relaxed); eprintln!("H1L {}", ck.pp(l).chars().take(400000).collect::<String>()); eprintln!("H1R {}", ck.pp(r).chars().take(400000).collect::<String>()); for (n_, t_) in exr.iter() { let ty = ck.infer(*t_)?; eprintln!("H1A {} = {} : {}", n_, ck.pp(*t_).chars().take(200).collect::<String>(), ck.pp_ty(ty).chars().take(300).collect::<String>()); } crate::check::PP_FULL.store(false, std::sync::atomic::Ordering::Relaxed); }
                    match ck.rt_gen_auto(l, r, &exr) {
                        Ok(g) => { let _ = ck.infer(g)?; (); Ok(g) }
                        Err(e) => { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG run {}: {}", tag, e.chars().take(2500).collect::<String>()); } Err(format!("{} failed", tag)) }
                    }
                };
                // GEN-c: KM″ ≡ QA ; ((CXM ▹ e) ; R₀), over KM″'s own atoms
                let hcx = hcw(self, cxm, ee)?;
                let rc = { let t = self.mf_etr(hcx, r0)?; self.mf_etr(qa, t)? };
                let mut exc: Vec<(String, TmId)> = vec![];
                for (i, x) in ka.iter().enumerate() {
                    let ty = self.infer(*x)?;
                    if matches!(self.st.tyd(ty), Ty::Star) || i == 2 || i == 7 { if !exc.iter().any(|e| e.1 == *x) { exc.push((format!("F{}", i), *x)); } }
                    else if !exc.iter().any(|e| e.1 == *x) { exc.push((format!("!f{}", i), *x)); }
                }
                let gc = {
                    let at = self.rt_kmx_atoms(qa, cxm, lkx, th)?;
                    let atr: Vec<(&str, TmId)> = at.iter().map(|(n, t)| (n.as_str(), *t)).collect();
                    match self.rt_gen_k(None, k, rc, &atr) { Ok(g) => { let _ = self.infer(g)?; (); Ok(g) } Err(e) => { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG L2704: {}", e.chars().take(1500).collect::<String>()); } Err(e) } }
                };
                // T's halves
                let (tt, kgbl) = self.etr_parts(kmt)?;
                let (t4, c5) = self.etr_parts(tt)?;
                let (t3, c4s) = self.etr_parts(t4)?;
                let (aa, c3) = self.etr_parts(t3)?;
                let bb = self.mf_etr(c4s, c5)?;
                let (_, s3, _) = self.eq_ends(c3)?;
                let Tm::Coh(_, s3a) = self.st.tmd(s3).clone() else { return Err("c3".into()) };
                let e19s = *s3a.last().unwrap();
                ();
                let eps = run(self, "eps e19s ≡ e", e19s, ee, exc.clone())?;
                let epsw = |ck: &mut Checker, m: TmId| -> R<TmId> {
                    let t = ck.mf_etr(m, e19s)?;
                    let Tm::Coh(_, ta) = ck.st.tmd(t).clone() else { return Err("epsw".into()) };
                    ck.rt_hcong(t, ta.len() - 1, eps)
                };
                let epm = epsw(self, km0)?;
                let epn = epsw(self, n0)?;
                // H1: QA ≡ A ; ε_M
                let mut ex1 = { base.clone() };
                ex1.push(("S".into(), ka[2])); ex1.push(("U".into(), ka[7]));
                if let Ok(spec) = Err::<String, std::env::VarError>(std::env::VarError::NotPresent) { let dr: Vec<String> = spec.split(',').map(|x| format!("!{}", x)).collect(); ex1.retain(|x| !dr.contains(&x.0)); }
                if let Ok(spec) = Ok::<String, std::env::VarError>(String::from("none")) { for i in spec.split(',').filter_map(|x| x.parse::<usize>().ok()) { ex1.push((format!("!f{}", i), ka[i])); } }
                let h1r = self.mf_etr(aa, epm)?;
                if std::env::var("KARRU_DBG").is_ok() { eprintln!("ARRU QA"); let _ = self.abc_arru_solved(&[qa]); eprintln!("ARRU AA"); let _ = self.abc_arru_solved(&[aa]); eprintln!("ARRU EPM"); let _ = self.abc_arru_solved(&[epm]); }
                let lt_ = { let (xi_, yi_, th_) = self.ac_arrow_ends(b, g)?; let sg_ = self.ac_sigma(th_, m[xi_ - 1], m[yi_ - 1], c[g - 1], c2[g - 1], m[g - 1])?; let a2 = sg_.aks[2].clone(); self.acs_sg(SgK::ArrL, a2[0..3].to_vec())? };
                if std::env::var("KPATH_DBG").is_ok() {
                    let (xi_, yi_, th_) = self.ac_arrow_ends(b, g)?; let sg_ = self.ac_sigma(th_, m[xi_ - 1], m[yi_ - 1], c[g - 1], c2[g - 1], m[g - 1])?; let a2 = sg_.aks[2].clone();
                    let uth_ = self.arr_uniq0(a2[0], a2[1], a2[2], a2[3], a2[4], a2[5], a2[6])?;
                    for (nm_, root) in [("QA", qa), ("AA", aa), ("EPM", epm)] {
                        // DFS for paths to uth_ (through args and types), print up to 3
                        let mut found_ = 0;
                        let mut st: Vec<(TmId, Vec<String>)> = vec![(root, vec![])];
                        let mut seen = std::collections::HashSet::new();
                        while let Some((t, path)) = st.pop() {
                            if t == uth_ { eprintln!("PATH {}: {}", nm_, path.join(" > ")); found_ += 1; if found_ >= 4 { break; } continue; }
                            if !seen.insert(t) { continue; }
                            let hn = self.abc_hname(t).unwrap_or_else(|| match self.st.tmd(t) { Tm::Sg(k, _, _) => format!("{:?}", k).chars().take(20).collect(), Tm::Var(_) => "var".into(), _ => "?".into() });
                            let kids: Vec<TmId> = match self.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => a, _ => vec![] };
                            for (i, k) in kids.iter().enumerate() { let mut p2 = path.clone(); p2.push(format!("{}#{}", hn, i)); st.push((*k, p2)); }
                            if let Ok(ty) = self.infer(t) { let mut ws = vec![]; self.tms_in_ty_c(ty, &mut ws); for w in ws { let mut p2 = path.clone(); p2.push(format!("{}:ty", hn)); st.push((w, p2)); } }
                        }
                        eprintln!("PATH {} done {}", nm_, found_);
                    }
                }
                let mut uts_ = self.abc_arru_solved_at(&[qa, h1r], Some(lt_))?;
                if std::env::var("KUTH_ON").is_ok() { uts_.extend(self.abc_uth_solved(b, g, m, c, c2)?); }
                ex1.extend(uts_.iter().cloned());
                let h1 = run(self, "H1 QA ≡ A ; εM", qa, h1r, ex1.clone());
                // H2: ε_N ; (KGB0 ▹ e ; R₀) ≡ B ; KGB(l₁)
                let hk = hcw(self, kgb0, ee)?;
                let h2l = { let t = self.mf_etr(hk, r0)?; self.mf_etr(epn, t)? };
                let h2r = self.mf_etr(bb, kgbl)?;
                let mut ex2h = ex1.clone();
                if let Ok(spec) = Ok::<String, std::env::VarError>(String::from("99")) {
                    let Tm::Coh(_, ga) = self.st.tmd(kgbl).clone() else { return Err("KGB".into()) };
                    let islt = self.abc_hname(kgbl).map(|h| h.starts_with("abc_kgb_lt")).unwrap_or(false);
                    let nk = if islt { 30 } else { 26 };
                    let ng = ga.len() - nk;
                    let skip: Vec<usize> = spec.split(',').filter_map(|x| x.parse::<usize>().ok()).collect();
                    for jj in 0..nk {
                        let x = ga[ng + jj];
                        if ex2h.iter().any(|e| e.1 == x) { continue; }
                        let ty = self.infer(x)?;
                        if matches!(self.st.tyd(ty), Ty::Star) { ex2h.push((format!("O{}", jj), x)); continue; }
                        // KGB at L_θ: L_θ, U_θ, k, AK at 16..19; the rest as KGB's from 16 on
                        if islt && jj == 19 && std::env::var("KAKW_OFF").is_err() { let (_, _, rr) = self.eq_ends(x)?; if let Ok((w_, t_)) = self.etr_parts(rr) { ex2h.push(("!AKW".into(), w_)); ex2h.push(("!AKT".into(), t_)); } }
                         if islt && (16..20).contains(&jj) { ex2h.push((format!("!g{}", jj + 100), x)); continue; }
                        let j = if islt && jj >= 20 { jj - 4 } else { jj };
                        let gf: Vec<usize> = Ok::<String, std::env::VarError>(String::from("18,19")).unwrap_or_default().split(',').filter_map(|x| x.parse::<usize>().ok()).collect();
                        if ((16..=19).contains(&j) && !gf.contains(&j)) || skip.contains(&j) { ex2h.push((format!("V{}", j), x)); } else { ex2h.push((format!("!g{}", j), x)); }
                    }
                }
                if let Ok(nms) = Err::<String, std::env::VarError>(std::env::VarError::NotPresent) {
                    let nms: Vec<String> = nms.split(',').map(|x| x.to_string()).collect();
                    let mut st = vec![h2l, h2r]; let mut sn = std::collections::HashSet::new();
                    while let Some(t) = st.pop() {
                        if !sn.insert(t) { continue; }
                        if let Ok(ty) = self.infer(t) { let mut ws = vec![]; self.tms_in_ty_c(ty, &mut ws); st.extend(ws); }
                        let pp = self.ppr(t);
                        if nms.contains(&pp) && !ex2h.iter().any(|e| e.1 == t) { (); ex2h.push((format!("LF{}", ex2h.len()), t)); }
                        match self.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
                    }
                }
                let h2 = run(self, "H2", h2l, h2r, ex2h.clone());
                {
                    // with KGB at L_θ, k's ends stay as they are (AK contracts k)
                    let ltk_ends: Vec<TmId> = match self.st.tmd(kgbl).clone() { Tm::Coh(_, ga) if self.abc_hname(kgbl).map(|h| h.starts_with("abc_kgb_lt")).unwrap_or(false) && std::env::var("KLTK_NAME").is_err() => { let kk = ga[ga.len() - 30 + 18]; let (_, x, y) = self.eq_ends(kk)?; vec![x, y] } _ => vec![] };
                    let he = match self.st.tmd(km0) { Tm::Coh(h, _) => *h, _ => return Err("km0".into()) };
                    let mut kf0 = vec![]; { let mut st = vec![km0]; while let Some(t) = st.pop() { let ise = matches!(self.st.tmd(t), Tm::Coh(h, _) if *h == he); if ise { let (a, b) = self.etr_parts(t)?; st.push(b); st.push(a); } else { kf0.push(t) } } }
                    ();
                    for (i, f) in kf0.iter().enumerate() { let (_, fx, fy) = self.eq_ends(*f)?; if std::env::var("KKF_OFF").is_err() && i + 1 < kf0.len() && fx != fy && !ex2h.iter().any(|e| e.1 == *f) {
                        { let (_, x, y) = self.eq_ends(*f)?; let nlast = kf0.len() - 2; for (k_, e) in [("s", x), ("t", y)] { if i == nlast && k_ == "t" { continue; } if !matches!(self.st.tmd(e), Tm::Var(_)) && !ex2h.iter().any(|q| q.1 == e) && !ltk_ends.contains(&e) { ex2h.push((format!("!kf{}{}", i, k_), e)); } } }
                        ex2h.push((format!("!kf{}", i), *f)); } }
                    if std::env::var("KKF_DBG").is_ok() { for (i, f) in kf0.iter().enumerate() { eprintln!("KF{} = {}", i, self.abc_dtree(*f, 3).chars().take(500).collect::<String>()); } }
                }
                let h1 = if h1.is_err() { run(self, "H1b QA ≡ A ; εM", qa, h1r, ex2h.clone()) } else { h1 };
                // D: ε_M ; (X0 ▹ e) ≡ (X0 ▹ e19s) ; ε_N
                let hx = hcw(self, y1, ee)?;
                let dl = self.mf_etr(epm, hx)?;
                let dr = self.mf_etr(c3, epn)?;
                let mut exd = base.clone();
                exd.push(("S".into(), ka[2])); exd.push(("!k0".into(), ka[3])); exd.push(("U".into(), ka[7])); exd.push(("!G".into(), ka[5]));
                exd.push(("+X0".into(), y1)); exd.push(("+eps".into(), eps));
                let d = {
                    let at: Vec<(&str, TmId)> = vec![("W", ka[0]), ("L", ka[1]), ("S", ka[2]), ("!k0", ka[3]), ("B", ka[4]), ("!G", ka[5]), ("!CX", ka[6]), ("U", ka[7]), ("+X0", y1)];
                    match self.rt_gen_k(None, dl, dr, &at) { Ok(g) => { let _ = self.infer(g)?; (); Ok(g) } Err(e) => { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG L2779: {}", e.chars().take(1500).collect::<String>()); } Err(e) } }
                };
                ();
                if std::env::var("KOS_DBG").is_ok() { for (nm, x) in [("gc", &gc), ("h1", &h1), ("h2", &h2), ("d", &d)] { if let Err(e) = x { eprintln!("OSDBG KMN {}: {}", nm, e.chars().take(1200).collect::<String>()); } } }
                if let (Ok(gc), Ok(h1), Ok(h2), Ok(d)) = (gc, h1, h2, d) {
                    let wl = |ck: &mut Checker, pp_: TmId, l: TmId| -> R<TmId> { let (_, ls, _) = ck.eq_ends(l)?; let t = ck.mf_etr(pp_, ls)?; let Tm::Coh(_, ta) = ck.st.tmd(t).clone() else { return Err("wl".into()) }; ck.rt_hcong(t, ta.len() - 1, l) };
                    let wr = |ck: &mut Checker, l: TmId, q: TmId| -> R<TmId> { let (_, ls, _) = ck.eq_ends(l)?; let t = ck.mf_etr(ls, q)?; let Tm::Coh(_, ta) = ck.st.tmd(t).clone() else { return Err("wr".into()) }; ck.rt_hcong(t, ta.len() - 3, l) };
                    let pg = |ck: &mut Checker, tag: &str, l: TmId, r: TmId, at: &[(&str, TmId)]| -> R<TmId> {
                        let mut ex: Vec<(String, TmId)> = vec![];
                        for (n, i) in [("W", 0), ("L", 1), ("S", 2), ("!k0", 3), ("B", 4), ("!G", 5), ("!CX", 6), ("U", 7)] { ex.push((n.to_string(), ka[i])); }
                        ex.extend(at.iter().map(|(n, t)| (format!("+{}", n), *t)));
                        let ex = filt(ck, l, r, &ex, false)?;
                        let exr: Vec<(&str, TmId)> = ex.iter().map(|(n, t)| (n.as_str(), *t)).collect();
                        let g = ck.rt_gen_k(None, l, r, &exr).map_err(|e| format!("[{}] {}", tag, e.chars().take(700).collect::<String>()))?;
 (); Ok(g)
                    };
                    let r3 = (|| -> R<TmId> {
                        let hx = hcw(self, y1, ee)?;
                        let hk = hcw(self, kgb0, ee)?;
                        let hxk = self.mf_etr(hx, hk)?;
                        let ff = pg(self, "F", hcx, hxk, &[("X0", y1), ("KGB0", kgb0)])?;
                        let s1 = gc;
                        let s2 = { let t = wr(self, ff, r0)?; wl(self, qa, t)? };
                        let hxkr = self.mf_etr(hxk, r0)?;
                        let s3 = wr(self, h1, hxkr)?;
                        let (_, _, s3r) = self.eq_ends(s3)?;
                        let ex_ = self.mf_etr(epm, hx)?; let kr = self.mf_etr(hk, r0)?; let rr = self.mf_etr(ex_, kr)?; let g1r = self.mf_etr(aa, rr)?;
                        let s4 = pg(self, "G1", s3r, g1r, &[("A", aa), ("eM", epm), ("hX", hx), ("hK", hk), ("R0", r0)])?;
                        let s5 = { let t = wr(self, d, kr)?; wl(self, aa, t)? };
                        let (_, _, s5r) = self.eq_ends(s5)?;
                        let nk = self.mf_etr(epn, kr)?; let cn = self.mf_etr(c3, nk)?; let g2r = self.mf_etr(aa, cn)?;
                        let s6 = pg(self, "G2", s5r, g2r, &[("A", aa), ("c3", c3), ("eN", epn), ("hK", hk), ("R0", r0)])?;
                        let s7 = { let t = wl(self, c3, h2)?; wl(self, aa, t)? };
                        let (_, _, s7r) = self.eq_ends(s7)?;
                        let (_, c1_, c2_) = { let (x, y) = self.etr_parts(aa)?; (0, x, y) };
                        let s8 = pg(self, "G3", s7r, kmt, &[("c1", c1_), ("c2", c2_), ("c3", c3), ("c4", c4s), ("c5", c5), ("KGB", kgbl)])?;
                        let tot = self.mf_chain(vec![s1, s2, s3, s4, s5, s6, s7, s8])?;
                        let c1s = self.mf_esym(c1)?;
                        let fin = self.mf_etr(tot, c1s)?;
                        self.slots.insert(slot, fin);
                        if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG KMN in"); }
                        ();
                        Ok(fin)
                    })();
                    if let Err(e) = r3 { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG L2821: {}", e.chars().take(1500).collect::<String>()); } }
                }
                Ok(())
            })();
            if let Err(e) = r2 { if std::env::var("KOS_DBG").is_ok() { eprintln!("OSDBG L2825: {}", e.chars().take(1500).collect::<String>()); } }
        }
        // the final GEN: KM″ ≡ T(IKM(k₀)) ; KGB(l₁)
        let mut ex2: Vec<(String, TmId)> = vec![];
        for (i, x) in found.iter().enumerate() { ex2.push((format!("K{}", i + 10), *x)); }
        for (n_, t) in [("K", u), ("z0", ups[0]), ("z1", ups[1]), ("zi", ups[2])] { if !ex2.iter().any(|e| e.1 == t) { ex2.push((n_.to_string(), t)); } }
        ex2.push(("!X0".into(), y1)); ex2.push(("!E20".into(), e20));
        if let Ok(spec) = Err::<String, std::env::VarError>(std::env::VarError::NotPresent) {
            for ix in spec.split(',').filter_map(|x| x.parse::<usize>().ok()) { if !ex2.iter().any(|e| e.1 == ia[ix]) { ex2.push((format!("!g{}", ix), ia[ix])); } }
        }
        {
            let forced: std::collections::HashSet<TmId> = ex2.iter().filter(|x| x.0.starts_with('!')).map(|x| x.1).collect();
            let mut occ = std::collections::HashSet::new();
            let mut st = vec![k, kmt];
            while let Some(t) = st.pop() {
                if !occ.insert(t) { continue; }
                if let Ok(ty) = self.infer(t) { let mut ws = vec![]; self.tms_in_ty_c(ty, &mut ws); st.extend(ws); }
                if forced.contains(&t) { continue; }
                match self.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
            }
            ex2.retain(|x| occ.contains(&x.1));
        }
        let exr: Vec<(&str, TmId)> = ex2.iter().map(|(n, t)| (n.as_str(), *t)).collect();
        match self.rt_gen_auto(k, kmt, &exr) {
            Ok(g2) => { let _ = self.infer(g2)?; (); }
            Err(e) => { let _ = e.chars().count(); (); }
        }
        Ok(())
    }

    /// OS_t's core: E_t's and Ξ_P's 3-cells taken out of their whiskerings, and the two
    /// equations between them (I on the β-arrow side, II on the leg side), with Q : |k₆| ≡ |k₁₃|
    pub(crate) fn abc_ot_core(&mut self, fs: &[TmId], xs: &[TmId]) -> R<()> {
        let args = |ck: &Checker, t: TmId| -> R<Vec<TmId>> { match ck.st.tmd(t) { Tm::Coh(_, a) => Ok(a.clone()), _ => Err("OT core: not a coherence".into()) } };
        if fs.len() != 12 || xs.len() != 5 { return Err(format!("OT core: {} / {} factors", fs.len(), xs.len())); }
        let last = |ck: &Checker, t: TmId| -> R<TmId> { Ok(*args(ck, t)?.last().unwrap()) };
        let lm3 = |ck: &Checker, t: TmId| -> R<TmId> { let a = args(ck, t)?; Ok(a[a.len() - 3]) };
        let (x1, x2, x3) = (last(self, fs[0])?, last(self, fs[1])?, last(self, fs[2])?);
        let y5 = last(self, fs[4])?;
        let z7 = lm3(self, fs[6])?;
        let ws: Vec<TmId> = (8..12).map(|i| lm3(self, fs[i])).collect::<R<Vec<_>>>()?;
        let p2 = last(self, xs[1])?;
        let p4 = lm3(self, xs[3])?;
        for (nm, t) in [("X1", x1), ("X2", x2), ("X3", x3), ("Y5", y5), ("Z7", z7), ("W9", ws[0]), ("W10", ws[1]), ("W11", ws[2]), ("W12", ws[3]), ("P2", p2), ("P4", p4)] {
            let (_, a, b) = self.eq_ends(t)?;
            let mut la = vec![]; let ta = self.rt_vtree(a, &mut la);
            let mut lb = vec![]; let tb = self.rt_vtree(b, &mut lb);
            eprintln!("OT core: {} : {} -> {}  ({} / {} leaves)  = {}", nm, ta.key(), tb.key(), la.len(), lb.len(), self.abc_dtree(t, 1).chars().take(120).collect::<String>());
        }
        let mut gl: Vec<TmId> = vec![];
        for (nm, t) in [("Y5", y5), ("P2", p2), ("Z7", z7), ("P4", p4)] {
            let mut fz = vec![]; self.abc_etr_factors(t, &mut fz);
            for (i, f) in fz.iter().enumerate() {
                let (_, a, b) = self.eq_ends(*f)?;
                let mut la = vec![]; let ta = self.rt_vtree(a, &mut la);
                let mut lb = vec![]; let tb = self.rt_vtree(b, &mut lb);
                let idx = |gl: &mut Vec<TmId>, l: &[TmId]| -> Vec<usize> { l.iter().map(|x| { if let Some(p) = gl.iter().position(|y| y == x) { p } else { gl.push(*x); gl.len() - 1 } }).collect() };
                let ia = idx(&mut gl, &la); let ib = idx(&mut gl, &lb);
                eprintln!("OT core: {}.{} : {} {:?} => {} {:?} = {}", nm, i, ta.key(), ia, tb.key(), ib, self.abc_dtree(*f, 1).chars().take(90).collect::<String>());
            }
        }
        for (i, l) in gl.iter().enumerate() { let (_, x, y) = self.cell_of(*l)?; eprintln!("OT core: leaf {} = {} : {} -> {}", i, self.abc_dtree(*l, 1).chars().take(60).collect::<String>(), self.ppr(x).chars().take(60).collect::<String>(), self.ppr(y).chars().take(60).collect::<String>()); }
        // I: X1 ; X2 ; X3 ; Y5.0′ ; Y5.1′ ≡ refl, the whiskL leaf taken off
        let mut y5f = vec![]; self.abc_etr_factors(y5, &mut y5f);
        let (y50, y51) = (last(self, y5f[0])?, last(self, y5f[1])?);
        let c1 = self.mf_chain(vec![x1, x2, x3, y50, y51])?;
        let (_, ca, cb) = self.eq_ends(c1)?;
        eprintln!("OT core: I chain ends equal {}", ca == cb);
        {
            let mut ex: Vec<(String, TmId)> = vec![];
            // each AC(Q) forced with its source |G⁻¹| (as end 0's final GEN)
            let mut seen = std::collections::HashSet::new(); let mut st = vec![c1]; let mut k = 0;
            while let Some(t) = st.pop() {
                if !seen.insert(t) { continue; }
                if let Tm::Coh(_, xs_) = self.st.tmd(t).clone() {
                    if self.abc_hname(t).map(|h| h.starts_with("rt_ac")).unwrap_or(false) {
                        let q = *xs_.last().unwrap();
                        let hq = self.abc_hname(q).unwrap_or_default();
                        if hq == "refl" || hq.starts_with("abc_ess") { st.extend(xs_); continue; }
                        if !ex.iter().any(|e| e.1 == q) { let (_, g0, _) = self.eq_ends(q)?; match std::env::var("KOTI_MODE").unwrap_or_default().as_str() { "plus" => ex.push((format!("+Q{}", k), q)), "q" => ex.push((format!("!Q{}", k), q)), "none" => {}, _ => { ex.push((format!("!g{}", k), g0)); ex.push((format!("!Q{}", k), q)); } } k += 1; eprintln!("OT core: I Q{} = {}", k - 1, self.abc_dtree(q, 1).chars().take(100).collect::<String>()); }
                        continue;
                    }
                    st.extend(xs_);
                }
            }
            if std::env::var("KOTI_X1").is_ok() { ex.push(("!X1".into(), x1)); }
            if let Ok(pfx) = crate::elab::kenv("KOTI_E") {
                // e_x : k ; u_x ≡ c_x of the RK/ABSK leaves, named whole
                let mut seen = std::collections::HashSet::new(); let mut st = vec![c1];
                while let Some(t) = st.pop() {
                    if !seen.insert(t) { continue; }
                    if let Tm::Coh(_, xs_) = self.st.tmd(t).clone() {
                        let h = self.abc_hname(t).unwrap_or_default();
                        if h == "abc_rk" || h == "abc_absk" { let e = *xs_.last().unwrap(); if !ex.iter().any(|x| x.1 == e) { ex.push((format!("{}E{}", pfx, ex.len()), e)); } }
                        st.extend(xs_);
                    }
                }
                eprintln!("OT core: I e's named {}", ex.iter().filter(|x| x.0.contains('E')).count());
            }
            if let Ok(nm) = crate::elab::kenv("KOTI_L") { if let Tm::Coh(_, xa) = self.st.tmd(x1).clone() { if nm == "all" { let n = xa.len(); for (i, v) in ["W", "L", "S", "A", "p", "B", "th", "c"].iter().enumerate().rev() { ex.insert(0, (v.to_string(), xa[n - 9 + i])); } } else { ex.insert(0, (nm, xa[1])); } } }
            if let Ok(nm) = std::env::var("KOTI_TU") { if let Some(q) = ex.iter().find(|e| e.0.starts_with("!g")).map(|e| e.1) { let (_, a, _) = self.eq_ends(q)?; let p = ex.iter().position(|e| e.0.starts_with("!g")).unwrap(); ex.insert(p, (nm, a)); } }
            if let Ok(o) = std::env::var("KOTI_ORD") { let key: Vec<&str> = o.split(',').collect(); ex.sort_by_key(|x| key.iter().position(|k| x.0.starts_with(k)).unwrap_or(99)); }
            if let Some(&kmn) = self.slots.get("KMN") { let (_, a, b) = self.eq_ends(kmn)?; let qs: Vec<TmId> = ex.iter().filter(|e| e.0.starts_with("!Q")).map(|e| e.1).collect(); eprintln!("OT core: KMN lhs is Q0 {}, rhs is Q1 {}", qs.first() == Some(&a), qs.get(1) == Some(&b)); } else { eprintln!("OT core: no KMN slot yet"); }
            let rf = self.refl_any(ca)?;
            let exr: Vec<(&str, TmId)> = ex.iter().map(|(n, t)| (n.as_str(), *t)).collect();
            if std::env::var("KOTI_FULL").is_ok() { crate::check::PP_FULL.store(true, std::sync::atomic::Ordering::Relaxed); }
            let rg = self.rt_gen_auto(c1, rf, &exr);
            crate::check::PP_FULL.store(false, std::sync::atomic::Ordering::Relaxed);
            if let Err(e) = &rg { if std::env::var("KOTI_FULL").is_ok() { let _ = std::fs::write("/tmp/otifull.txt", e); } }
            match rg { Ok(g) => { self.infer(g)?; eprintln!("OT core: I GEN ok"); self.slots.insert("OTI", g);
                OT_EXI.with(|c| *c.borrow_mut() = ex.clone());
                // X3 solved: X3 ≡ (X1 ; X2)⁻¹ ; (Y5.0′ ; Y5.1′)⁻¹, by the same GEN; then rewritten in E_t
                let a = self.mf_chain(vec![x1, x2])?; let a = self.mf_esym(a)?;
                let b = self.mf_chain(vec![y50, y51])?; let b = self.mf_esym(b)?;
                let rhs = self.mf_chain(vec![a, b])?;
                match self.rt_gen_auto(x3, rhs, &exr) {
                    Ok(si) => { self.infer(si)?; eprintln!("OT core: X3 solved");
                        if let Some(&cur) = self.slots.get("OTCUR") {
                            match self.rt_rewrite(cur, si) { Ok(rw) => { self.infer(rw)?; eprintln!("OT core: X3 rewritten in E_t"); self.slots.insert("OTRW1", rw);
                                if let Err(e) = self.abc_ot_leg(y5, z7, &ws, p4, &gl) { eprintln!("OT core: leg failed: {}", e.chars().take(1500).collect::<String>()); }
                            } Err(e) => eprintln!("OT core: X3 rewrite failed: {}", e.chars().take(400).collect::<String>()) }
                        }
                    }
                    Err(e) => eprintln!("OT core: X3 solve failed: {}", e.chars().take(400).collect::<String>()),
                }
            } Err(e) => { let i = e.rfind("]:").unwrap_or(0); eprintln!("OT core: I GEN failed: {} … {}", e.chars().take(300).collect::<String>(), &e[i..].chars().take(400).collect::<String>()) } }
        }
        Ok(())
    }

    /// OS_t's leg equation: (leaf12 ◃ y) ; Z7 ; (W9 … W12 ▹ my) ≡ P4, y the 3-cell of Y5.8 = y ▹ c2f;
    /// then Z7.1 solved from it and rewritten in E_t (after X3's rewrite)
    pub(crate) fn abc_ot_leg(&mut self, y5: TmId, z7: TmId, ws: &[TmId], p4: TmId, gl: &[TmId]) -> R<()> {
        let args = |ck: &Checker, t: TmId| -> R<Vec<TmId>> { match ck.st.tmd(t) { Tm::Coh(_, a) => Ok(a.clone()), _ => Err("OT leg: not a coherence".into()) } };
        let mut y5f = vec![]; self.abc_etr_factors(y5, &mut y5f);
        let y58 = *y5f.last().unwrap();
        let ya = args(self, y58)?; let y = ya[ya.len() - 3];
        let mut zf = vec![]; self.abc_etr_factors(z7, &mut zf);
        if zf.len() != 3 { return Err(format!("OT leg: Z7 has {} factors", zf.len())); }
        let (l12, l15) = (gl[12], gl[15]);
        let left = self.evcr_at(l12, y)?;
        let mut ch = vec![left]; ch.extend(zf.iter().copied());
        for w in ws { ch.push(self.evcl_at(*w, l15)?); }
        for (i, f) in ch.iter().enumerate() { if let Err(e) = self.infer(*f) { return Err(format!("OT leg: piece {} ill typed: {}", i, e.chars().take(300).collect::<String>())); } }
        let l = self.mf_chain(ch.clone())?;
        let (_, a1, b1) = self.eq_ends(l)?; let (_, a2, b2) = self.eq_ends(p4)?;
        eprintln!("OT leg: parallel to P4: {} {}", a1 == a2, b1 == b2);
        if std::env::var("KOTL_DBG").is_ok() {
            let mut p4f = vec![]; self.abc_etr_factors(p4, &mut p4f);
            for (nm, t) in [("Z7.1", zf[1]), ("P4.0", p4f[0]), ("P4.1", p4f[1])] {
                let a = args(self, t)?;
                for (i, x) in a.iter().enumerate() { let ty = self.infer(*x)?; let d = self.st.ty_dim(ty); if d >= 1 { eprintln!("OT leg: {} arg {} (dim {}) = {} : {}", nm, i, d, self.abc_dtree(*x, 2).chars().take(140).collect::<String>(), self.pp_ty(ty).chars().take(160).collect::<String>()); } }
            }
        }
        let mut ex: Vec<(String, TmId)> = vec![];
        if let Ok(v) = std::env::var("KOTL_EX") {
            // named subterms by head name: h[:prefix]
            for spec in v.split(',') {
                let (h, pf) = spec.split_once(':').unwrap_or((spec, "!"));
                let mut seen = std::collections::HashSet::new(); let mut st = vec![l, p4];
                while let Some(t) = st.pop() {
                    if !seen.insert(t) { continue; }
                    if let Tm::Coh(_, xs_) = self.st.tmd(t).clone() {
                        if self.abc_hname(t).map(|x| x.starts_with(h)).unwrap_or(false) && !ex.iter().any(|e| e.1 == t) { ex.push((format!("{}{}{}", pf, h.chars().filter(|c| c.is_alphanumeric()).collect::<String>(), ex.len()), t)); continue; }
                        st.extend(xs_);
                    }
                }
            }
            eprintln!("OT leg: named {:?}", ex.iter().map(|e| e.0.clone()).collect::<Vec<_>>());
        }
        if let Ok(o) = crate::elab::kenv("KOTL_SY") {
            // Z7.1 is built from Y ≡ P4 by SOLVE and RTS (as end 0's CHX, BB): Y, S(Y), RTS(Y) named
            let za = args(self, zf[1])?;
            let (sv, rts) = (za[13], za[14]);
            let sa = args(self, sv)?; let yy = *sa.last().unwrap();
            eprintln!("OT leg: Y is P4: {}", yy == p4);
            let mut v = vec![("!Y".to_string(), yy), ("!SY".into(), sv), ("!RTSY".into(), rts)];
            if o == "yonly" { v.truncate(1); } else if o == "srts" { v.remove(0); }
            ex.extend(v);
        }
        if let Ok(pf) = crate::elab::kenv("KOTL_LV") {
            // the 2-cell leaves opaque
            let mut lv = vec![];
            for f in ch.iter().chain([p4].iter()) { let mut ff = vec![]; self.abc_etr_factors(*f, &mut ff); for g in ff { let (_, a, b) = self.eq_ends(g)?; let _ = self.rt_vtree(a, &mut lv); let _ = self.rt_vtree(b, &mut lv); } }
            let mut k = 0;
            for mut x in lv {
                if crate::elab::kenv("KOTL_WIN").is_ok() {
                    let h = self.abc_hname(x).unwrap_or_default();
                    if h == "abs" && crate::elab::kenv("KOTL_WIN").unwrap() == "2" { if let Tm::Coh(_, xa) = self.st.tmd(x).clone() { x = *xa.last().unwrap(); while self.abc_hname(x).map(|h| h == "esym").unwrap_or(false) { let Tm::Coh(_, ea) = self.st.tmd(x).clone() else { break }; x = *ea.last().unwrap(); } } }
                    else if h == "whiskR" || h == "whiskL" { if let Tm::Coh(_, xa) = self.st.tmd(x).clone() { let d = { let t = self.infer(x)?; self.st.ty_dim(t) }; if let Some(c) = xa.iter().copied().find(|c| self.infer(*c).map(|t| self.st.ty_dim(t) == d).unwrap_or(false)) { x = c; } } }
                }
                if let Ok(sk) = crate::elab::kenv("KOTL_LVS") { if sk.split(',').any(|q| q.parse::<usize>().ok().map(|i| gl.get(i) == Some(&x)).unwrap_or(false)) { continue; } }
                if let Ok(sk) = std::env::var("KOTL_LVX") { let h = self.abc_hname(x).unwrap_or_default(); if sk.split(',').any(|q| q == h) { continue; } }
                if !ex.iter().any(|e| e.1 == x) { ex.push((format!("{}L{}", pf, k), x)); k += 1; }
            }
            eprintln!("OT leg: {} leaves named", k);
        }
        if let Ok(pf) = std::env::var("KOTL_PC") {
            // the 3-cell pieces opaque (y, Z7.0, Z7.2, the W's)
            let mut v = vec![("y", y), ("Z0", zf[0]), ("Z2", zf[2])];
            let wn = ["W9", "W10", "W11", "W12"];
            for (i, w) in ws.iter().enumerate() { v.push((wn[i], *w)); }
            for (n, t) in v { if !pf.contains(&format!("-{}", n)) { ex.push((format!("{}{}", &pf[..1], n), t)); } }
        }
        if std::env::var("KOTL_DBG").is_ok() {
            let mut p4f = vec![]; self.abc_etr_factors(p4, &mut p4f);
            let mut named: Vec<(String, TmId)> = ch.iter().enumerate().map(|(i, t)| (format!("ch{}", i), *t)).collect();
            for (i, t) in p4f.iter().enumerate() { named.push((format!("P4.{}", i), *t)); }
            for (nm, r) in named {
                let mut seen = std::collections::HashSet::new(); let mut st = vec![r];
                while let Some(t) = st.pop() {
                    if !seen.insert(t) { continue; }
                    if let Tm::Coh(_, xs_) = self.st.tmd(t).clone() {
                        if self.abc_hname(t).map(|h| h.starts_with("rt_ac")).unwrap_or(false) { let q = *xs_.last().unwrap(); eprintln!("OT leg: {} has AC of {}", nm, self.abc_dtree(q, 1).chars().take(60).collect::<String>()); continue; }
                        st.extend(xs_);
                    }
                }
            }
        }
        if let Ok(md) = crate::elab::kenv("KOTL_QQ") {
            // the two move identities for L5 ≡ L3⁻¹: Z7.2's (Q1) against W9's (Q0)
            let acq = |ck: &mut Checker, r: TmId| -> Option<TmId> {
                let mut seen = std::collections::HashSet::new(); let mut st = vec![r];
                while let Some(t) = st.pop() { if !seen.insert(t) { continue; } if let Tm::Coh(_, xs_) = ck.st.tmd(t).clone() { if ck.abc_hname(t).map(|h| h.starts_with("rt_ac")).unwrap_or(false) { return xs_.last().copied(); } st.extend(xs_); } }
                None
            };
            let (q1, q0) = (acq(self, zf[2]).ok_or("Q1")?, acq(self, ws[0]).ok_or("Q0")?);
            let t0 = self.infer(q0)?; let t1 = self.infer(q1)?;
            eprintln!("OT leg: Q0, Q1 parallel: {}", t0 == t1);
            eprintln!("OT leg: Q0 = {}", self.abc_dtree(q0, 3).chars().take(700).collect::<String>());
            eprintln!("OT leg: Q1 = {}", self.abc_dtree(q1, 3).chars().take(700).collect::<String>());
            eprintln!("OT leg: Q type = {}", self.pp_ty(t0).chars().take(400).collect::<String>());
            for k in ["KNN_FIN", "KGN", "OTHF", "OTHN"] { if let Some(&f) = self.slots.get(k) { let (_, a, b) = self.eq_ends(f)?; eprintln!("OT leg: {} = {}  ≡  {}", k, self.abc_dtree(a, 2).chars().take(300).collect::<String>(), self.abc_dtree(b, 2).chars().take(300).collect::<String>()); } }
            for k in ["KNN_FIN", "KGN", "OTHF", "OTHN"] { if let Some(&f) = self.slots.get(k) { let (_, a, b) = self.eq_ends(f)?; eprintln!("OT leg: {}: lhs Q0 {} Q1 {}; rhs Q0 {} Q1 {}", k, a == q0, a == q1, b == q0, b == q1); } }
            let qa = args(self, q0)?;
            let mind: u32 = md.parse().unwrap_or(2);
            let mut qx: Vec<(String, TmId)> = vec![];
            for (i, a) in qa.iter().enumerate() { let ty = self.infer(*a)?; let d = self.st.ty_dim(ty); eprintln!("OT leg: Q0 arg {} dim {} = {}", i, d, self.abc_dtree(*a, 1).chars().take(80).collect::<String>()); if d >= mind && !matches!(self.st.tmd(*a), Tm::Var(..)) { qx.push((format!("!q{}", i), *a)); } }
            if crate::elab::kenv("KOTL_FS").is_ok() {
                // KF′ ≡ IKA_f ; KFB by the KN′ split's code, f side
                match self.abc_kn_split(qa[14], qa[12], qa[13], q1, q0, "KFN_FIN") { Ok(_) => eprintln!("OT leg: f split ran; slot {}", self.slots.contains_key("KFN_FIN")), Err(e) => eprintln!("OT leg: f split failed: {}", e.chars().take(800).collect::<String>()) }
            }
            let qxr: Vec<(&str, TmId)> = qx.iter().map(|(n, t)| (n.as_str(), *t)).collect();
            match self.rt_gen_auto(q1, q0, &qxr) { Ok(g) => { self.infer(g)?; eprintln!("OT leg: Q1 ≡ Q0 GEN ok"); self.slots.insert("OTQQ", g); } Err(e) => eprintln!("OT leg: Q1 ≡ Q0 failed: {}", e.chars().take(500).collect::<String>()) }
        }
        if let Ok(pf) = crate::elab::kenv("KOTL_AC") {
            let mut seen = std::collections::HashSet::new(); let mut st = vec![l, p4]; let mut k = 0;
            while let Some(t) = st.pop() {
                if !seen.insert(t) { continue; }
                if let Tm::Coh(_, xs_) = self.st.tmd(t).clone() {
                    if self.abc_hname(t).map(|h| h.starts_with("rt_ac")).unwrap_or(false) {
                        let q = *xs_.last().unwrap();
                        let hq = self.abc_hname(q).unwrap_or_default();
                        if hq == "refl" || hq.starts_with("abc_ess") { st.extend(xs_); continue; }
                        if !ex.iter().any(|e| e.1 == q) { eprintln!("OT leg: AC Q{} = {}", k, self.abc_dtree(q, 2).chars().take(150).collect::<String>()); ex.push((format!("{}Q{}", pf, k), q)); k += 1; }
                        continue;
                    }
                    st.extend(xs_);
                }
            }
        }
        if let Ok(o) = crate::elab::kenv("KOTL_OBJ") {
            // the objects and arrows in pasting order, from Z7.1's head (W, L, l₁, lift₀, B, uy, cy, u2y)
            let za = args(self, zf[1])?;
            let nm = ["W", "L", "l1", "k1", "B", "uy", "cy", "u2y"];
            let ix = [0usize, 1, 2, 3, 5, 6, 7, 9];
            let sel: Vec<&str> = o.split(',').collect();
            let mut v = vec![];
            for (n, i) in nm.iter().zip(ix.iter()) { if o == "all" || sel.contains(n) { v.push((n.to_string(), za[*i])); } }
            eprintln!("OT leg: objects {:?}", v.iter().map(|x| format!("{}={}", x.0, self.ppr(x.1).chars().take(30).collect::<String>())).collect::<Vec<_>>());
            ex.splice(0..0, v);
        }
        if let Some(&kfn) = self.slots.get("KFN_FIN") {
            if crate::elab::kenv("KOTL_KFN").is_ok() {
                let (_, a, b) = self.eq_ends(kfn)?;
                eprintln!("OT leg: KF′ ≡ IKA_f;KFB ends named: {} {}", ex.iter().any(|e| e.1 == a), ex.iter().any(|e| e.1 == b));
                ex.retain(|e| e.1 != a);
            }
        }
        if let Ok(v) = crate::elab::kenv("KOTL_ORD") { let key: Vec<&str> = v.split(',').collect(); ex.sort_by_key(|x| key.iter().position(|k| x.0.starts_with(k)).unwrap_or(99)); }
        if std::env::var("KOTL_IV").is_ok() {
            // the interval's cell υ₃ : υ₁ → υ₂ with its ends first (as end 0's final GEN)
            let mut st: Vec<TmId> = vec![l, p4];
            let mut seen = std::collections::HashSet::new();
            let mut hit = None;
            while let Some(t) = st.pop() {
                if !seen.insert(t) { continue; }
                if matches!(self.st.tmd(t), Tm::Sg(..)) && self.ppr(t).starts_with("υ3(") { hit = Some(t); break; }
                match self.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
                if let Ok(ty) = self.infer(t) { let mut ws = vec![]; self.tms_in_ty_c(ty, &mut ws); st.extend(ws); }
            }
            if let Some(u3) = hit { let (_, u1, u2) = self.cell_of(u3)?; ex.splice(0..0, [("i0".to_string(), u1), ("i1".into(), u2), ("i01".into(), u3)]); eprintln!("OT leg: interval atoms placed"); }
        }
        let exr: Vec<(&str, TmId)> = ex.iter().map(|(n, t)| (n.as_str(), *t)).collect();
        // KF′ moved to IKA_f ; KFB in the leg chain first
        let mut pre: Option<TmId> = None;
        let mut l = l;
        if crate::elab::kenv("KOTL_KFN").is_ok() { if let Some(&kfn) = self.slots.get("KFN_FIN") { let w = self.rt_rewrite(l, kfn).map_err(|e| format!("[leg KF′ rewrite] {}", e))?; self.infer(w)?; l = self.eq_rhs_of(w)?; pre = Some(w); eprintln!("OT leg: KF′ rewritten in the leg chain"); } }
        if std::env::var("KOTL_WHO").is_ok() {
            let l17 = gl[17];
            let mut lf = vec![]; self.abc_etr_factors(l, &mut lf);
            for (i, f) in lf.iter().enumerate() { let mut m = std::collections::HashMap::new(); let c = self.rt_contains_pub(*f, l17, &mut m); let ty = self.infer(*f)?; let mut ws = vec![]; self.tms_in_ty_c(ty, &mut ws); let mut c2 = false; for w in ws { let mut m2 = std::collections::HashMap::new(); if self.rt_contains_pub(w, l17, &mut m2) { c2 = true; } } eprintln!("OT leg: piece {} ({}) has leaf 17: term {} type {}", i, self.abc_dtree(*f, 1).chars().take(60).collect::<String>(), c, c2); }
            for (n, t) in ex.iter() { let ty = self.infer(*t)?; let mut ws = vec![]; self.tms_in_ty_c(ty, &mut ws); let mut c2 = false; for w in ws { let mut m2 = std::collections::HashMap::new(); if self.rt_contains_pub(w, l17, &mut m2) { c2 = true; } } let mut m = std::collections::HashMap::new(); let c = self.rt_contains_pub(*t, l17, &mut m); if c || c2 { eprintln!("OT leg: atom {} has leaf 17: term {} type {}", n, c, c2); } }
        }
        let g = self.rt_gen_auto(l, p4, &exr).map_err(|e| format!("[leg GEN] {}", e))?;
        let g = if let Some(w) = pre { self.mf_etr(w, g)? } else { g };
        self.infer(g)?;
        eprintln!("OT leg: GEN ok");
        self.slots.insert("OTII", g);
        // Z7.1 ≡ Z7.0⁻¹ ; left⁻¹ ; P4 ; (W's ▹ my)⁻¹ ; Z7.2⁻¹
        let mut lf = vec![]; self.abc_etr_factors(l, &mut lf);
        if lf.len() != ch.len() { return Err(format!("OT leg: {} factors after the KF′ move, {} before", lf.len(), ch.len())); }
        let z0i = self.mf_esym(lf[1])?; let li = self.mf_esym(lf[0])?;
        let wch = self.mf_chain(lf[4..].to_vec())?; let wi = self.mf_esym(wch)?;
        let z2i = self.mf_esym(lf[3])?;
        let rhs = self.mf_chain(vec![z0i, li, p4, wi, z2i])?;
        let si = self.rt_gen_auto(lf[2], rhs, &exr).map_err(|e| format!("[leg solve] {}", e))?;
        self.infer(si)?;
        eprintln!("OT leg: Z7.1 solved");
        let rw1 = *self.slots.get("OTRW1").ok_or("OTRW1")?;
        let mut rw = rw1;
        if pre.is_some() { let kfn = self.slots["KFN_FIN"]; let (_, _, e1) = self.eq_ends(rw)?; let x = self.rt_rewrite(e1, kfn)?; self.infer(x)?; rw = self.mf_etr(rw, x)?; eprintln!("OT leg: KF′ moved in E_t"); }
        let (_, _, e1) = self.eq_ends(rw)?;
        let rw2 = self.rt_rewrite(e1, si)?;
        self.infer(rw2)?;
        let rw = self.mf_etr(rw, rw2)?;
        eprintln!("OT leg: Z7.1 rewritten in E_t");
        self.slots.insert("OTRW", rw);
        if crate::elab::kenv("KOTF2").is_ok() {
            match self.abc_ot_final(rw, &ex) { Ok(os) => {
                if let (Some(&vt), Some(&vst), Some(&och)) = (self.slots.get("VT"), self.slots.get("VST"), self.slots.get("OTCH")) {
                    let mut vf = vec![]; let _ = self.abc_etree_stop(vt, &[], &mut vf);
                    let mut sf = vec![]; let _ = self.abc_etree_stop(vst, &[], &mut sf);
                    eprintln!("OT: VT has {} factors, VS_t {}", vf.len(), sf.len());
                    for (i, f) in vf.iter().enumerate() { let mut hit = String::new(); for (k, g) in sf.iter().enumerate() { if f == g { hit = format!("= VS_t[{}]", k); } else if self.mf_esym(*g)? == *f { hit = format!("= VS_t[{}]⁻¹", k); } else if self.mf_esym(*f)? == *g { hit = format!("⁻¹ = VS_t[{}]", k); } } eprintln!("OT: VT[{}] {} {}", i, hit, self.abc_dtree(*f, 1).chars().take(80).collect::<String>()); }
                    let _ = och;
                    let r_ = (|| -> R<TmId> {
                        // OT : VT ≡ refl. VT = VS_t's factors inverted, then Ξ_P; its fourth factor evcl(K′, b) is
                        // (evcl(K′⁻¹, b))⁻¹ = VS_t[1]⁻¹; Ξ_P back to VS_t by OS_t; then cancellation
                        let mut chs = vec![];
                        let mut cur = vt;
                        let ka = match self.st.tmd(vf[3]) { Tm::Coh(_, a) => a.clone(), _ => return Err("VT[3]".into()) };
                        let (k_, b_) = (ka[ka.len() - 3], ka[ka.len() - 1]);
                        let inv = self.abc_evcl_inv(k_, b_)?;
                        let (_, _, ir) = self.eq_ends(inv)?;
                        let s1i = self.mf_esym(sf[1])?;
                        eprintln!("OT: VT[3] is VS_t[1]⁻¹ after the inverse move: {}", ir == s1i);
                        let st = self.rt_rewrite(cur, inv)?; cur = self.eq_rhs_of(st)?; chs.push(st);
                        let ost = self.mf_etr(och, os)?;
                        let osi = self.mf_esym(ost)?;
                        let st = self.rt_rewrite(cur, osi)?; cur = self.eq_rhs_of(st)?; chs.push(st);
                        let c = self.abc_cancel_refl(cur, &sf)?;
                        chs.push(c);
                        let ot = self.mf_chain(chs)?;
                        self.infer(ot)?;
                        self.slots.insert("OSTFULL", ost);
                        Ok(ot)
                    })();
                    match r_ { Ok(ot) => { let (_, a, b) = self.eq_ends(ot)?; eprintln!("OT: built, VT ≡ refl: {} {}", a == vt, self.abc_hname(b).unwrap_or_default()); self.slots.insert("OTFIN", ot); } Err(e) => eprintln!("OT: failed: {}", e.chars().take(800).collect::<String>()) }
                    if vf.len() == 10 && sf.len() == 5 && std::env::var("KOT_VTDBG").is_ok() {
                        let s1i = self.mf_esym(sf[1])?;
                        let t1 = self.infer(s1i)?; let t2 = self.infer(vf[3])?;
                        eprintln!("OT: VT[3] parallel to VS_t[1]⁻¹: {}", t1 == t2);
                        let ka = match self.st.tmd(sf[1]) { Tm::Coh(_, a) => a.clone(), _ => vec![] };
                        let kb = match self.st.tmd(vf[3]) { Tm::Coh(_, a) => a.clone(), _ => vec![] };
                        eprintln!("OT: heads {} {}; args {} {}", self.abc_hname(sf[1]).unwrap_or_default(), self.abc_hname(vf[3]).unwrap_or_default(), ka.len(), kb.len());
                        if ka.len() == 9 && kb.len() == 9 {
                            for (nm, k) in [("K", ka[6]), ("K'", kb[6])] { let mut fl = vec![]; let t = self.abc_etree_stop(k, &[], &mut fl); eprintln!("OT: {} tree {}", nm, t.key()); for (i, f) in fl.iter().enumerate() { eprintln!("OT:   {}[{}] = {} {}", nm, i, f, self.abc_dtree(*f, 1).chars().take(120).collect::<String>()); } }
                        }
                        for (i, (x, y)) in ka.iter().zip(kb.iter()).enumerate() { if x != y { let xi = self.mf_esym(*x).ok(); eprintln!("OT: arg {} differs; VT's is esym of VS's: {}; {} | {}", i, xi == Some(*y), self.abc_dtree(*x, 1).chars().take(100).collect::<String>(), self.abc_dtree(*y, 1).chars().take(100).collect::<String>()); } }
                        eprintln!("OT: VT[3] = {}", self.abc_dtree(vf[3], 3).chars().take(500).collect::<String>());
                    }
                } let (_, a, b) = self.eq_ends(os)?; eprintln!("OT final: OS_t′ ok: {}", b == self.slots["XIP"]); let _ = a; self.slots.insert("OSTX", os); } Err(e) => eprintln!("OT final failed: {}", e.chars().take(1500).collect::<String>()) }
        }
        if std::env::var("KOTF").is_ok() {
            // E_t (rewritten) ≡ Ξ_P: one GEN over both equations' atoms
            let xip = *self.slots.get("XIP").ok_or("XIP")?;
            let (_, _, e2) = self.eq_ends(rw)?;
            let mut fx: Vec<(String, TmId)> = vec![];
            let mode = std::env::var("KOTF").unwrap();
            let exi = OT_EXI.with(|c| c.borrow().clone());
            if mode.contains('l') { for e in ex.iter() { if !fx.iter().any(|x| x.1 == e.1 || x.0 == e.0) { fx.push(e.clone()); } } }
            if mode.contains('i') { for e in exi.iter() { if !fx.iter().any(|x| x.1 == e.1) { let n = if fx.iter().any(|x| x.0 == e.0) { format!("{}_i", e.0) } else { e.0.clone() }; fx.push((n, e.1)); } } }
            if let Ok(v) = std::env::var("KOTF_ORD") { let key: Vec<&str> = v.split(',').collect(); fx.sort_by_key(|x| key.iter().position(|k| x.0 == *k).unwrap_or(99)); }
            eprintln!("OT final: atoms {:?}", fx.iter().map(|x| x.0.clone()).collect::<Vec<_>>());
            let fxr: Vec<(&str, TmId)> = fx.iter().map(|(n, t)| (n.as_str(), *t)).collect();
            match self.rt_gen_auto(e2, xip, &fxr) { Ok(g) => { self.infer(g)?; eprintln!("OT final: E_t ≡ Ξ_P GEN ok"); let os = self.mf_etr(rw, g)?; self.infer(os)?; self.slots.insert("OSTX", os); } Err(e) => eprintln!("OT final: GEN failed: {}", e.chars().take(600).collect::<String>()) }
        }
        Ok(())
    }

    /// OS : VS ≡ Ξ_Q from the probes' pieces (slots): XS down to XC(A), XC(B)
    /// (OS0 … OS4), Kθ (KTH), Kα at KM″ (KAL) and KM″ ≡ KM (KMN)
    pub(crate) fn abc_os_glue(&mut self) -> R<TmId> {
        let sl = |ck: &Checker, k: &str| -> R<TmId> { ck.slots.get(k).copied().ok_or_else(|| format!("OS: slot {} missing", k)) };
        let (vs, xiq) = (sl(self, "VS")?, sl(self, "XIQ")?);
        let (kth, kal, kmn) = (sl(self, "KTH")?, sl(self, "KAL")?, sl(self, "KMN")?);
        // Kα at KM: R_α(KM″) ≡ R_α(KM) by congruence of AC along KM″ ≡ KM
        let (_, _, ra) = self.eq_ends(kal)?;
        let (s1, rest) = self.etr_parts(ra)?;
        let (_, kmx, _) = self.eq_ends(kmn)?;
        let ac0 = self.rt_ac(kmx)?;
        let ac1 = self.rt_cong_at(ac0, kmx, kmn)?;
        let s1c = self.rt_cong_at(s1, ac0, ac1)?;
        let ka2 = { let x = self.rt_cwr(s1c, rest)?; self.mf_etr(kal, x)? };
        let _ = self.infer(ka2)?;
        eprintln!("OS: Kα at KM ok");
        let mut steps = vec![];
        let mut cur = vs;
        for k in ["OS0", "OS1", "OS2", "OS3", "OS4", "KTH", "KA2"] {
            let e = if k == "KA2" { ka2 } else { sl(self, k)? };
            let st = self.rt_rewrite(cur, e).map_err(|x| format!("[{}] {}", k, x))?;
            cur = self.eq_rhs_of(st)?;
            steps.push(st);
            let _ = self.infer(st)?;
            eprintln!("OS: rewrite {} ok", k);
        }
        let ch = self.mf_chain(steps)?;
        let (_, el, er) = self.eq_ends(cur)?;
        let (_, ql, qr) = self.eq_ends(xiq)?;
        eprintln!("OS: E parallel to Ξ_Q: {} {}", el == ql, er == qr);
        {
            // the β part after βB: evcl(s5, m▹θ) ; f8 … f12 ≡ x7
            let mut fs = vec![]; self.abc_etr_factors(cur, &mut fs);
            let mut xs = vec![]; self.abc_etr_factors(xiq, &mut xs);
            let Tm::Coh(_, f7a) = self.st.tmd(fs[6]).clone() else { return Err("f7".into()) };
            let (ra_, q) = (f7a[f7a.len() - 3], f7a[f7a.len() - 1]);
            let (_, rest) = self.etr_parts(ra_)?;
            let (bbk, s5) = self.etr_parts(rest)?;
            let (_, bbx) = self.etr_parts(bbk)?;
            let (_, bbx) = self.etr_parts(bbx)?;
            let xb = { let Tm::Coh(_, xa) = self.st.tmd(xs[5]).clone() else { return Err("x6".into()) }; xa[xa.len() - 3] };
            eprintln!("OS: β: x6 is evcl(bb, q): {}; q's: {}", xb == bbx, { let Tm::Coh(_, xa) = self.st.tmd(xs[5]).clone() else { return Err("x6".into()) }; xa[xa.len() - 1] == q });
            let mut ch = vec![self.evcl_at(s5, q)?];
            ch.extend(fs[7..].iter().copied());
            let l = self.mf_chain(ch)?;
            let r = xs[6];
            let (_, l1, l2) = self.eq_ends(l)?; let (_, r1, r2) = self.eq_ends(r)?;
            eprintln!("OS: β rest parallel to x7: {} {}", l1 == r1, l2 == r2);
            let (_, cx, cx2) = self.cell_of(q)?;
            let mut bx: Vec<(String, TmId)> = vec![("!CX".into(), cx), ("!CX2".into(), cx2), ("!MXT".into(), q)];
            if let Some(t) = self.slots.get("BY1").copied() {
                {
                    let (_, lu, cy_) = self.eq_ends(t)?;
                    let Tm::Coh(_, ca) = self.st.tmd(lu).clone() else { return Err("by1".into()) };
                    let n = ca.len();
                    let (w0, tt, l1, bo, uy) = (ca[n - 5], ca[n - 4], ca[n - 3], ca[n - 2], ca[n - 1]);
                    let _ = (tt, l1, uy);
                    bx.splice(0..0, [("W".to_string(), w0), ("Bo".into(), bo), ("!LU".into(), lu), ("cy".into(), cy_)]);
                }
                bx.push(("!by1".into(), t));
            }
            { let Tm::Coh(_, sa) = self.st.tmd(s5).clone() else { return Err("s5".into()) }; bx.push(("%cg".into(), *sa.last().unwrap())); }
            // KF′ and its source
            let mut st = vec![l]; let mut seen = std::collections::HashSet::new();
            while let Some(t) = st.pop() {
                if !seen.insert(t) { continue; }
                if let Tm::Coh(_, a) = self.st.tmd(t).clone() {
                    if self.abc_hname(t).map(|h| h.starts_with("rt_ac")).unwrap_or(false) {
                        let qq = *a.last().unwrap();
                        let hq = self.abc_hname(qq).unwrap_or_default();
                        if hq != "refl" && !hq.starts_with("abc_ess") && !bx.iter().any(|e| e.1 == qq) { let (_, g0, _) = self.eq_ends(qq)?; bx.push(("!gF".into(), g0)); bx.push(("!QF".into(), qq)); }
                    }
                    st.extend(a);
                }
            }
            {
                let key = ["W", "Bo", "!LU", "cy", "!CX", "%cg", "!CX2", "!MXT", "!by1", "!gF", "!QF"];
                bx.sort_by_key(|x| key.iter().position(|k| *k == x.0).unwrap_or(99));
            }
            if let Ok(d) = Err::<String, std::env::VarError>(std::env::VarError::NotPresent) { bx.retain(|x| !d.split(',').any(|q| q == x.0)); }
            let bxr: Vec<(&str, TmId)> = bx.iter().map(|(n, t)| (n.as_str(), *t)).collect();
            match self.rt_gen_auto(l, r, &bxr) { Ok(g) => { let _ = self.infer(g)?; eprintln!("OS: β rest GEN ok"); self.slots.insert("BETA", g); } Err(e) => eprintln!("OS: β rest GEN failed: {}", e.chars().take(2500).collect::<String>()) }
        }
        let (gl_, gr_) = { self.abc_os_core(cur, xiq)? };
        let mut ex: Vec<(String, TmId)> = vec![];
        {
            for (nm, k) in [("chx", "CHX"), ("bb", "BB")] {
                let y = sl(self, k)?;
                let s = self.abc_solve(y)?;
                let r = self.rt_rts(y)?;
                ex.push((format!("!{}", nm), y)); ex.push((format!("!S{}", nm), s)); ex.push((format!("!RTS{}", nm), r));
            }
        }
        {
            for (nm, k) in [("!bx1", "BX1"), ("!bx2", "BX2"), ("!by1", "BY1")] { if let Some(t) = self.slots.get(k).copied() { ex.push((nm.into(), t)); } }
        }
        if let Ok(pfx) = Err::<String, std::env::VarError>(std::env::VarError::NotPresent) {
            // the AC's move identities, forced (with their ends when pfx is '+')
            let mut seen = std::collections::HashSet::new();
            let mut st = vec![gl_, gr_];
            let mut k = 0;
            while let Some(t) = st.pop() {
                if !seen.insert(t) { continue; }
                if let Tm::Coh(_, xs) = self.st.tmd(t).clone() {
                    if self.abc_hname(t).map(|h| h.starts_with("rt_ac")).unwrap_or(false) {
                        let q = *xs.last().unwrap();
                        if !ex.iter().any(|e| e.1 == q) {
                            let tq = self.infer(q)?;
                            let same: Vec<String> = ex.iter().filter(|e| e.0.contains('Q')).filter_map(|e| { let t2 = self.infer(e.1).ok()?; if t2 == tq { Some(e.0.clone()) } else { None } }).collect();
                            ex.push((format!("{}Q{}", pfx, k), q)); k += 1;
                            eprintln!("OS: AC arg Q{} = {} (same type as {:?})", k - 1, self.abc_tree(q, 0).chars().take(200).collect::<String>(), same);
                            if same.len() > 0 {
                                let o = ex.iter().find(|e| e.0 == same[0]).unwrap().1;
                                if let (Ok((a1, b1)), Ok((a2, b2))) = (self.etr_parts(q), self.etr_parts(o)) { eprintln!("    parts equal: {} {}", a1 == a2, b1 == b2); }
                            }
                        }
                        continue;
                    }
                    st.extend(xs);
                }
            }
        }
        {
            // each AC(Q) (Q a move identity) forced with its source |G⁻¹|, which it contracts
            let mut seen = std::collections::HashSet::new();
            let mut st = vec![gl_, gr_];
            let mut k = 0;
            while let Some(t) = st.pop() {
                if !seen.insert(t) { continue; }
                if let Tm::Coh(_, xs) = self.st.tmd(t).clone() {
                    if self.abc_hname(t).map(|h| h.starts_with("rt_ac")).unwrap_or(false) {
                        let q = *xs.last().unwrap();
                        let hq = self.abc_hname(q).unwrap_or_default();
                        if hq == "refl" || hq.starts_with("abc_ess") { st.extend(xs); continue; }
                        {
                            if !ex.iter().any(|e| e.1 == q) {
                                let (_, g0, _) = self.eq_ends(q)?;
                                ex.push((format!("!g{}", k), g0)); ex.push((format!("!Q{}", k), q)); k += 1;
                                eprintln!("OS: Q{} = {}", k - 1, self.abc_tree(q, 0).chars().take(100).collect::<String>());
                            }
                        }
                        continue;
                    }
                    st.extend(xs);
                }
            }
        }
        {
            let mut found: Vec<TmId> = vec![];
            let mut st: Vec<TmId> = vec![gl_, gr_];
            for e in &ex { st.push(e.1); if let Ok(t) = self.infer(e.1) { let mut ws = vec![]; self.tms_in_ty_c(t, &mut ws); st.extend(ws); } }
            let mut seen = std::collections::HashSet::new();
            let skip: Vec<String> = Err::<String, std::env::VarError>(std::env::VarError::NotPresent).unwrap_or_else(|_| "lst(,(B/".into()).split(',').map(|x| x.to_string()).collect();
            while let Some(t) = st.pop() {
                if !seen.insert(t) { continue; }
                if let Ok(ty) = self.infer(t) {
                    if matches!(self.st.tyd(ty), Ty::Star) && !matches!(self.st.tmd(t), Tm::Var(_)) && !found.contains(&t) {
                        let p_ = self.ppr(t);
                        if !skip.iter().any(|x| !x.is_empty() && p_.starts_with(x.as_str())) { found.push(t); }
                    }
                }
                match self.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
            }
            for (i, o) in found.iter().enumerate() { eprintln!("OS: object O{} = {}", i, self.ppr(*o)); ex.insert(0, (format!("O{}", i), *o)); }
        }
        if let Ok(d) = Ok::<String, std::env::VarError>(String::from("!bb,!Sbb,!RTSbb,!by1")) { ex.retain(|x| !d.split(',').any(|q| q == x.0)); }
        {
            // the interval's cell υ₃ : υ₁ → υ₂ with its ends first, source before target
            let mut st: Vec<TmId> = vec![gl_, gr_];
            for e in &ex { if let Ok(t) = self.infer(e.1) { let mut ws = vec![]; self.tms_in_ty_c(t, &mut ws); st.extend(ws); } }
            let mut seen = std::collections::HashSet::new();
            let mut hit = None;
            while let Some(t) = st.pop() {
                if !seen.insert(t) { continue; }
                if matches!(self.st.tmd(t), Tm::Sg(..)) && self.ppr(t).starts_with("υ3(") { hit = Some(t); break; }
                match self.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
                if let Ok(ty) = self.infer(t) { let mut ws = vec![]; self.tms_in_ty_c(ty, &mut ws); st.extend(ws); }
            }
            if let Some(u3) = hit {
                let (_, u1, u2) = self.cell_of(u3)?;
                let k = ex.iter().take_while(|x| x.0.starts_with('O')).count();
                ex.splice(k..k, [("i0".to_string(), u1), ("i1".into(), u2), ("i01".into(), u3)]);
                eprintln!("OS: interval atoms placed");
            }
        }
        let exr: Vec<(&str, TmId)> = ex.iter().map(|(n, t)| (n.as_str(), *t)).collect();
        let fin = self.rt_gen_auto(gl_, gr_, &exr).map_err(|e| format!("[final GEN] {}", e))?;
        let _ = self.infer(fin)?;
        eprintln!("OS: final GEN ok");
        if let (Some(&rce), Some(&rcx), Some(&beta)) = (self.slots.get("RCE"), self.slots.get("RCX"), self.slots.get("BETA")) {
            let os = self.abc_os_final(cur, xiq, fin, rce, rcx, beta)?;
            eprintln!("OS: E ≡ Ξ_Q assembled");
            return self.mf_etr(ch, os);
        }
        self.mf_etr(ch, fin)
    }

    /// an ≡ chain's etr tree, leaves collected
    fn abc_etree(&mut self, t: TmId, out: &mut Vec<TmId>) -> crate::acrt::VT {
        use crate::acrt::VT;
        if self.ppr(t).starts_with("etr") { if let Ok((a, b)) = self.etr_parts(t) { let x = self.abc_etree(a, out); let y = self.abc_etree(b, out); return VT::c2(x, y); } }
        out.push(t);
        VT::L(out.len() - 1)
    }
    fn abc_etree_build(&mut self, t: &crate::acrt::VT, ls: &[TmId]) -> R<TmId> {
        use crate::acrt::VT;
        match t { VT::L(i) => Ok(ls[*i]), VT::C2(a, b) => { let x = self.abc_etree_build(a, ls)?; let y = self.abc_etree_build(b, ls)?; self.mf_etr(x, y) } VT::C3(..) => Err("etree: ternary".into()) }
    }

    /// E ≡ Ξ_Q from the θ part (strip lemmas, recombination, the core GEN),
    /// the β part and two generic split lemmas
    pub(crate) fn abc_os_final(&mut self, e: TmId, xiq: TmId, fin: TmId, rce: TmId, rcx: TmId, beta: TmId) -> R<TmId> {
        // θ: E_θ ≡ Ξ_θ
        let (_, _, re) = self.eq_ends(rce)?;
        let st = self.rt_rewrite(re, fin)?;
        let (_, _, re2) = self.eq_ends(st)?;
        let (_, _, rx) = self.eq_ends(rcx)?;
        if re2 != rx { return Err("OS final: θ sides differ after the core".into()); }
        let rcxi = self.mf_esym(rcx)?;
        let th = self.mf_chain(vec![rce, st, rcxi])?;
        // the pieces
        let mut fl = vec![]; let et = self.abc_etree(e, &mut fl);
        let mut xl = vec![]; let xt = self.abc_etree(xiq, &mut xl);
        if fl.len() != 12 || xl.len() != 7 { return Err(format!("OS final: {} E factors, {} Ξ_Q factors", fl.len(), xl.len())); }
        let Tm::Coh(_, f7a) = self.st.tmd(fl[6]).clone() else { return Err("f7".into()) };
        let (ra, q) = (f7a[f7a.len() - 3], f7a[f7a.len() - 1]);
        let (s1, rest) = self.etr_parts(ra)?;
        let (bbk, s5) = self.etr_parts(rest)?;
        let (wab, ybb) = self.etr_parts(bbk)?;
        let (y, bb) = self.etr_parts(ybb)?;
        let et2 = et.clone(); let xt2 = xt.clone();
        // split 1: E ≡ (E_θ ; evcl(bb, q)) ; (evcl(s5, q) ; f8 … f12)
        let h1 = self.mf_head(&format!("abc_os_split1_{}", et.key()), &mut |ck, gn| {
            let st = ck.st.star;
            let p = gn.v(ck, "P", st); let qq = gn.v(ck, "Q", st);
            let mt = ck.st.arr(st, p, qq);
            let n0 = gn.v(ck, "n0", mt); let m = gn.v(ck, "m", mt);
            let at = ck.st.arr(mt, n0, m);
            let mut a = vec![gn.v(ck, "A0", at)];
            let mut ks = vec![];
            for (i, nm) in ["s1", "wab", "y", "bb", "s5"].iter().enumerate() {
                let x = gn.v(ck, &format!("A{}", i + 1), at);
                let ty = ck.eqv_of(a[i], x)?; ks.push(gn.v(ck, nm, ty)); a.push(x);
            }
            let n3 = gn.v(ck, "n3", mt);
            let t = ck.st.arr(mt, m, n3); let q = gn.v(ck, "q", t);
            let dt = ck.st.arr(mt, n0, n3);
            let mut d = vec![gn.v(ck, "D0", dt)];
            let mut f = vec![];
            for i in 1..=6 {
                let x = if i == 6 { ck.vc(a[0], q)? } else { gn.v(ck, &format!("D{}", i), dt) };
                let ty = ck.eqv_of(d[i - 1], x)?; f.push(gn.v(ck, &format!("f{}", i), ty)); d.push(x);
            }
            let mut ee = vec![ck.vc(a[5], q)?];
            let mut g = vec![];
            for i in 8..=12 {
                let x = gn.v(ck, &format!("E{}", i), dt);
                let ty = ck.eqv_of(*ee.last().unwrap(), x)?; g.push(gn.v(ck, &format!("f{}", i), ty)); ee.push(x);
            }
            // f7 as built
            let yb = ck.mf_etr(ks[2], ks[3])?; let wy = ck.mf_etr(ks[1], yb)?; let r5 = ck.mf_etr(wy, ks[4])?; let r = ck.mf_etr(ks[0], r5)?;
            let f7 = ck.evcl_at(r, q)?;
            let mut leaves = f.clone(); leaves.push(f7); leaves.extend(g.iter().copied());
            let l = ck.abc_etree_build(&et2, &leaves)?;
            let wy2 = ck.mf_etr(ks[1], ks[2])?; let r1 = ck.mf_etr(ks[0], wy2)?;
            let mut th = f.clone(); th.push(ck.evcl_at(r1, q)?);
            let eth = ck.mf_chain(th)?;
            let x6 = ck.evcl_at(ks[3], q)?;
            let mut bl = vec![ck.evcl_at(ks[4], q)?]; bl.extend(g.iter().copied());
            let bl = ck.mf_chain(bl)?;
            let r = { let a = ck.mf_etr(eth, x6)?; ck.mf_etr(a, bl)? };
            ck.eqv_of(l, r)
        })?;
        let (_, d0, _) = self.eq_ends(fl[0])?;
        let (_, a0, _) = self.eq_ends(s1)?;
        let (mt, n0, m) = self.cell_of(a0)?;
        let (_, p, pq) = self.arr_parts(mt, "split")?;
        let (_, _, n3) = self.cell_of(q)?;
        let mut args = vec![p, pq, n0, m, a0];
        for k in [s1, wab, y, bb, s5] { let (_, _, b) = self.eq_ends(k)?; args.push(b); args.push(k); }
        args.push(n3); args.push(q);
        args.push(d0);
        for i in 0..6 { let (_, _, b) = self.eq_ends(fl[i])?; if i < 5 { args.push(b); } args.push(fl[i]); }
        for i in 7..12 { let (_, _, b) = self.eq_ends(fl[i])?; args.push(b); args.push(fl[i]); }
        let l1 = self.coh_at(h1, args).map_err(|e| format!("OS split1: {}", e.chars().take(600).collect::<String>()))?;
        let (_, l1l, l1r) = self.eq_ends(l1)?;
        if l1l != e { return Err("OS split1: lhs is not E".into()); }
        eprintln!("OS: split1 ok");
        // split 2: Ξ_Q ≡ (Ξ_θ ; evcl(bb, q)) ; x7
        let h2 = self.mf_head(&format!("abc_os_split2_{}", xt.key()), &mut |ck, gn| {
            let st = ck.st.star;
            let p = gn.v(ck, "P", st); let qq = gn.v(ck, "Q", st);
            let mt = ck.st.arr(st, p, qq);
            let n0 = gn.v(ck, "n0", mt); let m = gn.v(ck, "m", mt);
            let at = ck.st.arr(mt, n0, m);
            let a3 = gn.v(ck, "A3", at); let a4 = gn.v(ck, "A4", at);
            let ty = ck.eqv_of(a3, a4)?; let bb = gn.v(ck, "bb", ty);
            let n3 = gn.v(ck, "n3", mt);
            let t = ck.st.arr(mt, m, n3); let q = gn.v(ck, "q", t);
            let dt = ck.st.arr(mt, n0, n3);
            let mut d = vec![gn.v(ck, "X0", dt)];
            let mut x = vec![];
            for i in 1..=5 {
                let v = if i == 5 { ck.vc(a3, q)? } else { gn.v(ck, &format!("X{}", i), dt) };
                let ty = ck.eqv_of(d[i - 1], v)?; x.push(gn.v(ck, &format!("x{}", i), ty)); d.push(v);
            }
            let e12 = gn.v(ck, "E12", dt);
            let a4q = ck.vc(a4, q)?;
            let ty = ck.eqv_of(a4q, e12)?; let x7 = gn.v(ck, "x7", ty);
            let x6 = ck.evcl_at(bb, q)?;
            let mut leaves = x.clone(); leaves.push(x6); leaves.push(x7);
            let l = ck.abc_etree_build(&xt2, &leaves)?;
            let xth = ck.mf_chain(x.clone())?;
            let r = { let a = ck.mf_etr(xth, x6)?; ck.mf_etr(a, x7)? };
            ck.eqv_of(l, r)
        })?;
        let (_, a3, a4) = self.eq_ends(bb)?;
        let mut args = vec![p, pq, n0, m, a3, a4, bb, n3, q, d0];
        for i in 0..5 { let (_, _, b) = self.eq_ends(xl[i])?; if i < 4 { args.push(b); } args.push(xl[i]); }
        let (_, _, e12) = self.eq_ends(xl[6])?; args.push(e12); args.push(xl[6]);
        let l2 = self.coh_at(h2, args).map_err(|e| format!("OS split2: {}", e.chars().take(600).collect::<String>()))?;
        let (_, l2l, l2r) = self.eq_ends(l2)?;
        if l2l != xiq { return Err("OS split2: lhs is not Ξ_Q".into()); }
        eprintln!("OS: split2 ok");
        // E ≡ (E_θ ; x6) ; βl ≡ (Ξ_θ ; x6) ; βl ≡ (Ξ_θ ; x6) ; x7 ≡ Ξ_Q
        let s_th = self.rt_rewrite(l1r, th)?;
        let (_, _, m1) = self.eq_ends(s_th)?;
        let s_b = self.rt_rewrite(m1, beta)?;
        let (_, _, m2) = self.eq_ends(s_b)?;
        if m2 != l2r { return Err("OS final: the two splits do not meet".into()); }
        let l2i = self.mf_esym(l2)?;
        self.mf_chain(vec![l1, s_th, s_b, l2i])
    }

    /// leaves of a right-nested KCOMP: (mvmv⁻¹ ; cong(ks)) ; rest
    pub(crate) fn abc_kcomp_leaves(&mut self, mut t: TmId) -> R<Vec<TmId>> {
        let ck = self;
        let mut out = vec![];
        loop {
            let isk = match ck.etr_parts(t) {
                Ok((ab, _)) => match ck.etr_parts(ab) {
                    Ok((_, cg)) => ck.abc_hname(cg).map(|n| n.starts_with("acs_mvcong")).unwrap_or(false),
                    Err(_) => false,
                },
                Err(_) => false,
            };
            match ck.etr_parts(t) {
                Ok((ab, rest)) if isk => {
                    let (_, cg) = ck.etr_parts(ab)?;
                    let Tm::Coh(_, cga) = ck.st.tmd(cg).clone() else { return Err("cong".into()) };
                    out.push(cga[cga.len() - 5]);
                    t = rest;
                }
                _ => { out.push(t); return Ok(out); }
            }
        }
    }

    pub(crate) fn abc_kalpha(&mut self, b: BrepId, sg1: &[TmId], g: usize, k0: TmId, e0: &[Option<TmId>], bfs0: &[Option<TmId>], an: TmId, k1: TmId, pa: TmId, qa: TmId, hp: TmId, lc: TmId, kcr: TmId, cym: TmId, cxm: TmId, kfp: TmId, kmx: TmId, lkxs: TmId) -> R<TmId> {
        let dbg = false;
        let (xi, yi, th) = self.ac_arrow_ends(b, g)?;
        let ups = self.sig_upsilon(b)?;
        let n = ups.len();
        let lifts: Vec<TmId> = (0..n).map(|q| self.st.tm(Tm::Sg(SgK::Lift(q as u32), b, sg1.to_vec()))).collect();
        let l1 = lifts[0];
        let (_, _, hm) = self.ac_uniq_parts(b, sg1, k0, e0, bfs0)?;
        let c0 = self.ac_c0(b, sg1)?;
        let rl = self.refl_any(l1)?;
        let mut ua = sg1.to_vec(); ua.extend(hm.iter().copied()); ua.push(rl);
        let uu = self.st.tm(Tm::Sg(SgK::Unit(c0), b, ua));
        let lky = self.ac_lk(b, sg1, k0, e0, bfs0, yi)?;
        let lkx = self.ac_lk(b, sg1, k0, e0, bfs0, xi)?;
        let (jy, l2y) = self.etr_parts(lky)?;
        let (jx, l2x) = self.etr_parts(lkx)?;
        let (_, jyl, eyp) = self.eq_ends(jy)?;
        let (_, eyl) = self.etr_parts(jyl)?;
        let (_, jxl, exp_) = self.eq_ends(jx)?;
        let (_, exl) = self.etr_parts(jxl)?;
        let ey0 = e0[yi - 1].ok_or("Kα: e_y(k₀)")?;
        let ex0 = e0[xi - 1].ok_or("Kα: e_x(k₀)")?;
        let lt = self.infer(l1)?;
        let (wins, tt) = self.io(lt)?;
        let wn: Vec<String> = (0..wins.len()).map(|i| format!("W{}", i)).collect();
        let base_atoms = |wn: &Vec<String>| -> Vec<(String, TmId)> { wins.iter().enumerate().map(|(i, w)| (wn[i].clone(), *w)).collect() };
        let bt = { let t = self.infer(ups[yi])?; let (_, _, x) = self.arr_parts(t, "Kα")?; x };
        let at = { let t = self.infer(ups[xi])?; let (_, _, x) = self.arr_parts(t, "Kα")?; x };
        let tb = { let t = self.infer(th)?; let (_, _, x) = self.arr_parts(t, "Kα")?; x };
        let ugt = self.infer(ups[g])?;
        let (_, _, gg) = self.arr_parts(ugt, "Kα")?;
        let cg = sg1[g];
        // RT and RT′
        let (bbh, rt) = self.abc_rt_at(b, sg1, k0, e0, bfs0, g)?;
        let (_, _, rr) = self.eq_ends(rt)?;
        let mut fs = vec![]; self.abc_etr_factors(rr, &mut fs);
        let last = |ck: &mut Checker, x: TmId| -> R<TmId> { let Tm::Coh(_, a) = ck.st.tmd(x).clone() else { return Err("Kα: last".into()) }; Ok(*a.last().unwrap()) };
        let thp = last(self, fs[1])?;
        let q = self.esym_arg_pub(fs[3])?;
        let mut qs = vec![]; self.abc_etr_factors(q, &mut qs);
        let th0 = last(self, qs[1])?;
        let ap = self.abc_absk(exp_, th)?;
        let a0 = self.abc_absk(ex0, th)?;
        let kp = self.rt_kform(exp_, th)?;
        let k0x = self.rt_kform(ex0, th)?;
        let mut ax = base_atoms(&wn);
        ax.extend([("T".to_string(), tt), ("!k0".into(), k0), ("A".into(), at), ("ux".into(), ups[xi]), ("B".into(), tb), ("th".into(), th), ("cx".into(), sg1[xi]), ("!exP".into(), exp_), ("!ex0".into(), ex0), ("!L2x".into(), l2x)]);
        let axr: Vec<(&str, TmId)> = ax.iter().map(|(n, t)| (n.as_str(), *t)).collect();
        let xrl2 = self.rt_gen(kp, k0x, &axr).map_err(|x| format!("[XRELL2] {}", x))?;
        let acx = self.rt_ac(xrl2)?;
        let txc = self.rt_tx_chain(ap, thp, th0, a0)?;
        let hx = hm[xi];
        let (_, nn, _) = self.eq_ends(hx)?;
        let (_, rest) = self.etr_parts(exp_)?;
        let (nb, _) = self.etr_parts(rest)?;
        let mut at2: Vec<(String, TmId)> = ax.iter().filter(|(n, _)| n != "!exP" && n != "!L2x" && n != "!ex0").cloned().collect();
        at2.extend([("!N".to_string(), nn), ("!NB".into(), nb), ("!ex0".into(), ex0)]);
        let at2r: Vec<(&str, TmId)> = at2.iter().map(|(n, t)| (n.as_str(), *t)).collect();
        let tx = self.rt_gen(acx, txc, &at2r).map_err(|x| format!("[TX] {}", x))?;
        let (_, rtr) = self.etr_parts(rr)?;
        let (rsx, t5) = self.etr_parts(rtr)?;
        let r_ = self.esym_arg_pub(rsx)?;
        let bf = bfs0[g - 1].ok_or("Kα: no B_f")?;
        let rtk = self.rt_rtk(thp, th0, ap, a0, fs[0], qs[0], fs[2], bf, r_, t5, rt, tx).map_err(|x| format!("[RT′] {}", x))?;
        let bbhk = self.abc_bbk(bbh, th)?;
        if dbg { eprintln!("Kα: RT′'s lhs is βB′(h⃗₀): {}", self.eq_ends(rtk)?.1 == bbhk); }
        // T_right's y-part: t5 ≡ r ; (X ▹ c_g), X : |e_y(k₀)| ≡ |e′_y|
        let f0 = { let (_, a, _) = self.eq_ends(ey0)?; a };
        let mut xa = base_atoms(&wn);
        xa.extend([("Bo".to_string(), bt), ("!f0".into(), f0), ("cy".into(), sg1[yi]), ("!eyP".into(), eyp), ("!ey0".into(), ey0), ("!L2y".into(), l2y)]);
        let xar: Vec<(&str, TmId)> = xa.iter().map(|(n, t)| (n.as_str(), *t)).collect();
        let ay0 = self.coh_abs(ey0)?;
        let ayp = self.coh_abs(eyp)?;
        let xx = self.rt_gen(ay0, ayp, &xar).map_err(|x| format!("[X] {}", x))?;
        let tyr = { let w = self.evcl_at(xx, cg)?; self.mf_etr(r_, w)? };
        let hy = hm[yi];
        let (_, ny, _) = self.eq_ends(hy)?;
        let (_, resty) = self.etr_parts(eyp)?;
        let (nby, _) = self.etr_parts(resty)?;
        let mut ya = base_atoms(&wn);
        let cxth = { let t = self.infer(cg)?; let (_, _, x) = self.arr_parts(t, "Kα")?; x };
        ya.extend([("Bo".to_string(), bt), ("!f0".into(), f0), ("cy".into(), sg1[yi]), ("!CX".into(), cxth), ("%cg".into(), cg), ("!N".into(), ny), ("!NB".into(), nby), ("!ey0".into(), ey0)]);
        let yar: Vec<(&str, TmId)> = ya.iter().map(|(n, t)| (n.as_str(), *t)).collect();
        let tyf = self.rt_gen(t5, tyr, &yar).map_err(|x| format!("[TY] {}", x))?;
        if dbg { eprintln!("Kα: TY ok"); }
        // LKF′, RWB′, LKF‴
        let lkf = self.abc_lkf_k(b, sg1, &hm, g)?;
        let rwb = self.abc_rwb_k(b, sg1, g)?;
        let lkf3 = self.rt_lkf3(lkf, rwb).map_err(|x| format!("[LKF‴] {}", x))?;
        let bbl = self.ac_beta_arrow(b, sg1, g)?;
        self.slots.insert("BB", bbl);
        let bblk = self.abc_bbk(bbl, th)?;
        let syl = self.abc_solve(bblk)?;
        let rtsl = self.rt_rts(bblk)?;
        // XRELs
        let (xrel, _, _) = self.rt_xrel(lkxs, th)?;
        if dbg { eprintln!("Kα: KGB's LK_x = {}", self.abc_tree(lkxs, 0).chars().take(300).collect::<String>()); }
        let xrj = self.rt_xrelj(jx, th)?;
        let mut ca = base_atoms(&wn);
        ca.extend([("L".to_string(), tt), ("S".into(), l1), ("!k0".into(), k0), ("U".into(), uu), ("A".into(), at), ("p".into(), ups[xi]), ("c".into(), sg1[xi]), ("!ej".into(), exl), ("!ek".into(), exp_), ("!J".into(), jx), ("!ex0".into(), ex0), ("!L2x".into(), l2x), ("B".into(), tb), ("th".into(), th)]);
        let car: Vec<(&str, TmId)> = ca.iter().map(|(n, t)| (n.as_str(), *t)).collect();
        let xrcr = { let a = self.mf_esym(xrl2)?; self.mf_etr(a, xrj)? };
        let xrelc = self.rt_gen(xrel, xrcr, &car).map_err(|x| format!("[XRELC] {}", x))?;
        if dbg { eprintln!("Kα: XRELC ok"); }
        // the A side
        let xca = self.rt_xc(an)?;
        let fxcc = self.rt_xcc(k1)?;
        let fx1 = self.rt_x1(pa, qa, kcr)?;
        let fx3 = self.rt_x3(hp, lc)?;
        let (_, _, fxccr) = self.eq_ends(fxcc)?;
        let (_, _, fx1l) = { let (t, l, r) = self.eq_ends(fx1)?; (t, l, r) };
        let _ = fx1l;
        let (_, xcmk, _) = self.eq_ends(fx1)?;
        let (_, xckc, _) = self.eq_ends(fx3)?;
        if dbg { eprintln!("Kα: XCC rhs is X1 lhs: {}", fxccr == xcmk); }
        let xchp = self.rt_xc(hp)?;
        let shp = self.abc_solve(xchp)?;
        let rtshp = self.rt_rts(xchp)?;
        // B_f(0)'s XS, XSXC, X1I
        let (_, xs0) = self.etr_parts(bf)?;
        let (x12b, _) = self.etr_parts(xs0)?;
        let (x1b, _) = self.etr_parts(x12b)?;
        let Tm::Coh(_, x1ba) = self.st.tmd(x1b).clone() else { return Err("Kα: XS".into()) };
        let hq = self.esym_arg_pub(x1ba[6])?;
        let (_, ml, _) = self.eq_ends(hq)?;
        let Tm::Coh(_, ma) = self.st.tmd(ml).clone() else { return Err("Kα: hq".into()) };
        let (kf_, kb_) = (ma[ma.len() - 5], ma[ma.len() - 2]);
        let e_ = self.esym_arg_pub(kf_)?;
        let xsxc = self.rt_xsxc(e_, kb_, hq)?;
        let x1i = self.rt_x1i(cym, cxm, hp)?;
        let xchq = self.rt_xc(hq)?;
        if dbg { eprintln!("Kα: XSXC lhs is XS₀: {}; X1I lhs is XC(hq): {}", self.eq_ends(xsxc)?.1 == xs0, self.eq_ends(x1i)?.1 == xchq); }
        // R_α in this form
        let ralpha = self.rt_ka_target2(kfp, kmx, bblk)?;
        if dbg { let (_, a1, a2) = self.eq_ends(xca)?; let (_, b1, b2) = self.eq_ends(ralpha)?; eprintln!("Kα: R_α parallel {} {}", a1 == b1, a2 == b2); }
        // the move atoms
        let (_, kfa, _) = self.eq_ends(pa)?;
        let (_, kma, _) = self.eq_ends(qa)?;
        let (_, kf0, _) = self.eq_ends(cym)?;
        let (_, km0, _) = self.eq_ends(cxm)?;
        let kl = self.rt_kform(exl, th)?;
        let (_, cxx, _) = self.eq_ends(kl)?;
        let (_, i0, _) = { let (t, _, r) = self.eq_ends(a0)?; (t, r, 0) };
        let (_, _, i0) = { let _ = i0; self.eq_ends(a0)? };
        let v30 = qs[0];
        let (_, v0, _) = self.eq_ends(v30)?;
        let (_, yy, _) = self.eq_ends(r_)?;
        let mut atoms = base_atoms(&wn);
        atoms.extend([
            ("T".to_string(), tt), ("l1".into(), l1), ("!k0".into(), k0), ("U".into(), uu), ("Bo".into(), bt), ("uy".into(), ups[yi]), ("!G".into(), gg), ("ug".into(), ups[g]),
            ("cy".into(), sg1[yi]), ("!eyL".into(), eyl), ("!CX".into(), cxx), ("!KL".into(), kl), ("%cg".into(), cg),
            ("!eyP".into(), eyp), ("!Jy".into(), jy), ("!ey0".into(), ey0), ("!L2y".into(), l2y),
            ("!KP".into(), kp), ("!XRJ".into(), xrj), ("!K0".into(), k0x), ("!XRELL2".into(), xrl2), ("!XREL".into(), xrel), ("!XRELC".into(), xrelc),
            ("!kfA".into(), kfa), ("!PA".into(), pa), ("!kf0".into(), kf0), ("!CYM".into(), cym), ("!kmA".into(), kma), ("!QA".into(), qa), ("!km0".into(), km0), ("!CXM".into(), cxm),
            ("!XChp".into(), xchp), ("!Shp".into(), shp), ("!RTShp".into(), rtshp),
            ("!XCKC".into(), xckc), ("!FX3".into(), fx3), ("!XCMK".into(), xcmk), ("!FX1".into(), fx1), ("!XCA".into(), xca), ("!FXCC".into(), fxcc),
            ("!XChq".into(), xchq), ("!X1I".into(), x1i), ("!XS0".into(), xs0), ("!XSXC".into(), xsxc),
            ("!I0".into(), i0), ("!A0".into(), a0), ("!V0".into(), v0), ("!v30".into(), v30), ("!Y".into(), yy), ("!r".into(), r_), ("!t5".into(), t5), ("!TY".into(), tyf),
            ("!BBH".into(), bbhk), ("!RTK".into(), rtk),
            ("!BBL".into(), bblk), ("!SYL".into(), syl), ("!RTSL".into(), rtsl), ("!LKF3".into(), lkf3),
        ]);
        for k in ["KAX_RN", "KAX_X", "KAX_KNB", "KAX_IKA"] { if let Some(t) = self.slots.get(k).copied() { atoms.push((format!("!{}", k), t)); } }
        if std::env::var("KAX_W").is_ok() && self.slots.contains_key("KAX_RN") {
            let f = |n: &str| atoms.iter().find(|x| x.0 == n).map(|x| x.1);
            if let (Some(m), Some(ff)) = (f("mx"), f("F")) { let w = self.whisk_r(m, ff)?; atoms.push(("!WMF".into(), w)); }
        }
        let atr: Vec<(&str, TmId)> = atoms.iter().map(|(n, t)| (n.as_str(), *t)).collect();
        self.rt_gen(xca, ralpha, &atr).map_err(|x| format!("[Kα GEN] {}", x))
    }
}

impl Checker {
    /// GEN for XC(K) ≡ target with the K5 atoms: the objects, X3 at each
    /// KCOMP node of K's tail and XC at each leaf, Lk's LKR/LKRT, Tk, and the
    /// lifts' SRT; `base` first (the interval atoms)
    pub(crate) fn abc_xc_gen(&mut self, x5: TmId, r5: TmId, b5: TmId, base: &[(String, TmId)], extra: &[(String, TmId)], y: bool) -> R<TmId> {
        let (_, b5l, _) = self.eq_ends(b5)?;
        let Tm::Coh(_, b5a) = self.st.tmd(b5l).clone() else { return Err("XCGEN: K lhs".into()) };
        let mut ex: Vec<(&str, TmId)> = vec![];
        let (km5, kg5) = (b5a[b5a.len() - 5], b5a[b5a.len() - 2]);
                                                let mut objn: Vec<(String, TmId)> = vec![];
                                                {
                                                    for x in base.iter() { ex.push((x.0.as_str(), x.1)); }
                                                    {
                                                        let kk0 = base[0].1;
                                                        let mut st = vec![x5, r5]; let mut seen = std::collections::HashSet::new();
                                                        let mut found: Vec<TmId> = vec![];
                                                        while let Some(t) = st.pop() {
                                                            if !seen.insert(t) { continue; }
                                                            if let Ok(ty) = self.infer(t) {
                                                                if matches!(self.st.tyd(ty), Ty::Star) && t != kk0 && !matches!(self.st.tmd(t), Tm::Var(_)) && !self.ppr(t).starts_with("lst(") && !found.contains(&t) { found.push(t); }
                                                                let mut ws = vec![]; self.tms_in_ty_pub(ty, &mut ws); st.extend(ws);
                                                            }
                                                            match self.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
                                                        }
                                                        ();
                                                        ();
                                                        for (i, x) in found.iter().enumerate() { if self.has_rres(*x) { continue; } objn.push((format!("K{}", i + 10), *x)); }
                                                    }
                                                }
                                                for (nm, x) in &objn { ex.push((nm.as_str(), *x)); if std::env::var("KXC_DBG").is_ok() { eprintln!("XCGEN obj {} = {}", nm, self.ppr(*x).chars().take(300).collect::<String>()); } }
                                                
                                                let mut fx3s: Vec<(String, TmId)> = vec![];
                                                {
                                                    let (ab5, k2) = self.etr_parts(b5)?;
                                                    let (_, mc) = self.etr_parts(ab5)?;
                                                    let Tm::Coh(_, ca) = self.st.tmd(mc).clone() else { return Err("K5: mvcong".into()) };
                                                    let s5 = *b5a.last().unwrap();
                                                    let mut k1o = None;
                                                    for &x in &ca {
                                                        if let Ok((_, xl, _)) = self.eq_ends(x) { if let Tm::Coh(_, xa) = self.st.tmd(xl).clone() { if xa.last() == Some(&s5) && xa.len() >= 9 { k1o = Some(x); } } }
                                                    }
                                                    let k1 = ca[ca.len() - 5];
                                                    
                                                    let fx3 = self.rt_x3(k1, k2).map_err(|e| format!("[X3] {}", e))?;
                                                    ();
                                                    let xk1 = self.rt_xc(k1)?; let xk2 = self.rt_xc(k2)?;
                                                    fx3s = vec![("!X5".into(), x5), ("!FX3".into(), fx3), ("!kf0".into(), km5), ("!kg0".into(), kg5), ("!XK1".into(), xk1), ("!XK2".into(), xk2)];
                                                    {
                                                        // split k₆₈ along its KCOMPs: each node gets X3, each leaf its XC
                                                        fx3s.retain(|x| x.0 != "!XK2");
                                                        let mut stack = vec![k2]; let mut ni = 0;
                                                        while let Some(k) = stack.pop() {
                                                            let node: Option<(TmId, TmId)> = (|| -> Option<(TmId, TmId)> {
                                                                let (ab, kk2) = self.etr_parts(k).ok()?;
                                                                let (a0, mc) = self.etr_parts(ab).ok()?;
                                                                if !self.abc_hname(a0).unwrap_or_default().contains("mvmv") && !self.ppr(a0).starts_with("esym") { return None; }
                                                                let Tm::Coh(_, ca) = self.st.tmd(mc).clone() else { return None };
                                                                if ca.len() < 5 { return None; }
                                                                let kk1 = ca[ca.len() - 5];
                                                                self.eq_ends(kk1).ok()?;
                                                                Some((kk1, kk2))
                                                            })();
                                                            match node {
                                                                Some((a, b)) => {
                                                                    match self.rt_x3(a, b) {
                                                                        Ok(f) => {
 let xk = self.rt_xc(k)?;
                                                                            let (_, la, _) = self.eq_ends(a)?; let Tm::Coh(_, laa) = self.st.tmd(la).clone() else { return Err("K5 split".into()) };
                                                                            ();
                                                                            fx3s.push((format!("!XN{}", ni), xk)); fx3s.push((format!("!FXN{}", ni), f));
                                                                            fx3s.push((format!("!kfN{}", ni), laa[laa.len() - 5])); fx3s.push((format!("!kgN{}", ni), laa[laa.len() - 2]));
                                                                            ni += 1; stack.push(a); stack.push(b);
                                                                        }
                                                                        Err(_) => { (); let xk = self.rt_xc(k)?; fx3s.push((format!("!XL{}", ni), xk)); ni += 1; }
                                                                    }
                                                                }
                                                                None => { let xk = self.rt_xc(k)?; (); fx3s.push((format!("!XL{}", ni), xk)); ni += 1; }
                                                            }
                                                        }
                                                    }
                                                }
                                                for (nm, x) in &fx3s { ex.push((nm.as_str(), *x)); }
                                                let mut nbs: Vec<TmId> = vec![];
                                                let mut lkn: Vec<(String, TmId)> = vec![];
                                                {
                                                    let mut st = vec![x5, r5]; st.extend(ex.iter().map(|x| x.1));
                                                    let mut seen = std::collections::HashSet::new(); let mut k = 0;
                                                    let mut found: Vec<TmId> = vec![];
                                                    while let Some(t) = st.pop() {
                                                        if !seen.insert(t) { continue; }
                                                        match self.st.tmd(t).clone() {
                                                            Tm::Sg(SgK::Unit(c), bb, a) => {
                                                                if let Ok(n) = self.cone_check(bb) { if a.len() == 2 * n + 1 { let c0 = self.ac_c0(bb, &a[..n])?; if c != c0 && !found.contains(&t) { found.push(t); } } }
                                                                st.extend(a);
                                                            }
                                                            Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a),
                                                            _ => {}
                                                        }
                                                        if let Ok(ty) = self.infer(t) { let mut ws = vec![]; self.tms_in_ty_pub(ty, &mut ws); st.extend(ws); }
                                                    }
                                                    for x in found {
                                                        match (self.rt_lkr(x), self.rt_lkrt(x)) {
                                                            (Ok(l), Ok(t)) => { lkn.push((format!("!LKX{}", k), x)); lkn.push((format!("!LKR{}", k), l)); lkn.push((format!("!LKT{}", k), t)); (); k += 1; }
                                                            (_, _) => (),
                                                        }
                                                    }
                                                }
                                                {
                                                    let mut st = vec![x5, r5]; st.extend(ex.iter().map(|x| x.1)); st.extend(lkn.iter().map(|x| x.1));
                                                    let mut seen = std::collections::HashSet::new();
                                                    let mut taus: Vec<(BrepId, Vec<TmId>)> = vec![];
                                                    let mut lktaus: Vec<Vec<TmId>> = vec![];
                                                    let mut tus: Vec<TmId> = vec![];
                                                    while let Some(t) = st.pop() {
                                                        if !seen.insert(t) { continue; }
                                                        match self.st.tmd(t).clone() {
                                                            Tm::Sg(SgK::Lift(0), bb, a) => { if self.cone_check(bb).is_ok() && !taus.iter().any(|x| x.0 == bb && x.1 == a) { taus.push((bb, a.clone())); } st.extend(a); }
                                                            Tm::Sg(SgK::Unit(c), bb, a) => {
                                                                if let Ok(n) = self.cone_check(bb) { if a.len() == 2 * n + 1 { let c0 = self.ac_c0(bb, &a[..n])?; if c != c0 { lktaus.push(a[..n].to_vec()); } } }
                                                                else if a.len() == 5 && !tus.contains(&t) { tus.push(t); }
                                                                st.extend(a);
                                                            }
                                                            Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a),
                                                            _ => {}
                                                        }
                                                        if let Ok(ty) = self.infer(t) { let mut ws = vec![]; self.tms_in_ty_pub(ty, &mut ws); st.extend(ws); }
                                                    }
                                                    let mut k = 0;
                                                    for tu in tus.clone() {
                                                        let Tm::Sg(_, tb, _) = self.st.tmd(tu).clone() else { continue };
                                                        let r: R<(TmId, TmId, TmId)> = (|| { let tk = self.ac_tlk(tb, tu)?; Ok((tk, self.rt_lkr(tk)?, self.rt_lkrt(tk)?)) })();
                                                        match r {
                                                            Ok((x, l, t_)) => {
                                                                let ptu = self.ppr(tu);
                                                                ();
                                                                if !self.abc_tu_lifted(tu) { let _ = &ptu; continue; } lkn.push((format!("!TKX{}", k), x)); lkn.push((format!("!TKR{}", k), l)); lkn.push((format!("!TKT{}", k), t_)); k += 1; }
                                                            Err(_) => (),
                                                        }
                                                    }
                                                    for (bb, tau) in taus {
                                                        if lktaus.contains(&tau) { continue; }
                                                        let n = self.cone_check(bb)?;
                                                        let jsel: Option<usize> = Some(if y { 2 } else { 1 });
                                                        for j in 1..n {
                                                            if jsel.map_or(false, |q| q != j) { continue; }
                                                            let r: R<(TmId, TmId)> = (|| {
                                                                let beta = self.cone_beta_eq(bb, &tau, j)?;
                                                                let (ls, d) = self.etr_parts(beta)?;
                                                                let l = self.esym_arg_pub(ls)?;
                                                                Ok((beta, self.rt_brt(l, d)?))
                                                            })();
                                                            match r {
                                                                Ok((b_, _)) => {
                                                                    ();
                                                                    {
                                                                        let (_, dd) = self.etr_parts(b_)?;
                                                                        let (d0, lam) = self.etr_parts(dd)?;
                                                                        let (sv, rts) = self.rt_srt(d0, lam)?;
                                                                        lkn.push((format!("!SL{}", k), sv)); lkn.push((format!("!RTSL{}", k), rts));
                                                                    }
                                                                    k += 1; }
                                                                Err(_) => (),
                                                            }
                                                        }
                                                    }
                                                }
                                                for (nm, x) in &lkn { ex.push((nm.as_str(), *x)); }
                                                let nbn: Vec<String> = (0..nbs.len()).map(|i| format!("!nb{}", i)).collect();
                                                for (i, &x) in nbs.iter().enumerate() { ex.push((nbn[i].as_str(), x)); }
                                                let drop = Ok::<String, std::env::VarError>(String::from("!ea,!eb,!ka,!kb,!Ya,!Yb,!MID,!KMB,!KGB,!kf0,!kg0,!kfN0,!kgN0,!kfN1,!kgN1,!XL2,!XL3,!XL4,!XK1")).unwrap_or_default();
                                                ex.retain(|x| !drop.split(',').any(|d| d == x.0));
        let drop = "!kf0,!kg0,!kfN0,!kgN0,!kfN1,!kgN1,!XL2,!XL3,!XL4,!XK1".to_string();
        ex.retain(|x| !drop.split(',').any(|d| d == x.0));
        // at y there is no θ: the Tk (the unit at the θ composite) is not used
        if y { ex.retain(|x| !x.0.starts_with("!TK")); }
        for (n, t) in extra { ex.push((n.as_str(), *t)); }
        if let Ok(d) = std::env::var("KXCGEN_DROP") { ex.retain(|x| !d.split(',').any(|q| q == x.0)); }
        let mut fnames: Vec<String> = vec![];
        let mut fterms: Vec<TmId> = vec![];
        if let Ok(fp) = std::env::var("KXC_FORCE") {
            let mut st = vec![x5, r5]; let mut seen = std::collections::HashSet::new();
            while let Some(t) = st.pop() {
                if !seen.insert(t) { continue; }
                let p_ = self.ppr(t);
                if fp.split(';').any(|q| !q.is_empty() && p_.starts_with(q)) && !fterms.contains(&t) { fterms.push(t); }
                match self.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
                if let Ok(ty) = self.infer(t) { let mut ws = vec![]; self.tms_in_ty_pub(ty, &mut ws); st.extend(ws); }
            }
            for i in 0..fterms.len() { fnames.push(format!("!F{}", i)); }
            eprintln!("XCGEN: forced {} terms", fterms.len());
        }
        for (i, t) in fterms.iter().enumerate() { ex.push((fnames[i].as_str(), *t)); }
        self.rt_gen_auto(x5, r5, &ex)
    }
}

impl Checker {
    /// IKA's generic context without REST
    pub(crate) fn abc_ika_ctx_core(&mut self, gn: &mut crate::grpd::Gen, n: usize) -> R<IkaCtx> {
        let ck = self;
        let st = ck.st.star;
        let ws = ck.objs_n(gn, n, "W");
        let jj = gn.v(ck, "J", st);
        let kk = gn.v(ck, "K", st);
        let c = gn.v(ck, "C", st);
        let mt3 = ck.st.multi([ws.clone(), vec![jj, kk]].concat(), c);
        let m = gn.v(ck, "M", mt3);
        let pj = ck.st.multi(vec![], jj);
        let p = gn.v(ck, "p", pj);
        let pk = ck.st.multi(vec![], kk);
        let q = gn.v(ck, "q", pk);
        let mtk = ck.st.multi([ws.clone(), vec![kk]].concat(), c);
        let mtj = ck.st.multi([ws.clone(), vec![jj]].concat(), c);
        let mt = ck.st.multi(ws.clone(), c);
        let idk = ck.id(kk)?;
        let idj = ck.id(jj)?;
        let mp = ck.plug(m, &ws, &[p, idk])?;
        let pp = gn.v(ck, "P", mtk);
        let t = ck.st.ty(Ty::Eqv(mtk, mp, pp));
        let k0m = gn.v(ck, "k0M", t);
        let ppq = ck.plug(pp, &ws, &[q])?;
        let cy = gn.v(ck, "cy", mt);
        let t = ck.st.ty(Ty::Eqv(mt, ppq, cy));
        let kp = gn.v(ck, "kP", t);
        let py = gn.v(ck, "py", mtj);
        let mq = ck.plug(m, &ws, &[idj, q])?;
        let t = ck.st.ty(Ty::Eqv(mtj, py, mq));
        let ky = gn.v(ck, "ky", t);
        let pyp = ck.plug(py, &ws, &[p])?;
        let t = ck.st.ty(Ty::Eqv(mt, pyp, cy));
        let k = gn.v(ck, "k", t);
        let kyz = ck.acs_wz(ky, &ws, p)?;
        let xc = ck.acs_xc(&ws, m, p, q)?;
        let w0 = ck.acs_wz(k0m, &ws, q)?;
        let r3 = ck.etr_any(w0, kp)?;
        let r2 = ck.etr_any(xc, r3)?;
        let r1 = ck.etr_any(kyz, r2)?;
        let t = ck.eqv_of(k, r1)?;
        let ak = gn.v(ck, "AK", t);
        Ok(IkaCtx { ws, jj, kk, c, m, p, q, k0m, kp, ky, k, rest: ak, ff: ak, ak })
    }

    /// IKYA : A ≡ k⁻¹, IKA's statement without REST (A := kP⁻¹ ; refl ;
    /// (k0M at q)⁻¹ ; reo⁻¹ ; (ky⁻¹ at p)), one head over IKA's context
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn abc_ikya(&mut self, ws: &[TmId], jj: TmId, kk: TmId, c: TmId, m: TmId, p: TmId, q: TmId, k0m: TmId, kp: TmId, ky: TmId, k: TmId, ak: TmId) -> R<TmId> {
        let n = ws.len();
        let h = self.mf_head(&format!("abc_ikya{}", n), &mut |ck, gn| {
            let v = ck.abc_ika_ctx_core(gn, n)?;
            let (l, r) = ck.abc_ikya_sides(&v.ws, v.jj, v.kk, v.c, v.m, v.p, v.q, v.k0m, v.kp, v.ky, v.k)?;
            ck.eqv_of(l, r)
        })?;
        let (_, _, pp) = self.eq_ends(k0m)?;
        let (_, _, cy) = self.eq_ends(kp)?;
        let (_, py, _) = self.eq_ends(ky)?;
        let mut a = ws.to_vec();
        a.extend([jj, kk, c, m, p, q, pp, k0m, cy, kp, py, ky, k, ak]);
        self.coh_at(h, a)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn abc_ikya_sides(&mut self, ws: &[TmId], jj: TmId, kk: TmId, c: TmId, m: TmId, p: TmId, q: TmId, k0m: TmId, kp: TmId, ky: TmId, k: TmId) -> R<(TmId, TmId)> {
        let kys = self.esym1(ky)?;
        let kf4 = self.ept_at(kys, p)?;
        let reo = self.reo_pub(ws, [jj, kk, c], p, q, m)?;
        let kf5 = self.esym1(reo)?;
        let e6 = self.ept_at(k0m, q)?;
        let kf6 = self.esym1(e6)?;
        let (_, ppq, _) = self.eq_ends(kp)?;
        let rf = self.refl_any(ppq)?;
        let kfr = self.esym1(kp)?;
        let x = self.etr_any(kf5, kf4)?;
        let x = self.etr_any(kf6, x)?;
        let x = self.etr_any(rf, x)?;
        let l = self.etr_any(kfr, x)?;
        let r = self.esym1(k)?;
        Ok((l, r))
    }

    /// One half of Kθ at y: IKA ≡ R from BSUB2's MVK(R_f, R_n): R's KCMVK
    /// carries Ω's Q in place of IKA's core; Q ≡ IKYA (at the lift, one GEN),
    /// the tail regrouped, then one GEN
    pub(crate) fn abc_kth_half_y(&mut self, ik: TmId, rr: TmId, base: &[(String, TmId)], a2: &[TmId]) -> R<TmId> {
        let (_, x2) = self.etr_parts(rr)?;
        let Tm::Coh(_, ka) = self.st.tmd(x2).clone() else { return Err("Kθy: KCMVK".into()) };
        let yr = ka[6];
        let Tm::Coh(_, ia) = self.st.tmd(ik).clone() else { return Err("Kθy: IKA".into()) };
        let n = ia.len() - 16;
        let w = ia[..n].to_vec();
        let g = |i: usize| ia[n + i];
        // abc_ika args after ws: jj kk c m p q pp k0m cy kp py ky k ak ff rest
        let yi = self.abc_ikya(&w, g(0), g(1), g(2), g(3), g(4), g(5), g(7), g(9), g(11), g(12), g(13)).map_err(|e| format!("[IKYA] {}", e))?;
        let (_, qa1, qa2) = self.eq_ends(yr)?; let (_, qb1, qb2) = self.eq_ends(yi)?;
        if qa1 != qb1 || qa2 != qb2 { return Err(format!("Kθy: Q and IKYA are not parallel: {} {}", qa1 == qb1, qa2 == qb2)); }
        if std::env::var("KTHY_DBG").is_ok() {
            let mut st = vec![yr, yi]; let mut seen = std::collections::HashSet::new();
            while let Some(t) = st.pop() {
                if !seen.insert(t) { continue; }
                let p_ = self.ppr(t);
                if p_.starts_with("arrunit") || p_.starts_with("arr_uniq") { eprintln!("KTHY: arrunit in Q/IKYA: {}", p_.chars().take(400).collect::<String>()); }
                match self.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
            }
            eprintln!("KTHY: Q = {}", self.abc_dtree(yr, 4));
            eprintln!("KTHY: a2 = {:?}", a2.iter().map(|x| self.ppr(*x).chars().take(120).collect::<String>()).collect::<Vec<_>>());
        }
        let mut ex: Vec<(String, TmId)> = base.to_vec();
        let keep: Vec<usize> = std::env::var("KTHY_KEEP").unwrap_or_else(|_| "all".into()).split(',').filter_map(|x| x.parse().ok()).collect();
        let all = std::env::var("KTHY_KEEP").map(|x| x == "all").unwrap_or(true);
        if std::env::var("KTHY_RULES").is_ok() {
            // IKA's arguments: ≡'s that are not coherence instances forced,
            // and a coherence ≡ forced when it contracts one of those
            for (ix, &t) in ia.iter().enumerate() {
                if ix == n + 15 || ix == n + 14 || ex.iter().any(|e| e.1 == t) || matches!(self.st.tmd(t), Tm::Var(_) | Tm::Coh(..)) { continue; }
                let ty = self.infer(t)?;
                ex.push((format!("{}i{}", if matches!(self.st.tyd(ty), Ty::Eqv(..)) { "!" } else { "" }, ix), t));
            }
            for (ix, &t) in ia.iter().enumerate() {
                if ex.iter().any(|e| e.1 == t) || !matches!(self.st.tmd(t), Tm::Coh(..)) { continue; }
                let Ok((_, l_, r_)) = self.eq_ends(t) else { continue };
                if ex.iter().any(|e| (e.1 == l_ || e.1 == r_) && e.0.starts_with('!')) { ex.push((format!("!ic{}", ix), t)); }
            }
        } else {
        for (ix, t) in ia.iter().enumerate() { if (all || keep.contains(&ix)) && ix != n + 15 && ix != n + 14 && !ex.iter().any(|e| e.1 == *t) { ex.push((format!("i{}", ix), *t)); } }
        }
        let exr: Vec<(&str, TmId)> = ex.iter().map(|(n, t)| (n.as_str(), *t)).collect();
        let z = match self.rt_gen_auto(yr, yi, &exr) {
            Ok(z) => z,
            Err(e0) => {
                // J over the arrunit of ky's data
                let mut exj: Vec<(String, TmId)> = vec![];
                let mut st = vec![yr, yi]; let mut seen = std::collections::HashSet::new();
                while let Some(t) = st.pop() {
                    if !seen.insert(t) { continue; }
                    if let Ok(ty) = self.infer(t) {
                        if matches!(self.st.tyd(ty), Ty::Star) && !matches!(self.st.tmd(t), Tm::Var(_)) && !self.ppr(t).starts_with("lst(") && !self.is_rres(t) && !exj.iter().any(|x| x.1 == t) && !base.iter().any(|x| x.1 == t) { exj.push((format!("K{}", exj.len() + 10), t)); }
                        let mut ws = vec![]; self.tms_in_ty_pub(ty, &mut ws); st.extend(ws);
                    }
                    match self.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
                }
                let mut exj2: Vec<(String, TmId)> = base.to_vec(); exj2.extend(exj);
                if let Ok(fp) = std::env::var("KTHY_FORCE") {
                    let mut st = vec![yr, yi]; let mut seen = std::collections::HashSet::new(); let mut k = 0;
                    while let Some(t) = st.pop() {
                        if !seen.insert(t) { continue; }
                        let p_ = self.ppr(t);
                        if fp.split(';').any(|q| !q.is_empty() && p_.starts_with(q)) && !exj2.iter().any(|x| x.1 == t) { exj2.push((format!("!DL{}", k), t)); k += 1; }
                        match self.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
                        if let Ok(ty) = self.infer(t) { let mut ws = vec![]; self.tms_in_ty_pub(ty, &mut ws); st.extend(ws); }
                    }
                }
                {
                    // θ u₁x, θ u₂x and θ m_x as atoms, so that the point lifts' κ's into them contract
                    let mut st = vec![yr, yi]; let mut sn = std::collections::HashSet::new(); let mut qs: Vec<(String, TmId)> = vec![];
                    while let Some(x) = st.pop() {
                        if !sn.insert(x) { continue; }
                        let ok = { let t_ = self.ppr(x); t_.len() < 40 && !t_.contains('[') && (t_.starts_with("comp(") || t_.starts_with("whiskR(")) };
                        if ok && !qs.iter().any(|q| q.1 == x) && !exj2.iter().any(|e| e.1 == x) { let t_ = self.ppr(x); qs.push((t_, x)); }
                        if let Ok(t) = self.infer(x) { let mut ws = vec![]; self.tms_in_ty_c(t, &mut ws); st.extend(ws); }
                        match self.st.tmd(x).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
                    }
                    qs.sort_by_key(|q| q.0.starts_with("whiskR"));
                    if std::env::var("KTHY_DBG").is_ok() { eprintln!("KTHY: Q atoms {:?}", qs.iter().map(|q| q.0.clone()).collect::<Vec<_>>()); }
                    for (i, (_, x)) in qs.iter().enumerate() { exj2.push((format!("!TQ{}", i), *x)); }
                }
                let exjr: Vec<(&str, TmId)> = exj2.iter().map(|(n, t)| (n.as_str(), *t)).collect();
                self.rt_jarr_base(yr, yi, a2[0], a2[1], a2[2], &exjr).map_err(|e| format!("[Q ≡ IKYA] direct: {} /// J: {}", e0, e))?
            }
        };
        let c1 = self.rt_hcong(x2, 6, z).map_err(|e| format!("[cong KCMVK] {}", e))?;
        let Tm::Coh(_, ra) = self.st.tmd(rr).clone() else { return Err("etr".into()) };
        let c2 = self.rt_hcong(rr, ra.len() - 1, c1).map_err(|e| format!("[cong etr] {}", e))?;
        let (_, _, wi) = self.eq_ends(c2)?;
        let (k8, _) = self.etr_parts(wi)?;
        let e = self.rt_regroup_tail(k8, 5).map_err(|e| format!("[regroup tail] {}", e))?;
        let Tm::Coh(_, wa) = self.st.tmd(wi).clone() else { return Err("etr".into()) };
        let c3 = self.rt_hcong(wi, wa.len() - 3, e).map_err(|e| format!("[cong regroup] {}", e))?;
        let (_, _, w2) = self.eq_ends(c3)?;
        let mut exw = ex.clone();
        for (ix, t) in ia.iter().enumerate() { if !exw.iter().any(|e| e.1 == *t) { exw.push((format!("j{}", ix), *t)); } }
        if crate::elab::kenv("KTHY_W_FORCE").is_ok() {
            exw = base.to_vec();
            for (ix, &t) in ia.iter().enumerate() {
                if exw.iter().any(|e| e.1 == t) || matches!(self.st.tmd(t), Tm::Var(_)) { continue; }
                let ty = self.infer(t)?;
                let forced = (!matches!(self.st.tmd(t), Tm::Coh(..)) && matches!(self.st.tyd(ty), Ty::Eqv(..))) || (crate::elab::kenv("KTHY_W_REST").is_ok() && ix >= n + 14);
                exw.push((format!("{}w{}", if forced { "!" } else { "" }, ix), t));
            }
            if crate::elab::kenv("KTHY_W_AKS").is_ok() {
                // an argument X : w⁻¹ ; k ≡ c whose k is a forced argument, in solved form
                let mut subs: Vec<TmId> = vec![]; { let mut st = vec![ik, w2]; let mut sn = std::collections::HashSet::new(); while let Some(x) = st.pop() { if !sn.insert(x) { continue; } if matches!(self.st.tmd(x), Tm::Sg(..)) { subs.push(x); } match self.st.tmd(x).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} } } }
                for (ix, &t) in subs.iter().enumerate() {
                    let Ok((_, l_, _)) = self.eq_ends(t) else { continue };
                    let Ok((ws_, k_)) = self.etr_parts(l_) else { continue };
                    if self.esym_arg_pub(ws_).is_err() || !exw.iter().any(|e| e.1 == k_ && e.0.starts_with('!')) { continue; }
                    let Ok((sx, stt)) = self.rt_aks(t) else { eprintln!("KTHY: aks failed at {}", ix); continue };
                    if let Some(e) = exw.iter_mut().find(|e| e.1 == t) { e.0 = format!("!wX{}", ix); } else { exw.push((format!("!wX{}", ix), t)); }
                    exw.push((format!("!wS{}", ix), sx)); exw.push((format!("!wT{}", ix), stt));
                    eprintln!("KTHY: solved arg {}", ix);
                }
            }
        }
        let exr: Vec<(&str, TmId)> = exw.iter().map(|(n, t)| (n.as_str(), *t)).collect();
        let gg = self.rt_gen_auto(ik, w2, &exr).map_err(|e| format!("[IKA ≡ W′] {}", e.chars().take(1500).collect::<String>()))?;
        let c3s = self.mf_esym(c3)?;
        let c2s = self.mf_esym(c2)?;
        let t = self.mf_etr(c3s, c2s)?;
        self.mf_etr(gg, t)
    }
}

impl Checker {
    /// Kθ from BSUB2 and K5: XC(K) ≡ (s₂′ ◃ AC(R_g ; KB_g)) ; MID ; (AC(R_f ; KB_f)⁻¹ ▹ s₂),
    /// for bs2 : K ≡ MVK(R_f, R_g) ; K₅ and k5 : XC(K₅) ≡ r₅ (XCC, X1, K5 whiskered,
    /// then the reassociation and two GENs Ga, Gb)
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn abc_kth_glue(&mut self, bs2: TmId, k5: TmId, kfb: TmId, kgb: TmId, mid: TmId, br5: TmId, s2l: TmId) -> R<TmId> {
        let wl = |ck: &mut Checker, pp_: TmId, l: TmId| -> R<TmId> { let (_, ls, _) = ck.eq_ends(l)?; let t = ck.mf_etr(pp_, ls)?; let Tm::Coh(_, ta) = ck.st.tmd(t).clone() else { return Err("wl".into()) }; ck.rt_hcong(t, ta.len() - 1, l) };
        let wr = |ck: &mut Checker, l: TmId, q: TmId| -> R<TmId> { let (_, ls, _) = ck.eq_ends(l)?; let t = ck.mf_etr(ls, q)?; let Tm::Coh(_, ta) = ck.st.tmd(t).clone() else { return Err("wr".into()) }; ck.rt_hcong(t, ta.len() - 3, l) };
        let s1 = self.rt_xcc(bs2)?;
        let (_, _, b2r) = self.eq_ends(bs2)?;
        let (mvk, b5) = self.etr_parts(b2r)?;
        let (rf, rg) = self.rt_mvk_parts(mvk)?;
        let s2 = self.rt_x1(rf, rg, b5)?;
        let (_, _, s2r) = self.eq_ends(s2)?;
        let (t1, v2s) = self.etr_parts(s2r)?;
        let (v1, _xc5) = self.etr_parts(t1)?;
        let s3 = { let a = wl(self, v1, k5)?; wr(self, a, v2s)? };
        let (_, _, s3r) = self.eq_ends(s3)?;
        let fm = self.mf_etr(rf, kfb)?;
        let fg = self.mf_etr(rg, kgb)?;
        let rtp = self.rt_kt_target(fm, fg, mid, br5, s2l)?;
        let mut at: Vec<(String, TmId)> = vec![];
        for (nm, x) in [("f", rf), ("g", rg)] { let (t, _, _) = self.eq_ends(x)?; if let Ty::Eqv(_, cx_, yy) = self.st.tyd(t).clone() { at.push((format!("!CX{}", nm), cx_)); at.push((format!("!Y{}", nm), yy)); } }
        at.push(("!S2".into(), s2l));
        at.push(("!S2P".into(), br5));
        at.extend([("+Rf".to_string(), rf), ("+Rg".into(), rg), ("+KMB".into(), kfb), ("+KGB".into(), kgb)]);
        let (t1_, v2s_) = self.etr_parts(s3r)?;
        let (v1_, r5_) = self.etr_parts(t1_)?;
        let (a1_, t2_) = self.etr_parts(r5_)?;
        let (m_, a3_) = self.etr_parts(t2_)?;
        let (a1p, t3_) = self.etr_parts(rtp)?;
        let (_, a3p) = self.etr_parts(t3_)?;
        let l = |i: usize| Br::L(i);
        let c = |a: Br, b: Br| Br::C(Box::new(a), Box::new(b));
        let ta = c(c(l(0), c(l(1), c(l(2), l(3)))), l(4));
        let tb = c(c(l(0), l(1)), c(l(2), c(l(3), l(4))));
        let asc = self.abc_eassoc(&[v1_, a1_, m_, a3_, v2s_], &ta, &tb)?;
        let occf = |ck: &mut Checker, l: TmId, r: TmId, ats: &Vec<(String, TmId)>| -> Vec<(String, TmId)> {
            let stop: std::collections::HashSet<TmId> = ats.iter().map(|x| x.1).collect();
            let mut occ = std::collections::HashSet::new();
            let mut st = vec![l, r];
            while let Some(t) = st.pop() {
                if !occ.insert(t) { continue; }
                if stop.contains(&t) { if let Ok(ty) = ck.infer(t) { let mut ws = vec![]; ck.tms_in_ty_c(ty, &mut ws); st.extend(ws); } continue; }
                if let Tm::Coh(_, a) | Tm::Sg(_, _, a) | Tm::MM(_, a) = ck.st.tmd(t).clone() { st.extend(a); }
            }
            ats.iter().filter(|x| occ.contains(&x.1)).cloned().collect()
        };
        let la = self.mf_etr(v1_, a1_)?;
        let mut at2a = occf(self, la, a1p, &at);
        at2a.retain(|x| x.0 != "!S2" && x.0 != "!CXf");
        let at2r: Vec<(&str, TmId)> = at2a.iter().map(|(n, t)| (n.as_str(), *t)).collect();
        let ga = self.rt_gen_auto(la, a1p, &at2r).map_err(|e| format!("[glue Ga] {}", e.chars().take(1200).collect::<String>()))?;
        let lb = self.mf_etr(a3_, v2s_)?;
        let at2b = occf(self, lb, a3p, &at);
        let at2r: Vec<(&str, TmId)> = at2b.iter().map(|(n, t)| (n.as_str(), *t)).collect();
        let gb = self.rt_gen_auto(lb, a3p, &at2r).map_err(|e| format!("[glue Gb] {}", e.chars().take(1200).collect::<String>()))?;
        let tl = self.mf_etr(m_, lb)?;
        let w1 = wr(self, ga, tl)?;
        let w2 = { let t = wl(self, m_, gb)?; wl(self, a1p, t)? };
        let s4 = self.mf_chain(vec![asc, w1, w2])?;
        self.mf_chain(vec![s1, s2, s3, s4])
    }
}

thread_local! { static OT_EXI: std::cell::RefCell<Vec<(String, TmId)>> = std::cell::RefCell::new(vec![]); }

impl Checker {
    /// KN′ ≡ IKA ; KNB at end 1 (end 0's split: R₀, GEN-c, E20, NAT, ε, H1, H2, H1b, D, then F, G1–G3);
    /// also run for the f side (KF′ ≡ IKA_f ; KFB)
    pub(crate) fn abc_kn_split(&mut self, pp: TmId, cym: TmId, lk_: TmId, knid: TmId, kfp: TmId, slot: &'static str) -> R<()> {

                                                let (_, _, par) = self.eq_ends(pp)?;
                                                let (_, ee) = self.etr_parts(par)?;
                                                let (_, _, cr) = self.eq_ends(cym)?;
                                                let hcw = |ck: &mut Checker, x: TmId, w: TmId| -> R<TmId> {
                                                    let (_, s, _) = ck.eq_ends(x)?;
                                                    let t = ck.mf_etr(s, w)?;
                                                    let Tm::Coh(_, ta) = ck.st.tmd(t).clone() else { return Err("hcw".into()) };
                                                    ck.rt_hcong(t, ta.len() - 3, x)
                                                };
                                                let ce = self.mf_etr(cr, ee)?;
                                                let pa0 = self.refl_any(ce)?;
                                                let cym0 = self.refl_any(cr)?;
                                                let r0 = self.rt_kfp(pa0, cym0, lk_).map_err(|e| format!("[R₀] {}", e.chars().take(500).collect::<String>()))?;
                                                eprintln!("OTK: split R₀ ok");
                                                let hcx = hcw(self, cym, ee)?;
                                                let rc = { let t = self.mf_etr(hcx, r0)?; self.mf_etr(pp, t)? };
                                                let at = self.rt_kfp_atoms(pp, cym, lk_)?;
                                                let atr: Vec<(&str, TmId)> = at.iter().map(|(n, t)| (n.as_str(), *t)).collect();
                                                let gc = self.rt_gen_k(None, kfp, rc, &atr).map_err(|e| format!("[GEN-c] {}", e.chars().take(500).collect::<String>()))?;
                                                self.infer(gc)?;
                                                eprintln!("OTK: split GEN-c ok");
                                                // E20 / NAT: IKA(l₁) ≡ T ; via REST's naturality along U
                                                let (x1, knb_) = self.etr_parts(knid)?;
                                                let (y1, kfb0) = self.etr_parts(cym)?;
                                                let Tm::Coh(_, ia) = self.st.tmd(x1).clone() else { return Err("IKA l".into()) };
                                                let Tm::Coh(_, ib) = self.st.tmd(y1).clone() else { return Err("IKA 0".into()) };
                                                let nn = ia.len();
                                                if ib.len() != nn { return Err(format!("IKA arities {} {}", nn, ib.len())); }
                                                let (ffl, restl, rest0) = (ia[nn - 2], ia[nn - 1], ib[nn - 1]);
                                                let Tm::Coh(_, ffa) = self.st.tmd(ffl).clone() else { return Err("ff".into()) };
                                                let gg = *ffa.last().unwrap();
                                                let (_, _, lkr) = self.eq_ends(lk_)?;
                                                let (up, _) = self.etr_parts(lkr)?;
                                                let uu = self.cone_apl_arg(up)?;
                                                let (_, _, k0t) = self.eq_ends(uu)?;
                                                let e19 = self.mf_wr(uu, gg)?;
                                                let lhs = self.mf_etr(restl, e19)?;
                                                let mut found: Vec<TmId> = vec![];
                                                { let mut st = vec![lhs, rest0]; let mut seen = std::collections::HashSet::new();
                                                  while let Some(t) = st.pop() { if !seen.insert(t) { continue; }
                                                    if let Ok(ty) = self.infer(t) { if matches!(self.st.tyd(ty), Ty::Star) && !matches!(self.st.tmd(t), Tm::Var(_)) && !self.ppr(t).starts_with("lst(") && !self.is_rres(t) && !found.contains(&t) { found.push(t); } }
                                                    match self.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} } } }
                                                let names: Vec<String> = (0..found.len()).map(|i| format!("K{}", i + 10)).collect();
                                                let mut ex: Vec<(&str, TmId)> = found.iter().enumerate().map(|(i, x)| (names[i].as_str(), *x)).collect();
                                                let mut f0v = vec![]; self.abc_etr_factors(rest0, &mut f0v);
                                                eprintln!("OTK: split REST₀ has {} factors", f0v.len());
                                                let za2 = { let Tm::Coh(_, bb) = self.st.tmd(f0v[2]).clone() else { return Err("wr".into()) }; bb[4] };
                                                ex.push(("!wz", f0v[0])); ex.push(("!za", f0v[1])); ex.push(("!za2", za2)); ex.push(("!k0", k0t));
                                                let (_, m0, _) = self.eq_ends(f0v[0])?; let (_, mz, _) = self.eq_ends(za2)?;
                                                ex.push(("!m0", m0)); ex.push(("!mz", mz));
                                                { let (_, _, xx1) = self.eq_ends(f0v[0])?; ex.push(("!x1", xx1)); let tk = self.infer(k0t)?; if let Ty::Arr(_, _, lt) = self.st.tyd(tk).clone() { ex.insert(0, ("Lt", lt)); } ex.push(("!G", gg)); }
                                                ex.push(("U", uu));
                                                ex.retain(|x| !x.0.starts_with('K'));
                                                let e20 = self.rt_gen_auto(lhs, rest0, &ex).map_err(|e| format!("[E20] {}", e.chars().take(600).collect::<String>()))?;
                                                eprintln!("OTK: split E20 ok");
                                                let nat = self.rt_nat_tail(x1, e19, e20).map_err(|e| format!("[NAT] {}", e.chars().take(600).collect::<String>()))?;
                                                let Tm::Coh(_, kna) = self.st.tmd(knid).clone() else { return Err("KN".into()) };
                                                let c1 = self.rt_hcong(knid, kna.len() - 3, nat)?;
                                                eprintln!("OTK: split NAT ok");
                                                let _ = (knb_, kfb0);
                                                self.slots.insert("NS_C1", c1); self.slots.insert("NS_Y1", y1); self.slots.insert("NS_KFB0", kfb0);
                                                let (_, _, kmt) = self.eq_ends(c1)?;
                                                let (tt, kgbl) = self.etr_parts(kmt)?;
                                                let (t4, c5) = self.etr_parts(tt)?;
                                                let (t3, c4s) = self.etr_parts(t4)?;
                                                let (aa, c3) = self.etr_parts(t3)?;
                                                let bb = self.mf_etr(c4s, c5)?;
                                                let (_, s3, _) = self.eq_ends(c3)?;
                                                let Tm::Coh(_, s3a) = self.st.tmd(s3).clone() else { return Err("c3".into()) };
                                                let e19s = *s3a.last().unwrap();
                                                let bi = self.interval()?;
                                                let ku = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
                                                let ups_: Vec<TmId> = (1..=3).map(|x| self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]))).collect();
                                                let mut base: Vec<(String, TmId)> = vec![];
                                                for (i, x) in found.iter().enumerate() { base.push((format!("K{}", i + 10), *x)); }
                                                for (n_, t) in [("K", ku), ("z0", ups_[0]), ("z1", ups_[1]), ("zi", ups_[2])] { if !base.iter().any(|e| e.1 == t) { base.push((n_.to_string(), t)); } }
                                                let filt = |ck: &mut Checker, l: TmId, r: TmId, ex: &Vec<(String, TmId)>| -> Vec<(String, TmId)> {
                                                    let forced: std::collections::HashSet<TmId> = ex.iter().filter(|x| x.0.starts_with('!') || x.0.starts_with('+')).map(|x| x.1).collect();
                                                    let mut occ = std::collections::HashSet::new(); let mut st = vec![l, r];
                                                    while let Some(t) = st.pop() { if !occ.insert(t) { continue; } if let Ok(ty) = ck.infer(t) { let mut ws = vec![]; ck.tms_in_ty_c(ty, &mut ws); st.extend(ws); } if forced.contains(&t) { continue; } match ck.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} } }
                                                    ex.iter().filter(|x| occ.contains(&x.1) || x.0.starts_with("!UT") || x.0.starts_with("!Y")).cloned().collect()
                                                };
                                                let run = |ck: &mut Checker, tag: &str, l: TmId, r: TmId, ex: Vec<(String, TmId)>| -> R<TmId> {
                                                    let ex = filt(ck, l, r, &ex);
                                                    let exr: Vec<(&str, TmId)> = ex.iter().map(|(n, t)| (n.as_str(), *t)).collect();
                                                    if std::env::var("KNS_FULL").map(|x| x == tag).unwrap_or(false) { crate::check::PP_FULL.store(true, std::sync::atomic::Ordering::Relaxed); }
                                                    let rr_ = ck.rt_gen_auto(l, r, &exr);
                                                    crate::check::PP_FULL.store(false, std::sync::atomic::Ordering::Relaxed);
                                                    if let Err(e) = &rr_ { if std::env::var("KNS_FULL").map(|x| x == tag).unwrap_or(false) { let _ = std::fs::write("/tmp/knsfull.txt", e); } }
                                                    match rr_ { Ok(g) => { ck.infer(g)?; eprintln!("OTK: split {} ok", tag); Ok(g) } Err(e) => { let i = e.rfind("]:").unwrap_or(0); eprintln!("OTK: split {} failed: {} … {}", tag, e.chars().take(300).collect::<String>(), &e[i..]); Err(format!("{} failed", tag)) } }
                                                };
                                                let kat: Vec<(String, TmId)> = at.iter().filter(|(n, _)| n.starts_with('W') || ["L", "S", "!k0", "U", "B", "p", "c"].contains(&n.as_str())).cloned().collect();
                                                let mut exc = base.clone();
                                                if crate::elab::kenv("KNS_EXC_ARGS").is_ok() {
                                                    let Tm::Coh(_, kfa_) = self.st.tmd(kfp).clone() else { return Err("KN′".into()) };
                                                    let sv = at.iter().find(|x| x.0 == "S").map(|x| x.1); let uv = at.iter().find(|x| x.0 == "U").map(|x| x.1);
                                                    for (i, &x) in kfa_.iter().enumerate() {
                                                        if exc.iter().any(|e| e.1 == x) { continue; }
                                                        let ty = self.infer(x)?;
                                                        if matches!(self.st.tyd(ty), Ty::Star) || Some(x) == sv || Some(x) == uv { exc.push((format!("F{}", i), x)); } else { exc.push((format!("!f{}", i), x)); }
                                                    }
                                                } else { exc.extend(kat.iter().cloned()); }
                                                eprintln!("OTK: split e19s = {}\nOTK: split ee = {}", self.ppr(e19s).chars().take(600).collect::<String>(), self.ppr(ee).chars().take(600).collect::<String>());
                                                let exe: Vec<(String, TmId)> = kat.iter().filter(|x| x.0 != "c").cloned().collect();
                                                let eps = run(self, "eps", e19s, ee, exe)?;
                                                let epsw = |ck: &mut Checker, m: TmId| -> R<TmId> { let t = ck.mf_etr(m, e19s)?; let Tm::Coh(_, ta) = ck.st.tmd(t).clone() else { return Err("epsw".into()) }; ck.rt_hcong(t, ta.len() - 1, eps) };
                                                let (_, kf0, _) = self.eq_ends(cym)?;
                                                let (_, _, n0) = self.eq_ends(y1)?;
                                                let epm = epsw(self, kf0)?;
                                                let epn = epsw(self, n0)?;
                                                let k0v = at.iter().find(|x| x.0 == "!k0").map(|x| x.1);
                                                let mut ex1: Vec<(String, TmId)> = if std::env::var("KNS_H1_EXC").is_ok() { exc.iter().filter(|x| std::env::var("KNS_KEEPK0").is_ok() || Some(x.1) != k0v).cloned().collect() } else {
                                                    let mut v = base.clone(); for x in at.iter() { if x.0 == "S" || x.0 == "U" { v.push(x.clone()); } } v };
                                                let h1r = self.mf_etr(aa, epm)?;
                                                let mut h1f: Vec<(String, TmId)> = vec![];
                                                let mut h1bf: Vec<(String, TmId)> = vec![];
                                                if std::env::var("KNS_TREE").is_ok() { eprintln!("OTK: split PA = {}", self.abc_dtree(pp, 3).chars().take(3000).collect::<String>()); eprintln!("OTK: split AA = {}", self.abc_dtree(aa, 3).chars().take(3000).collect::<String>()); eprintln!("OTK: split EPM = {}", self.abc_dtree(epm, 3).chars().take(1500).collect::<String>()); }
                                                if std::env::var("KNS_TLK").is_ok() {
                                                    let had = std::env::var("KAC_LT").is_ok(); std::env::set_var("KAC_LT", "1"); std::env::set_var("KARRU_OFF", "1"); std::env::set_var("KTLK_RAW", "1");
                                                    let u = self.abc_arru_solved_at(&[pp, h1r], None);
                                                    if !had { std::env::remove_var("KAC_LT"); } std::env::remove_var("KARRU_OFF"); std::env::remove_var("KTLK_RAW");
                                                    for (n_, t_) in u?.into_iter() { eprintln!("OTK: split tlk atom {}", n_); h1bf.push((format!("!Y{}", &n_[1..]), t_)); }
                                                }
                                                if let Ok(pfx) = std::env::var("KNS_ARRY") {
                                                    // the arrunit's Aks at its ends (solved), for the arrunits at p = pfx
                                                    let mut st = vec![pp, h1r]; let mut sn = std::collections::HashSet::new(); let mut us: Vec<Vec<TmId>> = vec![];
                                                    while let Some(x) = st.pop() {
                                                        if !sn.insert(x) { continue; }
                                                        if let Tm::Sg(SgK::ArrU(_), _, a) = self.st.tmd(x).clone() { if a.len() >= 7 && self.ppr(a[0]) == pfx { let v = a[..7].to_vec(); if !us.contains(&v) { us.push(v); } } }
                                                        if let Ok(t) = self.infer(x) { let mut ws = vec![]; self.tms_in_ty_c(t, &mut ws); st.extend(ws); }
                                                        match self.st.tmd(x).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
                                                    }
                                                    let es: Vec<usize> = std::env::var("KNS_ARRY_E").unwrap_or("0,1".into()).split(',').filter_map(|x| x.parse().ok()).collect();
                                                    for (j, a2) in us.iter().enumerate() {
                                                        eprintln!("OTK: split arrunit {} c = {}", j, self.ppr(a2[3]).chars().take(120).collect::<String>());
                                                        if let Ok(o) = std::env::var("KNS_ARRY_ONLY") { if !o.split(',').any(|x| x == j.to_string()) { continue; } }
                                                        for &e in es.iter() {
                                                            let ak = self.arr_ak_at(a2[0], a2[1], a2[2], a2[3], a2[4], a2[5], a2[6], e)?;
                                                            let (sx, stt) = self.rt_aks(ak)?;
                                                            h1bf.push((format!("!YS{}_{}", j, e), sx)); h1bf.push((format!("!YT{}_{}", j, e), stt));
                                                        }
                                                        if std::env::var("KNS_ARRY_I").is_ok() { let ai = self.rt_ai_at(a2[0], a2[1], a2[2], a2[3], a2[4], a2[5], a2[6])?; let (sx, stt) = self.rt_aks(ai)?; h1bf.push((format!("!YS{}_i", j), sx)); h1bf.push((format!("!YT{}_i", j), stt)); }
                                                    }
                                                }
                                                if std::env::var("KNS_LEAF").is_ok() {
                                                    // the leaf factors of the etr chains in PA and A (not ε's pieces), named whole
                                                    let mut st = vec![pp, aa]; let mut sn = std::collections::HashSet::new(); let mut leaves: Vec<TmId> = vec![];
                                                    while let Some(t) = st.pop() {
                                                        if !sn.insert(t) { continue; }
                                                        if self.ppr(t).starts_with("etr") { let mut fs = vec![]; self.abc_etr_factors(t, &mut fs); for f in fs { if !self.ppr(f).starts_with("etr") { if !leaves.contains(&f) { leaves.push(f); } } } if std::env::var("KNS_LEAF_TOP").is_ok() { continue; } }
                                                        if let Tm::Coh(_, a) = self.st.tmd(t).clone() { st.extend(a); }
                                                    }
                                                    let sk: Vec<String> = std::env::var("KNS_LEAF_SKIP").unwrap_or("unit,refl,esym[".into()).split(',').map(|x| x.to_string()).collect();
                                                    let mut k = 0;
                                                    for f in leaves {
                                                        let Ok((_, fx, fy)) = self.eq_ends(f) else { continue };
                                                        if fx == fy || matches!(self.st.tmd(f), Tm::Var(_)) || ex1.iter().any(|e| e.1 == f) { continue; }
                                                        let d = self.abc_dtree(f, 2);
                                                        if sk.iter().any(|x| d.contains(x.as_str()) || self.ppr(f).starts_with(x.as_str())) { continue; }
                                                        if std::env::var("KNS_LEAF_DBG").is_ok() { eprintln!("OTK: split leaf L{} = {}", k, d.chars().take(150).collect::<String>()); }
                                                        h1f.push((format!("{}L{}", std::env::var("KNS_LEAF_P").unwrap_or("!".into()), k), f)); k += 1;
                                                    }
                                                }
                                                if std::env::var("KNS_KF").is_ok() {
                                                    // PA's etr factors, each forced whole (as end 0's kf factors of KM₀)
                                                    if std::env::var("KNS_KF_EPS").is_ok() { h1f.push(("!EPS".into(), eps)); }
                                                    if std::env::var("KNS_KF_E19").is_ok() { h1f.push(("!E19".into(), e19s)); }
                                                    if std::env::var("KNS_KF_E19T").is_ok() {
                                                        // terms whose type mentions e19s, other than through the given atoms, are named whole
                                                        let mut st = vec![pp, h1r]; let mut sn = std::collections::HashSet::new(); let mut k = 0;
                                                        while let Some(t) = st.pop() {
                                                            if !sn.insert(t) || t == eps || t == e19s || t == ee { continue; }
                                                            if let Ok(ty) = self.infer(t) { let mut ws = vec![]; self.tms_in_ty_c(ty, &mut ws);
                                                                let deep = { let mut s2 = ws.clone(); let mut n2 = std::collections::HashSet::new(); let mut hit = false; while let Some(w) = s2.pop() { if w == e19s { hit = true; break; } if w == ee || !n2.insert(w) { continue; } if let Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) = self.st.tmd(w).clone() { s2.extend(a); } } hit };
                                                                if deep && matches!(self.st.tyd(ty), Ty::Eqv(..)) { eprintln!("OTK: split H1 E19T{} = {}", k, self.abc_dtree(t, 3).chars().take(160).collect::<String>()); h1f.push((format!("!E19T{}", k), t)); k += 1; continue; } }
                                                            match self.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
                                                        }
                                                    }
                                                    let roots: Vec<TmId> = if std::env::var("KNS_KF_AA").is_ok() { vec![pp, aa] } else { vec![pp] };
                                                    for (ri, root) in roots.iter().enumerate() {
                                                        let he = match self.st.tmd(*root) { Tm::Coh(h, _) => *h, _ => continue };
                                                        let mut fs = vec![]; let mut st = vec![*root];
                                                        while let Some(t) = st.pop() { let ise = matches!(self.st.tmd(t), Tm::Coh(h, _) if *h == he); if ise { let (a, b) = self.etr_parts(t)?; st.push(b); st.push(a); } else { fs.push(t) } }
                                                        for (i, f) in fs.iter().enumerate() {
                                                            let (_, fx, fy) = self.eq_ends(*f)?;
                                                            if fx == fy || (*f == ee && std::env::var("KNS_KF_EE").is_err()) || ex1.iter().any(|e| e.1 == *f) || matches!(self.st.tmd(*f), Tm::Var(_)) { continue; }
                                                            if let Ok(skip) = std::env::var("KNS_KF_SKIP") { if skip.split(',').any(|x| x == format!("{}_{}", ri, i)) { continue; } }
                                                            eprintln!("OTK: split H1 kf{}_{} = {}", ri, i, self.abc_dtree(*f, 3).chars().take(200).collect::<String>());
                                                            h1f.push((format!("!kf{}_{}", ri, i), *f));
                                                        }
                                                    }
                                                }
                                                if std::env::var("KNS_ARRU").is_ok() { let had = std::env::var("KAC_LT").is_ok(); std::env::set_var("KAC_LT", "1"); let u = self.abc_arru_solved_at(&[pp, h1r], None); if !had { std::env::remove_var("KAC_LT"); } let u = u?; eprintln!("OTK: split arru atoms {}", u.len()); h1f.extend(u); }
                                                if let Ok(pat) = std::env::var("KNS_H1_F") {
                                                    let mut st = vec![pp, h1r]; let mut sn = std::collections::HashSet::new(); let mut k = 0;
                                                    while let Some(t) = st.pop() {
                                                        if !sn.insert(t) { continue; }
                                                        if let Ok(ty) = self.infer(t) { let mut ws = vec![]; self.tms_in_ty_c(ty, &mut ws); st.extend(ws);
                                                            if let Ok((_, _, r_)) = self.eq_ends(t) { let rp = self.ppr(r_); if { let tp = self.ppr(t); pat.split(";;").any(|q| { let mut it = q.splitn(2, "@@"); let a = it.next().unwrap_or(""); let b = it.next().unwrap_or(""); tp.starts_with(a) && rp.starts_with(b) }) } && !ex1.iter().any(|e| e.1 == t) && !h1f.iter().any(|e: &(String, TmId)| e.1 == t) { eprintln!("OTK: split H1 force {} : … == {}", self.ppr(t).chars().take(80).collect::<String>(), rp.chars().take(80).collect::<String>()); h1f.push((format!("!HF{}", k), t)); k += 1; } } }
                                                        match self.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
                                                    }
                                                }
                                                if std::env::var("KNS_CLOSE").is_ok() {
                                                    // a coherence whose type recomputes a forced composite, other than as its argument, is named whole too
                                                    let fz: Vec<TmId> = h1f.iter().filter(|x| x.0.starts_with('!') || x.0.starts_with('+')).map(|x| x.1).filter(|t| matches!(self.st.tmd(*t), Tm::Coh(..))).collect();
                                                    let mut st = vec![pp, h1r]; let mut sn = std::collections::HashSet::new(); let mut k = 0;
                                                    while let Some(t) = st.pop() {
                                                        if !sn.insert(t) || fz.contains(&t) || h1f.iter().any(|e| e.1 == t) { continue; }
                                                        if let Ok(ty) = self.infer(t) { let mut ws = vec![]; self.tms_in_ty_c(ty, &mut ws); st.extend(ws); }
                                                        let a = match self.st.tmd(t).clone() { Tm::Coh(_, a) => a, Tm::Sg(_, _, a) | Tm::MM(_, a) => { st.extend(a); continue } _ => continue };
                                                        if let Ok(ty) = self.infer(t) {
                                                            let mut ws = vec![]; self.tms_in_ty_c(ty, &mut ws);
                                                            let mut s2 = ws; let mut n2 = std::collections::HashSet::new(); let mut hit = None;
                                                            while let Some(w) = s2.pop() { if fz.contains(&w) { hit = Some(w); break; } if !n2.insert(w) { continue; } if let Tm::Sg(_, _, b) | Tm::Coh(_, b) | Tm::MM(_, b) = self.st.tmd(w).clone() { s2.extend(b); } }
                                                            if std::env::var("KNS_CLOSE_DBG").map(|x| self.ppr(t).starts_with(&x)).unwrap_or(false) { eprintln!("OTK: close dbg {} hit {:?}", self.ppr(t).chars().take(60).collect::<String>(), hit.map(|w| self.abc_dtree(w, 2).chars().take(80).collect::<String>())); }
                                                            let pfx_hit = std::env::var("KNS_CLOSE_PFX").map(|x| { let tp = self.ppr(t); x.split(',').any(|q| tp.starts_with(q)) }).unwrap_or(false);
                                                            if pfx_hit && hit.is_some() { eprintln!("OTK: split close C{} = {}", k, self.abc_dtree(t, 2).chars().take(150).collect::<String>()); h1f.push((format!("!C{}", k), t)); k += 1; continue; }
                                                            if std::env::var("KNS_CLOSE_PFX").is_ok() { st.extend(a); continue; }
                                                            if let Some(w) = hit { let inside = { let mut s3 = a.clone(); let mut n3 = std::collections::HashSet::new(); let mut f = false; while let Some(x) = s3.pop() { if x == w { f = true; break; } if !n3.insert(x) { continue; } if let Tm::Sg(_, _, b) | Tm::Coh(_, b) | Tm::MM(_, b) = self.st.tmd(x).clone() { s3.extend(b); } } f }; if !inside && matches!(self.st.tyd(ty), Ty::Eqv(..)) && t != pp && t != h1r {
                                                                eprintln!("OTK: split close C{} = {}", k, self.abc_dtree(t, 2).chars().take(150).collect::<String>()); h1f.push((format!("!C{}", k), t)); k += 1; continue; } }
                                                        }
                                                        st.extend(a);
                                                    }
                                                }
                                                let h1 = run(self, "H1", pp, h1r, { let mut v = ex1.clone(); v.extend(h1f.iter().cloned()); v });
                                                if std::env::var("KNS_H1_J").is_ok() {
                                                    let mut st = vec![pp, h1r]; let mut sn = std::collections::HashSet::new(); let mut pqs: Vec<Vec<TmId>> = vec![];
                                                    while let Some(x) = st.pop() {
                                                        if !sn.insert(x) { continue; }
                                                        if let Tm::Sg(SgK::ArrU(_), _, a) = self.st.tmd(x).clone() { let v = a[..3].to_vec(); if !pqs.contains(&v) { pqs.push(v); } }
                                                        if let Ok(t) = self.infer(x) { let mut ws = vec![]; self.tms_in_ty_c(t, &mut ws); st.extend(ws); }
                                                        match self.st.tmd(x).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
                                                    }
                                                    let mut v = ex1.clone(); v.extend(h1f.iter().cloned());
                                                    let v = filt(self, pp, h1r, &v);
                                                    let exr: Vec<(&str, TmId)> = v.iter().map(|(a, b)| (a.as_str(), *b)).collect();
                                                    for (i, pq) in pqs.iter().enumerate() {
                                                        eprintln!("OTK: split H1 J at arrunit {} p = {}", i, self.ppr(pq[0]).chars().take(80).collect::<String>());
                                                        match self.rt_jarr_base(pp, h1r, pq[0], pq[1], pq[2], &exr) { Ok(_) => eprintln!("OTK: split H1 J base {} ok", i), Err(e) => { let k = e.rfind("]:").unwrap_or(0); eprintln!("OTK: split H1 J base {} failed: {} … {}", i, e.chars().take(200).collect::<String>(), &e[k..]) } }
                                                    }
                                                }
                                                let hk = hcw(self, kfb0, ee)?;
                                                let h2l = { let t = self.mf_etr(hk, r0)?; self.mf_etr(epn, t)? };
                                                let h2r = self.mf_etr(bb, kgbl)?;
                                                let mut ex2h = ex1.clone();
                                                { let Tm::Coh(_, ga) = self.st.tmd(kgbl).clone() else { return Err("KNB".into()) };
                                                  for (jj, &x) in ga.iter().enumerate() { if ex2h.iter().any(|e| e.1 == x) { continue; } let ty = self.infer(x)?; if matches!(self.st.tyd(ty), Ty::Star) { ex2h.push((format!("O{}", jj), x)); } else if !matches!(self.st.tmd(x), Tm::Var(_)) { ex2h.push((format!("!g{}", jj), x)); } } }
                                                let h2 = run(self, "H2", h2l, h2r, ex2h.clone());
                                                if crate::elab::kenv("KNS_LKF").is_ok() {
                                                    // as end 0's KM₀: LK's etr factors, with their ends, named whole
                                                    let (_, kfz, _) = self.eq_ends(cym)?;
                                                    if let Tm::Coh(he, _) = self.st.tmd(kfz).clone() {
                                                        let mut kf0 = vec![]; let mut st = vec![kfz];
                                                        while let Some(t) = st.pop() { let ise = matches!(self.st.tmd(t), Tm::Coh(h, _) if *h == he); if ise { let (a, b) = self.etr_parts(t)?; st.push(b); st.push(a); } else { kf0.push(t) } }
                                                        for (i, f) in kf0.iter().enumerate() {
                                                            let (_, fx, fy) = self.eq_ends(*f)?;
                                                            if !(i + 1 < kf0.len() && fx != fy && !ex2h.iter().any(|e| e.1 == *f)) { continue; }
                                                            let nlast = kf0.len() - 2;
                                                            for (k_, e) in [("s", fx), ("t", fy)] { if i == nlast && k_ == "t" { continue; } if std::env::var("KNS_LKF_SKIPE").unwrap_or_default().split(',').any(|x| x == format!("{}{}", i, k_)) { continue; } if !matches!(self.st.tmd(e), Tm::Var(_)) && !ex2h.iter().any(|q| q.1 == e) { ex2h.push((format!("!kf{}{}", i, k_), e)); } }
                                                            eprintln!("OTK: split LK factor {} = {}", i, self.abc_dtree(*f, 2).chars().take(120).collect::<String>());
                                                            ex2h.push((format!("!kf{}", i), *f));
                                                        }
                                                    }
                                                }
                                                let h1 = if h1.is_err() { run(self, "H1b", pp, h1r, { let unf: Vec<String> = std::env::var("KNS_H1B_UNF").unwrap_or_default().split(',').map(|x| format!("!g{}", x)).collect(); let dropg: Vec<String> = crate::elab::kenv("KNS_H1B_DROPG").unwrap_or_default().split(',').map(|x| x.to_string()).collect(); let mut v: Vec<(String, TmId)> = ex2h.iter().filter(|x| !dropg.contains(&x.0)).map(|x| if unf.contains(&x.0) { (format!("V{}", &x.0[2..]), x.1) } else { x.clone() }).collect(); v.extend(h1f.iter().cloned()); v.extend(h1bf.iter().cloned()); v }) } else { h1 };
                                                if std::env::var("KNS_H1B_J").is_ok() && h1.is_err() {
                                                    let mut st = vec![pp, h1r]; let mut sn = std::collections::HashSet::new(); let mut pqs: Vec<Vec<TmId>> = vec![];
                                                    while let Some(x) = st.pop() {
                                                        if !sn.insert(x) { continue; }
                                                        if let Tm::Sg(SgK::ArrU(_), _, a) = self.st.tmd(x).clone() { let v = a[..3].to_vec(); if !pqs.contains(&v) { pqs.push(v); } }
                                                        if let Ok(t) = self.infer(x) { let mut ws = vec![]; self.tms_in_ty_c(t, &mut ws); st.extend(ws); }
                                                        match self.st.tmd(x).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
                                                    }
                                                    let drop: Vec<String> = std::env::var("KNS_H1B_DROP").unwrap_or_default().split(',').map(|x| x.to_string()).collect();
                                                    let mut v: Vec<(String, TmId)> = ex2h.iter().filter(|x| !drop.contains(&x.0)).cloned().collect(); v.extend(h1f.iter().cloned());
                                                    let v = filt(self, pp, h1r, &v);
                                                    let exr: Vec<(&str, TmId)> = v.iter().map(|(a, b)| (a.as_str(), *b)).collect();
                                                    for (i, pq) in pqs.iter().enumerate() {
                                                        if self.ppr(pq[0]) != "u1y" { continue; }
                                                        match self.rt_jarr_base(pp, h1r, pq[0], pq[1], pq[2], &exr) { Ok(_) => eprintln!("OTK: split H1b J base {} ok", i), Err(e) => { let k = e.rfind("]:").unwrap_or(0); eprintln!("OTK: split H1b J base {} failed: {} … {}", i, e.chars().take(200).collect::<String>(), &e[k..]) } }
                                                    }
                                                }
                                                let hx = hcw(self, y1, ee)?;
                                                let dl = self.mf_etr(epm, hx)?;
                                                let dr = self.mf_etr(c3, epn)?;
                                                let mut exd = kat.clone(); exd.push(("+X0".into(), y1));
                                                let d = run(self, "D", dl, dr, exd.clone());
                                                ex1.clear();
                                                let _ = bb;
                                                let (h1, h2, d) = (h1?, h2?, d?);
                                                let wl = |ck: &mut Checker, pp_: TmId, l: TmId| -> R<TmId> { let (_, ls, _) = ck.eq_ends(l)?; let t = ck.mf_etr(pp_, ls)?; let Tm::Coh(_, ta) = ck.st.tmd(t).clone() else { return Err("wl".into()) }; ck.rt_hcong(t, ta.len() - 1, l) };
                                                let wr = |ck: &mut Checker, l: TmId, q: TmId| -> R<TmId> { let (_, ls, _) = ck.eq_ends(l)?; let t = ck.mf_etr(ls, q)?; let Tm::Coh(_, ta) = ck.st.tmd(t).clone() else { return Err("wr".into()) }; ck.rt_hcong(t, ta.len() - 3, l) };
                                                let pg = |ck: &mut Checker, tag: &str, l: TmId, r: TmId, at: &[(&str, TmId)]| -> R<TmId> {
                                                    let mut ex: Vec<(String, TmId)> = kat.clone();
                                                    ex.extend(at.iter().map(|(n, t)| (format!("+{}", n), *t)));
                                                    let ex = filt(ck, l, r, &ex);
                                                    let exr: Vec<(&str, TmId)> = ex.iter().map(|(n, t)| (n.as_str(), *t)).collect();
                                                    match ck.rt_gen_k(None, l, r, &exr) { Ok(g) => { ck.infer(g)?; eprintln!("OTK: split {} ok", tag); Ok(g) } Err(e) => { let i = e.rfind("]:").unwrap_or(0); eprintln!("OTK: split {} failed: {} … {}", tag, e.chars().take(300).collect::<String>(), &e[i..]); Err(format!("{} failed", tag)) } }
                                                };
                                                let hx = hcw(self, y1, ee)?;
                                                let hk = hcw(self, kfb0, ee)?;
                                                let hxk = self.mf_etr(hx, hk)?;
                                                let ff = pg(self, "F", hcx, hxk, &[("X0", y1), ("KGB0", kfb0)])?;
                                                let s1 = gc;
                                                let s2 = { let t = wr(self, ff, r0)?; wl(self, pp, t)? };
                                                let hxkr = self.mf_etr(hxk, r0)?;
                                                let s3 = wr(self, h1, hxkr)?;
                                                let (_, _, s3r) = self.eq_ends(s3)?;
                                                let ex_ = self.mf_etr(epm, hx)?; let kr = self.mf_etr(hk, r0)?; let rr_ = self.mf_etr(ex_, kr)?; let g1r = self.mf_etr(aa, rr_)?;
                                                let s4 = pg(self, "G1", s3r, g1r, &[("A", aa), ("eM", epm), ("hX", hx), ("hK", hk), ("R0", r0)])?;
                                                let s5 = { let t = wr(self, d, kr)?; wl(self, aa, t)? };
                                                let (_, _, s5r) = self.eq_ends(s5)?;
                                                let nk = self.mf_etr(epn, kr)?; let cn = self.mf_etr(c3, nk)?; let g2r = self.mf_etr(aa, cn)?;
                                                let s6 = pg(self, "G2", s5r, g2r, &[("A", aa), ("c3", c3), ("eN", epn), ("hK", hk), ("R0", r0)])?;
                                                let s7 = { let t = wl(self, c3, h2)?; wl(self, aa, t)? };
                                                let (_, _, s7r) = self.eq_ends(s7)?;
                                                let (c1_, c2_) = self.etr_parts(aa)?;
                                                let s8 = pg(self, "G3", s7r, kmt, &[("c1", c1_), ("c2", c2_), ("c3", c3), ("c4", c4s), ("c5", c5), ("KGB", kgbl)])?;
                                                let tot = self.mf_chain(vec![s1, s2, s3, s4, s5, s6, s7, s8])?;
                                                let c1s = self.mf_esym(c1)?;
                                                let fin = self.mf_etr(tot, c1s)?;
                                                let tf = self.infer(fin)?;
                                                eprintln!("OTK: split KN′ ≡ IKA;KNB ok ({})", self.pp_ty(tf).len());
                                                self.slots.insert(slot, fin);
                                                self.slots.insert("NS_GC", gc); self.slots.insert("NS_R0", r0); self.slots.insert("NS_EE", ee);
                                                Ok(())
    }
}

impl Checker {
    /// an ≡ chain's etr tree, the given cells kept whole
    fn abc_etree_stop(&mut self, t: TmId, stop: &[TmId], out: &mut Vec<TmId>) -> crate::acrt::VT {
        use crate::acrt::VT;
        if !stop.contains(&t) && self.ppr(t).starts_with("etr") { if let Ok((a, b)) = self.etr_parts(t) { let x = self.abc_etree_stop(a, stop, out); let y = self.abc_etree_stop(b, stop, out); return VT::c2(x, y); } }
        out.push(t);
        VT::L(out.len() - 1)
    }

    /// right-nested tree over leaves i..j
    pub(crate) fn abc_vt_right(i: usize, j: usize) -> crate::acrt::VT {
        use crate::acrt::VT;
        if i + 1 >= j { VT::L(i) } else { VT::c2(VT::L(i), Self::abc_vt_right(i + 1, j)) }
    }

    /// junction 2-cells of a chain's leaves: D₀ = source of the first, Dᵢ = target of the i-th
    fn abc_junctions(&mut self, ls: &[TmId]) -> R<Vec<TmId>> {
        let mut d = vec![];
        let (_, a, _) = self.eq_ends(ls[0])?; d.push(a);
        for l in ls { let (_, _, b) = self.eq_ends(*l)?; d.push(b); }
        Ok(d)
    }

    /// t (an ≡ chain of 3-cells between parallel 2-cells) ≡ its leaves bracketed as `target`;
    /// a generic coherence with the leaves and junctions as variables
    pub(crate) fn abc_reassoc(&mut self, t: TmId, stop: &[TmId], target: &crate::acrt::VT) -> R<TmId> {
        let mut ls = vec![]; let src = self.abc_etree_stop(t, stop, &mut ls);
        let n = ls.len();
        let d = self.abc_junctions(&ls)?;
        let (mt, n0, n1) = self.cell_of(d[0])?;
        let (_, p, q) = self.arr_parts(mt, "reassoc")?;
        let key = format!("abc_reassoc_{}_{}", src.key(), target.key());
        let (s2, t2) = (src.clone(), target.clone());
        let hd = self.mf_head(&key, &mut |ck, gn| {
            let st = ck.st.star;
            let p = gn.v(ck, "P", st); let q = gn.v(ck, "Q", st);
            let mt = ck.st.arr(st, p, q);
            let n0 = gn.v(ck, "n0", mt); let n1 = gn.v(ck, "n1", mt);
            let dt = ck.st.arr(mt, n0, n1);
            let mut dv = vec![gn.v(ck, "D0", dt)];
            let mut fv = vec![];
            for i in 1..=n { let x = gn.v(ck, &format!("D{}", i), dt); let ty = ck.eqv_of(dv[i - 1], x)?; fv.push(gn.v(ck, &format!("f{}", i), ty)); dv.push(x); }
            let l = ck.abc_etree_build(&s2, &fv)?;
            let r = ck.abc_etree_build(&t2, &fv)?;
            ck.eqv_of(l, r)
        })?;
        let mut args = vec![p, q, n0, n1, d[0]];
        for i in 1..=n { args.push(d[i]); args.push(ls[i - 1]); }
        let g = self.coh_at(hd, args)?;
        let (_, l, _) = self.eq_ends(g)?;
        if l != t { return Err("reassoc: generic lhs differs".into()); }
        Ok(g)
    }

    /// evcr(w, t) ≡ evcr(w, l₁) ; … ; evcr(w, lₙ) (mf_chain), t's etr tree with the stop cells whole
    pub(crate) fn abc_evcr_dist(&mut self, w: TmId, t: TmId, stop: &[TmId]) -> R<TmId> {
        let mut ls = vec![]; let src = self.abc_etree_stop(t, stop, &mut ls);
        let n = ls.len();
        let d = self.abc_junctions(&ls)?;
        let (wt, m0, m1) = self.cell_of(w)?;
        let (_, p, q) = self.arr_parts(wt, "evcr dist")?;
        let (_, _, m2) = self.cell_of(d[0])?;
        let key = format!("abc_evcr_dist_{}", src.key());
        let s2 = src.clone();
        let hd = self.mf_head(&key, &mut |ck, gn| {
            let st = ck.st.star;
            let p = gn.v(ck, "P", st); let q = gn.v(ck, "Q", st);
            let mt = ck.st.arr(st, p, q);
            let m0 = gn.v(ck, "m0", mt); let m1 = gn.v(ck, "m1", mt);
            let wt = ck.st.arr(mt, m0, m1); let w = gn.v(ck, "w", wt);
            let m2 = gn.v(ck, "m2", mt);
            let dt = ck.st.arr(mt, m1, m2);
            let mut dv = vec![gn.v(ck, "D0", dt)];
            let mut fv = vec![];
            for i in 1..=n { let x = gn.v(ck, &format!("D{}", i), dt); let ty = ck.eqv_of(dv[i - 1], x)?; fv.push(gn.v(ck, &format!("f{}", i), ty)); dv.push(x); }
            let k = ck.abc_etree_build(&s2, &fv)?;
            let l = ck.evcr_at(w, k)?;
            let mut rs = vec![]; for f in &fv { rs.push(ck.evcr_at(w, *f)?); }
            let r = ck.mf_chain(rs)?;
            ck.eqv_of(l, r)
        })?;
        let mut args = vec![p, q, m0, m1, w, m2, d[0]];
        for i in 1..=n { args.push(d[i]); args.push(ls[i - 1]); }
        let g = self.coh_at(hd, args)?;
        let (_, l, _) = self.eq_ends(g)?;
        if l != self.evcr_at(w, t)? { return Err("evcr dist: generic lhs differs".into()); }
        Ok(g)
    }

    /// the strip atoms for a set of 3-cells: the objects, the 1-cell nodes and the 2-cell leaves
    /// (an |e| leaf by its ≡ when `abs_in`, a variable leaf renamed with '%')
    pub(crate) fn abc_strip_atoms(&mut self, fs: &[TmId], abs_in: bool) -> R<Vec<(String, TmId)>> {
        let mut lv = vec![];
        for f in fs { let (_, a, b) = self.eq_ends(*f)?; self.abc_leaves_stop(a, &[], &mut lv); self.abc_leaves_stop(b, &[], &mut lv); }
        let (mt, _, _) = self.cell_of(lv[0])?;
        let (_, pp_, qq_) = self.arr_parts(mt, "strip atoms")?;
        let mut ex: Vec<(String, TmId)> = vec![("P".into(), pp_), ("Q".into(), qq_)];
        let mut nodes: Vec<TmId> = vec![];
        for (i, &l) in lv.iter().enumerate() {
            let (_, x, y) = self.cell_of(l)?;
            for e in [x, y] { if !nodes.contains(&e) { nodes.push(e); ex.push((format!("!n{}", nodes.len() - 1), e)); } }
            let mut x = l;
            if abs_in && self.abc_hname(x).map(|h| h == "abs").unwrap_or(false) { if let Tm::Coh(_, xa) = self.st.tmd(x).clone() { x = *xa.last().unwrap(); while self.abc_hname(x).map(|h| h == "esym").unwrap_or(false) { let Tm::Coh(_, ea) = self.st.tmd(x).clone() else { break }; x = *ea.last().unwrap(); } } }
            let pf = if matches!(self.st.tmd(x), Tm::Var(_)) { "%" } else { "!" };
            if !ex.iter().any(|e| e.1 == x) { ex.push((format!("{}L{}", pf, i), x)); }
        }
        Ok(ex)
    }

    /// a rebracketing-like factor (same leaves on both ends) against rt_rebr over its leaves
    pub(crate) fn abc_rebr_norm(&mut self, f: TmId) -> R<(TmId, TmId)> {
        let (_, a, b) = self.eq_ends(f)?;
        let mut la = vec![]; let ta = self.abc_vtree_stop(a, &[], &mut la);
        let mut lb = vec![]; let tb = self.abc_vtree_stop(b, &[], &mut lb);
        if la != lb { return Err("rebr norm: leaves differ".into()); }
        let r = self.rt_rebr(&la, &ta, &tb)?;
        if r == f { let rf = self.refl_any(f)?; return Ok((rf, r)); }
        let ex = self.abc_strip_atoms(&[f], true)?;
        let exr: Vec<(&str, TmId)> = ex.iter().map(|(n, t)| (n.as_str(), *t)).collect();
        let g = self.rt_gen_auto(f, r, &exr)?;
        self.infer(g)?;
        Ok((g, r))
    }

    /// evcr(w, a) ; (evcr(w, b) ; (evcr(w, (a ; b)⁻¹ ; c⁻¹) ; r)) ≡ evcr(w, c⁻¹) ; r, a generic coherence
    /// (a, b, c and r's ends variables; b may be a loop)
    pub(crate) fn abc_evcr_cancel(&mut self, w: TmId, a: TmId, b: TmId, c: TmId, r: TmId) -> R<TmId> {
        let hd = self.mf_head("abc_evcr_cancel", &mut |ck, gn| {
            let st = ck.st.star;
            let p = gn.v(ck, "P", st); let q = gn.v(ck, "Q", st);
            let mt = ck.st.arr(st, p, q);
            let m0 = gn.v(ck, "m0", mt); let m1 = gn.v(ck, "m1", mt);
            let wt = ck.st.arr(mt, m0, m1); let w = gn.v(ck, "w", wt);
            let m2 = gn.v(ck, "m2", mt);
            let dt = ck.st.arr(mt, m1, m2);
            let d0 = gn.v(ck, "D0", dt); let d1 = gn.v(ck, "D1", dt);
            let t = ck.eqv_of(d0, d1)?; let a = gn.v(ck, "a", t);
            let d2 = gn.v(ck, "D2", dt);
            let t = ck.eqv_of(d1, d2)?; let b = gn.v(ck, "b", t);
            let d3 = gn.v(ck, "D3", dt);
            let t = ck.eqv_of(d3, d0)?; let c = gn.v(ck, "c", t);
            let et = ck.st.arr(mt, m0, m2); let e = gn.v(ck, "E", et);
            let wd3 = ck.vc(w, d3)?;
            let t = ck.eqv_of(wd3, e)?; let r = gn.v(ck, "r", t);
            let ab = ck.mf_etr(a, b)?; let abi = ck.mf_esym(ab)?; let ci = ck.mf_esym(c)?;
            let x3 = ck.mf_etr(abi, ci)?;
            let f3 = ck.evcr_at(w, x3)?; let f3r = ck.mf_etr(f3, r)?;
            let f2 = ck.evcr_at(w, b)?; let f2r = ck.mf_etr(f2, f3r)?;
            let f1 = ck.evcr_at(w, a)?; let l = ck.mf_etr(f1, f2r)?;
            let g = ck.evcr_at(w, ci)?; let rr = ck.mf_etr(g, r)?;
            ck.eqv_of(l, rr)
        })?;
        let (wt, m0, m1) = self.cell_of(w)?;
        let (_, p, q) = self.arr_parts(wt, "evcr cancel")?;
        let (_, d0, d1) = self.eq_ends(a)?;
        let (_, _, d2) = self.eq_ends(b)?;
        let (_, d3, _) = self.eq_ends(c)?;
        let (_, _, m2) = self.cell_of(d0)?;
        let (_, _, e) = self.eq_ends(r)?;
        self.coh_at(hd, vec![p, q, m0, m1, w, m2, d0, d1, a, d2, b, d3, c, e, r])
    }

    /// evcl(k, b) ≡ (evcl(k⁻¹, b))⁻¹, a generic coherence
    pub(crate) fn abc_evcl_inv(&mut self, k: TmId, b: TmId) -> R<TmId> {
        let hd = self.mf_head("abc_evcl_inv", &mut |ck, gn| {
            let st = ck.st.star;
            let p = gn.v(ck, "P", st); let q = gn.v(ck, "Q", st);
            let mt = ck.st.arr(st, p, q);
            let n0 = gn.v(ck, "n0", mt); let n1 = gn.v(ck, "n1", mt);
            let at = ck.st.arr(mt, n0, n1);
            let a = gn.v(ck, "a", at); let a2 = gn.v(ck, "a2", at);
            let kt = ck.eqv_of(a, a2)?; let k = gn.v(ck, "k", kt);
            let n2 = gn.v(ck, "n2", mt);
            let bt = ck.st.arr(mt, n1, n2); let b = gn.v(ck, "b", bt);
            let l = ck.evcl_at(k, b)?;
            let ki = ck.mf_esym(k)?; let x = ck.evcl_at(ki, b)?; let r = ck.mf_esym(x)?;
            ck.eqv_of(l, r)
        })?;
        let (_, a, a2) = self.eq_ends(k)?;
        let (at, n0, n1) = self.cell_of(a)?;
        let (_, p, q) = self.arr_parts(at, "evcl inv")?;
        let (_, _, n2) = self.cell_of(b)?;
        self.coh_at(hd, vec![p, q, n0, n1, a, a2, k, n2, b])
    }

    /// a chain whose leaves are eᵢ and eⱼ⁻¹ (the eᵢ a chain D₀ ≡ … ≡ Dₙ) against refl, when it is a loop
    /// that cancels by groupoid laws: a generic coherence over the eᵢ
    pub(crate) fn abc_cancel_refl(&mut self, t: TmId, es: &[TmId]) -> R<TmId> {
        let mut ls = vec![]; let tr = self.abc_etree_stop(t, &[], &mut ls);
        let mut map: Vec<(usize, bool)> = vec![];
        for l in &ls {
            let mut hit = None;
            for (k, e) in es.iter().enumerate() { if l == e { hit = Some((k, false)); break; } let ei = self.mf_esym(*e)?; if *l == ei { hit = Some((k, true)); break; } }
            map.push(hit.ok_or("cancel: a leaf is neither eᵢ nor eᵢ⁻¹")?);
        }
        let n = es.len();
        let d = self.abc_junctions(es)?;
        let (mt, n0, n1) = self.cell_of(d[0])?;
        let (_, p, q) = self.arr_parts(mt, "cancel")?;
        let (_, t0, _) = self.eq_ends(t)?;
        let di = d.iter().position(|x| *x == t0).ok_or("cancel: the loop's base is no junction")?;
        let key = format!("abc_cancel_refl_{}_{}_{}", tr.key(), map.iter().map(|(k, i)| format!("{}{}", k, if *i { "i" } else { "" })).collect::<Vec<_>>().join(","), di);
        let (tr2, map2) = (tr.clone(), map.clone());
        let hd = self.mf_head(&key, &mut |ck, gn| {
            let st = ck.st.star;
            let p = gn.v(ck, "P", st); let q = gn.v(ck, "Q", st);
            let mt = ck.st.arr(st, p, q);
            let n0 = gn.v(ck, "n0", mt); let n1 = gn.v(ck, "n1", mt);
            let dt = ck.st.arr(mt, n0, n1);
            let mut dv = vec![gn.v(ck, "D0", dt)];
            let mut ev = vec![];
            for i in 1..=n { let x = gn.v(ck, &format!("D{}", i), dt); let ty = ck.eqv_of(dv[i - 1], x)?; ev.push(gn.v(ck, &format!("e{}", i), ty)); dv.push(x); }
            let mut lt = vec![];
            for (k, inv) in &map2 { lt.push(if *inv { ck.mf_esym(ev[*k])? } else { ev[*k] }); }
            let l = ck.abc_etree_build(&tr2, &lt)?;
            let r = ck.refl_any(dv[di])?;
            ck.eqv_of(l, r)
        })?;
        let mut args = vec![p, q, n0, n1, d[0]];
        for i in 1..=n { args.push(d[i]); args.push(es[i - 1]); }
        let g = self.coh_at(hd, args)?;
        let (_, l, _) = self.eq_ends(g)?;
        if l != t { return Err("cancel: generic lhs differs".into()); }
        Ok(g)
    }

    /// OS_t's last step: E_t (rewritten) ≡ Ξ_P. f5's evcr(w, Y5) split around P2,
    /// the chain regrouped as (prefix ; evcr(w, P2)) ; suffix, Ξ_P as (x1 ; x2) ; (x3 ; x4 ; x5),
    /// then prefix ≡ x1 and suffix ≡ x3 ; x4 ; x5 by GEN
    pub(crate) fn abc_ot_final(&mut self, rw: TmId, exl: &[(String, TmId)]) -> R<TmId> {
        use crate::acrt::VT;
        let xip = *self.slots.get("XIP").ok_or("XIP")?;
        let (_, _, e2) = self.eq_ends(rw)?;
        let mut fe = vec![]; let _ = self.abc_etree_stop(e2, &[], &mut fe);
        let mut xe = vec![]; let _ = self.abc_etree_stop(xip, &[], &mut xe);
        if fe.len() != 12 || xe.len() != 5 { return Err(format!("OT final: {} / {} factors", fe.len(), xe.len())); }
        let a5 = match self.st.tmd(fe[4]) { Tm::Coh(_, a) => a.clone(), _ => return Err("f5".into()) };
        let (w, y5) = (a5[a5.len() - 5], a5[a5.len() - 1]);
        let ax2 = match self.st.tmd(xe[1]) { Tm::Coh(_, a) => a.clone(), _ => return Err("x2".into()) };
        let p2 = *ax2.last().unwrap();
        eprintln!("OT final: x2 is evcr(w, P2): {}", self.evcr_at(w, p2)? == xe[1]);
        let dist = self.abc_evcr_dist(w, y5, &[p2])?;
        self.infer(dist)?;
        eprintln!("OT final: f5 split around P2");
        let st1 = self.rt_rewrite(e2, dist)?;
        let e3 = self.eq_rhs_of(st1)?;
        let xp2 = self.evcr_at(w, p2)?;
        let mut le = vec![]; let _ = self.abc_etree_stop(e3, &[], &mut le);
        let mut j = le.iter().position(|x| *x == xp2).ok_or("OT final: evcr(w, P2) not a factor")?;
        let n = le.len();
        let tgt = VT::c2(VT::c2(Self::abc_vt_right(0, j), VT::L(j)), Self::abc_vt_right(j + 1, n));
        let re = self.abc_reassoc(e3, &[], &tgt)?;
        self.infer(re)?;
        let pre = self.abc_etree_build(&Self::abc_vt_right(0, j), &le[..j].to_vec())?;
        { let (_, _, r1) = self.eq_ends(re)?; let mut m = std::collections::HashMap::new(); let c1 = self.rt_contains_pub(r1, pre, &mut m); eprintln!("OT final: regrouped has prefix {}", c1); }
        let suf = { let v = le[j + 1..].to_vec(); let m = v.len(); self.abc_etree_build(&Self::abc_vt_right(0, m), &v)? };
        eprintln!("OT final: E_t regrouped ({} factors, P2 at {})", n, j);
        let xt = VT::c2(VT::c2(VT::L(0), VT::L(1)), Self::abc_vt_right(2, 5));
        let rx = self.abc_reassoc(xip, &[], &xt)?;
        self.infer(rx)?;
        let xsuf = { let v = xe[2..].to_vec(); let m = v.len(); self.abc_etree_build(&Self::abc_vt_right(0, m), &v)? };
        // prefix ≡ x1 (the β-arrow equation's atoms) and suffix ≡ x3 ; x4 ; x5 (the leg's)
        let mut exl: Vec<(String, TmId)> = exl.to_vec();
        if std::env::var("KOTF_SL").is_err() {
            // strip style: objects, 1-cell nodes and 2-cell leaves opaque (an |e| leaf by its ≡), then the leg's content atoms
            let keep: Vec<(String, TmId)> = exl.iter().filter(|e| e.0 == "!Y" || e.0 == "!SY" || e.0 == "!RTSY" || e.0.starts_with("!Q")).cloned().collect();
            exl.clear();
            let mut lv = vec![];
            let mut sp = le[j + 1..].to_vec(); sp.extend_from_slice(&xe[2..]);
            for f in sp.iter() { let (_, a, b) = self.eq_ends(*f)?; self.abc_leaves_stop(a, &[], &mut lv); self.abc_leaves_stop(b, &[], &mut lv); }
            let (mt, _, _) = self.cell_of(lv[0])?;
            let (_, pp_, qq_) = self.arr_parts(mt, "suffix")?;
            exl.push(("P".into(), pp_)); exl.push(("Q".into(), qq_));
            let mut nodes: Vec<TmId> = vec![];
            for (i, &l) in lv.iter().enumerate() {
                let (_, x, y) = self.cell_of(l)?;
                for e in [x, y] { if !nodes.contains(&e) { nodes.push(e); exl.push((format!("!n{}", nodes.len() - 1), e)); } }
                let mut x = l;
                if self.abc_hname(x).map(|h| h == "abs").unwrap_or(false) { if let Tm::Coh(_, xa) = self.st.tmd(x).clone() { x = *xa.last().unwrap(); while self.abc_hname(x).map(|h| h == "esym").unwrap_or(false) { let Tm::Coh(_, ea) = self.st.tmd(x).clone() else { break }; x = *ea.last().unwrap(); } } }
                let x0 = x; let x = self.st.strip_ev(x);
                let pf = if matches!(self.st.tmd(x), Tm::Var(_)) && std::env::var("KOTF_NOPCT").is_err() { "%" } else { "!" };
                if !exl.iter().any(|e| e.1 == x) { exl.push((format!("{}L{}", pf, i), x)); }
                eprintln!("OT final: suffix leaf {} = {} (ev {})", i, if x0 != x { "wrapped" } else { "" }, self.abc_dtree(l, 1).chars().take(60).collect::<String>());
            }
            exl.extend(keep);
        }
        let exlr: Vec<(&str, TmId)> = exl.iter().map(|(n, t)| (n.as_str(), *t)).collect();
        let gs = self.rt_gen_auto(suf, xsuf, &exlr).map_err(|e| format!("[suffix GEN] {}", e.chars().take(600).collect::<String>()))?;
        self.infer(gs)?;
        eprintln!("OT final: suffix ≡ x3 ; x4 ; x5 ok");
        let mut exi = OT_EXI.with(|c| c.borrow().clone());
        if std::env::var("KOTF_NOM").is_err() {
            // the lift's move cell l₁ → S (the leg's L0) named, after S
            let f = |n: &str| exl.iter().find(|e| e.0 == n).map(|e| e.1);
            if let (Some(l1), Some(m)) = (f("l1"), f("!L0")) {
                if let Some(i) = exi.iter().position(|e| e.0 == "S") { exi.insert(i, ("l1".into(), l1)); exi.insert(i + 2, ("!M".into(), m)); }
            }
        }
        let mut pre = pre;
        let mut pre_st: Option<TmId> = None;
        if std::env::var("KOTF_NORM").is_err() {
            // the rebracketing factors of the prefix (f4's x2d1) as plain rebracketings
            let mut cur = pre;
            let mut steps = vec![];
            for k in 0..j {
                let h = self.abc_hname(le[k]).unwrap_or_default();
                if !h.starts_with("rt_x2d") { continue; }
                let (g, r) = self.abc_rebr_norm(le[k]).map_err(|e| format!("[rebr norm {}] {}", k, e.chars().take(500).collect::<String>()))?;
                eprintln!("OT final: prefix factor {} ({}) is a plain rebracketing", k, h);
                let st = self.rt_rewrite(cur, g)?; cur = self.eq_rhs_of(st)?; steps.push(st);
                le[k] = r;
            }
            if !steps.is_empty() { pre_st = Some(self.mf_chain(steps)?); pre = cur; }
        }
        if std::env::var("KOTF_NOCANCEL").is_err() {
            // X1, X2 and X3 = (X1 ; X2)⁻¹ ; c⁻¹ cancel to c⁻¹ (c = y50 ; y51) under the whisker
            let a1 = match self.st.tmd(le[0]) { Tm::Coh(_, a) => a.clone(), _ => return Err("f1".into()) };
            let a3 = match self.st.tmd(le[2]) { Tm::Coh(_, a) => a.clone(), _ => return Err("f3".into()) };
            let w01 = a1[a1.len() - 5];
            let (x1, x2) = (*a1.last().unwrap(), *match self.st.tmd(le[1]) { Tm::Coh(_, a) => a.clone(), _ => return Err("f2".into()) }.last().unwrap());
            let x3 = *a3.last().unwrap();
            let (_, ci) = self.etr_parts(x3)?;
            let c = self.esym_arg_pub(ci)?;
            let rest = self.abc_etree_build(&Self::abc_vt_right(3, j), &le[..j].to_vec())?;
            let g = self.abc_evcr_cancel(w01, x1, x2, c, rest)?;
            self.infer(g)?;
            let (_, gl_, gr_) = self.eq_ends(g)?;
            eprintln!("OT final: X1, X2, X3 cancel under the whisker (lhs is the prefix: {})", gl_ == pre);
            let st = self.rt_rewrite(pre, g)?;
            pre = gr_;
            pre_st = Some(match pre_st { Some(p0) => self.mf_etr(p0, st)?, None => st });
            let mut nl = vec![self.evcr_at(w01, ci)?]; nl.extend_from_slice(&le[3..]);
            le = nl;
            j -= 2;
        }
        if std::env::var("KOTF_PI").is_err() {
            // strip style: the objects, the 1-cell nodes and the 2-cell leaves opaque, then the content 3-cells X1, X2, y50, y51
            let mut fl = le[..j].to_vec(); fl.push(xe[0]);
            exi = self.abc_strip_atoms(&fl, false)?;
            let lastarg = |ck: &Checker, t: TmId| -> R<TmId> { match ck.st.tmd(t) { Tm::Coh(_, a) => Ok(*a.last().unwrap()), _ => Err("prefix: not a coherence".into()) } };
            let off = if std::env::var("KOTF_NOCANCEL").is_err() { 2 } else { 0 };
            let (x1, x2) = (lastarg(self, le[0])?, lastarg(self, le[1])?);
            let y50 = { let t = lastarg(self, le[4 - off])?; lastarg(self, t)? };
            let y51 = { let t = lastarg(self, le[5 - off])?; lastarg(self, t)? };
            let _ = (x1, x2);
            for (n, t) in [("!y50", y50), ("!y51", y51)] { exi.push((n.into(), t)); }
            eprintln!("OT final: prefix atoms {:?}", exi.iter().map(|e| e.0.clone()).collect::<Vec<_>>());
            for k in 0..j { if let Tm::Coh(_, a) = self.st.tmd(le[k]).clone() { let h = self.abc_hname(le[k]).unwrap_or_default(); if h.starts_with("rt_x2d") { for x in a.iter() { let ty = self.infer(*x)?; if self.st.ty_dim(ty) >= 2 { eprintln!("OT final: {} arg : {}", h, self.pp_ty(ty).chars().take(400).collect::<String>()); } } } } }
        }
        let exir: Vec<(&str, TmId)> = exi.iter().map(|(n, t)| (n.as_str(), *t)).collect();
        let gp = self.rt_gen_auto(pre, xe[0], &exir).map_err(|e| format!("[prefix GEN] {}", e.chars().take(600).collect::<String>()))?;
        self.infer(gp)?;
        eprintln!("OT final: prefix ≡ x1 ok");
        let (_, _, r1) = self.eq_ends(re)?;
        let (r1, pst) = if let Some(ps) = pre_st { let x = self.rt_rewrite(r1, ps).map_err(|e| format!("[pre rewrite] {}", e))?; (self.eq_rhs_of(x)?, Some(x)) } else { (r1, None) };
        let s2 = self.rt_rewrite(r1, gp).map_err(|e| format!("[prefix rewrite] {}", e))?;
        let r2 = self.eq_rhs_of(s2)?;
        let s3 = self.rt_rewrite(r2, gs).map_err(|e| format!("[suffix rewrite] {}", e))?;
        let r3 = self.eq_rhs_of(s3)?;
        let (_, _, rxr) = self.eq_ends(rx)?;
        if r3 != rxr { return Err("OT final: regrouped sides differ after the two GENs".into()); }
        let rxi = self.mf_esym(rx)?;
        let mut ch = vec![rw, st1, re]; if let Some(x) = pst { ch.push(x); } ch.extend([s2, s3, rxi]);
        let os = self.mf_chain(ch)?;
        self.infer(os)?;
        Ok(os)
    }
}
