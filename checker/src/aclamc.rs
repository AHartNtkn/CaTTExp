//! Λ on cells into a cone with arrows. For cones c, c′
//! over the diagram of b and m (m_v : c_v → c′_v at the legs, m_f :
//! c_f ; (m_x ▹ θ) → m_y ; c′_f at the arrows), with T := First{X; m :
//! (W⃗, I ▸ X)}:
//!
//! ```text
//! â_v := [T; A_v, [c_v, c′_v, m_v]]     â_f := Cut(σ_f) moved (ac_arrow_comp)
//! L := [b; T, â⃗]                         σ := L ∘ υ_m
//! Λ(m) := mv(σ(1⃗, i), κ₀, κ₁)            κ_ε : σ(1⃗, x_ε) ≡ [c_ε]
//! ```
//!
//! κ_ε is uniqueness into b (ac_uniq) at k_ε := u_ε ; L, u_ε := υ_m(1⃗, x_ε),
//! from e_v := as ; (u_ε ◃ β^L_v) ; G_v at the legs and B_f (acb_bf over
//! D_f, adf_df) at the arrows, moved to σ(1⃗, x_ε) by Z (adf_za).

use crate::check::Checker;
use crate::syntax::*;
use crate::fxmap::{HashMap, New};

type R<T> = Result<T, String>;

pub(crate) struct AcLamc {
    pub phi: TmId,
    pub ci: TmId,
    pub l2: TmId,
    pub sgt: Vec<TmId>,
    pub um: TmId,
    pub ws: Vec<TmId>,
    /// (â_v, β_v) at the legs
    pub tl: Vec<Option<(TmId, TmId)>>,
    /// per end ε: (k_ε, e⃗, B⃗, κ_ε)
    pub ends: Vec<(TmId, Vec<Option<TmId>>, Vec<Option<TmId>>, TmId)>,
}

impl Checker {
    /// Λ on cells into a cone with arrows: [c⃗] → [c⃗′]
    pub(crate) fn ac_lamc(&mut self, b: StructureId, w: TmId, c: &[TmId], c2: &[TmId], m: &[TmId]) -> R<TmId> {
        Ok(self.ac_lamc_parts(b, w, c, c2, m)?.phi)
    }

    pub(crate) fn ac_lamc_parts(&mut self, b: StructureId, w: TmId, c: &[TmId], c2: &[TmId], m: &[TmId]) -> R<AcLamc> {
        let (_, es) = self.sig_entries(b)?;
        let n = es.len();
        if c.len() + 1 != n || c2.len() + 1 != n || m.len() + 1 != n {
            return Err(format!("Λ on cells into a cone: {} components each", n - 1));
        }
        let bi = self.interval()?;
        let icar = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        let ups: Vec<TmId> = (1..=3).map(|x| self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]))).collect();
        let ii = ups[2];
        let ws: Vec<TmId> = match self.st.tmd(w).clone() {
            Tm::MM(Mm::Lst, xs) => xs,
            _ => vec![w],
        };
        let mut wsi = ws.clone();
        wsi.push(icar);
        let (tb, _, _) = self.ac_tsig(&wsi)?;
        let ut = self.sig_upsilon(tb)?;
        let (tcar, um) = (ut[0], ut[1]);
        // the cone over T
        let mut sgt = vec![tcar];
        let mut tl: Vec<Option<(TmId, TmId)>> = vec![None];
        for j in 1..n {
            if self.cone_legs_at(b, j).is_some() {
                let p = self.acs_sg_pub(SgK::ArrL, vec![c[j - 1], c2[j - 1], m[j - 1]])?;
                let (a, be) = self.acs_tlift(tb, p)?;
                sgt.push(a);
                tl.push(Some((a, be)));
            } else {
                let e = self.ac_ends(b, j)?;
                let af = self.ac_arrow_comp(tb, [e.thy, e.thx], m[e.x - 1], m[e.y - 1], c[j - 1], c2[j - 1], m[j - 1])?;
                sgt.push(af);
                tl.push(None);
            }
        }
        let l2 = self.st.tm(Tm::Sg(SgK::Lift(0), b, sgt.clone()));
        self.infer(l2)?;
        let sig = self.mcomp_canon(vec![l2, um])?;
        self.infer(sig)?;
        let bu = self.sig_upsilon(b)?;
        let mut kap = vec![];
        let mut ends = vec![];
        for eps in 0..2 {
            let z = ups[eps];
            let ke = if eps == 0 { SgK::ArrK0 } else { SgK::ArrK1 };
            let u = self.plug(um, &ws, &[z])?;
            let k = self.comp(u, l2)?;
            let mut e: Vec<Option<TmId>> = vec![];
            let mut bf: Vec<Option<TmId>> = vec![];
            for j in 1..n {
                if let Some((a, be)) = tl[j] {
                    let k0 = self.acs_sg_pub(ke.clone(), vec![c[j - 1], c2[j - 1], m[j - 1]])?;
                    let g = self.adf_g(um, a, be, &ws, z, k0)?;
                    let s1 = self.mf_as(u, l2, bu[j])?;
                    let el = self.cone_beta_eq(b, &sgt, j)?;
                    let s2 = self.mf_wl(u, el)?;
                    e.push(Some(self.mf_chain(vec![s1, s2, g]).map_err(|x| format!("[e_v {}] {}", j, x))?));
                    bf.push(None);
                } else {
                    if !self.is_arrow_cone(b) {
                        let en = self.ac_ends(b, j)?;
                        let (mx, my) = (m[en.x - 1], m[en.y - 1]);
                        let df = self.ace_df(tb, [en.thy, en.thx], mx, my, c[j - 1], c2[j - 1], m[j - 1], eps).map_err(|x| format!("[D_f {}] {}", j, x))?;
                        e.push(None);
                        bf.push(Some(self.ace_bf(b, u, &sgt, j, &df).map_err(|x| format!("[B_f {}] {}", j, x))?));
                        continue;
                    }
                    let (ix, iy, th) = self.ac_arrow_ends(b, j)?;
                    // W2 is not yet at a list apex: the β equations are
                    // whiskerings at lst(W⃗) and the forward chain's are
                    // apl at W⃗; the bridge between them is open
                    let list_apex = matches!(self.st.tmd(w), Tm::MM(Mm::Lst, _));
                    if !list_apex {
                        let cx = crate::acbca::W2Ctx { b, sgt: sgt.clone(), l2, um, ws: ws.clone(), tl: tl.clone(), tb, g: j };
                        let bfw = self.abc_bf_w2(&cx, c, c2, m, &e, eps).map_err(|x| format!("[B_f (W2) {}] {}", j, x))?;
                        e.push(None);
                        bf.push(Some(bfw));
                        continue;
                    }
                    let (df, gx, gy) = self.adf_df(tb, th, m[ix - 1], m[iy - 1], c[j - 1], c2[j - 1], m[j - 1], eps).map_err(|x| format!("[D_f {}] {}", j, x))?;
                    e.push(None);
                    bf.push(Some(self.acb_bf(b, u, &sgt, j, gx, gy, Some(df)).map_err(|x| format!("[B_f {}] {}", j, x))?));
                }
            }
            let mut sg = vec![w];
            sg.extend_from_slice(if eps == 0 { c } else { c2 });
            let un = self.ac_uniq(b, &sg, k, &e, &bf).map_err(|x| format!("[uniq] {}", x))?;
            let za = self.adf_za(um, l2, &ws, z)?;
            let uns = self.esym1(un)?;
            kap.push(self.etr_any(za, uns)?);
            ends.push((k, e, bf, kap[eps]));
        }
        let ci = self.plug(sig, &ws, &[ii])?;
        let phi = self.mv(ci, kap[0], kap[1])?;
        self.cone_lamc_of.insert(phi, (b, w, c.to_vec(), c2.to_vec(), m.to_vec()));
        Ok(AcLamc { phi, ci, l2, sgt, um, ws, tl, ends })
    }

    /// whisk_r(mv(x, ka, kb), p) ≡ mv(whisk_r(x, p), ka ▹ p, kb ▹ p)
    pub(crate) fn acl_wrmv(&mut self, x: TmId, ka: TmId, kb: TmId, p: TmId) -> R<TmId> {
        let (mt, f, f2) = self.eq_ends(ka)?;
        let (_, g, g2) = self.eq_ends(kb)?;
        let (ins, c) = self.io(mt)?;
        let n = ins.len();
        let h = self.mf_head(&format!("acl_wrmv{}", n), &mut |ck, gn| {
            let st = ck.st.star;
            let ws = ck.objs_n(gn, n, "W");
            let c = gn.v(ck, "C", st);
            let mt = ck.st.multi(ws.clone(), c);
            let f = gn.v(ck, "f", mt);
            let f2 = gn.v(ck, "f2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f, f2));
            let ka = gn.v(ck, "ka", t);
            let g = gn.v(ck, "g", mt);
            let g2 = gn.v(ck, "g2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, g, g2));
            let kb = gn.v(ck, "kb", t);
            let xt = ck.st.arr(mt, f, g);
            let x = gn.v(ck, "x", xt);
            let d = gn.v(ck, "D", st);
            let pt = ck.st.arr(st, c, d);
            let p = gn.v(ck, "p", pt);
            let mm = ck.mv(x, ka, kb)?;
            let l = ck.whisk_r(mm, p)?;
            let xp = ck.whisk_r(x, p)?;
            let ap = ck.cone_apl_pub(ka, p)?;
            let bp = ck.cone_apl_pub(kb, p)?;
            let r = ck.mv(xp, ap, bp)?;
            ck.eqv_of(l, r)
        })?;
        let (_, d) = self.ends3(p)?;
        let mut args = ins;
        args.extend([c, f, f2, ka, g, g2, kb, x, d, p]);
        self.coh_at(h, args)
    }

    /// A(z) : plug(υ ; l, z) ; π ≡ plug(υ ; (l ; π), z)
    pub(crate) fn acl_evz(&mut self, um: TmId, l: TmId, p: TmId, ws: &[TmId], z: TmId) -> R<TmId> {
        let n = ws.len();
        let h = self.mf_head(&format!("acl_evz{}", n), &mut |ck, gn| {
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
            let ul = ck.comp(um, l)?;
            let ulz = ck.plug(ul, &ws, &[z])?;
            let lhs = ck.comp(ulz, p)?;
            let lp = ck.comp(l, p)?;
            let ulp = ck.comp(um, lp)?;
            let rhs = ck.plug(ulp, &ws, &[z])?;
            ck.eqv_of(lhs, rhs)
        })?;
        let ut = self.infer(um)?;
        let (ins, t) = self.io(ut)?;
        let (_, ll) = self.ends3(l)?;
        let (_, a) = self.ends3(p)?;
        let mut args = ws.to_vec();
        args.extend([ins[n], t, um, ll, l, a, p, z]);
        self.coh_at(h, args)
    }

    /// EVA : mv(plug(υ ; l, e) ▹ π, A(k₀), A(k₁)) ≡ plug(υ ; (l ; π), e)
    pub(crate) fn acl_eva(&mut self, um: TmId, l: TmId, p: TmId, ws: &[TmId], ke: TmId) -> R<TmId> {
        let n = ws.len();
        let h = self.mf_head(&format!("acl_eva{}", n), &mut |ck, gn| {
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
            let (k0, k1, ke) = ck.points(gn, kk, "k");
            let ul = ck.comp(um, l)?;
            let ule = ck.plug(ul, &ws, &[ke])?;
            let x = ck.whisk_r(ule, p)?;
            let a0 = ck.acl_evz(um, l, p, &ws, k0)?;
            let a1 = ck.acl_evz(um, l, p, &ws, k1)?;
            let lhs = ck.mv(x, a0, a1)?;
            let lp = ck.comp(l, p)?;
            let ulp = ck.comp(um, lp)?;
            let rhs = ck.plug(ulp, &ws, &[ke])?;
            ck.eqv_of(lhs, rhs)
        })?;
        let ut = self.infer(um)?;
        let (ins, t) = self.io(ut)?;
        let (_, ll) = self.ends3(l)?;
        let (_, a) = self.ends3(p)?;
        let (_, k0, k1) = self.cell_of(ke)?;
        let mut args = ws.to_vec();
        args.extend([ins[n], t, um, ll, l, a, p, k0, k1, ke]);
        self.coh_at(h, args)
    }

    /// YB : the ≡ collected at a leg is e_j(c_ε)⁻¹, from
    /// LK : e_j(c_ε) ≡ (U ▹ π) ; e_j(k_ε)
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn acl_yb(&mut self, um: TmId, l: TmId, p: TmId, ws: &[TmId], z: TmId, el: TmId, beta: TmId, kap: TmId, uu: TmId, ej: TmId, lk: TmId) -> R<TmId> {
        let n = ws.len();
        let h = self.mf_head(&format!("acl_yb{}", n), &mut |ck, gn| {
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
            // the collected ≡
            let wl = ck.mf_wl(um, el)?;
            let ep = ck.etr_any(wl, beta)?;
            let epz = ck.acs_wz(ep, &ws, z)?;
            let az = ck.acl_evz(um, l, p, &ws, z)?;
            let za = ck.adf_za(um, l, &ws, z)?;
            let us = ck.esym1(uu)?;
            let kp = ck.etr_any(za, us)?;
            let kpp = ck.cone_apl_pub(kp, p)?;
            let azs = ck.esym1(az)?;
            let l3 = ck.etr_any(azs, kpp)?;
            let epzs = ck.esym1(epz)?;
            let l2 = ck.etr_any(epzs, l3)?;
            let kaps = ck.esym1(kap)?;
            let lhs = ck.etr_any(kaps, l2)?;
            let rhs = ck.esym1(ej)?;
            ck.eqv_of(lhs, rhs)
        })?;
        let ut = self.infer(um)?;
        let (ins, t) = self.io(ut)?;
        let (_, ll) = self.ends3(l)?;
        let (_, a) = self.ends3(p)?;
        let (_, _, ah) = self.eq_ends(el)?;
        let (_, _, pp) = self.eq_ends(beta)?;
        let (_, _, c) = self.eq_ends(kap)?;
        let (_, s, _) = self.eq_ends(uu)?;
        let mut args = ws.to_vec();
        args.extend([ins[n], t, um, ll, l, a, p, z, ah, el, pp, beta, c, kap, s, uu, ej, lk]);
        self.coh_at(h, args)
    }

    /// FB : mv(x, ka, kb) ; |eb| ≡ |ea| ; x from Ya : ka ≡ ea⁻¹, Yb : kb ≡ eb⁻¹
    pub(crate) fn acl_fb(&mut self, x: TmId, ea: TmId, ya: TmId, eb: TmId, yb: TmId) -> R<TmId> {
        let (mt, f, g) = self.cell_of(x)?;
        let (ins, c) = self.io(mt)?;
        let n = ins.len();
        let h = self.mf_head(&format!("acl_fb{}", n), &mut |ck, gn| {
            let st = ck.st.star;
            let ws = ck.objs_n(gn, n, "W");
            let c = gn.v(ck, "C", st);
            let mt = ck.st.multi(ws.clone(), c);
            let f = gn.v(ck, "f", mt);
            let g = gn.v(ck, "g", mt);
            let xt = ck.st.arr(mt, f, g);
            let x = gn.v(ck, "x", xt);
            let ff = gn.v(ck, "F", mt);
            let t = ck.st.ty(Ty::Eqv(mt, ff, f));
            let ea = gn.v(ck, "ea", t);
            let t = ck.st.ty(Ty::Eqv(mt, f, ff));
            let ka = gn.v(ck, "ka", t);
            let eas = ck.esym1(ea)?;
            let t = ck.eqv_of(ka, eas)?;
            gn.v(ck, "Ya", t);
            let gg = gn.v(ck, "G", mt);
            let t = ck.st.ty(Ty::Eqv(mt, gg, g));
            let eb = gn.v(ck, "eb", t);
            let t = ck.st.ty(Ty::Eqv(mt, g, gg));
            let kb = gn.v(ck, "kb", t);
            let ebs = ck.esym1(eb)?;
            let t = ck.eqv_of(kb, ebs)?;
            gn.v(ck, "Yb", t);
            let m = ck.mv(x, ka, kb)?;
            let aeb = ck.coh_abs(eb)?;
            let l = ck.comp(m, aeb)?;
            let aea = ck.coh_abs(ea)?;
            let r = ck.comp(aea, x)?;
            ck.eqv_of(l, r)
        })?;
        let (_, ff, _) = self.eq_ends(ea)?;
        let (_, ka, _) = self.eq_ends(ya)?;
        let (_, gg, _) = self.eq_ends(eb)?;
        let (_, kb, _) = self.eq_ends(yb)?;
        let mut args = ins;
        args.extend([c, f, g, x, ff, ea, ka, ya, gg, eb, kb, yb]);
        self.coh_at(h, args)
    }

    /// betaC at an arrow entry j: the construction of `acbca.rs`, its result
    /// checked against betaC's type
    pub(crate) fn abc_bca_arrow(&mut self, b: StructureId, w: TmId, c: &[TmId], c2: &[TmId], m: &[TmId], j: usize) -> R<TmId> {
        // the construction runs on generic cones: c⃗, c⃗′ and m⃗ become
        // variables of their types (the vertex legs' types, an arrow leg
        // c_f : c_y → c_x ; θ, and m's components between them), and its
        // result is instantiated at the given ones. Instances where two
        // components coincide (c⃗ = c⃗′, an identity m) then use the same
        // heads as the generic one
        let (_, es) = self.sig_entries(b)?;
        let n = es.len();
        if c.len() + 1 != n || c2.len() + 1 != n || m.len() + 1 != n {
            return Err(format!("betaC: {} components each", n - 1));
        }
        let mut sub: HashMap<VarId, TmId> = HashMap::new();
        let mut thv: Vec<Option<TmId>> = vec![None; n];
        // the diagram's arrows θ become variables too (an identity θ, or two
        // equal ones, are instances of the generic diagram)
        let gb = {
            let Structure::Sig(last, es1, rec, stl) = self.st.structures.get(b).clone();
            let star = self.st.star;
            // Δ's shape: a carrier, vertices x : X → D_x, arrows
            // f : y → x ; θ_f. Each D_x and θ_f becomes a variable
            let mut ok = stl.is_empty() && matches!(self.st.tyd(es1[0].ty), Ty::Star);
            let mut out = vec![es1[0].clone()];
            if ok {
                let v0 = self.st.fresh_var("X", star);
                let mut gens: Vec<VarId> = vec![v0];
                let mut gts: Vec<TmId> = vec![self.st.var(v0)];
                let mut img: Vec<Option<TmId>> = vec![None; n];
                for k in 1..n {
                    let t = self.st.open_ty(es1[k].ty, &gts);
                    let nt = if self.cone_legs_at(b, k).is_some() {
                        match self.st.tyd(t).clone() {
                            Ty::Arr(a, x, d) if a == star && x == gts[0] => {
                                let dv = self.st.fresh_var(&format!("D{}", k), star);
                                sub.insert(dv, d);
                                let dt = self.st.var(dv);
                                img[k] = Some(dt);
                                self.st.arr(star, gts[0], dt)
                            }
                            _ => { ok = false; break; }
                        }
                    } else {
                        let (ix, iy, th) = self.ac_arrow_ends(b, k)?;
                        let (Some(dx), Some(dy)) = (img[ix], img[iy]) else { ok = false; break; };
                        let tt = self.st.arr(star, dx, dy);
                        let fv = self.st.fresh_var(&format!("θ{}", k), tt);
                        sub.insert(fv, th);
                        let ft = self.st.var(fv);
                        thv[k] = Some(ft);
                        let cx = self.comp(gts[ix], ft)?;
                        let a = self.infer(gts[iy])?;
                        self.st.arr(a, gts[iy], cx)
                    };
                    let mut memo = HashMap::new();
                    if self.st.subst_ty(nt, &sub, &mut memo) != t { ok = false; break; }
                    let ev = self.st.fresh_var(&format!("e{}", k), nt);
                    let ty = self.st.close_ty(nt, &gens);
                    out.push(Entry { ty });
                    gens.push(ev);
                    gts.push(self.st.var(ev));
                }
            }
            if !ok {
                return Err("betaC at an arrow entry: Δ is not a carrier with vertices X → D and arrows y → x ; θ".into());
            }
            self.st.structures.intern(Structure::Sig(last, out, rec, stl))
        };
        {
            let mut memo = HashMap::new();
            let bt = self.st.tm(Tm::Sg(SgK::Car(0), gb, vec![]));
            let bt = self.st.subst_tm(bt, &sub, &mut memo);
            if bt != self.st.tm(Tm::Sg(SgK::Car(0), b, vec![])) { return Err("internal: the generic diagram".into()); }
        }
        let (gb, b0) = (gb, b);
        let b = gb;
        let (mut gc, mut gc2, mut gm): (Vec<TmId>, Vec<TmId>, Vec<TmId>) = (vec![], vec![], vec![]);
        for k in 1..n {
            // a leg's type is its entry of Δ at the legs before it
            let (tc, tc2) = {
                let (_, ges) = self.sig_entries(b)?;
                let mut a1 = vec![w]; a1.extend_from_slice(&gc);
                let mut a2 = vec![w]; a2.extend_from_slice(&gc2);
                (self.st.open_ty(ges[k].ty, &a1), self.st.open_ty(ges[k].ty, &a2))
            };
            let vc = self.st.fresh_var(&format!("c{}", k), tc);
            let vc2 = self.st.fresh_var(&format!("c'{}", k), tc2);
            let (xc, xc2) = (self.st.var(vc), self.st.var(vc2));
            gc.push(xc);
            gc2.push(xc2);
            sub.insert(vc, c[k - 1]);
            sub.insert(vc2, c2[k - 1]);
        }
        // m⃗ after both cones, as a context lists them
        for k in 1..n {
            let (xc, xc2) = (gc[k - 1], gc2[k - 1]);
            let tm = if self.cone_legs_at(b, k).is_some() {
                let tc = self.infer(xc)?;
                self.st.arr(tc, xc, xc2)
            } else {
                let (ix, iy, th) = self.ac_arrow_ends(b, k)?;
                let mxt = self.whisk_r(gm[ix - 1], th)?;
                let s = self.comp(xc, mxt)?;
                let t = self.comp(gm[iy - 1], xc2)?;
                let a = self.infer(s)?;
                self.st.arr(a, s, t)
            };
            let vm = self.st.fresh_var(&format!("m{}", k), tm);
            gm.push(self.st.var(vm));
            sub.insert(vm, m[k - 1]);
        }
        // the given components have the generic types at the given ones
        for (k, (g, x)) in gc.iter().zip(c).chain(gc2.iter().zip(c2)).chain(gm.iter().zip(m)).enumerate() {
            let tg = self.infer(*g)?;
            let mut memo = HashMap::new();
            let tg = self.st.subst_ty(tg, &sub, &mut memo);
            if self.infer(*x)? != tg {
                return Err(format!("betaC: component {} of the cones is not of the form the construction takes", k % (n - 1) + 1));
            }
        }
        self.abc_others = (1..n).filter(|&k| k != j && self.cone_legs_at(gb, k).is_none()).flat_map(|k| [Some(gc[k - 1]), Some(gc2[k - 1]), Some(gm[k - 1]), thv[k]]).flatten().collect();
        let e = self.abc_bca_arrow_gen(gb, w, &gc, &gc2, &gm, j);
        self.abc_others.clear();
        let e = e?;
        let mut memo = HashMap::new();
        let e = self.st.subst_tm(e, &sub, &mut memo);
        let ty = self.ac_bca_type(b0, w, c, c2, m, j)?;
        let pt = self.infer(ty.path_b)?;
        let gt = self.st.ty(Ty::Eqv(pt, ty.path_b, ty.path_a));
        if self.infer(e)? != gt { return Err("the construction's result, instantiated, does not have betaC's type".into()); }
        Ok(e)
    }

    fn abc_bca_arrow_gen(&mut self, b: StructureId, w: TmId, c: &[TmId], c2: &[TmId], m: &[TmId], j: usize) -> R<TmId> {
        self.slots.clear();
        // the arrow component m_f, which [J base] keeps out of its renamed variables
        self.slots.insert("MF", m[j - 1]);
        self.abc_why.clear();
        let r = self.abc_fwd(b, w, c, c2, m, j);
        let e = self.slots.remove("BCA_ARROW");
        self.slots.clear();
        let pr = r?;
        let why = std::mem::take(&mut self.abc_why).join("; ");
        let e = e.ok_or_else(|| format!("the construction did not close: {}", if why.is_empty() { pr.chars().take(300).collect::<String>() } else { why }))?;
        let ty = self.ac_bca_type(b, w, c, c2, m, j)?;
        let pt = self.infer(ty.path_b)?;
        let gt = self.st.ty(Ty::Eqv(pt, ty.path_b, ty.path_a));
        if self.infer(e)? != gt { return Err("the construction's result does not have betaC's type".into()); }
        Ok(e)
    }

    /// betaC at a leg j: Λ(m) ▹ π_j ; β_j(c⃗′) ≡ β_j(c⃗) ; m_j
    pub(crate) fn ac_betac_leg(&mut self, b: StructureId, w: TmId, c: &[TmId], c2: &[TmId], m: &[TmId], j: usize) -> R<TmId> {
        if j == 0 {
            return Err("betaC: not at the apex".into());
        }
        if self.cone_legs_at(b, j).is_none() {
            // the printer's names and the head-check depth are restored after a failure
            let fold0 = self.fold.clone();
            let depth0 = self.internal_depth;
            let r = self.abc_bca_arrow(b, w, c, c2, m, j);
            self.fold = fold0;
            self.internal_depth = depth0;
            self.slots.clear();
            return r.map_err(|e| format!("betaC at an arrow entry of a cone with arrows: not derived for this cone: {}", e.chars().take(4000).collect::<String>()));
        }
        let lp = self.ac_lamc_parts(b, w, c, c2, m)?;
        let bi = self.interval()?;
        let ups: Vec<TmId> = (1..=3).map(|x| self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]))).collect();
        let ii = ups[2];
        let bu = self.sig_upsilon(b)?;
        let pj = bu[j];
        let (_ah, beta) = lp.tl[j].ok_or("internal: betaC leg")?;
        let ws = lp.ws.clone();
        let (kap0, kap1) = (lp.ends[0].3, lp.ends[1].3);
        // Λ ▹ π ≡ mv(m_j, K₀, K₁)
        let s1 = self.acl_wrmv(lp.ci, kap0, kap1, pj)?;
        let (_, _, s1r) = self.eq_ends(s1)?;
        let (a1, b1) = self.adf_mvk_pub(s1r)?;
        let eva = self.acl_eva(lp.um, lp.l2, pj, &ws, ii)?;
        let e_a = self.acc_mvi(eva)?;
        let el = self.cone_beta_eq(b, &lp.sgt, j)?;
        let wl = self.mf_wl(lp.um, el)?;
        let ep = self.etr_any(wl, beta)?;
        let cc = self.acc_cc(ep, &ws, ii)?;
        let e_c = self.acc_mvi(cc)?;
        let fp = vec![c[j - 1], c2[j - 1], m[j - 1]];
        let kip = self.acs_sg_pub(SgK::ArrKi, fp.clone())?;
        let e_p = self.acc_mvi(kip)?;
        let st1 = self.adf_sub(e_a, a1, b1)?;
        let (_, _, r1) = self.eq_ends(st1)?;
        let (a2, b2) = self.adf_mvk_pub(r1)?;
        let st2 = self.adf_sub(e_c, a2, b2)?;
        let (_, _, r2) = self.eq_ends(st2)?;
        let (a3, b3) = self.adf_mvk_pub(r2)?;
        let st3 = self.adf_sub(e_p, a3, b3)?;
        let d0 = self.mf_chain(vec![s1, st1, st2, st3])?;
        // the ≡'s, by Lk at both ends
        let mut ys = vec![];
        let mut ejs = vec![];
        for eps in 0..2 {
            let (k, e, bf, kap) = lp.ends[eps].clone();
            let mut sg = vec![w];
            sg.extend_from_slice(if eps == 0 { c } else { c2 });
            let ej = self.cone_beta_eq(b, &sg, j)?;
            let lk0 = self.ac_lk(b, &sg, k, &e, &bf, j)?;
            let lk = self.adf_sl(lk0)?;
            let (_, _, lkr) = self.eq_ends(lk)?;
            let (upi, _) = self.etr_parts(lkr)?;
            let uu = self.cone_apl_arg(upi)?;
            let ke = if eps == 0 { SgK::ArrK0 } else { SgK::ArrK1 };
            let kz = self.acs_sg_pub(ke, fp.clone())?;
            let _ = kap;
            ys.push(self.acl_yb(lp.um, lp.l2, pj, &ws, ups[eps], el, beta, kz, uu, ej, lk)?);
            ejs.push(ej);
        }
        let wphi = self.whisk_r(lp.phi, pj)?;
        let b2c = self.coh_abs(ejs[1])?;
        let g1 = self.ch_cong(&[wphi, b2c], 0, d0)?;
        let fb = self.acl_fb(m[j - 1], ejs[0], ys[0], ejs[1], ys[1])?;
        self.mf_chain(vec![g1, fb])
    }
}
