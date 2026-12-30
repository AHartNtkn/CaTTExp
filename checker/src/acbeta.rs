//! Slice 2, step 2: the β-shaped arrow data at an evaluated Λ, k₀ := u ; L
//! for u : V → T and L := [T; â⃗] (`notes/checker-lim-mu-retirement.md`,
//! "Plan for step 2", point 3). Step 1's β at the arrow for L, whiskered
//! by u, is moved to k₀ by generic heads over 1-cells and 2-cells with
//! variable ends (whisker associativity, a pentagon, an interchange, and
//! whiskering and |–| distributing over composites), chained with
//! `chain2.rs`.

use crate::check::Checker;
use crate::syntax::*;

type R<T> = Result<T, String>;

impl Checker {
    fn acb_ends(&mut self, f: TmId) -> R<(TmId, TmId)> {
        self.ends3(f)
    }

    /// comp3(a, b, c) ≡ lnest(a, b, c)
    pub(crate) fn acb_v3(&mut self, a: TmId, b: TmId, c: TmId) -> R<TmId> {
        let x = self.ac_v3(a, b, c)?;
        let y = self.ac_va(a, b, c)?;
        self.mf_etr(x, y)
    }

    /// H_a : (u ; l) ◃ s ≡ lnest(|as(u, l, g)|, u ◃ (l ◃ s), |as(u, l, h)⁻¹|) for s : g → h
    pub(crate) fn acb_ha(&mut self, u: TmId, l: TmId, s: TmId) -> R<TmId> {
        let hd = self.mf_head("acb_ha", &mut |ck, gn| {
            let st = ck.st.star;
            let v = gn.v(ck, "V", st);
            let t = gn.v(ck, "T", st);
            let ut = ck.st.arr(st, v, t);
            let u = gn.v(ck, "u", ut);
            let ll = gn.v(ck, "L", st);
            let lt = ck.st.arr(st, t, ll);
            let l = gn.v(ck, "l", lt);
            let a = gn.v(ck, "A", st);
            let gt = ck.st.arr(st, ll, a);
            let g = gn.v(ck, "g", gt);
            let h = gn.v(ck, "h", gt);
            let sty = ck.st.arr(gt, g, h);
            let s = gn.v(ck, "s", sty);
            let ul = ck.comp(u, l)?;
            let lhs = ck.whisk_l(ul, s)?;
            let ag = ck.mf_as(u, l, g)?;
            let aag = ck.coh_abs(ag)?;
            let ls = ck.whisk_l(l, s)?;
            let uls = ck.whisk_l(u, ls)?;
            let ah = ck.mf_as(u, l, h)?;
            let ahs = ck.esym1(ah)?;
            let aah = ck.coh_abs(ahs)?;
            let rhs = ck.lnest(&[aag, uls, aah])?;
            let t = ck.infer(lhs)?;
            Ok(ck.st.ty(Ty::Eqv(t, lhs, rhs)))
        })?;
        let (v, t) = self.acb_ends(u)?;
        let (_, ll) = self.acb_ends(l)?;
        let st = self.infer(s)?;
        let (gt, g, h) = self.arr_parts(st, "H_a")?;
        let (_, _, a) = self.arr_parts(gt, "H_a")?;
        self.coh_at(hd, vec![v, t, u, ll, l, a, g, h, s])
    }

    /// P : lnest(|as(u, l, p ; θ)⁻¹|, assoc_r(u ; l, p, θ), |as(u, l, p)| ▹ θ)
    ///   ≡ lnest(u ◃ assoc_r(l, p, θ), assoc_r(u, l ; p, θ))
    pub(crate) fn acb_p(&mut self, u: TmId, l: TmId, p: TmId, th: TmId) -> R<TmId> {
        let hd = self.mf_head("acb_p", &mut |ck, gn| {
            let st = ck.st.star;
            let v = gn.v(ck, "V", st);
            let t = gn.v(ck, "T", st);
            let ut = ck.st.arr(st, v, t);
            let u = gn.v(ck, "u", ut);
            let ll = gn.v(ck, "L", st);
            let lt = ck.st.arr(st, t, ll);
            let l = gn.v(ck, "l", lt);
            let x = gn.v(ck, "X", st);
            let pt = ck.st.arr(st, ll, x);
            let p = gn.v(ck, "p", pt);
            let y = gn.v(ck, "Y", st);
            let tt = ck.st.arr(st, x, y);
            let th = gn.v(ck, "th", tt);
            let pth = ck.comp(p, th)?;
            let a1 = ck.mf_as(u, l, pth)?;
            let a1s = ck.esym1(a1)?;
            let x1 = ck.coh_abs(a1s)?;
            let ul = ck.comp(u, l)?;
            let x2 = ck.assoc_r(ul, p, th)?;
            let a3 = ck.mf_as(u, l, p)?;
            let aa3 = ck.coh_abs(a3)?;
            let x3 = ck.whisk_r(aa3, th)?;
            let lhs = ck.lnest(&[x1, x2, x3])?;
            let alp = ck.assoc_r(l, p, th)?;
            let y1 = ck.whisk_l(u, alp)?;
            let lp = ck.comp(l, p)?;
            let y2 = ck.assoc_r(u, lp, th)?;
            let rhs = ck.lnest(&[y1, y2])?;
            let t = ck.infer(lhs)?;
            Ok(ck.st.ty(Ty::Eqv(t, lhs, rhs)))
        })?;
        let (v, t) = self.acb_ends(u)?;
        let (_, ll) = self.acb_ends(l)?;
        let (_, x) = self.acb_ends(p)?;
        let (_, y) = self.acb_ends(th)?;
        self.coh_at(hd, vec![v, t, u, ll, l, x, p, y, th])
    }

    /// S3 : lnest(assoc_r(u, f, θ), (u ◃ z) ▹ θ) ≡ lnest(u ◃ (z ▹ θ), assoc_r(u, g, θ)) for z : f → g
    pub(crate) fn acb_s3(&mut self, u: TmId, z: TmId, th: TmId) -> R<TmId> {
        let hd = self.mf_head("acb_s3", &mut |ck, gn| {
            let st = ck.st.star;
            let v = gn.v(ck, "V", st);
            let t = gn.v(ck, "T", st);
            let ut = ck.st.arr(st, v, t);
            let u = gn.v(ck, "u", ut);
            let x = gn.v(ck, "X", st);
            let ft = ck.st.arr(st, t, x);
            let f = gn.v(ck, "f", ft);
            let g = gn.v(ck, "g", ft);
            let zt = ck.st.arr(ft, f, g);
            let z = gn.v(ck, "z", zt);
            let y = gn.v(ck, "Y", st);
            let tt = ck.st.arr(st, x, y);
            let th = gn.v(ck, "th", tt);
            let a1 = ck.assoc_r(u, f, th)?;
            let uz = ck.whisk_l(u, z)?;
            let uzt = ck.whisk_r(uz, th)?;
            let lhs = ck.lnest(&[a1, uzt])?;
            let zt2 = ck.whisk_r(z, th)?;
            let uzt2 = ck.whisk_l(u, zt2)?;
            let a2 = ck.assoc_r(u, g, th)?;
            let rhs = ck.lnest(&[uzt2, a2])?;
            let t = ck.infer(lhs)?;
            Ok(ck.st.ty(Ty::Eqv(t, lhs, rhs)))
        })?;
        let (v, t) = self.acb_ends(u)?;
        let zt = self.infer(z)?;
        let (ft, f, g) = self.arr_parts(zt, "S3")?;
        let (_, _, x) = self.arr_parts(ft, "S3")?;
        let (_, y) = self.acb_ends(th)?;
        self.coh_at(hd, vec![v, t, u, x, f, g, z, y, th])
    }

    /// |etr(a, b)| ≡ lnest(|a|, |b|) for a : f ≡ g, b : g ≡ h between 1-cells
    pub(crate) fn acb_abs_etr(&mut self, a: TmId, b: TmId) -> R<TmId> {
        let hd = self.mf_head("acb_abs_etr", &mut |ck, gn| {
            let st = ck.st.star;
            let o0 = gn.v(ck, "P", st);
            let o1 = gn.v(ck, "Q", st);
            let mt = ck.st.arr(st, o0, o1);
            let f = gn.v(ck, "f", mt);
            let g = gn.v(ck, "g", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f, g));
            let a = gn.v(ck, "a", t);
            let h = gn.v(ck, "h", mt);
            let t = ck.st.ty(Ty::Eqv(mt, g, h));
            let b = gn.v(ck, "b", t);
            let ab = ck.etr_any(a, b)?;
            let l = ck.coh_abs(ab)?;
            let aa = ck.coh_abs(a)?;
            let ba = ck.coh_abs(b)?;
            let r = ck.lnest(&[aa, ba])?;
            let t = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(t, l, r)))
        })?;
        let at = self.infer(a)?;
        let Ty::Eqv(mt, f, g) = self.st.tyd(at).clone() else { return Err("internal: abs etr".into()) };
        let (_, p, q) = self.arr_parts(mt, "abs etr")?;
        let h = self.eq_rhs_of(b)?;
        self.coh_at(hd, vec![p, q, f, g, a, h, b])
    }

    /// |u ◃ e| ≡ u ◃ |e| for e : f ≡ g (mf_wl)
    pub(crate) fn acb_abs_wl(&mut self, u: TmId, e: TmId) -> R<TmId> {
        let hd = self.mf_head("acb_abs_wl", &mut |ck, gn| {
            let st = ck.st.star;
            let v = gn.v(ck, "V", st);
            let t = gn.v(ck, "T", st);
            let ut = ck.st.arr(st, v, t);
            let u = gn.v(ck, "u", ut);
            let a = gn.v(ck, "A", st);
            let mt = ck.st.arr(st, t, a);
            let f = gn.v(ck, "f", mt);
            let g = gn.v(ck, "g", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f, g));
            let e = gn.v(ck, "e", t);
            let ue = ck.mf_wl(u, e)?;
            let l = ck.coh_abs(ue)?;
            let ae = ck.coh_abs(e)?;
            let r = ck.whisk_l(u, ae)?;
            let t = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(t, l, r)))
        })?;
        let (v, t) = self.acb_ends(u)?;
        let et = self.infer(e)?;
        let Ty::Eqv(mt, f, g) = self.st.tyd(et).clone() else { return Err("internal: abs wl".into()) };
        let (_, _, a) = self.arr_parts(mt, "abs wl")?;
        self.coh_at(hd, vec![v, t, u, a, f, g, e])
    }

    /// lnest(x, y) ▹ θ ≡ lnest(x ▹ θ, y ▹ θ)
    pub(crate) fn acb_wrd(&mut self, x: TmId, y: TmId, th: TmId) -> R<TmId> {
        let hd = self.mf_head("acb_wrd", &mut |ck, gn| {
            let st = ck.st.star;
            let o0 = gn.v(ck, "P", st);
            let o1 = gn.v(ck, "Q", st);
            let mt = ck.st.arr(st, o0, o1);
            let f = gn.v(ck, "f", mt);
            let g = gn.v(ck, "g", mt);
            let xt = ck.st.arr(mt, f, g);
            let x = gn.v(ck, "x", xt);
            let h = gn.v(ck, "h", mt);
            let yt = ck.st.arr(mt, g, h);
            let y = gn.v(ck, "y", yt);
            let o2 = gn.v(ck, "R", st);
            let tt = ck.st.arr(st, o1, o2);
            let th = gn.v(ck, "th", tt);
            let xy = ck.comp(x, y)?;
            let l = ck.whisk_r(xy, th)?;
            let xt2 = ck.whisk_r(x, th)?;
            let yt2 = ck.whisk_r(y, th)?;
            let r = ck.comp(xt2, yt2)?;
            let t = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(t, l, r)))
        })?;
        let xt = self.infer(x)?;
        let (mt, f, g) = self.arr_parts(xt, "wrd")?;
        let (_, p, q) = self.arr_parts(mt, "wrd")?;
        let yt = self.infer(y)?;
        let (_, _, h) = self.arr_parts(yt, "wrd")?;
        let (_, r) = self.acb_ends(th)?;
        self.coh_at(hd, vec![p, q, f, g, x, h, y, r, th])
    }

    /// u ◃ lnest(x, y) ≡ lnest(u ◃ x, u ◃ y)
    pub(crate) fn acb_wld(&mut self, u: TmId, x: TmId, y: TmId) -> R<TmId> {
        let hd = self.mf_head("acb_wld", &mut |ck, gn| {
            let st = ck.st.star;
            let v = gn.v(ck, "V", st);
            let t = gn.v(ck, "T", st);
            let ut = ck.st.arr(st, v, t);
            let u = gn.v(ck, "u", ut);
            let a = gn.v(ck, "A", st);
            let mt = ck.st.arr(st, t, a);
            let f = gn.v(ck, "f", mt);
            let g = gn.v(ck, "g", mt);
            let xt = ck.st.arr(mt, f, g);
            let x = gn.v(ck, "x", xt);
            let h = gn.v(ck, "h", mt);
            let yt = ck.st.arr(mt, g, h);
            let y = gn.v(ck, "y", yt);
            let xy = ck.comp(x, y)?;
            let l = ck.whisk_l(u, xy)?;
            let ux = ck.whisk_l(u, x)?;
            let uy = ck.whisk_l(u, y)?;
            let r = ck.comp(ux, uy)?;
            let t = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(t, l, r)))
        })?;
        let (v, t) = self.acb_ends(u)?;
        let xt = self.infer(x)?;
        let (mt, f, g) = self.arr_parts(xt, "wld")?;
        let (_, _, a) = self.arr_parts(mt, "wld")?;
        let yt = self.infer(y)?;
        let (_, _, h) = self.arr_parts(yt, "wld")?;
        self.coh_at(hd, vec![v, t, u, a, f, g, x, h, y])
    }

    /// u ◃ x ≡ u ◃ y from e : x ≡ y (2-cells)
    pub(crate) fn acb_wlc(&mut self, u: TmId, e: TmId) -> R<TmId> {
        let hd = self.mf_head("acb_wlc", &mut |ck, gn| {
            let st = ck.st.star;
            let v = gn.v(ck, "V", st);
            let t = gn.v(ck, "T", st);
            let ut = ck.st.arr(st, v, t);
            let u = gn.v(ck, "u", ut);
            let a = gn.v(ck, "A", st);
            let mt = ck.st.arr(st, t, a);
            let f = gn.v(ck, "f", mt);
            let g = gn.v(ck, "g", mt);
            let xt = ck.st.arr(mt, f, g);
            let x = gn.v(ck, "x", xt);
            let y = gn.v(ck, "y", xt);
            let t = ck.st.ty(Ty::Eqv(xt, x, y));
            gn.v(ck, "e", t);
            let l = ck.whisk_l(u, x)?;
            let r = ck.whisk_l(u, y)?;
            let t = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(t, l, r)))
        })?;
        let (v, t) = self.acb_ends(u)?;
        let et = self.infer(e)?;
        let Ty::Eqv(xt, x, y) = self.st.tyd(et).clone() else { return Err("internal: wlc".into()) };
        let (mt, f, g) = self.arr_parts(xt, "wlc")?;
        let (_, _, a) = self.arr_parts(mt, "wlc")?;
        self.coh_at(hd, vec![v, t, u, a, f, g, x, y, e])
    }

    /// |e| for e := lnest-shaped mf_chain(a₁, …, aₙ) of ≡ between 1-cells:
    /// |e| ≡ lnest(|a₁|, …, |aₙ|)
    pub(crate) fn acb_abs_chain(&mut self, parts: &[TmId]) -> R<TmId> {
        // e_k := etr(e_{k−1}, a_k); |e_k| ≡ lnest(|e_{k−1}|, |a_k|) ≡ …
        let mut cur = parts[0];
        let mut list = vec![self.coh_abs(parts[0])?];
        let mut acc: Option<TmId> = None;
        for &a in &parts[1..] {
            let st = self.acb_abs_etr(cur, a)?; // |etr(cur, a)| ≡ lnest(|cur|, |a|)
            let aa = self.coh_abs(a)?;
            let step = match acc {
                None => st,
                Some(prev) => {
                    // lnest(|cur|, |a|) ≡ lnest(list…, |a|) by prev at factor 0
                    let ac = self.coh_abs(cur)?;
                    let (r, _) = self.ch_rw(&[ac, aa], 0, 1, &list, prev)?;
                    self.mf_etr(st, r)?
                }
            };
            list.push(aa);
            acc = Some(step);
            cur = self.etr_any(cur, a)?;
        }
        match acc {
            Some(x) => Ok(x),
            None => self.refl_any(list[0]),
        }
    }

    /// x ▹ θ ≡ y ▹ θ from e : x ≡ y (2-cells)
    pub(crate) fn acb_wrc(&mut self, e: TmId, th: TmId) -> R<TmId> {
        let hd = self.mf_head("acb_wrc", &mut |ck, gn| {
            let st = ck.st.star;
            let o0 = gn.v(ck, "P", st);
            let o1 = gn.v(ck, "Q", st);
            let mt = ck.st.arr(st, o0, o1);
            let f = gn.v(ck, "f", mt);
            let g = gn.v(ck, "g", mt);
            let xt = ck.st.arr(mt, f, g);
            let x = gn.v(ck, "x", xt);
            let y = gn.v(ck, "y", xt);
            let t = ck.st.ty(Ty::Eqv(xt, x, y));
            gn.v(ck, "e", t);
            let o2 = gn.v(ck, "R", st);
            let tt = ck.st.arr(st, o1, o2);
            let th = gn.v(ck, "th", tt);
            let l = ck.whisk_r(x, th)?;
            let r = ck.whisk_r(y, th)?;
            let t = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(t, l, r)))
        })?;
        let et = self.infer(e)?;
        let Ty::Eqv(xt, x, y) = self.st.tyd(et).clone() else { return Err("internal: wrc".into()) };
        let (mt, f, g) = self.arr_parts(xt, "wrc")?;
        let (_, p, q) = self.arr_parts(mt, "wrc")?;
        let (_, r) = self.acb_ends(th)?;
        self.coh_at(hd, vec![p, q, f, g, x, y, e, r, th])
    }

    /// lnest(a, b, c) ▹ θ ≡ lnest(a ▹ θ, b ▹ θ, c ▹ θ)
    fn acb_wr3(&mut self, a: TmId, b: TmId, c: TmId, th: TmId) -> R<TmId> {
        let ab = self.comp(a, b)?;
        let s1 = self.acb_wrd(ab, c, th)?;
        let at = self.whisk_r(a, th)?;
        let bt = self.whisk_r(b, th)?;
        let abt = self.whisk_r(ab, th)?;
        let ct = self.whisk_r(c, th)?;
        let w2 = self.acb_wrd(a, b, th)?;
        let (s2, _) = self.ch_rw(&[abt, ct], 0, 1, &[at, bt], w2)?;
        self.mf_etr(s1, s2)
    }

    /// the β-shaped arrow data at k₀ := u ; l for the arrow j of the cone b
    /// with arrows, given L := l's data sg_T (step 1's β for it), the
    /// evaluations G_v : u ; â_v ≡ c_v and D_f :
    /// lnest(u ◃ â_f, assoc_r(u, â_x, θ), |G_x| ▹ θ) ≡ lnest(|G_y|, c_f).
    /// e_v := mf_chain(as(u, l, π_v), u ◃ e^L_v, G_v). With `df` None,
    /// returns the chain up to D_f (for probes).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn acb_bf(&mut self, b: StructureId, u: TmId, sgt: &[TmId], j: usize, gx: TmId, gy: TmId, df: Option<TmId>) -> R<TmId> {
        let (ix, iy, th) = self.ac_arrow_ends(b, j)?;
        let ups = self.sig_upsilon(b)?;
        let (px, py, pf) = (ups[ix], ups[iy], ups[j]);
        let l = self.st.tm(Tm::Sg(SgK::Lift(0), b, sgt.to_vec()));
        self.infer(l)?;
        let k0 = self.comp(u, l)?;
        let elx = self.cone_beta_eq(b, sgt, ix)?;
        let ely = self.cone_beta_eq(b, sgt, iy)?;
        let ax = self.mf_as(u, l, px)?;
        let ay = self.mf_as(u, l, py)?;
        let wx = self.mf_wl(u, elx)?;
        let wy = self.mf_wl(u, ely)?;
        let ex = self.mf_chain(vec![ax, wx, gx])?;
        let ey = self.mf_chain(vec![ay, wy, gy])?;
        let w0 = self.whisk_l(k0, pf)?;
        let a0 = self.assoc_r(k0, px, th)?;
        let aex = self.coh_abs(ex)?;
        let bx = self.whisk_r(aex, th)?;
        let mut steps = vec![self.acb_v3(w0, a0, bx)?];
        let xs = vec![w0, a0, bx];
        // L1: (u ; l) ◃ π_f
        let l1 = self.acb_ha(u, l, pf)?;
        let aay = self.coh_abs(ay)?;
        let lw = self.whisk_l(l, pf)?;
        let uw = self.whisk_l(u, lw)?;
        let pxt = self.comp(px, th)?;
        let ah = self.mf_as(u, l, pxt)?;
        let ahs = self.esym1(ah)?;
        let aah = self.coh_abs(ahs)?;
        let (r, xs) = self.ch_rw(&xs, 0, 1, &[aay, uw, aah], l1)?;
        steps.push(r);
        // L4: |e_x| ▹ θ
        let aax = self.coh_abs(ax)?;
        let awx = self.coh_abs(wx)?;
        let agx = self.coh_abs(gx)?;
        let c1 = self.acb_abs_chain(&[ax, wx, gx])?;
        let aelx = self.coh_abs(elx)?;
        let uel = self.whisk_l(u, aelx)?;
        let c2 = self.acb_abs_wl(u, elx)?;
        let (c2r, _) = self.ch_rw(&[aax, awx, agx], 1, 2, &[uel], c2)?;
        let c12 = self.mf_etr(c1, c2r)?;
        let c3 = self.acb_wrc(c12, th)?;
        let c4 = self.acb_wr3(aax, uel, agx, th)?;
        let l4 = self.mf_etr(c3, c4)?;
        let axt = self.whisk_r(aax, th)?;
        let uelt = self.whisk_r(uel, th)?;
        let agxt = self.whisk_r(agx, th)?;
        let (r, xs) = self.ch_rw(&xs, 4, 5, &[axt, uelt, agxt], l4)?;
        steps.push(r);
        // L2: the pentagon
        let l2 = self.acb_p(u, l, px, th)?;
        let alp = self.assoc_r(l, px, th)?;
        let ua = self.whisk_l(u, alp)?;
        let lpx = self.comp(l, px)?;
        let asr1 = self.assoc_r(u, lpx, th)?;
        let (r, xs) = self.ch_rw(&xs, 2, 5, &[ua, asr1], l2)?;
        steps.push(r);
        // L3: the interchange
        let l3 = self.acb_s3(u, aelx, th)?;
        let bl = self.whisk_r(aelx, th)?;
        let ub = self.whisk_l(u, bl)?;
        let ax_hat = self.eq_rhs_of(elx)?;
        let asr2 = self.assoc_r(u, ax_hat, th)?;
        let (r, xs) = self.ch_rw(&xs, 3, 5, &[ub, asr2], l3)?;
        steps.push(r);
        // L5: u ◃ (step 1's β for L)
        let bl_eq = self.ac_beta_arrow(b, sgt, j)?;
        let wa = self.comp(lw, alp)?;
        let e5a = self.acb_wld(u, wa, bl)?;
        let uwa = self.whisk_l(u, wa)?;
        let e5b = self.acb_wld(u, lw, alp)?;
        let (e5b, _) = self.ch_rw(&[uwa, ub], 0, 1, &[uw, ua], e5b)?;
        let e5 = self.mf_etr(e5a, e5b)?;
        let e5s = self.mf_esym(e5)?;
        let v3 = self.acb_v3(lw, alp, bl)?;
        let v3s = self.mf_esym(v3)?;
        let w1 = self.acb_wlc(u, v3s)?;
        let w2 = self.acb_wlc(u, bl_eq)?;
        let blr = self.eq_rhs_of(bl_eq)?;
        let Tm::Coh(_, ba) = self.st.tmd(blr).clone() else { return Err("internal: bf".into()) };
        let (aely, af) = (ba[ba.len() - 3], ba[ba.len() - 1]);
        let w3 = self.acb_wld(u, aely, af)?;
        let l5 = self.mf_chain(vec![e5s, w1, w2, w3])?;
        let uely = self.whisk_l(u, aely)?;
        let uaf = self.whisk_l(u, af)?;
        let (r, xs) = self.ch_rw(&xs, 1, 4, &[uely, uaf], l5)?;
        steps.push(r);
        let Some(df) = df else {
            return self.mf_chain(steps);
        };
        // L6: the evaluation
        let agy = self.coh_abs(gy)?;
        let dfr = self.eq_rhs_of(df)?;
        let Tm::Coh(_, da) = self.st.tmd(dfr).clone() else { return Err("internal: bf, D_f".into()) };
        let cf = da[da.len() - 1];
        let (r, xs) = self.ch_rw(&xs, 2, 5, &[agy, cf], df)?;
        steps.push(r);
        // L7: |e_y|
        let d1 = self.acb_abs_chain(&[ay, wy, gy])?;
        let awy = self.coh_abs(wy)?;
        let d2 = self.acb_abs_wl(u, ely)?;
        let (d2r, _) = self.ch_rw(&[aay, awy, agy], 1, 2, &[uely], d2)?;
        let d12 = self.mf_etr(d1, d2r)?;
        let d12s = self.mf_esym(d12)?;
        let aey = self.coh_abs(ey)?;
        let (r, _) = self.ch_rw(&xs, 0, 3, &[aey], d12s)?;
        steps.push(r);
        self.mf_chain(steps)
    }
}
