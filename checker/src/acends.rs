//! Cell entries of a cone with any ends: a_y ; θ′ → a_x ; θ, each θ optional
//! (`CellEnds`), such as f : b ; G → a ; F of a comma object. acone.rs,
//! acbeta.rs and adf.rs hold β, uniqueness and D_f for entries a_y → a_x ; θ in
//! the shape that the β at an arrow of Λ on cells (acbca.rs) is read from. Here
//! they are for all ends, with the cell moved to the components' ends:
//!
//! ```text
//! ê := as(k, υ_v, θ)⁻¹ ; (e ▹ θ) : k ; (υ_v ; θ) ≡ c_v ; θ   for e : k ; υ_v ≡ c_v
//!      (ê := e when no θ follows)
//! β-shape at k :  mv(k ◃ υ_f, ê_y, ê_x) ≡ c_f
//! ```
//!
//! The ends of the 2-cells are variables in every head, so that a head's context
//! contracts to a pasting context; the θ's are only in heads without 2-cells.

use crate::acone::CellEnds;
use crate::check::{Checker, R};
use crate::grpd::Gen;
use crate::syntax::*;

/// D_f : mv(u ◃ â_f, Ĝ_y, Ĝ_x) ≡ c_f with G_v : u ; â_v ≡ c_v
pub(crate) struct AceDf {
    pub eq: TmId,
    pub gy: TmId,
    pub gx: TmId,
}

impl Checker {
    /// P, Q and the type of maps P → Q
    fn ace_hom(ck: &mut Checker, g: &mut Gen) -> TyId {
        let s = ck.st.star;
        let p = g.v(ck, "P", s);
        let q = g.v(ck, "Q", s);
        ck.st.arr(s, p, q)
    }

    fn ace_eqv(&mut self, g: &mut Gen, n: &str, a: TmId, b: TmId) -> R<TmId> {
        let t = self.eqv_of(a, b)?;
        Ok(g.v(self, n, t))
    }

    /// e ▹ θ : x ▹ θ → y ▹ θ for a cell e : x → y between 2-cells
    pub(crate) fn ace_whisk3(&mut self, e: TmId, th: TmId) -> R<TmId> {
        let hd = self.mf_head("ace_whisk3", &mut |ck, g| {
            let mt = Self::ace_hom(ck, g);
            let (s, _, q) = ck.arr_parts(mt, "e ▹ θ")?;
            let a = g.v(ck, "a", mt);
            let b = g.v(ck, "b", mt);
            let xt = ck.st.arr(mt, a, b);
            let x = g.v(ck, "x", xt);
            let y = g.v(ck, "y", xt);
            let et = ck.st.arr(xt, x, y);
            g.v(ck, "e", et);
            let r = g.v(ck, "R", s);
            let tt = ck.st.arr(s, q, r);
            let th = g.v(ck, "th", tt);
            let l = ck.whisk_r(x, th)?;
            let r = ck.whisk_r(y, th)?;
            let t = ck.infer(l)?;
            Ok(ck.st.arr(t, l, r))
        })?;
        let (xt, x, y) = self.cell_of(e)?;
        let (mt, a, b) = self.arr_parts(xt, "e ▹ θ")?;
        let (_, p, q) = self.arr_parts(mt, "e ▹ θ")?;
        let (_, r) = self.ends3(th)?;
        self.coh_at(hd, vec![p, q, a, b, x, y, e, r, th])
    }

    /// ê (module comment)
    pub(crate) fn ace_hat(&mut self, k: TmId, u: TmId, e: TmId, th: Option<TmId>) -> R<TmId> {
        let Some(th) = th else { return Ok(e) };
        let a = self.mf_as(k, u, th)?;
        let a = self.esym1(a)?;
        let w = self.mf_wr(e, th)?;
        self.etr_any(a, w)
    }

    /// K(k′) ≡ λ ; ê⁻¹ from L : k′ ≡ λ ; e⁻¹ (at an end with θ)
    fn ace_lk(&mut self, k: TmId, u: TmId, e: TmId, l: TmId, th: Option<TmId>) -> R<TmId> {
        let Some(th) = th else { return Ok(l) };
        let hd = self.mf_head("ace_lk", &mut |ck, g| {
            let s = ck.st.star;
            let v = g.v(ck, "V", s);
            let t = g.v(ck, "L", s);
            let kt = ck.st.arr(s, v, t);
            let k = g.v(ck, "k", kt);
            let a = g.v(ck, "A", s);
            let ut = ck.st.arr(s, t, a);
            let u = g.v(ck, "u", ut);
            let b = g.v(ck, "B", s);
            let tt = ck.st.arr(s, a, b);
            let th = g.v(ck, "th", tt);
            let ct = ck.st.arr(s, v, a);
            let c = g.v(ck, "c", ct);
            let ku = ck.comp(k, u)?;
            let e = ck.ace_eqv(g, "e", ku, c)?;
            let lam = ck.cone_lueq(c)?;
            let es = ck.esym1(e)?;
            let r = ck.etr_any(lam, es)?;
            let kpt = ck.infer(r)?;
            let kp = g.v(ck, "kp", kpt);
            ck.ace_eqv(g, "l", kp, r)?;
            let lhs = ck.ac_k_end(kp, Some(th))?;
            let eh = ck.ace_hat(k, u, e, Some(th))?;
            let ehs = ck.esym1(eh)?;
            let cth = ck.comp(c, th)?;
            let lam2 = ck.cone_lueq(cth)?;
            let rhs = ck.etr_any(lam2, ehs)?;
            ck.eqv_of(lhs, rhs)
        })?;
        let (v, t) = self.ends3(k)?;
        let (a, b) = self.ends3(th)?;
        let (_, _, c) = self.eq_ends(e)?;
        let (_, kp, _) = self.eq_ends(l)?;
        self.coh_at(hd, vec![v, t, k, a, u, b, th, c, e, kp, l])
    }

    /// the variables shared by `ace_conj` and `ace_unconj`: w : p → q,
    /// c, d, ê_y : p ≡ c, ê_x : q ≡ d, f : c → d, K_y, K_x with
    /// K ≡ λ ; ê⁻¹; and the two terms mv(w, ê_y, ê_x) and conj(K_y, 1 ◃ f, K_x)
    fn ace_cj_vars(ck: &mut Checker, g: &mut Gen) -> R<(TmId, TmId, TmId, TmId)> {
        let mt = Self::ace_hom(ck, g);
        let (_, v, _) = ck.arr_parts(mt, "ace")?;
        let p = g.v(ck, "p", mt);
        let q = g.v(ck, "q", mt);
        let wt = ck.st.arr(mt, p, q);
        let w = g.v(ck, "w", wt);
        let c = g.v(ck, "c", mt);
        let ey = ck.ace_eqv(g, "ey", p, c)?;
        let d = g.v(ck, "d", mt);
        let ex = ck.ace_eqv(g, "ex", q, d)?;
        let ft = ck.st.arr(mt, c, d);
        let f = g.v(ck, "f", ft);
        let mut ks = vec![];
        for (c, e, n) in [(c, ey, "y"), (d, ex, "x")] {
            let lam = ck.cone_lueq(c)?;
            let es = ck.esym1(e)?;
            let r = ck.etr_any(lam, es)?;
            let kt = ck.infer(r)?;
            let k = g.v(ck, &format!("K{}", n), kt);
            ck.ace_eqv(g, &format!("L{}", n), k, r)?;
            ks.push(k);
        }
        let iv = ck.id(v)?;
        let one = ck.whisk_l(iv, f)?;
        let m = ck.mv(w, ey, ex)?;
        let cj = ck.mf_conj(ks[0], one, ks[1])?;
        Ok((w, f, m, cj))
    }

    fn ace_cj_args(&mut self, w: TmId, eh: [TmId; 2], f: TmId, lk: [TmId; 2]) -> R<Vec<TmId>> {
        let (mt, p, q) = self.cell_of(w)?;
        let (_, v, a) = self.arr_parts(mt, "ace")?;
        let (_, c, d) = self.cell_of(f)?;
        let (_, ky, _) = self.eq_ends(lk[0])?;
        let (_, kx, _) = self.eq_ends(lk[1])?;
        Ok(vec![v, a, p, q, w, c, eh[0], d, eh[1], f, ky, lk[0], kx, lk[1]])
    }

    /// conj(K_y, 1 ◃ f, K_x) ≡ w from B : mv(w, ê_y, ê_x) ≡ f
    fn ace_conj(&mut self, w: TmId, eh: [TmId; 2], f: TmId, lk: [TmId; 2], b: TmId) -> R<TmId> {
        let hd = self.mf_head("ace_conj", &mut |ck, g| {
            let (w, f, m, cj) = Self::ace_cj_vars(ck, g)?;
            ck.ace_eqv(g, "B", m, f)?;
            ck.eqv_of(cj, w)
        })?;
        let mut a = self.ace_cj_args(w, eh, f, lk)?;
        a.push(b);
        self.coh_at(hd, a)
    }

    /// mv(w, ê_y, ê_x) ≡ f from X : w ≡ conj(K_y, 1 ◃ f, K_x)
    fn ace_unconj(&mut self, w: TmId, eh: [TmId; 2], f: TmId, lk: [TmId; 2], x: TmId) -> R<TmId> {
        let hd = self.mf_head("ace_unconj", &mut |ck, g| {
            let (w, f, m, cj) = Self::ace_cj_vars(ck, g)?;
            ck.ace_eqv(g, "X", w, cj)?;
            ck.eqv_of(m, f)
        })?;
        let mut a = self.ace_cj_args(w, eh, f, lk)?;
        a.push(x);
        self.coh_at(hd, a)
    }

    /// uniq's morphism cell at a cell entry, Nat⟨k⟩(1 ◃ σ_f) ≡ k ◃ υ_f, from
    /// the β-shape at k (`acu_cell` for any ends)
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn ace_cell(&mut self, b: StructureId, sg: &[TmId], ups: &[TmId], hm: &[TmId], e: &[Option<TmId>], j: usize, bf: TmId) -> R<TmId> {
        let CellEnds { y, thy, x, thx } = self.ac_ends(b, j)?;
        let k = hm[0];
        let dc = self.ac_det_cell(b, sg, ups, hm, j)?;
        let (mut eh, mut lk) = (vec![], vec![]);
        for (v, th) in [(y, thy), (x, thx)] {
            let ev = e[v - 1].ok_or("internal: uniq, a cell entry before its leg")?;
            let (d, r) = self.etr_parts(hm[v])?;
            let l = self.ac_cancel(d, r)?;
            eh.push(self.ace_hat(k, ups[v], ev, th)?);
            lk.push(self.ace_lk(k, ups[v], ev, l, th)?);
        }
        let w = self.whisk_l(k, ups[j])?;
        let c = self.ace_conj(w, [eh[0], eh[1]], sg[j], [lk[0], lk[1]], bf)?;
        self.mf_etr(dc, c)
    }

    /// β at a cell entry: mv([σ] ◃ υ_j, ê_y, ê_x) ≡ σ_j, and e_y, e_x
    pub(crate) fn ace_beta(&mut self, b: StructureId, sg: &[TmId], j: usize) -> R<(TmId, [TmId; 2])> {
        self.sig_structure(b, sg, "β of a cone")?;
        let CellEnds { y, thy, x, thx } = self.ac_ends(b, j)?;
        let n = self.sig_entries(b)?.1.len();
        let hm: Vec<TmId> = (0..n).map(|q| self.st.tm(Tm::Sg(SgK::Lift(q as u32), b, sg.to_vec()))).collect();
        let ups = self.sig_upsilon(b)?;
        let k = hm[0];
        let xp = self.ac_det_conj(b, sg, j)?;
        let (mut es, mut eh, mut lk) = (vec![], vec![], vec![]);
        for (v, th) in [(y, thy), (x, thx)] {
            let e = self.cone_beta_eq(b, sg, v)?;
            let d = self.cone_det(b, sg, &ups, &hm, v)?;
            let lam = self.cone_lueq(sg[v])?;
            let l = self.ac_l1(d, hm[v], lam)?;
            eh.push(self.ace_hat(k, ups[v], e, th)?);
            lk.push(self.ace_lk(k, ups[v], e, l, th)?);
            es.push(e);
        }
        let w = self.whisk_l(k, ups[j])?;
        let r = self.ace_unconj(w, [eh[0], eh[1]], sg[j], [lk[0], lk[1]], xp)?;
        Ok((r, [es[0], es[1]]))
    }

    /// β at a cell entry as the surface has it:
    /// (Λc ◃ π_j) ; t_x ≡ t_y ; c_j with t_v := assoc(Λc, π_v, θ) ; (β_v ▹ θ),
    /// or β_v when no θ follows
    pub(crate) fn ace_beta_cells(&mut self, b: StructureId, sg: &[TmId], j: usize) -> R<TmId> {
        let (be, es) = self.ace_beta(b, sg, j)?;
        let CellEnds { y, thy, x, thx } = self.ac_ends(b, j)?;
        let ups = self.sig_upsilon(b)?;
        let k = self.st.tm(Tm::Sg(SgK::Lift(0), b, sg.to_vec()));
        let w = self.whisk_l(k, ups[j])?;
        let ey = self.ace_hat(k, ups[y], es[0], thy)?;
        let ex = self.ace_hat(k, ups[x], es[1], thx)?;
        // w ; |ê_x| ≡ |ê_y| ; c
        let hd = self.mf_head("ace_sq", &mut |ck, g| {
            let mt = Self::ace_hom(ck, g);
            let p = g.v(ck, "p", mt);
            let q = g.v(ck, "q", mt);
            let wt = ck.st.arr(mt, p, q);
            let w = g.v(ck, "w", wt);
            let c = g.v(ck, "c", mt);
            let ey = ck.ace_eqv(g, "ey", p, c)?;
            let d = g.v(ck, "d", mt);
            let ex = ck.ace_eqv(g, "ex", q, d)?;
            let ft = ck.st.arr(mt, c, d);
            let f = g.v(ck, "f", ft);
            let m = ck.mv(w, ey, ex)?;
            ck.ace_eqv(g, "B", m, f)?;
            let ax = ck.coh_abs(ex)?;
            let l = ck.comp(w, ax)?;
            let ay = ck.coh_abs(ey)?;
            let r = ck.comp(ay, f)?;
            ck.eqv_of(l, r)
        })?;
        let (mt, p, q) = self.cell_of(w)?;
        let (_, v, a) = self.arr_parts(mt, "β at a cell entry")?;
        let (_, c, d) = self.cell_of(sg[j])?;
        let mut eq = self.coh_at(hd, vec![v, a, p, q, w, c, ey, d, ex, sg[j], be])?;
        if let Some(th) = thx {
            let (h, a, bb) = self.ace_abs_hat(k, ups[x], es[1], th)?;
            let s = self.mf_vwl(w, h)?;
            let v3 = self.ac_v3(w, a, bb)?;
            let ss = self.mf_esym(s)?;
            eq = self.mf_chain(vec![v3, ss, eq])?;
        }
        if let Some(th) = thy {
            let (h, a, bb) = self.ace_abs_hat(k, ups[y], es[0], th)?;
            let s = self.ac_vwr(h, sg[j])?;
            let va = self.ac_va(a, bb, sg[j])?;
            let vas = self.mf_esym(va)?;
            let v3 = self.ac_v3(a, bb, sg[j])?;
            let v3s = self.mf_esym(v3)?;
            eq = self.mf_chain(vec![eq, s, vas, v3s])?;
        }
        Ok(eq)
    }

    /// |ê| ≡ assoc(k, u, θ) ; (|e| ▹ θ), and the two cells
    fn ace_abs_hat(&mut self, k: TmId, u: TmId, e: TmId, th: TmId) -> R<(TmId, TmId, TmId)> {
        let hd = self.mf_head("ace_abs_hat", &mut |ck, g| {
            let s = ck.st.star;
            let v = g.v(ck, "V", s);
            let t = g.v(ck, "L", s);
            let kt = ck.st.arr(s, v, t);
            let k = g.v(ck, "k", kt);
            let a = g.v(ck, "A", s);
            let ut = ck.st.arr(s, t, a);
            let u = g.v(ck, "u", ut);
            let b = g.v(ck, "B", s);
            let tt = ck.st.arr(s, a, b);
            let th = g.v(ck, "th", tt);
            let ct = ck.st.arr(s, v, a);
            let c = g.v(ck, "c", ct);
            let ku = ck.comp(k, u)?;
            let e = ck.ace_eqv(g, "e", ku, c)?;
            let eh = ck.ace_hat(k, u, e, Some(th))?;
            let l = ck.coh_abs(eh)?;
            let ar = ck.assoc_r(k, u, th)?;
            let ae = ck.coh_abs(e)?;
            let aw = ck.whisk_r(ae, th)?;
            let r = ck.comp(ar, aw)?;
            ck.eqv_of(l, r)
        })?;
        let (v, t) = self.ends3(k)?;
        let (a, b) = self.ends3(th)?;
        let (_, _, c) = self.eq_ends(e)?;
        let h = self.coh_at(hd, vec![v, t, k, a, u, b, th, c, e])?;
        let ar = self.assoc_r(k, u, th)?;
        let ae = self.coh_abs(e)?;
        let aw = self.whisk_r(ae, th)?;
        Ok((h, ar, aw))
    }

    /// K ≡ Ĝ⁻¹ at an end of D_f, for the K that D₀ : u ◃ â_f ≡ mv(c_f, K_y, K_x)
    /// gives there: with θ, K = t₀⁻¹ ; Kp_b ; (U ▹ u) (over Tk for U)
    #[allow(clippy::too_many_arguments)]
    fn ace_zq(&mut self, ws: &[TmId], z: TmId, um: TmId, ah: TmId, be: TmId, kx: TmId, th: TmId, uu: TmId, tk: TmId) -> R<TmId> {
        let n = ws.len();
        let h = self.mf_head(&format!("ace_zq{}", n), &mut |ck, g| {
            let st = ck.st.star;
            let ws = ck.objs_n(g, n, "W");
            let kv = g.v(ck, "K", st);
            let t = g.v(ck, "T", st);
            let ut = ck.st.multi([ws.clone(), vec![kv]].concat(), t);
            let um = g.v(ck, "um", ut);
            let a = g.v(ck, "A", st);
            let at = ck.st.arr(st, t, a);
            let ah = g.v(ck, "ah", at);
            let mta = ck.st.multi([ws.clone(), vec![kv]].concat(), a);
            let p = g.v(ck, "p", mta);
            let ua = ck.comp(um, ah)?;
            let be = ck.ace_eqv(g, "be", ua, p)?;
            let b = g.v(ck, "B", st);
            let tht = ck.st.arr(st, a, b);
            let th = g.v(ck, "th", tht);
            let bt = ck.st.arr(st, t, b);
            let bb = g.v(ck, "b", bt);
            let ht = ck.comp(ah, th)?;
            let uu = ck.ace_eqv(g, "U", bb, ht)?;
            let ub = ck.comp(um, bb)?;
            let tp = ck.mcomp_canon(vec![th, p])?;
            let bc = ck.ace_eqv(g, "bc", ub, tp)?;
            let uw = ck.eqv_whisk_pub(uu, &[um])?;
            let hh = ck.acs_tas(um, ah, th, be)?;
            let r = ck.etr_any(uw, hh)?;
            ck.ace_eqv(g, "tk", bc, r)?;
            let pk = ck.st.multi(vec![], kv);
            let z = g.v(ck, "z", pk);
            let mt = ck.st.multi(ws.clone(), a);
            let c = g.v(ck, "c", mt);
            let pz = ck.plug(p, &ws, &[z])?;
            let kx = ck.ace_eqv(g, "kx", pz, c)?;
            let u = ck.plug(um, &ws, &[z])?;
            let t0 = ck.acs_thz(th, p, z, kx)?;
            let t0s = ck.esym1(t0)?;
            let kpb = ck.adf_kp(um, bb, bc, &ws, z)?;
            let uwu = ck.eqv_whisk_pub(uu, &[u])?;
            let k2 = ck.etr_any(kpb, uwu)?;
            let l = ck.etr_any(t0s, k2)?;
            let gx = ck.adf_g(um, ah, be, &ws, z, kx)?;
            let gh = ck.ace_hat(u, ah, gx, Some(th))?;
            let r = ck.esym1(gh)?;
            ck.eqv_of(l, r)
        })?;
        let ut = self.infer(um)?;
        let (ins, t) = self.io(ut)?;
        let (_, a) = self.ends3(ah)?;
        let (_, _, p) = self.eq_ends(be)?;
        let (_, b) = self.ends3(th)?;
        let (_, bb, _) = self.eq_ends(uu)?;
        let (_, _, c) = self.eq_ends(kx)?;
        let (_, bc, _) = self.eq_ends(tk)?;
        let mut args = ws.to_vec();
        args.extend([ins[n], t, um, a, ah, p, be, b, th, bb, uu, bc, tk, z, c, kx]);
        self.coh_at(h, args)
    }

    /// D_f for the arrow component â_f of Λ on cells, at the end ε
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn ace_df(&mut self, tb: StructureId, ths: [Option<TmId>; 2], mx: TmId, my: TmId, cf: TmId, cf2: TmId, mf: TmId, eps: usize) -> R<AceDf> {
        let bi = self.interval()?;
        let x0 = self.st.tm(Tm::Sg(SgK::Up(1 + eps as u32), bi, vec![]));
        let ke = if eps == 0 { SgK::ArrK0 } else { SgK::ArrK1 };
        let sg = self.ac_sigma_at(ths, mx, my, cf, cf2, mf)?;
        let (cut, _, _, _) = self.ac_cut(tb, sg.cell)?;
        let um = self.sig_upsilon(tb)?[1];
        let umt = self.infer(um)?;
        let (vs, _) = self.io(umt)?;
        let ws = vs[..vs.len() - 1].to_vec();
        let u = self.plug(um, &ws, &[x0])?;
        let (_, src, tgt) = self.cell_of(cut)?;
        let uy = self.ac_tends(tb, ths[0], my, src)?;
        let ux = self.ac_tends(tb, ths[1], mx, tgt)?;
        let af = self.mv(cut, uy, ux)?;
        // D₀ : u ◃ â_f ≡ mv(c_f, K_y, K_x)
        let b1 = self.acc_wmv(u, cut, uy, ux)?;
        let cbeta = self.acc_cutbeta(tb, sg.cell)?;
        let cb = self.adf_mvsolve(cbeta)?;
        let pb = self.adf_pb(um, cut, cb, &ws, x0)?;
        let mut d0 = b1;
        let ea = self.adf_ea(&sg, &ws, eps)?;
        for s in [pb, ea] {
            let (_, _, r) = self.eq_ends(d0)?;
            let (a, b) = self.adf_mvk_pub(r)?;
            let s = self.adf_sub(s, a, b)?;
            d0 = self.mf_etr(d0, s)?;
        }
        let (_, _, d0r) = self.eq_ends(d0)?;
        let (kay, kax) = self.adf_mvk_pub(d0r)?;
        // at each end: G, Ĝ and K ≡ Ĝ⁻¹
        let (mut gs, mut gh, mut ys) = (vec![], vec![], vec![]);
        for (th, m, uu, have) in [(ths[0], my, uy, kay), (ths[1], mx, ux, kax)] {
            let (_, c, c2) = self.cell_of(m)?;
            let p = self.acs_sg_pub(SgK::ArrL, vec![c, c2, m])?;
            let k0 = self.acs_sg_pub(ke.clone(), vec![c, c2, m])?;
            let (a, be) = self.acs_tlift(tb, p)?;
            let gv = self.adf_g(um, a, be, &ws, x0, k0)?;
            let y = match th {
                None => {
                    let kp = self.adf_kp(um, a, be, &ws, x0)?;
                    self.adf_y(u, a, kp, k0)?
                }
                Some(th) => {
                    let tk = self.ac_tlk(tb, uu)?;
                    let tk = self.adf_sl(tk)?;
                    self.ace_zq(&ws, x0, um, a, be, k0, th, uu, tk)?
                }
            };
            let (_, l, _) = self.eq_ends(y)?;
            if l != have {
                return Err(format!("internal: D_f, the ≡ at an end differs:\n  {}\n  {}", self.pp(l), self.pp(have)));
            }
            gh.push(self.ace_hat(u, a, gv, th)?);
            gs.push(gv);
            ys.push(y);
        }
        let w = self.whisk_l(u, af)?;
        let f = if eps == 0 { cf } else { cf2 };
        let eq = self.ace_solve(w, d0, [gh[0], gh[1]], [ys[0], ys[1]], f)?;
        Ok(AceDf { eq, gy: gs[0], gx: gs[1] })
    }

    /// mv(w, a, b) ≡ f from D : w ≡ mv(f, a′, b′), a′ ≡ a⁻¹, b′ ≡ b⁻¹
    fn ace_solve(&mut self, w: TmId, d: TmId, ab: [TmId; 2], y: [TmId; 2], f: TmId) -> R<TmId> {
        let (mt, p, q) = self.cell_of(w)?;
        let (ins, o) = self.io(mt)?;
        let n = ins.len();
        let hd = self.mf_head(&format!("ace_solve{}", n), &mut |ck, g| {
            let ws = ck.objs_n(g, n, "W");
            let s = ck.st.star;
            let o = g.v(ck, "O", s);
            let mt = ck.st.multi(ws, o);
            let p = g.v(ck, "p", mt);
            let q = g.v(ck, "q", mt);
            let c = g.v(ck, "c", mt);
            let d = g.v(ck, "d", mt);
            let ft = ck.st.arr(mt, c, d);
            let f = g.v(ck, "f", ft);
            let mut ab = vec![];
            let mut sy = vec![];
            for (n, p, c) in [("a", p, c), ("b", q, d)] {
                let a = ck.ace_eqv(g, n, p, c)?;
                let s = ck.ace_eqv(g, &format!("{}s", n), c, p)?;
                let r = ck.esym1(a)?;
                ck.ace_eqv(g, &format!("Y{}", n), s, r)?;
                ab.push(a);
                sy.push(s);
            }
            let m = ck.mv(f, sy[0], sy[1])?;
            let wt = ck.st.arr(mt, p, q);
            let w = g.v(ck, "w", wt);
            ck.ace_eqv(g, "D", w, m)?;
            let l = ck.mv(w, ab[0], ab[1])?;
            ck.eqv_of(l, f)
        })?;
        let (_, c, dd) = self.cell_of(f)?;
        let mut a = ins;
        a.extend([o, p, q, c, dd, f]);
        for i in 0..2 {
            let (_, s, _) = self.eq_ends(y[i])?;
            a.extend([ab[i], s, y[i]]);
        }
        a.extend([w, d]);
        self.coh_at(hd, a)
    }

    /// ê(e) ≡ as(u, l, π ; θ) ; (u ◃ ê(e^L)) ; ê(G) for e := as(u, l, π) ;
    /// (u ◃ e^L) ; G, and refl when no θ follows; with the right side
    fn ace_hats(&mut self, u: TmId, l: TmId, pi: TmId, el: TmId, gv: TmId, th: Option<TmId>) -> R<(TmId, TmId)> {
        let sides = |ck: &mut Checker, u: TmId, l: TmId, pi: TmId, el: TmId, gv: TmId, th: Option<TmId>| -> R<(TmId, TmId)> {
            let chain = |ck: &mut Checker, pi: TmId, el: TmId, gv: TmId| -> R<TmId> {
                let a = ck.mf_as(u, l, pi)?;
                let w = ck.mf_wl(u, el)?;
                ck.mf_chain(vec![a, w, gv])
            };
            let e = chain(ck, pi, el, gv)?;
            let (_, _, ah) = ck.eq_ends(el)?;
            let k = ck.comp(u, l)?;
            let lhs = ck.ace_hat(k, pi, e, th)?;
            let pt = match th { Some(th) => ck.comp(pi, th)?, None => pi };
            let elh = ck.ace_hat(l, pi, el, th)?;
            let gh = ck.ace_hat(u, ah, gv, th)?;
            Ok((lhs, chain(ck, pt, elh, gh)?))
        };
        let (lhs, rhs) = sides(self, u, l, pi, el, gv, th)?;
        let Some(th) = th else { return Ok((self.refl_any(lhs)?, rhs)) };
        let hd = self.mf_head("ace_hats", &mut |ck, g| {
            let s = ck.st.star;
            let v = g.v(ck, "V", s);
            let t = g.v(ck, "T", s);
            let ut = ck.st.arr(s, v, t);
            let u = g.v(ck, "u", ut);
            let lo = g.v(ck, "L", s);
            let lt = ck.st.arr(s, t, lo);
            let l = g.v(ck, "l", lt);
            let a = g.v(ck, "A", s);
            let pt = ck.st.arr(s, lo, a);
            let pi = g.v(ck, "pi", pt);
            let b = g.v(ck, "B", s);
            let tt = ck.st.arr(s, a, b);
            let th = g.v(ck, "th", tt);
            let at = ck.st.arr(s, t, a);
            let ah = g.v(ck, "ah", at);
            let lp = ck.comp(l, pi)?;
            let el = ck.ace_eqv(g, "el", lp, ah)?;
            let ct = ck.st.arr(s, v, a);
            let c = g.v(ck, "c", ct);
            let ua = ck.comp(u, ah)?;
            let gv = ck.ace_eqv(g, "G", ua, c)?;
            let (x, y) = sides(ck, u, l, pi, el, gv, Some(th))?;
            ck.eqv_of(x, y)
        })?;
        let (v, t) = self.ends3(u)?;
        let (_, lo) = self.ends3(l)?;
        let (a, b) = self.ends3(th)?;
        let (_, _, ah) = self.eq_ends(el)?;
        let (_, _, c) = self.eq_ends(gv)?;
        let r = self.coh_at(hd, vec![v, t, u, lo, l, a, pi, b, th, ah, el, c, gv])?;
        Ok((r, rhs))
    }

    /// the β-shape at k := u ; [σ_T] for the cell entry j, from the β at j of
    /// [σ_T] and D_f (`acb_bf` for any ends)
    pub(crate) fn ace_bf(&mut self, b: StructureId, u: TmId, sgt: &[TmId], j: usize, df: &AceDf) -> R<TmId> {
        let CellEnds { y, thy, x, thx } = self.ac_ends(b, j)?;
        let ups = self.sig_upsilon(b)?;
        let l = self.st.tm(Tm::Sg(SgK::Lift(0), b, sgt.to_vec()));
        self.infer(l)?;
        let (bl, els) = self.ace_beta(b, sgt, j)?;
        let hd = self.mf_head("ace_bf", &mut |ck, g| {
            let s = ck.st.star;
            let v = g.v(ck, "V", s);
            let t = g.v(ck, "T", s);
            let ut = ck.st.arr(s, v, t);
            let u = g.v(ck, "u", ut);
            let lo = g.v(ck, "L", s);
            let lt = ck.st.arr(s, t, lo);
            let l = g.v(ck, "l", lt);
            let b = g.v(ck, "B", s);
            let rt = ck.st.arr(s, lo, b);
            let r = [g.v(ck, "ry", rt), g.v(ck, "rx", rt)];
            let pt = ck.st.arr(rt, r[0], r[1]);
            let pf = g.v(ck, "pf", pt);
            let at = ck.st.arr(s, t, b);
            let ct = ck.st.arr(s, v, b);
            let (mut als, mut cs, mut els, mut gs, mut qs) = (vec![], vec![], vec![], vec![], vec![]);
            for i in 0..2 {
                let al = g.v(ck, &format!("al{}", i), at);
                let lr = ck.comp(l, r[i])?;
                let el = ck.ace_eqv(g, &format!("el{}", i), lr, al)?;
                let c = g.v(ck, &format!("c{}", i), ct);
                let ua = ck.comp(u, al)?;
                let gv = ck.ace_eqv(g, &format!("G{}", i), ua, c)?;
                let a = ck.mf_as(u, l, r[i])?;
                let w = ck.mf_wl(u, el)?;
                let ch = ck.mf_chain(vec![a, w, gv])?;
                let qt = ck.infer(ch)?;
                let q = g.v(ck, &format!("q{}", i), qt);
                ck.ace_eqv(g, &format!("Q{}", i), q, ch)?;
                als.push(al);
                cs.push(c);
                els.push(el);
                gs.push(gv);
                qs.push(q);
            }
            let aft = ck.st.arr(at, als[0], als[1]);
            let af = g.v(ck, "af", aft);
            let lw = ck.whisk_l(l, pf)?;
            let m = ck.mv(lw, els[0], els[1])?;
            ck.ace_eqv(g, "BL", m, af)?;
            let cft = ck.st.arr(ct, cs[0], cs[1]);
            let cf = g.v(ck, "cf", cft);
            let uw = ck.whisk_l(u, af)?;
            let m = ck.mv(uw, gs[0], gs[1])?;
            ck.ace_eqv(g, "DF", m, cf)?;
            let k = ck.comp(u, l)?;
            let kw = ck.whisk_l(k, pf)?;
            let m = ck.mv(kw, qs[0], qs[1])?;
            ck.eqv_of(m, cf)
        })?;
        let (v, t) = self.ends3(u)?;
        let (_, lo) = self.ends3(l)?;
        let (rt, ry, rx) = self.cell_of(ups[j])?;
        let (_, _, bb) = self.arr_parts(rt, "ace_bf")?;
        let mut args = vec![v, t, u, lo, l, bb, ry, rx, ups[j]];
        for (i, (v, th, gv)) in [(y, thy, df.gy), (x, thx, df.gx)].into_iter().enumerate() {
            let (qq, _) = self.ace_hats(u, l, ups[v], els[i], gv, th)?;
            let elh = self.ace_hat(l, ups[v], els[i], th)?;
            let (_, _, ah) = self.eq_ends(els[i])?;
            let gh = self.ace_hat(u, ah, gv, th)?;
            let (_, _, al) = self.eq_ends(elh)?;
            let (_, _, c) = self.eq_ends(gh)?;
            let (_, q, _) = self.eq_ends(qq)?;
            args.extend([al, elh, c, gh, q, qq]);
        }
        let (_, _, cf) = self.eq_ends(df.eq)?;
        args.extend([sgt[j], bl, cf, df.eq]);
        self.coh_at(hd, args)
    }

    /// η : [h ; υ⃗, σ⃗_f] ≡ h with σ_f := assoc(h, υ_y, θ′) ; (h ◃ υ_f) ;
    /// assoc′(h, υ_x, θ), without the associator at an end where no map follows
    pub(crate) fn ace_eta(&mut self, b: StructureId, h: TmId) -> R<TmId> {
        let n = self.sig_entries(b)?.1.len();
        let ups = self.sig_upsilon(b)?;
        let ht = self.infer(h)?;
        let (_, v, _) = self.arr_parts(ht, "η of a cone")?;
        let mut sg = vec![v];
        let (mut e, mut bf) = (vec![], vec![]);
        for j in 1..n {
            if self.cone_legs_at(b, j).is_some() {
                let c = self.comp(h, ups[j])?;
                sg.push(c);
                e.push(Some(self.refl_any(c)?));
                bf.push(None);
                continue;
            }
            let CellEnds { y, thy, x, thx } = self.ac_ends(b, j)?;
            let w = self.whisk_l(h, ups[j])?;
            // per end: ê, and the associator α with α ≡ |ê⁻¹| at y, |ê| at x
            let mut eh = vec![];
            let mut al = vec![];
            for (q, v, th) in [(0, y, thy), (1, x, thx)] {
                let ev = e[v - 1].ok_or("internal: η, a cell entry before its leg")?;
                eh.push(self.ace_hat(h, ups[v], ev, th)?);
                al.push(match th { Some(th) => Some(self.ace_eta_as(h, ups[v], th, q == 1)?), None => None });
            }
            let hd = self.mf_head(&format!("ace_eta{}{}", al[0].is_some(), al[1].is_some()), &mut |ck, g| {
                let mt = Self::ace_hom(ck, g);
                let p = g.v(ck, "p", mt);
                let q = g.v(ck, "q", mt);
                let wt = ck.st.arr(mt, p, q);
                let w = g.v(ck, "w", wt);
                let mut path = vec![w];
                let mut es = vec![];
                for (i, p) in [p, q].into_iter().enumerate() {
                    if al[i].is_none() {
                        es.push(ck.refl_any(p)?);
                        continue;
                    }
                    let c = g.v(ck, &format!("c{}", i), mt);
                    let e = ck.ace_eqv(g, &format!("e{}", i), p, c)?;
                    let ae = if i == 0 { ck.esym1(e)? } else { e };
                    let r = ck.coh_abs(ae)?;
                    let at = ck.infer(r)?;
                    let a = g.v(ck, &format!("a{}", i), at);
                    ck.ace_eqv(g, &format!("A{}", i), a, r)?;
                    if i == 0 { path.insert(0, a) } else { path.push(a) }
                    es.push(e);
                }
                let l = ck.mv(w, es[0], es[1])?;
                let r = ck.ace_path(&path)?;
                ck.eqv_of(l, r)
            })?;
            let (mt, p, q) = self.cell_of(w)?;
            let (_, vv, a) = self.arr_parts(mt, "η of a cone")?;
            let mut args = vec![vv, a, p, q, w];
            let mut path = vec![w];
            for i in 0..2 {
                let Some(ea) = al[i] else { continue };
                let (_, a, _) = self.eq_ends(ea)?;
                let (_, _, c) = self.eq_ends(eh[i])?;
                args.extend([c, eh[i], a, ea]);
                if i == 0 { path.insert(0, a) } else { path.push(a) }
            }
            sg.push(self.ace_path(&path)?);
            e.push(None);
            bf.push(Some(self.coh_at(hd, args)?));
        }
        self.ac_uniq(b, &sg, h, &e, &bf)
    }

    /// the composite of one, two or three cells
    fn ace_path(&mut self, p: &[TmId]) -> R<TmId> {
        match *p {
            [a] => Ok(a),
            [a, b] => self.comp(a, b),
            [a, b, c] => self.comp3(a, b, c),
            _ => Err("internal: a path of one to three cells".into()),
        }
    }

    /// assoc′(h, u, θ) ≡ |ê(refl)|, or assoc(h, u, θ) ≡ |ê(refl)⁻¹|
    fn ace_eta_as(&mut self, h: TmId, u: TmId, th: TmId, fwd: bool) -> R<TmId> {
        let hd = self.mf_head(&format!("ace_eta_as{}", fwd), &mut |ck, g| {
            let s = ck.st.star;
            let v = g.v(ck, "V", s);
            let t = g.v(ck, "L", s);
            let kt = ck.st.arr(s, v, t);
            let h = g.v(ck, "h", kt);
            let a = g.v(ck, "A", s);
            let ut = ck.st.arr(s, t, a);
            let u = g.v(ck, "u", ut);
            let b = g.v(ck, "B", s);
            let tt = ck.st.arr(s, a, b);
            let th = g.v(ck, "th", tt);
            let c = ck.comp(h, u)?;
            let rf = ck.refl_any(c)?;
            let e = ck.ace_hat(h, u, rf, Some(th))?;
            let e = if fwd { e } else { ck.esym1(e)? };
            let r = ck.coh_abs(e)?;
            let l = if fwd { ck.assoc_r(h, u, th)? } else { ck.assoc_fwd(h, u, th)? };
            ck.eqv_of(l, r)
        })?;
        let (v, t) = self.ends3(h)?;
        let (a, b) = self.ends3(th)?;
        self.coh_at(hd, vec![v, t, h, a, u, b, th])
    }
}
