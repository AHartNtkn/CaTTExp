//! (T-lim) at n = 0, for a cone of legs: (s, ε) of L from (s_j, ε_j) of its
//! legs, ε : s ; δ₀ ≡ 1 over P := P₂(L), whose generic pair is f, g : y → x ; 1.
//!
//! In a 0-truncated C the arrow entries of Q := P₂(C) are identities:
//!
//! ```text
//! a_x : x ≡ S,  a_y : y ≡ S  (S := s_C),   f ≡ |E(a_x, a_y)|            tz_flat
//! E(a_x, a_y) := a_y ; ru(S)⁻¹ ; (a_x⁻¹ ▹ 1) : y ≡ x ; 1
//! ```
//!
//! since f ≡ 1 ◃ f ≡ (S ; δ) ◃ f ≡ S ◃ (δ ◃ f), and δ ◃ f is the identity cell
//! of δ. Precomposed with q_j := P₂(π_j) this gives a^j_x : x ; π_j ≡ q_j ; s_j
//! and f ▹ π_j ≡ |E(a^j_x, a^j_y)|. With s := [q_j ; s_j]_L uniqueness into L
//! gives a_x : x ≡ s and a_y : y ≡ s, and `cu_cell` gives f ≡ |E(a_x, a_y)|
//! for both arrows. So s ; δ and 1 have the same entries in P₂(L).
//!
//! Every step is one coherence, with the laws used as hypotheses.

use crate::check::Checker;
use crate::grpd::Gen;
use crate::syntax::*;

type R<T> = Result<T, String>;

/// the entries of P₂(C): the ends x, y and an arrow f : y → x ; 1
struct Ent {
    x: TmId,
    y: TmId,
    f: TmId,
}

impl Checker {
    /// δ₀ : C → P₂(C) and its data
    fn tz_delta(&mut self, c: TmId) -> R<(TmId, Vec<TmId>)> {
        let d = self.delta(c, 0)?;
        match self.st.tmd(d).clone() {
            Tm::Sg(SgK::Lift(0), _, sg) => Ok((d, sg)),
            _ => Err("internal: δ₀".into()),
        }
    }

    pub(crate) fn tz_p(&mut self, c: TmId) -> R<(StructureId, TmId)> {
        let (p, _, _) = self.pn(c, 2)?;
        match self.st.tmd(p) {
            Tm::Sg(SgK::Car(0), b, _) => Ok((*b, p)),
            _ => Err("internal: P₂".into()),
        }
    }

    /// the entries of P₂(C) at the arrow j (3 or 4)
    fn tz_ent(&mut self, b: StructureId, j: usize) -> R<(Ent, usize, usize)> {
        let (ix, iy, _) = self.ac_arrow_ends(b, j)?;
        let ups = self.sig_upsilon(b)?;
        Ok((Ent { x: ups[ix], y: ups[iy], f: ups[j] }, ix, iy))
    }

    /// E(a_x, a_y) : y ≡ x ; 1 for a_x : x ≡ S, a_y : y ≡ S
    pub(crate) fn tz_e(&mut self, ax: TmId, ay: TmId) -> R<TmId> {
        let (_, _, s) = self.eq_ends(ax)?;
        let (_, c) = self.ends3(s)?;
        let i = self.id(c)?;
        let r = self.mf_ru(s)?;
        let r = self.esym1(r)?;
        let axs = self.esym1(ax)?;
        let w = self.cone_apl_pub(axs, i)?;
        let r = self.etr_any(r, w)?;
        self.etr_any(ay, r)
    }

    fn tz_flat_cell(&mut self, ax: TmId, ay: TmId) -> R<TmId> {
        let e = self.tz_e(ax, ay)?;
        self.coh_abs(e)
    }

    /// comp3(k ◃ f, assoc(k, x, θ), |e_x| ▹ θ), the left side of a β at an arrow
    pub(crate) fn tz_bl(&mut self, k: TmId, x: TmId, f: TmId, th: TmId, ex: TmId) -> R<TmId> {
        let w = self.whisk_l(k, f)?;
        let a = self.assoc_r(k, x, th)?;
        let e = self.coh_abs(ex)?;
        let e = self.whisk_r(e, th)?;
        self.comp3(w, a, e)
    }

    /// mv(k ◃ f; e_y, as ; (e_x ▹ θ)) : Z_y → Z_x ; θ for e_x : k ; x ≡ Z_x
    fn tz_pull(&mut self, k: TmId, x: TmId, f: TmId, th: TmId, ex: TmId, ey: TmId) -> R<TmId> {
        let w = self.whisk_l(k, f)?;
        let a = self.mf_as(k, x, th)?;
        let a = self.esym1(a)?;
        let e = self.cone_apl_pub(ex, th)?;
        let r = self.etr_any(a, e)?;
        self.mv(w, ey, r)
    }

    /// (S ◃ σ) ; assoc : S ; i_y → (S ; i_x) ; θ
    fn tz_tau(&mut self, s: TmId, sg: TmId, ix: TmId, th: TmId) -> R<TmId> {
        let w = self.whisk_l(s, sg)?;
        let a = self.assoc_r(s, ix, th)?;
        self.comp(w, a)
    }

    /// (S ; δ) ; x ≡ S ; i from b : δ ; x ≡ i
    fn tz_sd(&mut self, s: TmId, d: TmId, x: TmId, b: TmId) -> R<TmId> {
        let a = self.mf_as(s, d, x)?;
        let w = self.mf_wl(s, b)?;
        self.etr_any(a, w)
    }

    fn tz_eqv(ck: &mut Checker, g: &mut Gen, n: &str, a: TmId, b: TmId) -> R<TmId> {
        let t = ck.eqv_of(a, b)?;
        Ok(g.v(ck, n, t))
    }

    /// a map variable n : x → y
    fn tz_map(ck: &mut Checker, g: &mut Gen, n: &str, x: TmId, y: TmId) -> TmId {
        let s = ck.st.star;
        let t = ck.st.arr(s, x, y);
        g.v(ck, n, t)
    }

    /// a cell variable n : a → x ; θ
    fn tz_cell(ck: &mut Checker, g: &mut Gen, n: &str, a: TmId, x: TmId, th: TmId) -> R<TmId> {
        let r = ck.comp(x, th)?;
        let t = ck.infer(a)?;
        let t = ck.st.arr(t, a, r);
        Ok(g.v(ck, n, t))
    }

    /// an arrow f : y → x ; 1 in a head: f₀ : y → x and ρ : f ≡ up(f₀), since a
    /// composite as f's target is not in a pasting context
    fn tz_arr(ck: &mut Checker, g: &mut Gen, y: TmId, x: TmId) -> R<TmId> {
        let t = ck.infer(y)?;
        let t0 = ck.st.arr(t, y, x);
        let f0 = g.v(ck, "f0", t0);
        let (_, c) = ck.ends3(x)?;
        let i = ck.id(c)?;
        let f = Self::tz_cell(ck, g, "f", y, x, i)?;
        let u = ck.tz_up(f0, y, x)?;
        Self::tz_eqv(ck, g, "rr", f, u)?;
        Ok(f)
    }

    fn tz_up(&mut self, f0: TmId, y: TmId, x: TmId) -> R<TmId> {
        let rf = self.refl_any(y)?;
        let r = self.mf_ru(x)?;
        let r = self.esym1(r)?;
        self.mv(f0, rf, r)
    }

    /// f₀ := mv(f; refl, ru) and ρ : f ≡ up(f₀)
    fn tz_f0(&mut self, e: &Ent) -> R<(TmId, TmId)> {
        let r = self.mf_ru(e.x)?;
        self.tz_rt(e.f, r)
    }

    /// f₀ := mv(f; refl, r) and f ≡ mv(f₀; refl, r⁻¹), for f : y → z, r : z ≡ x
    pub(crate) fn tz_rt(&mut self, f: TmId, r: TmId) -> R<(TmId, TmId)> {
        let tf = self.infer(f)?;
        let (_, y, z) = self.cell_parts(tf, "a cell")?;
        let (_, _, x) = self.eq_ends(r)?;
        let rf = self.refl_any(y)?;
        let f0 = self.mv(f, rf, r)?;
        let (p, c) = self.ends3(y)?;
        let h = self.mf_head("tz_f0", &mut |ck, g| {
            let st = ck.st.star;
            let p = g.v(ck, "P", st);
            let c = g.v(ck, "C", st);
            let y = Self::tz_map(ck, g, "y", p, c);
            let z = Self::tz_map(ck, g, "z", p, c);
            let mt = ck.st.arr(st, p, c);
            let t = ck.st.arr(mt, y, z);
            let f = g.v(ck, "f", t);
            let x = Self::tz_map(ck, g, "x", p, c);
            let r = Self::tz_eqv(ck, g, "r", z, x)?;
            let rf = ck.refl_any(y)?;
            let f0 = ck.mv(f, rf, r)?;
            let rs = ck.esym1(r)?;
            let u = ck.mv(f0, rf, rs)?;
            ck.eqv_of(f, u)
        })?;
        let rr = self.coh_at(h, vec![p, c, y, z, f, x, r])?;
        Ok((f0, rr))
    }

    /// σ ≡ |e⁻¹| ; X from a β-shaped m : X ≡ |e| ; σ
    pub(crate) fn tz_bare(&mut self, m: TmId, e: TmId, sg: TmId) -> R<TmId> {
        let (_, xx, _) = self.eq_ends(m)?;
        let (_, a, b) = self.eq_ends(e)?;
        let (p, q) = self.ends3(a)?;
        let ts = self.infer(sg)?;
        let (_, _, c) = self.cell_parts(ts, "β at an arrow")?;
        let h = self.mf_head("tz_bare", &mut |ck, g| {
            let s = ck.st.star;
            let p = g.v(ck, "P", s);
            let q = g.v(ck, "Q", s);
            let mt = ck.st.arr(s, p, q);
            let a = g.v(ck, "a", mt);
            let b = g.v(ck, "b", mt);
            let e = Self::tz_eqv(ck, g, "e", a, b)?;
            let c = g.v(ck, "c", mt);
            let t = ck.st.arr(mt, b, c);
            let sg = g.v(ck, "s", t);
            let t = ck.st.arr(mt, a, c);
            let xx = g.v(ck, "X", t);
            let ae = ck.coh_abs(e)?;
            let r = ck.comp(ae, sg)?;
            Self::tz_eqv(ck, g, "m", xx, r)?;
            let r = ck.tz_unb(e, xx)?;
            ck.eqv_of(sg, r)
        })?;
        self.coh_at(h, vec![p, q, a, b, e, c, sg, xx, m])
    }

    pub(crate) fn tz_unb(&mut self, e: TmId, xx: TmId) -> R<TmId> {
        let es = self.esym1(e)?;
        let ae = self.coh_abs(es)?;
        self.comp(ae, xx)
    }

    /// H1 : pull((S ; δ) ◃ f) ≡ (S ◃ σ) ; assoc, from δ's β's at x, y and f
    fn tz_h1(&mut self, s: TmId, d: TmId, e: &Ent, bx: TmId, by: TmId, sg: TmId, m: TmId) -> R<TmId> {
        let l = self.tz_bare(m, by, sg)?;
        let (qq, c0) = self.ends3(s)?;
        let (p, c) = self.ends3(e.x)?;
        let (_, _, ix) = self.eq_ends(bx)?;
        let (_, _, iy) = self.eq_ends(by)?;
        let h = self.mf_head("tz_h1", &mut |ck, g| {
            let st = ck.st.star;
            let qq = g.v(ck, "Q", st);
            let c0 = g.v(ck, "C0", st);
            let s = Self::tz_map(ck, g, "S", qq, c0);
            let p = g.v(ck, "P", st);
            let d = Self::tz_map(ck, g, "d", c0, p);
            let c = g.v(ck, "C", st);
            let i = ck.id(c)?;
            let y = Self::tz_map(ck, g, "y", p, c);
            let x = Self::tz_map(ck, g, "x", p, c);
            let f = Self::tz_arr(ck, g, y, x)?;
            let ix = Self::tz_map(ck, g, "ix", c0, c);
            let iy = Self::tz_map(ck, g, "iy", c0, c);
            let dx = ck.comp(d, x)?;
            let bx = Self::tz_eqv(ck, g, "bx", dx, ix)?;
            let dy = ck.comp(d, y)?;
            let by = Self::tz_eqv(ck, g, "by", dy, iy)?;
            let sg = Self::tz_cell(ck, g, "sg", iy, ix, i)?;
            let bl = ck.tz_bl(d, x, f, i, bx)?;
            let r = ck.tz_unb(by, bl)?;
            Self::tz_eqv(ck, g, "l", sg, r)?;
            let k = ck.comp(s, d)?;
            let ex = ck.tz_sd(s, d, x, bx)?;
            let ey = ck.tz_sd(s, d, y, by)?;
            let l = ck.tz_pull(k, x, f, i, ex, ey)?;
            let r = ck.tz_tau(s, sg, ix, i)?;
            ck.eqv_of(l, r)
        })?;
        let (f0, rr) = self.tz_f0(e)?;
        self.coh_at(h, vec![qq, c0, s, p, d, c, e.y, e.x, f0, e.f, rr, ix, iy, bx, by, sg, l])
    }

    /// a₀ : x ≡ Z, by 1 ; x and ε : k ≡ 1 from e : k ; x ≡ Z
    fn tz_a0(&mut self, eps: TmId, x: TmId, e: TmId) -> R<TmId> {
        let l = self.cone_lueq(x)?;
        let l = self.esym1(l)?;
        let w = self.cone_apl_pub(eps, x)?;
        let w = self.esym1(w)?;
        let r = self.etr_any(w, e)?;
        self.etr_any(l, r)
    }

    /// mv(τ; a_y⁻¹, a_x⁻¹ ▹ θ) : y → x ; θ for a_x : x ≡ Z_x, a_y : y ≡ Z_y
    fn tz_push(&mut self, tau: TmId, th: TmId, ax: TmId, ay: TmId) -> R<TmId> {
        let ays = self.esym1(ay)?;
        let axs = self.esym1(ax)?;
        let w = self.cone_apl_pub(axs, th)?;
        self.mv(tau, ays, w)
    }

    /// H2 : f ≡ push(τ) from ε : k ≡ 1 and pull(k ◃ f) ≡ τ
    fn tz_h2(&mut self, eps: TmId, e: &Ent, ex: TmId, ey: TmId, m: TmId) -> R<TmId> {
        let (_, k, _) = self.eq_ends(eps)?;
        let (_, _, zx) = self.eq_ends(ex)?;
        let (_, _, zy) = self.eq_ends(ey)?;
        let (_, _, tau) = self.eq_ends(m)?;
        let (p, c) = self.ends3(e.x)?;
        let h = self.mf_head("tz_h2", &mut |ck, g| {
            let st = ck.st.star;
            let p = g.v(ck, "P", st);
            let c = g.v(ck, "C", st);
            let i = ck.id(c)?;
            let k = Self::tz_map(ck, g, "k", p, p);
            let ip = ck.id(p)?;
            let eps = Self::tz_eqv(ck, g, "eps", k, ip)?;
            let y = Self::tz_map(ck, g, "y", p, c);
            let x = Self::tz_map(ck, g, "x", p, c);
            let f = Self::tz_arr(ck, g, y, x)?;
            let zx = Self::tz_map(ck, g, "zx", p, c);
            let zy = Self::tz_map(ck, g, "zy", p, c);
            let kx = ck.comp(k, x)?;
            let ex = Self::tz_eqv(ck, g, "ex", kx, zx)?;
            let ky = ck.comp(k, y)?;
            let ey = Self::tz_eqv(ck, g, "ey", ky, zy)?;
            let tau = Self::tz_cell(ck, g, "tau", zy, zx, i)?;
            let l = ck.tz_pull(k, x, f, i, ex, ey)?;
            Self::tz_eqv(ck, g, "m", l, tau)?;
            let ax = ck.tz_a0(eps, x, ex)?;
            let ay = ck.tz_a0(eps, y, ey)?;
            let r = ck.tz_push(tau, i, ax, ay)?;
            ck.eqv_of(f, r)
        })?;
        let (f0, rr) = self.tz_f0(e)?;
        self.coh_at(h, vec![p, c, k, eps, e.y, e.x, f0, e.f, rr, zx, zy, ex, ey, tau, m])
    }

    /// H3 : push(τ₀) ≡ |E(a_x ; ru, a_y ; ru)| at τ₀ := (S ◃ δ's cell) ; assoc
    fn tz_h3(&mut self, s: TmId, ax: TmId, ay: TmId) -> R<TmId> {
        let (p, c) = self.ends3(s)?;
        let (_, x, _) = self.eq_ends(ax)?;
        let (_, y, _) = self.eq_ends(ay)?;
        let h = self.mf_head("tz_h3", &mut |ck, g| {
            let st = ck.st.star;
            let p = g.v(ck, "P", st);
            let c = g.v(ck, "C", st);
            let s = Self::tz_map(ck, g, "S", p, c);
            let x = Self::tz_map(ck, g, "x", p, c);
            let y = Self::tz_map(ck, g, "y", p, c);
            let i = ck.id(c)?;
            let si = ck.comp(s, i)?;
            let ax = Self::tz_eqv(ck, g, "ax", x, si)?;
            let ay = Self::tz_eqv(ck, g, "ay", y, si)?;
            let sg = ck.tz_delta(c)?.1[3];
            let tau = ck.tz_tau(s, sg, i, i)?;
            let l = ck.tz_push(tau, i, ax, ay)?;
            let ax = ck.tz_ru(ax, s)?;
            let ay = ck.tz_ru(ay, s)?;
            let r = ck.tz_flat_cell(ax, ay)?;
            ck.eqv_of(l, r)
        })?;
        self.coh_at(h, vec![p, c, s, x, y, ax, ay])
    }

    fn tz_ru(&mut self, a: TmId, s: TmId) -> R<TmId> {
        let r = self.mf_ru(s)?;
        self.etr_any(a, r)
    }

    /// (a_x, a_y, f ≡ |E(a_x, a_y)|) at the arrow j of P₂(C), from the datum
    pub(crate) fn tz_flat(&mut self, c: TmId, s: TmId, eps: TmId, j: usize) -> R<(TmId, TmId, TmId)> {
        let (b, _) = self.tz_p(c)?;
        let (d, dsg) = self.tz_delta(c)?;
        let (e, ix, iy) = self.tz_ent(b, j)?;
        let i = self.id(c)?;
        let bx = self.cone_beta_eq(b, &dsg, ix)?;
        let by = self.cone_beta_eq(b, &dsg, iy)?;
        let m = self.ac_beta_arrow(b, &dsg, j)?;
        let h1 = self.tz_h1(s, d, &e, bx, by, dsg[j], m).map_err(|e| format!("[H1] {}", e))?;
        let ex = self.tz_sd(s, d, e.x, bx)?;
        let ey = self.tz_sd(s, d, e.y, by)?;
        let h2 = self.tz_h2(eps, &e, ex, ey, h1).map_err(|e| format!("[H2] {}", e))?;
        let ax = self.tz_a0(eps, e.x, ex)?;
        let ay = self.tz_a0(eps, e.y, ey)?;
        let h3 = self.tz_h3(s, ax, ay).map_err(|e| format!("[H3] {}", e))?;
        let r = self.mf_etr(h2, h3)?;
        Ok((self.tz_ru(ax, s)?, self.tz_ru(ay, s)?, r))
    }

    /// for maps x, y : W → C and φ : y → x ; 1 (the shape of P₂(C)'s
    /// arrows): E := E(a_x, a_y) : y ≡ x ; 1 and H6 : φ ≡ |E|, from the datum
    /// (s, ε) of C at n = 0, pulled back along q := [x, y, φ, φ] : W → P₂(C)
    pub(crate) fn tz_arrow_eq(&mut self, c: TmId, s: TmId, eps: TmId, w: TmId, x: TmId, y: TmId, phi: TmId) -> R<(TmId, TmId)> {
        let (bq, _) = self.tz_p(c)?;
        let qsg = vec![w, x, y, phi, phi];
        let q = self.st.tm(Tm::Sg(SgK::Lift(0), bq, qsg.clone()));
        self.infer(q).map_err(|e| format!("[q] {}", e))?;
        let a = 3;
        let (e, ix, iy) = self.tz_ent(bq, a)?;
        let (ax, ay, fl) = self.tz_flat(c, s, eps, a)?;
        let bx = self.cone_beta_eq(bq, &qsg, ix)?;
        let by = self.cone_beta_eq(bq, &qsg, iy)?;
        let m = self.ac_beta_arrow(bq, &qsg, a)?;
        let h6 = self.tz_h6(q, &e, ax, ay, fl, bx, by, qsg[a], m).map_err(|e| format!("[H6] {}", e))?;
        let ajx = self.tz_aj(q, bx, ax)?;
        let ajy = self.tz_aj(q, by, ay)?;
        let big = self.tz_e(ajx, ajy)?;
        Ok((big, h6))
    }

    /// a^j : x′ ≡ q ; S from β : q ; x ≡ x′ and a : x ≡ S
    pub(crate) fn tz_aj(&mut self, q: TmId, be: TmId, a: TmId) -> R<TmId> {
        let bs = self.esym1(be)?;
        let w = self.mf_wl(q, a)?;
        self.etr_any(bs, w)
    }

    /// H6 : φ ≡ |E(a^j_x, a^j_y)| for the arrow φ of q : P → P₂(A)
    #[allow(clippy::too_many_arguments)]
    fn tz_h6(&mut self, q: TmId, e: &Ent, ax: TmId, ay: TmId, fl: TmId, bx: TmId, by: TmId, phi: TmId, m: TmId) -> R<TmId> {
        let l = self.tz_bare(m, by, phi)?;
        let (p, qq) = self.ends3(q)?;
        let (_, _, s) = self.eq_ends(ax)?;
        let (_, a) = self.ends3(s)?;
        let (_, _, x2) = self.eq_ends(bx)?;
        let (_, _, y2) = self.eq_ends(by)?;
        let h = self.mf_head("tz_h6", &mut |ck, g| {
            let st = ck.st.star;
            let p = g.v(ck, "P", st);
            let qq = g.v(ck, "Q", st);
            let q = Self::tz_map(ck, g, "q", p, qq);
            let a = g.v(ck, "A", st);
            let i = ck.id(a)?;
            let s = Self::tz_map(ck, g, "S", qq, a);
            let x = Self::tz_map(ck, g, "x", qq, a);
            let y = Self::tz_map(ck, g, "y", qq, a);
            let ax = Self::tz_eqv(ck, g, "ax", x, s)?;
            let ay = Self::tz_eqv(ck, g, "ay", y, s)?;
            let f = Self::tz_cell(ck, g, "f", y, x, i)?;
            let r = ck.tz_flat_cell(ax, ay)?;
            Self::tz_eqv(ck, g, "fl", f, r)?;
            let x2 = Self::tz_map(ck, g, "x2", p, a);
            let y2 = Self::tz_map(ck, g, "y2", p, a);
            let qx = ck.comp(q, x)?;
            let bx = Self::tz_eqv(ck, g, "bx", qx, x2)?;
            let qy = ck.comp(q, y)?;
            let by = Self::tz_eqv(ck, g, "by", qy, y2)?;
            let phi = Self::tz_cell(ck, g, "ph", y2, x2, i)?;
            let bl = ck.tz_bl(q, x, f, i, bx)?;
            let r = ck.tz_unb(by, bl)?;
            Self::tz_eqv(ck, g, "l", phi, r)?;
            let axj = ck.tz_aj(q, bx, ax)?;
            let ayj = ck.tz_aj(q, by, ay)?;
            let r = ck.tz_flat_cell(axj, ayj)?;
            ck.eqv_of(phi, r)
        })?;
        self.coh_at(h, vec![p, qq, q, a, s, e.x, e.y, ax, ay, e.f, fl, x2, y2, bx, by, phi, l])
    }

    /// (x ; 1) ; π ≡ (x ; π) ; 1
    fn tz_sw(&mut self, x: TmId, pi: TmId) -> R<TmId> {
        let (_, l) = self.ends3(x)?;
        let i = self.id(l)?;
        let r = self.mf_ru(x)?;
        let xi = self.cone_apl_pub(r, pi)?;
        let xp = self.comp(x, pi)?;
        let u = self.mf_ru(xp)?;
        let u = self.esym1(u)?;
        let _ = i;
        self.etr_any(xi, u)
    }

    /// φ := the arrow f ▹ π as y ; π → (x ; π) ; 1
    fn tz_phi(&mut self, e: &Ent, pi: TmId) -> R<TmId> {
        let w = self.whisk_r(e.f, pi)?;
        let yp = self.comp(e.y, pi)?;
        let rf = self.refl_any(yp)?;
        let sw = self.tz_sw(e.x, pi)?;
        self.mv(w, rf, sw)
    }

    /// φ at the arrow j of P₂(L) in b, for a leg π
    pub(crate) fn tz_leg(&mut self, b: StructureId, j: usize, pi: TmId) -> R<TmId> {
        let (e, _, _) = self.tz_ent(b, j)?;
        self.tz_phi(&e, pi)
    }

    /// the way back: y ; π → (x ; 1) ; π
    fn tz_phb(&mut self, x: TmId, y: TmId, pi: TmId, phi: TmId) -> R<TmId> {
        let yp = self.comp(y, pi)?;
        let rf = self.refl_any(yp)?;
        let sw = self.tz_sw(x, pi)?;
        let sw = self.esym1(sw)?;
        self.mv(phi, rf, sw)
    }

    /// H7a : f ▹ π ≡ back(φ(f))
    fn tz_h7a(&mut self, e: &Ent, pi: TmId) -> R<TmId> {
        let (p, l) = self.ends3(e.x)?;
        let (_, a) = self.ends3(pi)?;
        let h = self.mf_head("tz_h7a", &mut |ck, g| {
            let st = ck.st.star;
            let p = g.v(ck, "P", st);
            let l = g.v(ck, "L", st);
            let y = Self::tz_map(ck, g, "y", p, l);
            let x = Self::tz_map(ck, g, "x", p, l);
            let i = ck.id(l)?;
            let f = Self::tz_arr(ck, g, y, x)?;
            let a = g.v(ck, "A", st);
            let pi = Self::tz_map(ck, g, "pi", l, a);
            let w = ck.whisk_r(f, pi)?;
            let phi = ck.tz_phi(&Ent { x, y, f }, pi)?;
            let r = ck.tz_phb(x, y, pi, phi)?;
            ck.eqv_of(w, r)
        })?;
        let (f0, rr) = self.tz_f0(e)?;
        self.coh_at(h, vec![p, l, e.y, e.x, f0, e.f, rr, a, pi])
    }

    /// H7b : back(|E(a^j_x, a^j_y)|) ≡ |E(u_x⁻¹, u_y⁻¹)| ▹ π for u_x : s ≡ x,
    /// from u's law (u_x ▹ π)⁻¹ ; β ≡ a^j_x
    #[allow(clippy::too_many_arguments)]
    fn tz_h7b(&mut self, s: TmId, pi: TmId, be: TmId, u: [TmId; 2], aj: [TmId; 2], lk: [TmId; 2]) -> R<TmId> {
        let (p, l) = self.ends3(s)?;
        let (_, a) = self.ends3(pi)?;
        let (_, _, c) = self.eq_ends(be)?;
        let (_, _, x) = self.eq_ends(u[0])?;
        let (_, _, y) = self.eq_ends(u[1])?;
        let h = self.mf_head("tz_h7b", &mut |ck, g| {
            let st = ck.st.star;
            let p = g.v(ck, "P", st);
            let l = g.v(ck, "L", st);
            let s = Self::tz_map(ck, g, "s", p, l);
            let a = g.v(ck, "A", st);
            let pi = Self::tz_map(ck, g, "pi", l, a);
            let c = Self::tz_map(ck, g, "c", p, a);
            let sp = ck.comp(s, pi)?;
            let be = Self::tz_eqv(ck, g, "be", sp, c)?;
            let mut r = vec![];
            for n in ["x", "y"] {
                let x = Self::tz_map(ck, g, n, p, l);
                let u = Self::tz_eqv(ck, g, &format!("u{}", n), s, x)?;
                let xp = ck.comp(x, pi)?;
                let aj = Self::tz_eqv(ck, g, &format!("a{}", n), xp, c)?;
                let up = ck.cone_apl_pub(u, pi)?;
                let up = ck.esym1(up)?;
                let lh = ck.etr_any(up, be)?;
                Self::tz_eqv(ck, g, &format!("l{}", n), lh, aj)?;
                let us = ck.esym1(u)?;
                r.push((x, aj, us));
            }
            let fl = ck.tz_flat_cell(r[0].1, r[1].1)?;
            let lhs = ck.tz_phb(r[0].0, r[1].0, pi, fl)?;
            let fl = ck.tz_flat_cell(r[0].2, r[1].2)?;
            let rhs = ck.whisk_r(fl, pi)?;
            ck.eqv_of(lhs, rhs)
        })?;
        self.coh_at(h, vec![p, l, s, a, pi, c, be, x, u[0], aj[0], lk[0], y, u[1], aj[1], lk[1]])
    }

    /// H4 : the β-shaped equation of k at f from pull(k ◃ f) ≡ τ, for the
    /// legs e_x ; g_x : k ; x ≡ x′ : it ends in |e_y ; g_y| ; mv(τ; g_y, g_x ▹ θ)
    fn tz_h4(&mut self, k: TmId, e: &Ent, ex: TmId, ey: TmId, m: TmId, gx: TmId, gy: TmId) -> R<TmId> {
        let (p2, p) = self.ends3(k)?;
        let (_, c) = self.ends3(e.x)?;
        let (_, zx, x2) = self.eq_ends(gx)?;
        let (_, zy, y2) = self.eq_ends(gy)?;
        let (_, _, tau) = self.eq_ends(m)?;
        let h = self.mf_head("tz_h4", &mut |ck, g| {
            let st = ck.st.star;
            let p2 = g.v(ck, "P2", st);
            let p = g.v(ck, "P", st);
            let k = Self::tz_map(ck, g, "k", p2, p);
            let c = g.v(ck, "C", st);
            let i = ck.id(c)?;
            let y = Self::tz_map(ck, g, "y", p, c);
            let x = Self::tz_map(ck, g, "x", p, c);
            let f = Self::tz_arr(ck, g, y, x)?;
            let zx = Self::tz_map(ck, g, "zx", p2, c);
            let zy = Self::tz_map(ck, g, "zy", p2, c);
            let kx = ck.comp(k, x)?;
            let ex = Self::tz_eqv(ck, g, "ex", kx, zx)?;
            let ky = ck.comp(k, y)?;
            let ey = Self::tz_eqv(ck, g, "ey", ky, zy)?;
            let tau = Self::tz_cell(ck, g, "tau", zy, zx, i)?;
            let l = ck.tz_pull(k, x, f, i, ex, ey)?;
            Self::tz_eqv(ck, g, "m", l, tau)?;
            let x2 = Self::tz_map(ck, g, "x2", p2, c);
            let y2 = Self::tz_map(ck, g, "y2", p2, c);
            let gx = Self::tz_eqv(ck, g, "gx", zx, x2)?;
            let gy = Self::tz_eqv(ck, g, "gy", zy, y2)?;
            let e1 = ck.etr_any(ex, gx)?;
            let e2 = ck.etr_any(ey, gy)?;
            let l = ck.tz_bl(k, x, f, i, e1)?;
            let ae = ck.coh_abs(e2)?;
            let gw = ck.cone_apl_pub(gx, i)?;
            let mm = ck.mv(tau, gy, gw)?;
            let r = ck.comp(ae, mm)?;
            ck.eqv_of(l, r)
        })?;
        let (f0, rr) = self.tz_f0(e)?;
        self.coh_at(h, vec![p2, p, k, c, e.y, e.x, f0, e.f, rr, zx, zy, ex, ey, tau, m, x2, y2, gx, gy])
    }

    /// g_x := ru(s) ; u_x : s ; 1 ≡ x for u_x : s ≡ x
    fn tz_g(&mut self, s: TmId, u: TmId) -> R<TmId> {
        let r = self.mf_ru(s)?;
        self.etr_any(r, u)
    }

    /// H5 : mv(τ₀; g_y, g_x ▹ 1) ≡ |E(u_x⁻¹, u_y⁻¹)|
    fn tz_h5(&mut self, s: TmId, ux: TmId, uy: TmId) -> R<TmId> {
        let (p, c) = self.ends3(s)?;
        let (_, _, x) = self.eq_ends(ux)?;
        let (_, _, y) = self.eq_ends(uy)?;
        let h = self.mf_head("tz_h5", &mut |ck, g| {
            let st = ck.st.star;
            let p = g.v(ck, "P", st);
            let c = g.v(ck, "C", st);
            let s = Self::tz_map(ck, g, "S", p, c);
            let x = Self::tz_map(ck, g, "x", p, c);
            let y = Self::tz_map(ck, g, "y", p, c);
            let ux = Self::tz_eqv(ck, g, "ux", s, x)?;
            let uy = Self::tz_eqv(ck, g, "uy", s, y)?;
            let i = ck.id(c)?;
            let sg = ck.tz_delta(c)?.1[3];
            let tau = ck.tz_tau(s, sg, i, i)?;
            let gx = ck.tz_g(s, ux)?;
            let gy = ck.tz_g(s, uy)?;
            let gw = ck.cone_apl_pub(gx, i)?;
            let l = ck.mv(tau, gy, gw)?;
            let a = ck.esym1(ux)?;
            let b = ck.esym1(uy)?;
            let r = ck.tz_flat_cell(a, b)?;
            ck.eqv_of(l, r)
        })?;
        self.coh_at(h, vec![p, c, s, x, y, ux, uy])
    }

    /// H8 : the β-shaped equation of 1 at f, with the legs λ
    fn tz_h8(&mut self, e: &Ent) -> R<TmId> {
        let (p, c) = self.ends3(e.x)?;
        let h = self.mf_head("tz_h8", &mut |ck, g| {
            let st = ck.st.star;
            let p = g.v(ck, "P", st);
            let c = g.v(ck, "C", st);
            let i = ck.id(c)?;
            let y = Self::tz_map(ck, g, "y", p, c);
            let x = Self::tz_map(ck, g, "x", p, c);
            let f = Self::tz_arr(ck, g, y, x)?;
            let ip = ck.id(p)?;
            let ex = ck.cone_lueq(x)?;
            let ey = ck.cone_lueq(y)?;
            let l = ck.tz_bl(ip, x, f, i, ex)?;
            let ae = ck.coh_abs(ey)?;
            let r = ck.comp(ae, f)?;
            ck.eqv_of(l, r)
        })?;
        let (f0, rr) = self.tz_f0(e)?;
        self.coh_at(h, vec![p, c, e.y, e.x, f0, e.f, rr])
    }

    /// the filler f → g over P₂(C) from (s, ε): f ≡ |E(a_x, a_y)| ≡ g
    pub(crate) fn tz_fill(&mut self, c: TmId, s: TmId, eps: TmId) -> R<TmId> {
        let (_, _, a) = self.tz_flat(c, s, eps, 3)?;
        let (_, _, b) = self.tz_flat(c, s, eps, 4)?;
        let b = self.mf_esym(b)?;
        let e = self.mf_etr(a, b)?;
        self.coh_abs(e)
    }

    /// (s, ε) at n = 0 of the cone `c` from those of its legs
    pub(crate) fn tl_zero(&mut self, c: TmId, parts: &[(TmId, TmId)]) -> R<(TmId, TmId)> {
        let b = match self.st.tmd(c) {
            Tm::Sg(SgK::Car(0), b, a) if a.is_empty() => *b,
            _ => return Err("internal: (T-lim), a cone expected".into()),
        };
        let legs = self.cone_legs(b).ok_or("internal: (T-lim), a cone of legs expected")?;
        if parts.len() != legs.len() {
            return Err("internal: (T-lim), one datum for each leg".into());
        }
        let nl = legs.len();
        let (bp, p) = self.tz_p(c)?;
        let arrows = [3usize, 4];
        let ups = self.sig_upsilon(bp)?;
        let pis: Vec<TmId> = (1..=nl).map(|j| self.st.tm(Tm::Sg(SgK::Up(j as u32), b, vec![]))).collect();
        // at each leg: c_j := q_j ; s_j, a^j at the two vertices, and
        // φ ≡ |E(a^j)| at the two arrows
        let mut sg = vec![p];
        let mut aj: Vec<[TmId; 2]> = vec![]; // by vertex entry 1, 2
        let mut hs: Vec<Vec<TmId>> = vec![];
        for (j, &(sj, ej)) in parts.iter().enumerate() {
            let (bq, _) = self.tz_p(legs[j])?;
            let mut qsg = vec![p];
            for v in 1..=2 {
                qsg.push(self.comp(ups[v], pis[j])?);
            }
            for a in arrows {
                let (e, _, _) = self.tz_ent(bp, a)?;
                qsg.push(self.tz_phi(&e, pis[j])?);
            }
            let q = self.st.tm(Tm::Sg(SgK::Lift(0), bq, qsg.clone()));
            self.infer(q).map_err(|e| format!("[q] {}", e))?;
            sg.push(self.comp(q, sj)?);
            let mut ajv = [q, q];
            let mut hv = vec![];
            for a in arrows {
                let (e, ix, iy) = self.tz_ent(bq, a)?;
                let (ax, ay, fl) = self.tz_flat(legs[j], sj, ej, a)?;
                let bx = self.cone_beta_eq(bq, &qsg, ix)?;
                let by = self.cone_beta_eq(bq, &qsg, iy)?;
                let m = self.ac_beta_arrow(bq, &qsg, a)?;
                hv.push(self.tz_h6(q, &e, ax, ay, fl, bx, by, qsg[a], m).map_err(|e| format!("[H6] {}", e))?);
                ajv[ix - 1] = self.tz_aj(q, bx, ax)?;
                ajv[iy - 1] = self.tz_aj(q, by, ay)?;
            }
            aj.push(ajv);
            hs.push(hv);
        }
        let s = self.st.tm(Tm::Sg(SgK::Lift(0), b, sg.clone()));
        self.infer(s)?;
        // u_v : s ≡ υ_v
        let mut us = vec![];
        let mut lks: Vec<Vec<TmId>> = vec![];
        for v in 0..2 {
            let es: Vec<TmId> = aj.iter().map(|a| a[v]).collect();
            us.push(self.cone_uniq(b, &sg, ups[v + 1], &es)?);
            lks.push((1..=nl).map(|j| self.cone_lk(b, &sg, ups[v + 1], &es, j)).collect::<R<Vec<_>>>()?);
        }
        let mut ffs = vec![];
        for (ia, a) in arrows.into_iter().enumerate() {
            let (e, ix, iy) = self.tz_ent(bp, a)?;
            // f ≡ |E(u_x⁻¹, u_y⁻¹)|, leg by leg
            let (ux, uy) = (us[ix - 1], us[iy - 1]);
            let (uxs, uys) = (self.esym1(ux)?, self.esym1(uy)?);
            let fl = self.tz_flat_cell(uxs, uys)?;
            let mut r = vec![];
            for j in 0..nl {
                let r1 = self.tz_h7a(&e, pis[j]).map_err(|e| format!("[H7a] {}", e))?;
                let yp = self.comp(e.y, pis[j])?;
                let rf = self.refl_any(yp)?;
                let sw = self.tz_sw(e.x, pis[j])?;
                let sw = self.esym1(sw)?;
                let r2 = self.cone_c7(hs[j][ia], rf, sw)?;
                let be = self.cone_beta_eq(b, &sg, j + 1)?;
                let r3 = self
                    .tz_h7b(s, pis[j], be, [ux, uy], [aj[j][ix - 1], aj[j][iy - 1]], [lks[ix - 1][j], lks[iy - 1][j]])
                    .map_err(|e| format!("[H7b] {}", e))?;
                let r12 = self.mf_etr(r1, r2)?;
                r.push(self.mf_etr(r12, r3)?);
            }
            ffs.push(self.cu_cell(b, e.f, fl, &r)?);
        }
        let e = self.tz_eps(c, s, &us, &ffs)?;
        Ok((s, e))
    }

    /// ε : s ; δ₀ ≡ 1 from u_v : s ≡ υ_v at the vertices of P₂(C) and
    /// f ≡ |E(u_x⁻¹, u_y⁻¹)| at the two arrows
    pub(crate) fn tz_eps(&mut self, c: TmId, s: TmId, us: &[TmId], ff: &[TmId]) -> R<TmId> {
        let (bp, p) = self.tz_p(c)?;
        let ups = self.sig_upsilon(bp)?;
        let (d, dsg) = self.tz_delta(c)?;
        let k = self.comp(s, d)?;
        let ip = self.id(p)?;
        let n = ups.len();
        let (mut e1, mut b1, mut e2, mut b2) = (vec![None; n - 1], vec![None; n - 1], vec![None; n - 1], vec![None; n - 1]);
        for v in 1..=2 {
            let bv = self.cone_beta_eq(bp, &dsg, v)?;
            let x = self.tz_sd(s, d, ups[v], bv)?;
            let g = self.tz_g(s, us[v - 1])?;
            e1[v - 1] = Some(self.etr_any(x, g)?);
            e2[v - 1] = Some(self.cone_lueq(ups[v])?);
        }
        for (ia, a) in [3usize, 4].into_iter().enumerate() {
            let (e, ix, iy) = self.tz_ent(bp, a)?;
            let (ux, uy) = (us[ix - 1], us[iy - 1]);
            // B_f of s ; δ
            let bx = self.cone_beta_eq(bp, &dsg, ix)?;
            let by = self.cone_beta_eq(bp, &dsg, iy)?;
            let m = self.ac_beta_arrow(bp, &dsg, a)?;
            let h1 = self.tz_h1(s, d, &e, bx, by, dsg[a], m)?;
            let ex = self.tz_sd(s, d, e.x, bx)?;
            let ey = self.tz_sd(s, d, e.y, by)?;
            let (gx, gy) = (self.tz_g(s, ux)?, self.tz_g(s, uy)?);
            let h4 = self.tz_h4(k, &e, ex, ey, h1, gx, gy).map_err(|e| format!("[H4] {}", e))?;
            let h5 = self.tz_h5(s, ux, uy).map_err(|e| format!("[H5] {}", e))?;
            let ffs = self.mf_esym(ff[ia])?;
            let h5 = self.mf_etr(h5, ffs)?;
            let ae = self.coh_abs(e1[iy - 1].ok_or("internal: (T-lim)")?)?;
            let w = self.mf_vwl(ae, h5)?;
            b1[a - 1] = Some(self.mf_etr(h4, w)?);
            b2[a - 1] = Some(self.tz_h8(&e).map_err(|e| format!("[H8] {}", e))?);
        }
        let mut psg = vec![p];
        psg.extend_from_slice(&ups[1..]);
        let u1 = self.ac_uniq(bp, &psg, k, &e1, &b1).map_err(|e| format!("[uniq s ; δ] {}", e))?;
        let u2 = self.ac_uniq(bp, &psg, ip, &e2, &b2).map_err(|e| format!("[uniq 1] {}", e))?;
        let u1s = self.mf_esym(u1)?;
        self.mf_etr(u1s, u2)
    }
}
