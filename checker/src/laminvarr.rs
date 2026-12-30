//! (LAM-inv) at a cone with arrows, derived: Inv(Λ(m⃗)) from the Inv of every
//! component, m_f : c_f ; (m_x ▹ θ) → m_y ; c′_f at the arrows included.
//!
//! As at a cone of legs (`laminv.rs`), Λ(m⃗) is a move of σ[i] for
//! σ = L₂ ∘ υ_m, and with l := [c⃗] and P := [l, l, |refl_l|] : (W⃗, I ▸ L) the
//! claim is L₂ ≡ P̂, P̂ : T → L the lift of P. Uniqueness into L asks for the
//! legs, e_v : P̂ ; π_v ≡ â_v, and at an arrow f for
//!
//! ```text
//! B_f : (P̂ ◃ π_f) ; as ; (|e_x| ▹ θ) ≡ |e_y| ; â_f
//! ```
//!
//! an equation of cells out of T. It holds if it holds at υ_m (`tcells.rs`),
//! and there â_f is σ_f by Cut-β, which is P ◃ π_f moved (`arrnat.rs`, with a
//! := |refl_l|).

use crate::arrnat::AnLeg;
use crate::check::Checker;
use crate::grpd::Gen;
use crate::syntax::*;

type R<T> = Result<T, String>;

impl Checker {
    /// mv(l ◃ π_f; β_y, β_q) ≡ c_f from c_f ≡ |β_y⁻¹| ; ((l ◃ π_f) ; |β_q|)
    fn la_bf(&mut self, n: usize, known: &[(&str, TmId)]) -> R<TmId> {
        let h = self.rt_head(&format!("la_bf{}", n), &mut |ck, g| {
            let v = ck.la_ctx(g, n)?;
            let w = ck.whisk_l(v.l, v.pf)?;
            let bq = ck.coh_abs(v.bq)?;
            let r = ck.comp(w, bq)?;
            let r = ck.tz_unb(v.by, r)?;
            let t = ck.infer(r)?;
            let cf = g.v(ck, "cf", t);
            let t = ck.eqv_of(cf, r)?;
            g.v(ck, "h", t);
            let w = ck.mv(w, v.by, v.bq)?;
            ck.eqv_of(w, cf)
        })?;
        self.rt_inst(h, known)
    }

    /// W⃗, L, l, C, π_y, π_q, π_f : π_y → π_q, and c_v, β_v : l ; π_v ≡ c_v. The end
    /// π_x ; θ of π_f is a variable π_q, or the context would not contract
    fn la_ctx(&mut self, g: &mut Gen, n: usize) -> R<LaCtx> {
        let s = self.st.star;
        let ws = self.objs_n(g, n, "W");
        let ll = g.v(self, "L", s);
        let mt = self.st.multi(ws, ll);
        let l = g.v(self, "l", mt);
        let c = g.v(self, "C", s);
        let mt = self.st.arr(s, ll, c);
        let py = g.v(self, "py", mt);
        let pq = g.v(self, "pq", mt);
        let t = self.st.arr(mt, py, pq);
        let pf = g.v(self, "pf", t);
        let by = self.la_be(g, "y", l, py)?;
        let bq = self.la_be(g, "q", l, pq)?;
        Ok(LaCtx { l, py, pq, pf, by, bq })
    }

    /// c, β : l ; π ≡ c
    fn la_be(&mut self, g: &mut Gen, e: &str, l: TmId, pi: TmId) -> R<TmId> {
        let lp = self.mcomp_canon(vec![pi, l])?;
        let t = self.infer(lp)?;
        let c = g.v(self, &format!("c{}", e), t);
        let t = self.eqv_of(lp, c)?;
        Ok(g.v(self, &format!("b{}", e), t))
    }

    /// x ≡ the given term, a new entry x
    fn la_def(&mut self, g: &mut Gen, nm: &str, r: TmId) -> R<TmId> {
        let t = self.infer(r)?;
        let x = g.v(self, nm, t);
        let t = self.eqv_of(x, r)?;
        g.v(self, &format!("h_{}", nm), t);
        Ok(x)
    }

    /// W⃗, L, l, A, π_x, c_x, β_x, C, θ
    fn la_cth(&mut self, g: &mut Gen, n: usize) -> R<[TmId; 4]> {
        let s = self.st.star;
        let ws = self.objs_n(g, n, "W");
        let ll = g.v(self, "L", s);
        let mt = self.st.multi(ws, ll);
        let l = g.v(self, "l", mt);
        let a = g.v(self, "A", s);
        let t = self.st.arr(s, ll, a);
        let px = g.v(self, "px", t);
        let bx = self.la_be(g, "x", l, px)?;
        let c = g.v(self, "C", s);
        let t = self.st.arr(s, a, c);
        let th = g.v(self, "th", t);
        Ok([l, px, bx, th])
    }

    /// The facts at the end π_x ; θ, which do not mention π_f:
    /// 0: as ; (|β_x| ▹ θ) ≡ |β_q|; 1: |e_x ▹ θ| ≡ m_x ▹ θ;
    /// 2: β′_q ≡ β_q ; (e_x ▹ θ); 3: ν_q ≡ the ν of the leg with these
    fn la_q(&mut self, n: usize, which: usize, known: &[(&str, TmId)]) -> R<TmId> {
        let h = self.rt_head(&format!("la_q{}_{}", which, n), &mut |ck, g| {
            let [l, px, bx, th] = ck.la_cth(g, n)?;
            let bq = ck.an_bq(n, th, px, l, bx)?;
            if which == 0 {
                let a = ck.assoc_r(l, px, th)?;
                let e = ck.coh_abs(bx)?;
                let e = ck.whisk_r(e, th)?;
                let l = ck.comp(a, e)?;
                let r = ck.coh_abs(bq)?;
                return ck.eqv_of(l, r);
            }
            let (ex, mx, dx) = ck.la_e(g, "x", bx)?;
            let eq = ck.la_wr(ex, th)?;
            if which == 1 {
                let l = ck.coh_abs(eq)?;
                let r = ck.whisk_r(mx, th)?;
                return ck.eqv_of(l, r);
            }
            let vx = ck.la_leg(l, px, bx, ex, dx)?;
            let vq = ck.an_legq(n, th, &vx)?;
            if which == 2 {
                let r = ck.etr_any(bq, eq)?;
                return ck.eqv_of(vq.be2, r);
            }
            let kn = [("l", l), ("px", px), ("th", th), ("bx", bx), ("ex", ex), ("dx", dx)];
            let dq = ck.la_q(n, 1, &kn)?;
            let hb = ck.la_q(n, 2, &kn)?;
            let r = ck.la_nu(n, l, vq.pi, bq, eq, dq, hb)?;
            ck.eqv_of(vq.nu, r)
        })?;
        self.rt_inst(h, known)
    }

    /// e ▹ θ for e : c ≡ c′ and a map θ after them
    fn la_wr(&mut self, e: TmId, th: TmId) -> R<TmId> {
        let n = self.la_ins(e)?;
        let h = self.rt_head(&format!("la_wr{}", n), &mut |ck, g| {
            let s = ck.st.star;
            let ws = ck.objs_n(g, n, "W");
            let a = g.v(ck, "A", s);
            let mt = ck.st.multi(ws, a);
            let c = g.v(ck, "c", mt);
            let c2 = g.v(ck, "c'", mt);
            let t = ck.eqv_of(c, c2)?;
            g.v(ck, "e", t);
            let b = g.v(ck, "B", s);
            let t = ck.st.arr(s, a, b);
            let th = g.v(ck, "th", t);
            let l = ck.mcomp_canon(vec![th, c])?;
            let r = ck.mcomp_canon(vec![th, c2])?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(h, &[("e", e), ("th", th)])
    }

    /// the number of inputs of the maps that e : c ≡ c′ is about
    fn la_ins(&mut self, e: TmId) -> R<usize> {
        let (t, _, _) = self.eq_ends(e)?;
        Ok(self.io(t)?.0.len())
    }

    /// ν : mv(|refl_l| ▹ π; β, β′) ≡ m from d : |e| ≡ m and β′ ≡ β ; e
    #[allow(clippy::too_many_arguments)]
    fn la_nu(&mut self, n: usize, l: TmId, pi: TmId, be: TmId, e: TmId, d: TmId, hb: TmId) -> R<TmId> {
        let h = self.rt_head(&format!("la_nu{}", n), &mut |ck, g| {
            let s = ck.st.star;
            let ws = ck.objs_n(g, n, "W");
            let ll = g.v(ck, "L", s);
            let mt = ck.st.multi(ws, ll);
            let l = g.v(ck, "l", mt);
            let a = g.v(ck, "A", s);
            let t = ck.st.arr(s, ll, a);
            let pi = g.v(ck, "pi", t);
            let be = ck.la_be(g, "", l, pi)?;
            let (e, m, _) = ck.la_e(g, "", be)?;
            let r = ck.etr_any(be, e)?;
            let b2 = ck.la_def(g, "b'", r)?;
            let rl = ck.refl_any(l)?;
            let a = ck.coh_abs(rl)?;
            let w = ck.whisk_r(a, pi)?;
            let w = ck.mv(w, be, b2)?;
            ck.eqv_of(w, m)
        })?;
        self.rt_inst(h, &[("l", l), ("pi", pi), ("b", be), ("e", e), ("d", d), ("h_b'", hb)])
    }

    /// u ◃ (x ; y) ≡ (u ◃ x) ; (u ◃ y), or u ◃ x ≡ u ◃ x′ from e : x ≡ x′, for a
    /// multimap u
    fn la_wl(&mut self, n: usize, comp: bool, known: &[(&str, TmId)]) -> R<TmId> {
        let h = self.rt_head(&format!("la_wl{}_{}", comp as u8, n), &mut |ck, g| {
            let s = ck.st.star;
            let vs = ck.objs_n(g, n, "V");
            let t0 = g.v(ck, "T", s);
            let t = ck.st.multi(vs, t0);
            let u = g.v(ck, "u", t);
            let a = g.v(ck, "A", s);
            let mt = ck.st.arr(s, t0, a);
            let f0 = g.v(ck, "f0", mt);
            let f1 = g.v(ck, "f1", mt);
            let t = ck.st.arr(mt, f0, f1);
            let x = g.v(ck, "x", t);
            let (l, r) = if comp {
                let f2 = g.v(ck, "f2", mt);
                let t = ck.st.arr(mt, f1, f2);
                let y = g.v(ck, "y", t);
                let xy = ck.comp(x, y)?;
                let a = ck.whisk_l(u, x)?;
                let b = ck.whisk_l(u, y)?;
                (ck.whisk_l(u, xy)?, ck.comp(a, b)?)
            } else {
                let x2 = g.v(ck, "x'", t);
                let t = ck.eqv_of(x, x2)?;
                g.v(ck, "e", t);
                (ck.whisk_l(u, x)?, ck.whisk_l(u, x2)?)
            };
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(h, known)
    }

    /// c ≡ |e⁻¹| ; (w ; z) from c ≡ |e⁻¹| ; comp3(w, a, b) and a ; b ≡ z
    fn la_c3(&mut self, n: usize, h3: TmId, hz: TmId, e: TmId) -> R<TmId> {
        let h = self.rt_head(&format!("la_c3_{}", n), &mut |ck, g| {
            let (_, _, mt) = ck.gmaps(g, n);
            let f0 = g.v(ck, "f0", mt);
            let y = g.v(ck, "y", mt);
            let t = ck.eqv_of(f0, y)?;
            let e = g.v(ck, "e", t);
            let mut f = f0;
            let mut o = vec![];
            for i in 0..3 {
                let f1 = g.v(ck, &format!("f{}", i + 1), mt);
                let t = ck.st.arr(mt, f, f1);
                o.push(g.v(ck, &format!("x{}", i), t));
                f = f1;
            }
            let ab = ck.comp(o[1], o[2])?;
            let t = ck.infer(ab)?;
            let z = g.v(ck, "z", t);
            let t = ck.eqv_of(ab, z)?;
            g.v(ck, "hz", t);
            let r = ck.comp3(o[0], o[1], o[2])?;
            let r = ck.tz_unb(e, r)?;
            let c = ck.la_def(g, "c", r)?;
            let r = ck.comp(o[0], z)?;
            let r = ck.tz_unb(e, r)?;
            ck.eqv_of(c, r)
        })?;
        self.rt_inst(h, &[("h_c", h3), ("hz", hz), ("e", e)])
    }

    /// e : c ≡ c′, m and d : |e| ≡ m
    fn la_e(&mut self, g: &mut Gen, q: &str, be: TmId) -> R<(TmId, TmId, TmId)> {
        let (t, _, c) = self.eq_ends(be)?;
        let c2 = g.v(self, &format!("c'{}", q), t);
        let t = self.eqv_of(c, c2)?;
        let e = g.v(self, &format!("e{}", q), t);
        let ae = self.coh_abs(e)?;
        let t = self.infer(ae)?;
        let m = g.v(self, &format!("m{}", q), t);
        let t = self.eqv_of(ae, m)?;
        let d = g.v(self, &format!("d{}", q), t);
        Ok((e, m, d))
    }

    /// E(e) : |e_y⁻¹| ; s ≡ c′ from e : s ≡ m_y ; c′ and d : |e_y| ≡ m_y, and back;
    /// `law`: e ≡ F(E(e))
    fn la_solve(&mut self, n: usize, which: usize, known: &[(&str, TmId)]) -> R<TmId> {
        let h = self.rt_head(&format!("la_solve{}_{}", which, n), &mut |ck, g| {
            let (_, _, mt) = ck.gmaps(g, n);
            let y = g.v(ck, "y", mt);
            let y2 = g.v(ck, "y2", mt);
            let t = ck.eqv_of(y, y2)?;
            let ey = g.v(ck, "ey", t);
            let ae = ck.coh_abs(ey)?;
            let t = ck.infer(ae)?;
            let my = g.v(ck, "my", t);
            let t = ck.eqv_of(ae, my)?;
            let dy = g.v(ck, "dy", t);
            let q = g.v(ck, "q", mt);
            if which == 1 {
                let t = ck.st.arr(mt, y, q);
                let s = g.v(ck, "s", t);
                let l = ck.tz_unb(ey, s)?;
                let t = ck.infer(l)?;
                let c = g.v(ck, "c", t);
                let t = ck.eqv_of(l, c)?;
                g.v(ck, "E", t);
                let r = ck.comp(my, c)?;
                return ck.eqv_of(s, r);
            }
            let t = ck.st.arr(mt, y2, q);
            let c = g.v(ck, "c", t);
            let r = ck.comp(my, c)?;
            let t = ck.infer(r)?;
            let s = g.v(ck, "s", t);
            let t = ck.eqv_of(s, r)?;
            let e = g.v(ck, "e", t);
            if which == 0 {
                let l = ck.tz_unb(ey, s)?;
                return ck.eqv_of(l, c);
            }
            let k = ck.la_solve(n, 0, &[("ey", ey), ("dy", dy), ("e", e)])?;
            let r = ck.la_solve(n, 1, &[("ey", ey), ("dy", dy), ("E", k)])?;
            ck.eqv_of(e, r)
        })?;
        self.rt_inst(h, known)
    }

    /// β′_f (which = 0) and ν_f (1) for a := |refl_l|, from β_f and Inv(m_f) = (e_f, d_f)
    fn la_f(&mut self, n: usize, which: usize, known: &[(&str, TmId)]) -> R<TmId> {
        let h = self.rt_head(&format!("la_f{}_{}", which, n), &mut |ck, g| {
            let v = ck.la_ctx(g, n)?;
            let w = ck.whisk_l(v.l, v.pf)?;
            let wm = ck.mv(w, v.by, v.bq)?;
            let t = ck.infer(wm)?;
            let cf = g.v(ck, "cf", t);
            let t = ck.eqv_of(wm, cf)?;
            let bf = g.v(ck, "bf", t);
            let (ey, _, dy) = ck.la_e(g, "y", v.by)?;
            let (eq, mq, dq) = ck.la_e(g, "q", v.bq)?;
            let r = ck.etr_any(v.bq, eq)?;
            let bq2 = ck.la_def(g, "bq'", r)?;
            let hb = ck.st.var(*g.vs.last().unwrap());
            let s = ck.comp(cf, mq)?;
            let s = ck.tz_unb(ey, s)?;
            let t = ck.infer(s)?;
            let cf2 = g.v(ck, "cf'", t);
            let t = ck.eqv_of(s, cf2)?;
            let ee = g.v(ck, "E", t);
            let by2 = ck.etr_any(v.by, ey)?;
            if which == 0 {
                let r = ck.mv(w, by2, bq2)?;
                return ck.eqv_of(r, cf2);
            }
            let f = ck.la_solve(n, 1, &[("ey", ey), ("dy", dy), ("E", ee)])?;
            let ef = ck.la_def(g, "ef", f)?;
            let af = ck.coh_abs(ef)?;
            let t = ck.infer(af)?;
            let mf = g.v(ck, "mf", t);
            let t = ck.eqv_of(af, mf)?;
            g.v(ck, "df", t);
            let r = ck.la_nu(n, v.l, v.pq, v.bq, eq, dq, hb)?;
            let nq = ck.la_def(g, "nq", r)?;
            let bf2 = ck.la_f(n, 0, &[
                ("l", v.l), ("pf", v.pf), ("by", v.by), ("bq", v.bq), ("bf", bf), ("ey", ey), ("dy", dy), ("eq", eq), ("dq", dq), ("h_bq'", hb), ("E", ee),
            ])?;
            let ly = ck.la_leg(v.l, v.py, v.by, ey, dy)?;
            let rf = ck.refl_any(v.l)?;
            let a = ck.coh_abs(rf)?;
            let na = ck.an_na(n, &[("a", a), ("pi_f", v.pf), ("nu_y", ly.nu), ("nu_q", nq), ("be_f", bf), ("be'_f", bf2)])?;
            ck.eqv_of(na, mf)
        })?;
        self.rt_inst(h, known)
    }

    /// the leg π for a := |refl_l|, from β : l ; π ≡ c, e : c ≡ c′ and d : |e| ≡ m
    fn la_leg(&mut self, l: TmId, pi: TmId, be: TmId, e: TmId, d: TmId) -> R<AnLeg> {
        let be2 = self.etr_any(be, e)?;
        Ok(AnLeg { pi, be, be2, nu: self.li_leg(l, pi, be, e, d)? })
    }

    /// B_f at υ: υ ◃ ((P̂ ◃ π_f) ; |ζ|) ≡ (υ ◃ |tu_y⁻¹|) ; mv(mv(σ_f; β_y⁻¹, β_h⁻¹); refl ▹ υ, U ▹ υ),
    /// for ζ : P̂ ; π_q ≡ â_x ; θ and ta : (â_x ; θ) ∘ υ ≡ t with ta ≡ ζ⁻¹ ▹ υ ; hh(gt)
    fn la_bu(&mut self, n: usize, known: &[(&str, TmId)]) -> R<TmId> {
        let h = self.rt_head(&format!("la_bu{}", n), &mut |ck, g| {
            let s = ck.st.star;
            let (um, ph, p, bp, ll) = ck.la_cp(g, n)?;
            let c = g.v(ck, "C", s);
            let mt = ck.st.arr(s, ll, c);
            let py = g.v(ck, "py", mt);
            let pq = g.v(ck, "pq", mt);
            let t = ck.st.arr(mt, py, pq);
            let pf = g.v(ck, "pf", t);
            let (gy, ay, ty, by) = ck.la_at(g, "y", um, ph, p, bp, py)?;
            let (gt, at, ze, ta) = ck.la_tq(g, um, ph, p, bp, pq)?;
            let t = ck.infer(at)?;
            let hc = g.v(ck, "hc", t);
            let t = ck.eqv_of(hc, at)?;
            let uu = g.v(ck, "U", t);
            let w = ck.eqv_whisk_pub(uu, &[um])?;
            let r = ck.etr_any(w, ta)?;
            let bh = ck.la_def(g, "bh", r)?;
            // σ_f
            let r = ck.an_rhs(p, pf, gy, gt)?;
            let sc = ck.la_def(g, "sc", r)?;
            let wp = ck.whisk_l(ph, pf)?;
            let az = ck.coh_abs(ze)?;
            let l = ck.comp(wp, az)?;
            let l = ck.whisk_l(um, l)?;
            let ey = ck.esym1(ty)?;
            let ae = ck.coh_abs(ey)?;
            let ae = ck.whisk_l(um, ae)?;
            let b0 = ck.esym1(by)?;
            let b1 = ck.esym1(bh)?;
            let m = ck.mv(sc, b0, b1)?;
            let rf = ck.refl_any(ay)?;
            let k0 = ck.eqv_whisk_pub(rf, &[um])?;
            let m = ck.mv(m, k0, w)?;
            let r = ck.comp(ae, m)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(h, known)
    }

    /// V⃗, T, υ, L, P̂, P, β_P : P̂ ∘ υ ≡ P
    fn la_cp(&mut self, g: &mut Gen, n: usize) -> R<(TmId, TmId, TmId, TmId, TmId)> {
        let s = self.st.star;
        let vs = self.objs_n(g, n, "V");
        let tt = g.v(self, "T", s);
        let t = self.st.multi(vs, tt);
        let um = g.v(self, "um", t);
        let ll = g.v(self, "L", s);
        let t = self.st.arr(s, tt, ll);
        let ph = g.v(self, "ph", t);
        let pu = self.mcomp_canon(vec![ph, um])?;
        let t = self.infer(pu)?;
        let p = g.v(self, "P", t);
        let t = self.eqv_of(pu, p)?;
        let bp = g.v(self, "bp", t);
        Ok((um, ph, p, bp, ll))
    }

    /// p_v, G_v : p_v ≡ P ; π_v, then â_v, tu_v : â_v ≡ P̂ ; π_v, and β_v ≡ (tu_v ▹ υ) ; hh
    #[allow(clippy::too_many_arguments)]
    fn la_at(&mut self, g: &mut Gen, e: &str, um: TmId, ph: TmId, p: TmId, bp: TmId, pi: TmId) -> R<(TmId, TmId, TmId, TmId)> {
        let pp = self.mcomp_canon(vec![pi, p])?;
        let t = self.infer(pp)?;
        let pv = g.v(self, &format!("p{}'", e), t);
        let t = self.eqv_of(pv, pp)?;
        let gg = g.v(self, &format!("G{}", e), t);
        let hp = self.comp(ph, pi)?;
        let t = self.infer(hp)?;
        let ah = g.v(self, &format!("a{}", e), t);
        let t = self.eqv_of(ah, hp)?;
        let tu = g.v(self, &format!("t{}", e), t);
        let hh = self.la_hh(um, ph, pi, bp, gg)?;
        let w = self.eqv_whisk_pub(tu, &[um])?;
        let r = self.etr_any(w, hh)?;
        let bt = self.la_def(g, &format!("bt{}", e), r)?;
        Ok((gg, ah, tu, bt))
    }

    /// t, gt : P ; π_q ≡ t, then z, ζ : P̂ ; π_q ≡ z, and ta ≡ (ζ⁻¹ ▹ υ) ; (hh ; gt)
    fn la_tq(&mut self, g: &mut Gen, um: TmId, ph: TmId, p: TmId, bp: TmId, pq: TmId) -> R<(TmId, TmId, TmId, TmId)> {
        let pp = self.mcomp_canon(vec![pq, p])?;
        let t = self.infer(pp)?;
        let tt = g.v(self, "t", t);
        let t = self.eqv_of(pp, tt)?;
        let gt = g.v(self, "gt", t);
        let hp = self.comp(ph, pq)?;
        let t = self.infer(hp)?;
        let at = g.v(self, "at", t);
        let t = self.eqv_of(hp, at)?;
        let ze = g.v(self, "ze", t);
        let r = self.la_ta(um, ph, pq, bp, ze, gt)?;
        let ta = self.la_def(g, "ta", r)?;
        Ok((gt, at, ze, ta))
    }

    fn la_ta(&mut self, um: TmId, ph: TmId, pq: TmId, bp: TmId, ze: TmId, gt: TmId) -> R<TmId> {
        let zs = self.esym1(ze)?;
        let w = self.eqv_whisk_pub(zs, &[um])?;
        let hh = self.acs_tas(um, ph, pq, bp)?;
        let r = self.etr_any(hh, gt)?;
        self.etr_any(w, r)
    }

    /// ζ : P̂ ; (π_x ; θ) ≡ â_x ; θ from tu_x : â_x ≡ P̂ ; π_x
    fn la_ze(&mut self, known: &[(&str, TmId)]) -> R<TmId> {
        let h = self.rt_head("la_ze", &mut |ck, g| {
            let [ph, px, ax, _, th] = ck.la_cz(g)?;
            let q = ck.comp(px, th)?;
            let l = ck.comp(ph, q)?;
            let r = ck.comp(ax, th)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(h, known)
    }

    /// T, L, P̂, A, π_x, â_x, tu_x, C, θ
    fn la_cz(&mut self, g: &mut Gen) -> R<[TmId; 5]> {
        let s = self.st.star;
        let tt = g.v(self, "T", s);
        let ll = g.v(self, "L", s);
        let t = self.st.arr(s, tt, ll);
        let ph = g.v(self, "ph", t);
        let a = g.v(self, "A", s);
        let t = self.st.arr(s, ll, a);
        let px = g.v(self, "px", t);
        let hp = self.comp(ph, px)?;
        let t = self.infer(hp)?;
        let ax = g.v(self, "ax", t);
        let t = self.eqv_of(ax, hp)?;
        let tx = g.v(self, "tx", t);
        let c = g.v(self, "C", s);
        let t = self.st.arr(s, a, c);
        let th = g.v(self, "th", t);
        Ok([ph, px, ax, tx, th])
    }

    /// as ; (|tu_x⁻¹| ▹ θ) ≡ |ζ|
    fn la_zc(&mut self, known: &[(&str, TmId)]) -> R<TmId> {
        let h = self.rt_head("la_zc", &mut |ck, g| {
            let [ph, px, _, tx, th] = ck.la_cz(g)?;
            let a = ck.assoc_r(ph, px, th)?;
            let e = ck.esym1(tx)?;
            let e = ck.coh_abs(e)?;
            let e = ck.whisk_r(e, th)?;
            let l = ck.comp(a, e)?;
            let z = ck.la_ze(&[("ph", ph), ("px", px), ("tx", tx), ("th", th)])?;
            let r = ck.coh_abs(z)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(h, known)
    }

    /// acs_tas(υ, â_x, θ, β_x) ≡ la_ta(ζ, an_gt(G_x)), by β_x's law
    fn la_tl(&mut self, n: usize, known: &[(&str, TmId)]) -> R<TmId> {
        let h = self.rt_head(&format!("la_tl{}", n), &mut |ck, g| {
            let s = ck.st.star;
            let (um, ph, p, bp, ll) = ck.la_cp(g, n)?;
            let a = g.v(ck, "A", s);
            let t = ck.st.arr(s, ll, a);
            let px = g.v(ck, "px", t);
            let (gx, ax, tx, bx) = ck.la_at(g, "x", um, ph, p, bp, px)?;
            let c = g.v(ck, "C", s);
            let t = ck.st.arr(s, a, c);
            let th = g.v(ck, "th", t);
            let l = ck.acs_tas(um, ax, th, bx)?;
            let gt = ck.an_gt(gx, px, p, th)?;
            let ze = ck.la_ze(&[("ph", ph), ("px", px), ("tx", tx), ("th", th)])?;
            let q = ck.comp(px, th)?;
            let r = ck.la_ta(um, ph, q, bp, ze, gt)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(h, known)
    }

    /// (P̂ ; π) ∘ υ ≡ p from β_P : P̂ ∘ υ ≡ P and G : p ≡ P ; π
    fn la_hh(&mut self, um: TmId, ph: TmId, pi: TmId, bp: TmId, gg: TmId) -> R<TmId> {
        let t = self.acs_tas(um, ph, pi, bp)?;
        let g = self.esym1(gg)?;
        self.etr_any(t, g)
    }

    /// Inv(Λ(m⃗)) at a cone with arrows
    pub(crate) fn lamc_inv_arrows(&mut self, phi: TmId, b: StructureId, w: TmId, c: &[TmId], c2: &[TmId], m: &[TmId]) -> R<(TmId, TmId)> {
        let mut inv = vec![];
        for (j, &mj) in m.iter().enumerate() {
            inv.push(self.inv_coh(mj).map_err(|e| format!("Λ on cells: its component {} is not invertible: {}", j + 1, e))?);
        }
        let lp = self.ac_lamc_parts(b, w, c, c2, m)?;
        if lp.phi != phi {
            return Err("internal: Λ on cells is rebuilt as another term".into());
        }
        let ups = self.sig_upsilon(b)?;
        let xs = self.uq_pts()?;
        let n = lp.ws.len();
        let mut sg = vec![w];
        sg.extend_from_slice(c);
        let l = self.st.tm(Tm::Sg(SgK::Lift(0), b, sg.clone()));
        let rl = self.refl_any(l)?;
        let q = self.coh_abs(rl)?;
        let [p, k0, k1, ki] = self.uq_cells(&[l, l, q])?;
        let kp = [k0, k1, ki];
        let bi = self.interval()?;
        let icar = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        let (tb, _, um) = self.ac_tsig(&[lp.ws.clone(), vec![icar]].concat())?;
        let (ph, bp) = self.acs_tlift(tb, p)?;
        // the legs
        let nj = m.len();
        let mut legs: Vec<Option<(AnLeg, TmId, TmId, TmId)>> = vec![None; nj + 1];
        let mut es = vec![None; nj];
        for j in 1..=nj {
            let Some(aj) = self.cone_legs_at(b, j) else { continue };
            let be = self.cone_beta_eq(b, &sg, j)?;
            let v = self.la_leg(l, ups[j], be, inv[j - 1].0, inv[j - 1].1)?;
            let ga = self.an_g(&lp.ws, p, xs, kp, &v)?;
            let g = self.uq_u(&ga)?;
            let hh = self.la_hh(um, ph, ups[j], bp, g)?;
            let h0 = self.comp(ph, ups[j])?;
            let pj = self.acs_sg_pub(SgK::ArrL, vec![c[j - 1], c2[j - 1], m[j - 1]])?;
            let tu = self.ac_tuniq(tb, &[aj, pj], h0, hh)?;
            let tl = self.ac_tlk(tb, tu)?;
            let tl = self.cu_bare(tl)?;
            es[j - 1] = Some(self.esym1(tu)?);
            legs[j] = Some((v, g, tu, tl));
        }
        let mut bf = vec![None; nj];
        for j in 1..=nj {
            if legs[j].is_some() {
                continue;
            }
            bf[j - 1] = Some(self.la_arrow(b, j, &lp, &sg, c2, m, inv[j - 1], (l, p, kp, tb, ph, bp), &legs, &inv, n).map_err(|e| format!("[arrow {}] {}", j, e))?);
        }
        let u = self.ac_uniq(b, &lp.sgt, ph, &es, &bf)?;
        let uw = self.eqv_whisk_pub(u, &[um])?;
        let k = self.mf_etr(uw, bp)?;
        let (lhs, z) = self.li_z(&lp.ws, xs, kp, k, [lp.ends[0].3, lp.ends[1].3])?;
        let (_, _, r) = self.eq_ends(z)?;
        if r != phi {
            return Err("internal: (LAM-inv), Z does not end at Λ on cells".into());
        }
        let (cn, dn) = self.inv_coh(lhs)?;
        let d = self.etr_any(dn, z)?;
        Ok((cn, d))
    }

    /// B_f
    #[allow(clippy::too_many_arguments, clippy::type_complexity)]
    fn la_arrow(
        &mut self, b: StructureId, j: usize, lp: &crate::aclamc::AcLamc, sg: &[TmId], c2: &[TmId], m: &[TmId], inv: (TmId, TmId),
        pd: (TmId, TmId, [TmId; 3], StructureId, TmId, TmId), legs: &[Option<(AnLeg, TmId, TmId, TmId)>], invs: &[(TmId, TmId)], n: usize,
    ) -> R<TmId> {
        let (l, p, kp, tb, ph, bp) = pd;
        let ups = self.sig_upsilon(b)?;
        let (ix, iy, th) = self.ac_arrow_ends(b, j)?;
        let (vx, gx, tx, hx) = legs[ix].ok_or("internal: la_arrow")?;
        let (vy, gy, ty, hy) = legs[iy].ok_or("internal: la_arrow")?;
        let (cf, cf2, mf) = (sg[j], c2[j - 1], m[j - 1]);
        // β_f, β′_f, ν_f
        let bb = self.ac_beta_arrow(b, sg, j)?;
        let bb = self.la_bare(n, bb, vy.be, cf)?;
        let ((ex, dx), (ey, dy)) = (invs[ix - 1], invs[iy - 1]);
        let kq = [("l", l), ("px", vx.pi), ("th", th), ("bx", vx.be), ("ex", ex), ("dx", dx)];
        let vq = self.an_legq(n, th, &vx)?;
        let q0 = self.la_q(n, 0, &kq[..4])?;
        let bb = self.la_c3(n, bb, q0, vy.be)?;
        let b0 = self.la_bf(n, &[("l", l), ("pf", ups[j]), ("by", vy.be), ("bq", vq.be), ("h", bb)])?;
        let eq = self.la_wr(ex, th)?;
        let dq = self.la_q(n, 1, &kq)?;
        let hb = self.la_q(n, 2, &kq)?;
        let nq = self.la_q(n, 3, &kq)?;
        let kn = [("ey", ey), ("dy", dy), ("e", inv.0), ("c", cf2)];
        let ee = self.la_solve(n, 0, &kn)?;
        let hf = self.la_solve(n, 2, &kn)?;
        let mut kn = vec![("l", l), ("pf", ups[j]), ("by", vy.be), ("bq", vq.be), ("bf", b0)];
        kn.extend([("ey", ey), ("dy", dy), ("eq", eq), ("dq", dq), ("h_bq'", hb), ("E", ee)]);
        let b1 = self.la_f(n, 0, &kn)?;
        kn.extend([("h_ef", hf), ("df", inv.1), ("h_nq", nq)]);
        let nf = self.la_f(n, 1, &kn)?;
        // σ_f
        let s = self.ac_sigma(th, m[ix - 1], m[iy - 1], cf, cf2, mf)?;
        let an = self.an_sigma(&s, &lp.ws, p, kp, th, ups[j], &vx, &vy, &vq, [b0, b1, nf])?;
        // â_f at υ
        let um = lp.um;
        let (cut, _, _, _) = self.ac_cut(tb, s.cell)?;
        let Tm::Coh(_, a) = self.st.tmd(lp.sgt[j]).clone() else { return Err("internal: â_f".into()) };
        let (rf, uu) = (a[a.len() - 5], a[a.len() - 2]);
        let w1 = self.acc_wmv(um, cut, rf, uu)?;
        let cb = self.acc_cutbeta(tb, s.cell)?;
        let (r0, u1) = (self.eqv_whisk_pub(rf, &[um])?, self.eqv_whisk_pub(uu, &[um])?);
        let w2 = self.acs_mvcong_pub(cb, r0, u1)?;
        let wa = self.mf_etr(w1, w2)?;
        let tl = self.ac_tlk(tb, uu)?;
        let hh = self.cu_bare(tl)?;
        let kz = [("ph", ph), ("px", vx.pi), ("tx", tx), ("th", th)];
        let ze = self.la_ze(&kz)?;
        let zc = self.la_zc(&kz)?;
        let gt = self.an_gt(gx, vx.pi, p, th)?;
        let ta = self.la_tl(n + 1, &[("um", um), ("bp", bp), ("ph", ph), ("px", vx.pi), ("Gx", gx), ("tx", tx), ("h_btx", hx), ("th", th)])?;
        let bu = self.la_bu(n + 1, &[
            ("um", um), ("ph", ph), ("bp", bp), ("pf", ups[j]), ("Gy", gy), ("ty", ty), ("h_bty", hy), ("gt", gt), ("ze", ze), ("h_ta", ta),
            ("U", uu), ("h_bh", hh), ("h_sc", an.eq),
        ])?;
        let ex = self.esym1(tx)?;
        let ey = self.esym1(ty)?;
        let lhs = self.tz_bl(ph, vx.pi, ups[j], th, ex)?;
        // lhs ≡ (P̂ ◃ π_f) ; |ζ|
        let Tm::Coh(_, a) = self.st.tmd(lhs).clone() else { return Err("internal: bl".into()) };
        let k = a.len();
        let v3 = self.ac_v3(a[k - 5], a[k - 3], a[k - 1])?;
        let v3 = { let w = self.mf_vwl(a[k - 5], zc)?; self.mf_etr(v3, w)? };
        let v3 = self.la_wl(n + 1, false, &[("u", um), ("e", v3)])?;
        let bu = self.mf_etr(v3, bu)?;
        let ae = self.coh_abs(ey)?;
        let rhs = self.comp(ae, lp.sgt[j])?;
        let wd = self.la_wl(n + 1, true, &[("u", um), ("x", ae), ("y", lp.sgt[j])])?;
        let we = self.whisk_l(um, ae)?;
        let wf = self.whisk_l(um, lp.sgt[j])?;
        let cg = self.ch_cong(&[we, wf], 1, wa)?;
        let r = self.mf_etr(wd, cg)?;
        let r = self.mf_esym(r)?;
        let r = self.mf_etr(bu, r)?;
        self.tu_cell(tb, lhs, rhs, r)
    }

    /// `tz_bare` over n inputs: c ≡ |e⁻¹| ; X from m : X ≡ |e| ; c
    fn la_bare(&mut self, n: usize, m: TmId, e: TmId, c: TmId) -> R<TmId> {
        let h = self.rt_head(&format!("la_bare{}", n), &mut |ck, g| {
            let (_, _, mt) = ck.gmaps(g, n);
            let a = g.v(ck, "a", mt);
            let b = g.v(ck, "b", mt);
            let t = ck.eqv_of(a, b)?;
            let e = g.v(ck, "e", t);
            let q = g.v(ck, "q", mt);
            let t = ck.st.arr(mt, b, q);
            let c = g.v(ck, "c", t);
            let t = ck.st.arr(mt, a, q);
            let x = g.v(ck, "X", t);
            let ae = ck.coh_abs(e)?;
            let r = ck.comp(ae, c)?;
            let t = ck.eqv_of(x, r)?;
            g.v(ck, "m", t);
            let r = ck.tz_unb(e, x)?;
            ck.eqv_of(c, r)
        })?;
        self.rt_inst(h, &[("m", m), ("e", e), ("c", c)])
    }
}

struct LaCtx {
    l: TmId,
    py: TmId,
    pq: TmId,
    pf: TmId,
    by: TmId,
    bq: TmId,
}
