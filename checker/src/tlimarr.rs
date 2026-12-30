//! (T-lim) at a cone with arrows, n ≤ 0: (s, ε) of L from those of its legs.
//!
//! Every equation at an arrow of the diagram is one between two parallel
//! arrows W → A_j, and those hold because A_j is 0-truncated:
//!
//! ```text
//! ta_par(φ, ψ)    φ ≡ ψ for φ, ψ : a → b between maps W → A
//! ta_loop(d, d′)  d ≡ d′ for d, d′ : a ≡ b between maps W → A
//! ```
//!
//! `ta_par` pulls the filler f ≡ g of P₂(A) back along [b, a, φ, ψ]. For
//! `ta_loop`, d is determined by the ≡ that P₂(A) gives at [b, a, |d|, |d|],
//! by (con) on d, and that reads |d| only.
//!
//! So a map into L is given up to ≡ by its legs alone (`ta_uniq`). With
//! s := [q_j ; s_j, …], q_j := P_{n+2}(π_j), this gives s ≡ x and s ≡ y over
//! P_{n+2}(L), which is ε at n = −1. At n = 0 it also gives f ≡ |E|: f, as a
//! map out of the free object on W, I, has the legs of the constant arrow, so
//! f ≡ |d| for some d (`li_z`), and d ≡ E since their legs agree (`ta_eq`).

use crate::check::Checker;
use crate::syntax::*;

type R<T> = Result<T, String>;

/// an object with its datum at level 0
type Dat = (TmId, TmId, TmId);

impl Checker {
    /// the map [x, y, f, f′] : W → P₂(A) for f, f′ : y → x ; 1
    fn ta_pt(&mut self, a: &Dat, x: TmId, y: TmId, f: [TmId; 2]) -> R<(TmId, Vec<TmId>)> {
        let (b, _) = self.tz_p(a.0)?;
        let (ix, _, _) = self.ac_arrow_ends(b, 3)?;
        let (w, _) = self.ends3(x)?;
        let sg = if ix == 1 { vec![w, x, y, f[0], f[1]] } else { vec![w, y, x, f[0], f[1]] };
        Ok((self.tl_lift(b, &sg)?, sg))
    }

    /// φ ≡ ψ for parallel arrows between maps into a 0-truncated object
    pub(crate) fn ta_par(&mut self, a: &Dat, phi: TmId, psi: TmId) -> R<TmId> {
        if phi == psi {
            return self.refl_any(phi);
        }
        let (c, s, eps) = *a;
        let tp = self.infer(phi)?;
        if tp != self.infer(psi)? {
            return Err("internal: (T-lim), two arrows that are not parallel".into());
        }
        let (_, y, x) = self.cell_parts(tp, "an arrow")?;
        let r = self.mf_ru(x)?;
        let r = self.esym1(r)?;
        let (p1, rr1) = self.tz_rt(phi, r)?;
        let (p2, rr2) = self.tz_rt(psi, r)?;
        let (q, sg) = self.ta_pt(a, x, y, [p1, p2])?;
        let (b, _) = self.tz_p(c)?;
        let (ix, iy, th) = self.ac_arrow_ends(b, 3)?;
        let ups = self.sig_upsilon(b)?;
        let (_, _, f3) = self.tz_flat(c, s, eps, 3)?;
        let (_, _, f4) = self.tz_flat(c, s, eps, 4)?;
        let f4 = self.mf_esym(f4)?;
        let fl = self.mf_etr(f3, f4)?; // υ_f ≡ υ_g
        let bx = self.cone_beta_eq(b, &sg, ix)?;
        let by = self.cone_beta_eq(b, &sg, iy)?;
        let m1 = self.ac_beta_arrow(b, &sg, 3)?;
        let m1 = self.tz_bare(m1, by, p1)?;
        let m2 = self.ac_beta_arrow(b, &sg, 4)?;
        let m2 = self.tz_bare(m2, by, p2)?;
        let m2 = self.mf_esym(m2)?;
        let mid = self.cong1(false, ups[3], ups[4], fl, &mut |ck, f| {
            let l = ck.tz_bl(q, ups[ix], f, th, bx)?;
            ck.tz_unb(by, l)
        })?;
        let e = self.mf_chain(vec![m1, mid, m2])?; // φ₀ ≡ ψ₀
        let rs = self.esym1(r)?;
        let rf = self.refl_any(y)?;
        let e = self.cone_c7(e, rf, rs)?;
        let rr2 = self.mf_esym(rr2)?;
        self.mf_chain(vec![rr1, e, rr2])
    }

    /// d ≡ d′ for d, d′ : u ≡ v between maps into a 0-truncated object
    pub(crate) fn ta_loop(&mut self, a: &Dat, d: TmId, d2: TmId) -> R<TmId> {
        if d == d2 {
            return self.refl_any(d);
        }
        let (c, s, eps) = *a;
        let (b, _) = self.tz_p(c)?;
        let (ix, iy, _) = self.ac_arrow_ends(b, 3)?;
        let ups = self.sig_upsilon(b)?;
        let (ax, ay, _) = self.tz_flat(c, s, eps, 3)?;
        let e = self.tz_e(ax, ay)?;
        let i = self.id(c)?;
        let (_, u, v) = self.eq_ends(d)?;
        // G(φ) : u ≡ y, by E at [y, u, φ, φ], for φ : u → y ; 1
        let gg = |ck: &mut Checker, y: TmId, f: TmId| -> R<TmId> {
            let (q, sg) = ck.ta_pt(a, y, u, [f, f])?;
            let bx = ck.cone_beta_eq(b, &sg, ix)?;
            let by = ck.cone_beta_eq(b, &sg, iy)?;
            let by = ck.esym1(by)?;
            let w = ck.mf_wl(q, e)?;
            let as1 = ck.mf_as(q, ups[ix], i)?;
            let as1 = ck.mf_esym(as1)?;
            let bx = ck.cone_apl_pub(bx, i)?;
            let r = ck.mf_ru(y)?;
            ck.mf_chain(vec![by, w, as1, bx, r])
        };
        let abs = |ck: &mut Checker, y: TmId, d: TmId| -> R<TmId> {
            let r = ck.mf_ru(y)?;
            let r = ck.esym1(r)?;
            let e = ck.etr_any(d, r)?;
            ck.coh_abs(e)
        };
        let rf = self.refl_any(u)?;
        let f0 = abs(self, u, rf)?;
        let g0 = gg(self, u, f0)?;
        let g0s = self.esym1(g0)?;
        let fam = self.over_pt(false, u, &mut |ck, y, q| {
            let f = abs(ck, y, q)?;
            let g = gg(ck, y, f)?;
            let r = ck.etr_any(g0s, g)?;
            ck.eqv_of(q, r)
        })?;
        let base = self.tc_canc(g0)?;
        let m1 = self.con_pt(false, u, fam, base, v, d)?;
        let m2 = self.con_pt(false, u, fam, base, v, d2)?;
        let m2 = self.mf_esym(m2)?;
        let (f1, f2) = (abs(self, v, d)?, abs(self, v, d2)?);
        let p = self.ta_par(a, f1, f2)?;
        let mid = self.cong1(false, f1, f2, p, &mut |ck, f| {
            let g = gg(ck, v, f)?;
            ck.etr_any(g0s, g)
        })?;
        self.mf_chain(vec![m1, mid, m2])
    }

    /// uniq into the cone b, with its equations at the arrows by `ta_par`:
    /// [σ] ≡ k from e_v : k ; υ_v ≡ σ_v at the legs
    pub(crate) fn ta_uniq(&mut self, b: StructureId, da: &[Option<Dat>], sg: &[TmId], k: TmId, e: &[Option<TmId>]) -> R<TmId> {
        let n = da.len();
        let ups = self.sig_upsilon(b)?;
        let mut bf = vec![None; n];
        for j in 1..=n {
            if da[j - 1].is_some() {
                continue;
            }
            let (ix, iy, th) = self.ac_arrow_ends(b, j)?;
            let (ex, ey) = (e[ix - 1].ok_or("internal: ta_uniq")?, e[iy - 1].ok_or("internal: ta_uniq")?);
            let l = self.tz_bl(k, ups[ix], ups[j], th, ex)?;
            let ae = self.coh_abs(ey)?;
            let r = self.comp(ae, sg[j])?;
            // the arrow lands where a_y does
            let d = da[iy - 1].ok_or("internal: ta_uniq")?;
            bf[j - 1] = Some(self.ta_par(&d, l, r)?);
        }
        self.ac_uniq(b, sg, k, e, &bf)
    }

    /// the data of k : W → L as a lift: k ; υ_v, and (k ◃ υ_f) ; assoc
    fn ta_etasg(&mut self, b: StructureId, da: &[Option<Dat>], k: TmId) -> R<Vec<TmId>> {
        let ups = self.sig_upsilon(b)?;
        let (w, _) = self.ends3(k)?;
        let mut sg = vec![w];
        for j in 1..=da.len() {
            sg.push(if da[j - 1].is_some() {
                self.comp(k, ups[j])?
            } else {
                let (ix, _, th) = self.ac_arrow_ends(b, j)?;
                let w = self.whisk_l(k, ups[j])?;
                let a = self.assoc_r(k, ups[ix], th)?;
                self.comp(w, a)?
            });
        }
        Ok(sg)
    }

    /// d ≡ d′ for d, d′ : u ≡ v into the cone b with 0-truncated legs
    fn ta_eq(&mut self, b: StructureId, da: &[Option<Dat>], d: TmId, d2: TmId) -> R<TmId> {
        let ups = self.sig_upsilon(b)?;
        let (_, u, v) = self.eq_ends(d)?;
        let sg = self.ta_etasg(b, da, v)?;
        let legs = |ck: &mut Checker, c: TmId| -> R<Vec<Option<TmId>>> {
            (1..=da.len()).map(|j| da[j - 1].map(|_| ck.cone_apl_pub(c, ups[j])).transpose()).collect()
        };
        let rf = self.refl_any(v)?;
        let e0 = legs(self, rf)?;
        let d0 = self.ta_uniq(b, da, &sg, v, &e0)?;
        let fam = self.over_pt(true, v, &mut |ck, y, c| {
            let e = legs(ck, c)?;
            let x = ck.ta_uniq(b, da, &sg, y, &e)?;
            let l = ck.etr_any(x, c)?;
            ck.eqv_of(l, d0)
        })?;
        let base = self.cone_c11(d0)?;
        let mut sol = vec![];
        for c in [d, d2] {
            let m = self.con_pt(true, v, fam, base, u, c)?;
            sol.push(self.cu_solve(m)?);
        }
        let mut e = legs(self, d)?;
        let e2 = legs(self, d2)?;
        let mut pf = sol[0];
        for j in 0..da.len() {
            let Some(dj) = da[j] else { continue };
            let (x, y) = (e[j].ok_or("internal: ta_eq")?, e2[j].ok_or("internal: ta_eq")?);
            let r = self.ta_loop(&dj, x, y)?;
            let e1 = e.clone();
            let st = self.cong1(false, x, y, r, &mut |ck, y| {
                let mut e1 = e1.clone();
                e1[j] = Some(y);
                let x = ck.ta_uniq(b, da, &sg, u, &e1)?;
                let xs = ck.esym1(x)?;
                ck.etr_any(xs, d0)
            })?;
            pf = self.mf_etr(pf, st)?;
            e[j] = Some(y);
        }
        let s2 = self.mf_esym(sol[1])?;
        self.mf_etr(pf, s2)
    }

    /// φ ≡ |e| for an arrow φ : a → b into the cone b with 0-truncated legs
    /// and any e : a ≡ b
    fn ta_cell(&mut self, br: StructureId, da: &[Option<Dat>], phi: TmId, e: TmId) -> R<TmId> {
        let (mt, a, b) = self.eq_ends(e)?;
        let (ws, _) = self.io(mt)?;
        let ups = self.sig_upsilon(br)?;
        let bi = self.interval()?;
        let xs: Vec<TmId> = (1..=3).map(|x| self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]))).collect();
        let xs = [xs[0], xs[1], xs[2]];
        let arr = |ck: &mut Checker, f: Vec<TmId>| -> R<(TmId, [TmId; 3])> {
            Ok((ck.acs_sg_pub(SgK::ArrL, f.clone())?, [
                ck.acs_sg_pub(SgK::ArrK0, f.clone())?,
                ck.acs_sg_pub(SgK::ArrK1, f.clone())?,
                ck.acs_sg_pub(SgK::ArrKi, f)?,
            ]))
        };
        // X := [a, b, φ] and the constant P := [a, a, |refl|]
        let (x, kx) = arr(self, vec![a, b, phi])?;
        let rf = self.refl_any(a)?;
        let q = self.coh_abs(rf)?;
        let (p, kp) = arr(self, vec![a, a, q])?;
        let icar = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        let (tb, _, um) = self.ac_tsig(&[ws.clone(), vec![icar]].concat())?;
        let (xh, bx) = self.acs_tlift(tb, x)?;
        let (ph, bp) = self.acs_tlift(tb, p)?;
        let sg = self.ta_etasg(br, da, xh)?;
        let (mut e1, mut e2) = (vec![None; da.len()], vec![None; da.len()]);
        for j in 1..=da.len() {
            let Some(dj) = da[j - 1] else { continue };
            let pi = ups[j];
            let m = self.whisk_r(phi, pi)?;
            let ej = self.cone_apl_pub(e, pi)?;
            let ae = self.coh_abs(ej)?;
            let d = self.ta_par(&dj, ae, m)?;
            let (_, c, c2) = self.eq_ends(ej)?;
            let be = self.refl_any(c)?;
            // P ; π ≡ [a ; π, b ; π, φ ▹ π] ≡ X ; π
            let g = self.li_g(xs, p, kp, a, pi, be, (ej, d))?;
            let t0 = self.acs_thz(pi, x, xs[0], kx[0])?;
            let t1 = self.acs_thz(pi, x, xs[1], kx[1])?;
            let ti = self.acs_thi_pub(pi, x, xs[2], kx[0], kx[1], kx[2])?;
            let xp = self.mcomp_canon(vec![pi, x])?;
            let uu = self.arr_uniq0(c, c2, m, xp, t0, t1, ti)?;
            let hx = self.cu_h(um, xh, pi, bx, uu)?;
            let tp = self.acs_tas(um, ph, pi, bp)?;
            let hp = self.mf_etr(tp, g)?;
            let pj = self.acs_sg_pub(SgK::ArrL, vec![c, c2, m])?;
            let h0 = self.comp(xh, pi)?;
            let u1 = self.ac_tuniq(tb, &[dj.0, pj], h0, hx)?;
            let h0 = self.comp(ph, pi)?;
            let u2 = self.ac_tuniq(tb, &[dj.0, pj], h0, hp)?;
            let u2 = self.esym1(u2)?;
            e1[j - 1] = Some(self.refl_any(sg[j])?);
            e2[j - 1] = Some(self.etr_any(u2, u1)?);
        }
        let k1 = self.ta_uniq(br, da, &sg, xh, &e1)?;
        let k2 = self.ta_uniq(br, da, &sg, ph, &e2)?;
        let k1 = self.mf_esym(k1)?;
        let k = self.mf_etr(k1, k2)?;
        let k = self.eqv_whisk_pub(k, &[um])?;
        let bx = self.mf_esym(bx)?;
        let k = self.mf_chain(vec![bx, k, bp])?;
        let (lhs, z) = self.li_z(&ws, xs, kp, k, [kx[0], kx[1]])?;
        let z = self.mf_etr(z, kx[2])?;
        let Tm::Coh(_, m) = self.st.tmd(lhs).clone() else { return Err("internal: (T-lim)".into()) };
        let n = m.len();
        let r = self.tc_refl(m[n - 5], m[n - 2])?;
        let (_, _, r1) = self.eq_ends(r)?;
        let d1 = self.abs_arg(r1)?;
        let l = self.ta_eq(br, da, d1, e)?;
        let l = self.cone_c15(l)?;
        let z = self.mf_esym(z)?;
        self.mf_chain(vec![z, r, l])
    }

    /// (s, ε) at n ≤ 0 of a cone with arrows. `parts` has the datum at n of
    /// each leg, by entry
    pub(crate) fn tl_arrows(&mut self, c: TmId, n: i32, parts: &[Option<(TmId, TmId, TmId)>]) -> R<(TmId, TmId)> {
        let b = self.tl_structure(c)?;
        let ups = self.sig_upsilon(b)?;
        let nj = parts.len();
        // the legs' data at level 0, for the equations at the arrows
        let mut da: Vec<Option<Dat>> = vec![];
        for p in parts {
            da.push(match *p {
                None => None,
                Some((a, mut s, mut e)) => {
                    for l in n..0 {
                        (s, e) = self.tc_up(a, l, s, e)?;
                    }
                    Some((a, s, e))
                }
            });
        }
        if n == -2 {
            return self.ta_contr(b, c, parts, &da);
        }
        let (p, _, _) = self.pn(c, (n + 2) as u32)?;
        let bp = self.tl_structure(p)?;
        let pv = self.sig_upsilon(bp)?;
        // a^j_v : υ_v ; π_j ≡ c_j := q_j ; s_j at the two vertices of P_{n+2}
        let mut sg = vec![p];
        let mut aj: [Vec<Option<TmId>>; 2] = [vec![], vec![]];
        for (j, part) in parts.iter().enumerate() {
            let Some((a, s, e)) = *part else {
                sg.push(p); // filled below
                aj[0].push(None);
                aj[1].push(None);
                continue;
            };
            let pi = ups[j + 1];
            let (pa, _, _) = self.pn(a, (n + 2) as u32)?;
            let ba = self.tl_structure(pa)?;
            let mut qsg = vec![p, self.comp(pv[1], pi)?, self.comp(pv[2], pi)?];
            if n == 0 {
                for f in [3, 4] {
                    qsg.push(self.tz_leg(bp, f, pi)?);
                }
            }
            let q = self.tl_lift(ba, &qsg)?;
            sg.push(self.comp(q, s)?);
            let av = self.sig_upsilon(ba)?;
            let ends = if n == 0 {
                let (ix, _, _) = self.ac_arrow_ends(ba, 3)?;
                let (ax, ay, _) = self.tz_flat(a, s, e, 3)?;
                if ix == 1 { [ax, ay] } else { [ay, ax] }
            } else {
                let mut r = [e, e];
                for i in 0..2 {
                    let sw = self.tl_sw(a, s, e, i, av[i + 1])?;
                    r[i] = self.mf_esym(sw)?;
                }
                r
            };
            for i in 0..2 {
                let be = self.cone_beta_eq(ba, &qsg, i + 1)?;
                aj[i].push(Some(self.tz_aj(q, be, ends[i])?));
            }
        }
        // the arrows of s: x ◃ π_f moved to the c_j
        for j in 1..=nj {
            if parts[j - 1].is_some() {
                continue;
            }
            let (ix, iy, th) = self.ac_arrow_ends(b, j)?;
            let w = self.whisk_l(pv[1], ups[j])?;
            let a = self.mf_as(pv[1], ups[ix], th)?;
            let a = self.esym1(a)?;
            let x = self.cone_apl_pub(aj[0][ix - 1].ok_or("internal: (T-lim)")?, th)?;
            let r = self.etr_any(a, x)?;
            sg[j] = self.mv(w, aj[0][iy - 1].ok_or("internal: (T-lim)")?, r)?;
        }
        let s = self.tl_lift(b, &sg)?;
        let us = [self.ta_uniq(b, &da, &sg, pv[1], &aj[0])?, self.ta_uniq(b, &da, &sg, pv[2], &aj[1])?];
        if n == -1 {
            let e = self.tl_eps(c, s, us)?;
            return Ok((s, e));
        }
        let mut ff = vec![];
        for a in [3, 4] {
            let (ix, iy, _) = self.ac_arrow_ends(bp, a)?;
            let (uxs, uys) = (self.esym1(us[ix - 1])?, self.esym1(us[iy - 1])?);
            let e = self.tz_e(uxs, uys)?;
            ff.push(self.ta_cell(b, &da, pv[a], e)?);
        }
        let e = self.tz_eps(c, s, &us, &ff)?;
        Ok((s, e))
    }

    /// n = −2: s := [s_j, |s_y ≡ s_x ; θ|], and ε as for a cone of legs
    fn ta_contr(&mut self, b: StructureId, c: TmId, parts: &[Option<(TmId, TmId, TmId)>], da: &[Option<Dat>]) -> R<(TmId, TmId)> {
        let ups = self.sig_upsilon(b)?;
        let top = self.top_obj();
        let bt = self.tl_structure(top)?;
        let mut sg = vec![top];
        for (j, p) in parts.iter().enumerate() {
            let t = match p {
                Some((_, s, _)) => *s,
                None => {
                    let (ix, iy, th) = self.ac_arrow_ends(b, j + 1)?;
                    let (a, s, e) = parts[iy - 1].ok_or("internal: (T-lim)")?;
                    let (s1, e1) = self.tc_up(a, -2, s, e)?;
                    let y = self.comp(sg[ix], th)?;
                    let d = self.tc_eq(a, s1, e1, sg[iy], y)?;
                    self.coh_abs(d)?
                }
            };
            sg.push(t);
        }
        let s = self.tl_lift(b, &sg)?;
        let bang = self.bang(c)?;
        let k = self.comp(bang, s)?;
        let i = self.id(c)?;
        let (mut e1, mut e2) = (vec![None; parts.len()], vec![None; parts.len()]);
        for (j, p) in parts.iter().enumerate() {
            let Some((aj, sj, ej)) = *p else { continue };
            let pj = ups[j + 1];
            let a1 = self.mf_as(bang, s, pj)?;
            let bj = self.cone_beta_eq(b, &sg, j + 1)?;
            let a2 = self.mf_wl(bang, bj)?;
            let a3 = self.tl_bang_leg(bt, c, pj, aj, sj, ej)?;
            e1[j] = Some(self.mf_chain(vec![a1, a2, a3])?);
            e2[j] = Some(self.cone_lueq(pj)?);
        }
        let mut usg = vec![c];
        usg.extend_from_slice(&ups[1..]);
        let u1 = self.ta_uniq(b, da, &usg, k, &e1)?;
        let u2 = self.ta_uniq(b, da, &usg, i, &e2)?;
        let u1 = self.mf_esym(u1)?;
        Ok((s, self.mf_etr(u1, u2)?))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// the cone of A₀ → A₂ ← A₁ (m = 2), of A₀ → A₁ (m = 1), or of ⊤-many legs
    fn arrows(n: i32, m: usize) -> R<()> {
        let mut ck = Checker::new();
        let star = ck.st.star;
        let mut legs = vec![];
        let mut parts = vec![];
        for i in 0..=m {
            let a = ck.st.fresh_var(&format!("A{}", i), star);
            let a = ck.st.var(a);
            let t = ck.trunc_s_ty(a, n)?;
            let s = ck.st.fresh_var("s", t);
            let s = ck.st.var(s);
            let t = ck.trunc_e_ty(a, n, s)?;
            let e = ck.st.fresh_var("e", t);
            let e = ck.st.var(e);
            legs.push(a);
            parts.push(Some((a, s, e)));
        }
        let mut es: Vec<Entry> = (0..=m).map(|_| Entry { ty: star }).collect();
        let mut th = legs.clone();
        for i in 0..m {
            let (x, y) = (ck.st.lvl(i as u32), ck.st.lvl(m as u32));
            let t = ck.st.arr(star, x, y);
            es.push(Entry { ty: t });
            let t = ck.st.arr(star, legs[i], legs[m]);
            let f = ck.st.fresh_var("th", t);
            th.push(ck.st.var(f));
            parts.push(None);
        }
        let names: Vec<String> = (0..th.len()).map(|i| format!("a{}", i)).collect();
        let b = ck.cone_structure_of(&es, &th, &names)?;
        let l = ck.st.tm(Tm::Sg(SgK::Car(0), b, vec![]));
        let (s, e) = ck.tl_arrows(l, n, &parts)?;
        let t = ck.trunc_s_ty(l, n)?;
        assert_eq!(ck.infer(s)?, t);
        let t = ck.trunc_e_ty(l, n, s)?;
        assert_eq!(ck.infer(e)?, t);
        Ok(())
    }

    #[test]
    fn limits_with_arrows() {
        for n in [-2, -1, 0] {
            for m in [1, 2] {
                arrows(n, m).unwrap_or_else(|e| panic!("n = {}, {} arrows: {}", n, m, e));
            }
        }
    }
}
