//! Cells into a cone of legs are determined by their legs.
//!
//! ```text
//! cu_eq(d, d′, r⃗)    d ≡ d′ for d, d′ : u ≡ v into L, from r_j : d ▹ π_j ≡ d′ ▹ π_j
//! cu_eta(α)          Λ(α ▹ π⃗) ≡ α for an arrow α : u → v into L
//! cu_cell(α, β, r⃗)   α ≡ β from r_j : α ▹ π_j ≡ β ▹ π_j
//! ```
//!
//! `cu_eq`: D(y, c) := uniq(v ; π⃗, y, c ▹ π⃗) : [v ; π⃗] ≡ y over c : y ≡ v.
//! By (con) on c, D(y, c) ; c ≡ D(v, refl), so c is determined by D(y, c),
//! which only reads c ▹ π⃗.
//!
//! `cu_eta`: Λ(α ▹ π⃗) is a move of (L₂ ∘ υ_m)[i], L₂ = [T; â⃗] (`cone_lamc`).
//! With α̂ := [T; [u, v, α]] and K : L₂ ≡ α̂ by uniqueness, α is a move of
//! the same cell along k′_z := K[x_z] ; β̂[x_z] ; κ_z. The two moves have the
//! same legs (one coherence, with the β-laws of T, of (arrow) and of the
//! cone as hypotheses), so they agree by `cu_eq`.

use crate::check::Checker;
use crate::syntax::*;

type R<T> = Result<T, String>;

impl Checker {
    fn cu_pi(&mut self, b: StructureId, j: usize) -> TmId {
        self.st.tm(Tm::Sg(SgK::Up(j as u32), b, vec![]))
    }

    /// e ≡ c ; l from r : c⁻¹ ; e ≡ l
    pub(crate) fn cu_bare(&mut self, r: TmId) -> R<TmId> {
        let (_, l0, l) = self.eq_ends(r)?;
        let (cs, e) = self.etr_parts(l0)?;
        let c = match self.st.tmd(cs) {
            Tm::Coh(_, a) => *a.last().ok_or("internal: cu_bare")?,
            _ => return Err("internal: cu_bare, an inverse expected".into()),
        };
        let (mt, x, y) = self.eq_ends(c)?;
        let (_, _, z) = self.eq_ends(e)?;
        let (ins, out) = self.io(mt)?;
        let n = ins.len();
        let h = self.mf_head(&format!("cu_bare{}", n), &mut |ck, g| {
            let (_, _, mt) = ck.gmaps(g, n);
            let x = g.v(ck, "x", mt);
            let y = g.v(ck, "y", mt);
            let t = ck.st.ty(Ty::Eqv(mt, x, y));
            let c = g.v(ck, "c", t);
            let z = g.v(ck, "z", mt);
            let t = ck.st.ty(Ty::Eqv(mt, x, z));
            let e = g.v(ck, "e", t);
            let t = ck.st.ty(Ty::Eqv(mt, y, z));
            let l = g.v(ck, "l", t);
            let cs = ck.esym1(c)?;
            let l0 = ck.etr_any(cs, e)?;
            let t = ck.eqv_of(l0, l)?;
            g.v(ck, "r", t);
            let cl = ck.etr_any(c, l)?;
            ck.eqv_of(e, cl)
        })?;
        let mut a = ins;
        a.extend([out, x, y, c, z, e, l, r]);
        self.coh_at(h, a)
    }

    /// d ≡ X⁻¹ ; N from m : X ; d ≡ N
    pub(crate) fn cu_solve(&mut self, m: TmId) -> R<TmId> {
        let (_, xd, nn) = self.eq_ends(m)?;
        let (x, d) = self.etr_parts(xd)?;
        let (mt, a, u) = self.eq_ends(x)?;
        let (_, _, v) = self.eq_ends(d)?;
        let (ins, out) = self.io(mt)?;
        let n = ins.len();
        let h = self.mf_head(&format!("cu_solve{}", n), &mut |ck, g| {
            let (_, _, mt) = ck.gmaps(g, n);
            let a = g.v(ck, "a", mt);
            let u = g.v(ck, "u", mt);
            let t = ck.st.ty(Ty::Eqv(mt, a, u));
            let x = g.v(ck, "X", t);
            let v = g.v(ck, "v", mt);
            let t = ck.st.ty(Ty::Eqv(mt, u, v));
            let d = g.v(ck, "d", t);
            let t = ck.st.ty(Ty::Eqv(mt, a, v));
            let nn = g.v(ck, "N", t);
            let xd = ck.etr_any(x, d)?;
            let t = ck.eqv_of(xd, nn)?;
            g.v(ck, "m", t);
            let xs = ck.esym1(x)?;
            let r = ck.etr_any(xs, nn)?;
            ck.eqv_of(d, r)
        })?;
        let mut args = ins;
        args.extend([out, a, u, x, v, d, nn, m]);
        self.coh_at(h, args)
    }

    /// d ≡ d′ for d, d′ : u ≡ v into the cone b, from r_j : d ▹ π_j ≡ d′ ▹ π_j
    pub(crate) fn cu_eq(&mut self, b: StructureId, d: TmId, d2: TmId, r: &[TmId]) -> R<TmId> {
        let legs = self.cone_legs(b).ok_or("internal: cu_eq, a cone of legs")?;
        if r.len() != legs.len() {
            return Err("internal: cu_eq, one equation for each leg".into());
        }
        let pis: Vec<TmId> = (1..=legs.len()).map(|j| self.cu_pi(b, j)).collect();
        let (mt, u, v) = self.eq_ends(d)?;
        let (_, w, _) = self.arr_parts(mt, "cu_eq")?;
        let mut sg = vec![w];
        for &p in &pis {
            sg.push(self.comp(v, p)?);
        }
        let dd = |ck: &mut Checker, y: TmId, c: TmId| -> R<TmId> {
            let e = pis.iter().map(|&p| ck.cone_apl_pub(c, p)).collect::<R<Vec<_>>>()?;
            ck.cone_uniq(b, &sg, y, &e)
        };
        let rf = self.refl_any(v)?;
        let d0 = dd(self, v, rf)?;
        let fam = self.over_pt(true, v, &mut |ck, y, c| {
            let x = dd(ck, y, c)?;
            let l = ck.etr_any(x, c)?;
            ck.eqv_of(l, d0)
        })?;
        // D(v, refl) ; refl ≡ D(v, refl)
        let base = self.cone_c11(d0)?;
        let mut sol = vec![];
        for c in [d, d2] {
            let m = self.con_pt(true, v, fam, base, u, c)?;
            sol.push(self.cu_solve(m)?);
        }
        // D(d)⁻¹ ; D₀ ≡ D(d′)⁻¹ ; D₀, one leg at a time
        let mut e = pis.iter().map(|&p| self.cone_apl_pub(d, p)).collect::<R<Vec<_>>>()?;
        let mut pf = sol[0];
        for j in 0..r.len() {
            let (_, a, a2) = self.eq_ends(r[j])?;
            if a != e[j] {
                return Err(format!("internal: cu_eq, the equation at leg {} starts at another ≡", j + 1));
            }
            let e0 = e.clone();
            let st = self.cong1(false, a, a2, r[j], &mut |ck, y| {
                let mut e1 = e0.clone();
                e1[j] = y;
                let x = ck.cone_uniq(b, &sg, u, &e1)?;
                let xs = ck.esym1(x)?;
                ck.etr_any(xs, d0)
            })?;
            pf = self.mf_etr(pf, st)?;
            e[j] = a2;
        }
        let s2 = self.mf_esym(sol[1])?;
        self.mf_etr(pf, s2)
    }

    /// (α̂ ; π) ∘ υ ≡ p_j from β̂ : α̂ ∘ υ ≡ p and U : p_j ≡ π ∘ p
    pub(crate) fn cu_h(&mut self, um: TmId, ah: TmId, pi: TmId, be: TmId, u: TmId) -> R<TmId> {
        let t = self.acs_tas(um, ah, pi, be)?;
        let us = self.mf_esym(u)?;
        self.mf_etr(t, us)
    }

    /// one end of Λ on cells, at a leg: (K[z] ; (β̂[z] ; κ)) ▹ π ≡ s₁ ; … ; s₅
    /// from the laws of K, of T's uniqueness and of (arrow)'s
    #[allow(clippy::too_many_arguments)]
    fn cu_leg(&mut self, n: usize, args: Vec<TmId>) -> R<TmId> {
        let h = self.mf_head(&format!("cu_leg{}", n), &mut |ck, g| {
            let s = ck.st.star;
            let ws = ck.objs_n(g, n, "W");
            let ii = g.v(ck, "I", s);
            let pt = ck.st.multi(vec![], ii);
            let z = g.v(ck, "z", pt);
            let wi = [ws.clone(), vec![ii]].concat();
            let tt = g.v(ck, "T", s);
            let ut = ck.st.multi(wi.clone(), tt);
            let um = g.v(ck, "um", ut);
            let ll = g.v(ck, "L", s);
            let at = ck.st.arr(s, tt, ll);
            let ah = g.v(ck, "ah", at);
            let pt = ck.st.multi(wi.clone(), ll);
            let p = g.v(ck, "p", pt);
            let au = ck.mcomp_canon(vec![ah, um])?;
            let t = ck.st.ty(Ty::Eqv(pt, au, p));
            let be = g.v(ck, "be", t);
            let lt = ck.st.multi(ws.clone(), ll);
            let u = g.v(ck, "u", lt);
            let pz = ck.plug(p, &ws, &[z])?;
            let t = ck.st.ty(Ty::Eqv(lt, pz, u));
            let ka = g.v(ck, "ka", t);
            let l2 = g.v(ck, "L2", at);
            let t = ck.st.ty(Ty::Eqv(at, l2, ah));
            let kk = g.v(ck, "K", t);
            let a = g.v(ck, "A", s);
            let pit = ck.st.arr(s, ll, a);
            let pi = g.v(ck, "pi", pit);
            let pjt = ck.st.multi(wi.clone(), a);
            let pj = g.v(ck, "pj", pjt);
            let ppi = ck.mcomp_canon(vec![pi, p])?;
            let t = ck.st.ty(Ty::Eqv(pjt, pj, ppi));
            let uu = g.v(ck, "U", t);
            // κ_j ≡ U[z] ; thz(κ)
            let pjz = ck.plug(pj, &ws, &[z])?;
            let upi = ck.comp(u, pi)?;
            let t = ck.eqv_of(pjz, upi)?;
            let kj = g.v(ck, "kj", t);
            let uz = ck.acs_wz_pub(uu, &ws, z)?;
            let th = ck.acs_thz(pi, p, z, ka)?;
            let r = ck.etr_any(uz, th)?;
            let t = ck.eqv_of(kj, r)?;
            g.v(ck, "l3", t);
            // β_τ ≡ (tu ▹ υ) ; H
            let ajt = ck.st.arr(s, tt, a);
            let aj = g.v(ck, "aj", ajt);
            let ahp = ck.comp(ah, pi)?;
            let t = ck.st.ty(Ty::Eqv(ajt, aj, ahp));
            let tu = g.v(ck, "tu", t);
            let aju = ck.mcomp_canon(vec![aj, um])?;
            let t = ck.eqv_of(aju, pj)?;
            let bt = g.v(ck, "bt", t);
            let tuu = ck.eqv_whisk_pub(tu, &[um])?;
            let hh = ck.cu_h(um, ah, pi, be, uu)?;
            let r = ck.mf_etr(tuu, hh)?;
            let t = ck.eqv_of(bt, r)?;
            g.v(ck, "l2", t);
            // β_j ≡ (K ▹ π) ; tu⁻¹
            let lp = ck.comp(l2, pi)?;
            let t = ck.eqv_of(lp, aj)?;
            let bj = g.v(ck, "bj", t);
            let kp = ck.cone_apl_pub(kk, pi)?;
            let tus = ck.esym1(tu)?;
            let r = ck.etr_any(kp, tus)?;
            let t = ck.eqv_of(bj, r)?;
            g.v(ck, "l1", t);
            // the two sides
            let k2 = ck.cu_end(&ws, um, z, kk, be, ka)?;
            let lhs = ck.cone_apl_pub(k2, pi)?;
            let s1 = ck.cone_a1(&ws, ii, tt, um, z, l2, pi)?;
            let umz = ck.plug(um, &ws, &[z])?;
            let s2 = ck.eqv_whisk_pub(bj, &[umz])?;
            let s3 = ck.cone_a2(&ws, ii, tt, um, z, aj)?;
            let s4 = ck.cone_apm(&ws, ii, z, bt)?;
            let mut r = kj;
            for x in [s4, s3, s2, s1] {
                r = ck.etr_any(x, r)?;
            }
            ck.eqv_of(lhs, r)
        })?;
        self.coh_at(h, args)
    }

    /// k′_z := K[υ[z]] ; (β̂[z] ; κ) : (L₂ ∘ υ)[z] ≡ u
    fn cu_end(&mut self, ws: &[TmId], um: TmId, z: TmId, kk: TmId, be: TmId, ka: TmId) -> R<TmId> {
        let ku = self.eqv_whisk_pub(kk, &[um])?;
        let kz = self.acs_wz_pub(ku, ws, z)?;
        let bz = self.acs_wz_pub(be, ws, z)?;
        let r = self.etr_any(bz, ka)?;
        self.etr_any(kz, r)
    }

    /// mv((L₂ ∘ υ)[i], k′₀, k′₁) ≡ α from K, β̂ and the κ's of [u, v, α]
    fn cu_move(&mut self, n: usize, args: Vec<TmId>) -> R<TmId> {
        let h = self.mf_head(&format!("cu_move{}", n), &mut |ck, g| {
            let s = ck.st.star;
            let ws = ck.objs_n(g, n, "W");
            let ii = g.v(ck, "I", s);
            let (z0, z1, zi) = ck.points(g, ii, "z");
            let wi = [ws.clone(), vec![ii]].concat();
            let tt = g.v(ck, "T", s);
            let ut = ck.st.multi(wi.clone(), tt);
            let um = g.v(ck, "um", ut);
            let ll = g.v(ck, "L", s);
            let at = ck.st.arr(s, tt, ll);
            let ah = g.v(ck, "ah", at);
            let pt = ck.st.multi(wi, ll);
            let p = g.v(ck, "p", pt);
            let au = ck.mcomp_canon(vec![ah, um])?;
            let t = ck.st.ty(Ty::Eqv(pt, au, p));
            let be = g.v(ck, "be", t);
            let lt = ck.st.multi(ws.clone(), ll);
            let mut ka = vec![];
            for (e, z) in [z0, z1].into_iter().enumerate() {
                let u = g.v(ck, &format!("u{}", e), lt);
                let pz = ck.plug(p, &ws, &[z])?;
                let t = ck.st.ty(Ty::Eqv(lt, pz, u));
                ka.push((u, g.v(ck, &format!("k{}", e), t)));
            }
            let t = ck.st.arr(lt, ka[0].0, ka[1].0);
            let al = g.v(ck, "al", t);
            let pi = ck.plug(p, &ws, &[zi])?;
            let m = ck.mv(pi, ka[0].1, ka[1].1)?;
            let t = ck.eqv_of(m, al)?;
            g.v(ck, "ki", t);
            let l2 = g.v(ck, "L2", at);
            let t = ck.st.ty(Ty::Eqv(at, l2, ah));
            let kk = g.v(ck, "K", t);
            let e0 = ck.cu_end(&ws, um, z0, kk, be, ka[0].1)?;
            let e1 = ck.cu_end(&ws, um, z1, kk, be, ka[1].1)?;
            let lu = ck.mcomp_canon(vec![l2, um])?;
            let y = ck.plug(lu, &ws, &[zi])?;
            let l = ck.mv(y, e0, e1)?;
            ck.eqv_of(l, al)
        })?;
        self.coh_at(h, args)
    }

    /// Λ(α ▹ π⃗) ≡ α for α : u → v into the cone b
    pub(crate) fn cu_eta(&mut self, b: StructureId, al: TmId) -> R<TmId> {
        let legs = self.cone_legs(b).ok_or("internal: cu_eta, a cone of legs")?;
        let nl = legs.len();
        let ta = self.infer(al)?;
        let (_, u, v) = self.cell_parts(ta, "a cell into a cone")?;
        let pis: Vec<TmId> = (1..=nl).map(|j| self.cu_pi(b, j)).collect();
        let mut m = vec![];
        for &p in &pis {
            m.push(self.whisk_r(al, p)?);
        }
        let (_, lp, k0, k1) = self.cone_lamcu_parts(b, u, v, &m)?;
        let bi = lp.bi;
        let xs: Vec<TmId> = (1..=3).map(|x| self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]))).collect();
        let f = vec![u, v, al];
        let p = self.acs_sg_pub(SgK::ArrL, f.clone())?;
        let kp = [
            self.acs_sg_pub(SgK::ArrK0, f.clone())?,
            self.acs_sg_pub(SgK::ArrK1, f.clone())?,
            self.acs_sg_pub(SgK::ArrKi, f)?,
        ];
        let wsi = [lp.ws.clone(), vec![lp.icar]].concat();
        let (tb, tcar, um) = self.ac_tsig(&wsi)?;
        if um != lp.um {
            return Err("internal: cu_eta, T".into());
        }
        let (ah, be) = self.acs_tlift(tb, p)?;
        let mut es = vec![];
        let mut leg = vec![];
        for (j, &pi) in pis.iter().enumerate() {
            let t0 = self.acs_thz(pi, p, xs[0], kp[0])?;
            let t1 = self.acs_thz(pi, p, xs[1], kp[1])?;
            let ti = self.acs_thi_pub(pi, p, xs[2], kp[0], kp[1], kp[2])?;
            let pp = self.mcomp_canon(vec![pi, p])?;
            let (c, c2) = (lp.c[j], lp.c2[j]);
            let uu = self.arr_uniq0(c, c2, m[j], pp, t0, t1, ti)?;
            let mut l3 = vec![];
            for e in 0..2 {
                let a = self.arr_ak_at(c, c2, m[j], pp, t0, t1, ti, e)?;
                l3.push(self.cu_bare(a)?);
            }
            let hh = self.cu_h(um, ah, pi, be, uu)?;
            let h0 = self.comp(ah, pi)?;
            let tu = self.ac_tuniq(tb, &[legs[j], lp.p[j]], h0, hh)?;
            let tl = self.ac_tlk(tb, tu)?;
            let l2 = self.cu_bare(tl)?;
            es.push(self.esym1(tu)?);
            leg.push((uu, l3, tu, l2));
        }
        let mut sgt = vec![tcar];
        sgt.extend(lp.lt.iter().copied());
        let kk = self.cone_uniq(b, &sgt, ah, &es)?;
        let ll = self.st.tm(Tm::Sg(SgK::Car(0), b, vec![]));
        // the ends
        let mut ends = vec![];
        let mut eqs = vec![];
        for (e, (kz, x)) in [(k0, u), (k1, v)].into_iter().enumerate() {
            let k2 = self.cu_end(&lp.ws, um, xs[e], kk, be, kp[e])?;
            let mut r = vec![];
            for (j, &pi) in pis.iter().enumerate() {
                let (uu, l3, tu, l2) = leg[j].clone();
                let lk = self.cone_lk(b, &sgt, ah, &es, j + 1)?;
                let l1 = self.cu_bare(lk)?;
                let (_, bj, _) = self.eq_ends(l1)?;
                let (_, bt, _) = self.eq_ends(l2)?;
                let (_, kj, _) = self.eq_ends(l3[e])?;
                let args = [lp.ws.clone(), vec![
                    lp.icar, xs[e], tcar, um, ll, ah, p, be, x, kp[e], lp.l2, kk, legs[j], pi, lp.p[j], uu,
                    kj, l3[e], lp.lt[j], tu, bt, l2, bj, l1,
                ]].concat();
                let r1 = self.cu_leg(lp.ws.len(), args)?;
                let r2 = self.cu_lamleg(b, &lp, e, x, kz, j)?;
                let r1 = self.mf_esym(r1)?;
                r.push(self.mf_etr(r2, r1).map_err(|e| format!("[cu_eta, leg {}] {}", j + 1, e))?);
            }
            eqs.push(self.cu_eq(b, kz, k2, &r)?);
            ends.push(k2);
        }
        let c6 = self.cone_c6(lp.ci, eqs[0], eqs[1])?;
        let args = [lp.ws.clone(), vec![
            lp.icar, xs[0], xs[1], xs[2], tcar, um, ll, ah, p, be, u, kp[0], v, kp[1], al, kp[2], lp.l2, kk,
        ]].concat();
        let mo = self.cu_move(lp.ws.len(), args)?;
        self.mf_etr(c6, mo)
    }

    /// k_z ▹ π_j ≡ s₁ ; … ; s₅ for an end k_z of Λ on cells between any maps
    fn cu_lamleg(&mut self, b: StructureId, lp: &crate::cone::LamcParts, z: usize, end: TmId, kz: TmId, jj: usize) -> R<TmId> {
        let pij = self.cu_pi(b, jj + 1);
        let s = lp.steps[z][jj];
        let mut tz = s[4];
        for k in (0..4).rev() {
            tz = self.etr_any(s[k], tz)?;
        }
        let (uz, cz) = lp.us[z];
        let (w, _) = self.ends3(end)?;
        let mut sg = vec![w];
        for i in 1..=lp.c.len() {
            let up = self.cu_pi(b, i);
            sg.push(self.comp(end, up)?);
        }
        let ez = self.cone_beta_eq(b, &sg, jj + 1)?;
        let lk = self.cone_lk(b, &sg, cz, &lp.es[z], jj + 1)?;
        let c8 = self.cone_c8(uz, pij)?;
        let au = self.cone_apl_pub(uz, pij)?;
        let c9 = self.cone_c9(au, ez, tz, lk)?;
        let pz = self.cone_etr(c8, c9)?;
        let (eta, rz) = self.cone_eta_leg(b, end, jj + 1)?;
        let _ = kz;
        let c17 = self.cone_c17(lp.kap[z], eta, pij)?;
        let c19 = self.cone_c19(pz, rz)?;
        self.cone_etr(c17, c19)
    }

    /// α ≡ β for α, β : u → v into the cone b, from r_j : α ▹ π_j ≡ β ▹ π_j
    pub(crate) fn cu_cell(&mut self, b: StructureId, al: TmId, be: TmId, r: &[TmId]) -> R<TmId> {
        let ta = self.infer(al)?;
        let (_, u, v) = self.cell_parts(ta, "a cell into a cone")?;
        let n = r.len();
        let mut m = vec![];
        for j in 1..=n {
            let p = self.cu_pi(b, j);
            m.push(self.whisk_r(al, p)?);
        }
        let e = self.cu_eta(b, al)?;
        let mut pf = self.mf_esym(e)?;
        for j in 0..n {
            let (_, a, a2) = self.eq_ends(r[j])?;
            if a != m[j] {
                return Err(format!("internal: cu_cell, the equation at leg {} starts at another cell", j + 1));
            }
            let m0 = m.clone();
            let st = self.cong1(false, a, a2, r[j], &mut |ck, y| {
                let mut m1 = m0.clone();
                m1[j] = y;
                ck.cone_lamcu(b, u, v, &m1)
            })?;
            pf = self.mf_etr(pf, st)?;
            m[j] = a2;
        }
        let e2 = self.cu_eta(b, be)?;
        self.mf_etr(pf, e2)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn setup(k: usize) -> R<(Checker, StructureId, Vec<TmId>, TyId)> {
        let mut ck = Checker::new();
        let star = ck.st.star;
        let mut legs = vec![];
        for i in 0..k {
            let a = ck.st.fresh_var(&format!("A{}", i), star);
            legs.push(ck.st.var(a));
        }
        let names: Vec<String> = (0..k).map(|i| format!("a{}", i)).collect();
        let b = ck.cone_structure(&legs, &names)?;
        let l = ck.st.tm(Tm::Sg(SgK::Car(0), b, vec![]));
        let w = ck.st.fresh_var("W", star);
        let w = ck.st.var(w);
        let mt = ck.st.arr(star, w, l);
        let pis = (1..=k).map(|j| ck.cu_pi(b, j)).collect();
        Ok((ck, b, pis, mt))
    }

    fn var(ck: &mut Checker, n: &str, t: TyId) -> TmId {
        let v = ck.st.fresh_var(n, t);
        ck.st.var(v)
    }

    fn eqs(k: usize) -> R<()> {
        let (mut ck, b, pis, mt) = setup(k)?;
        let u = var(&mut ck, "u", mt);
        let v = var(&mut ck, "v", mt);
        let t = ck.st.ty(Ty::Eqv(mt, u, v));
        let (d, d2) = (var(&mut ck, "d", t), var(&mut ck, "d2", t));
        let mut r = vec![];
        for &p in &pis {
            let (a, a2) = (ck.cone_apl_pub(d, p)?, ck.cone_apl_pub(d2, p)?);
            let t = ck.eqv_of(a, a2)?;
            r.push(var(&mut ck, "r", t));
        }
        let e = ck.cu_eq(b, d, d2, &r)?;
        let want = ck.eqv_of(d, d2)?;
        assert_eq!(ck.infer(e)?, want);
        Ok(())
    }

    fn cells(k: usize) -> R<()> {
        let (mut ck, b, pis, mt) = setup(k)?;
        let u = var(&mut ck, "u", mt);
        let v = var(&mut ck, "v", mt);
        let t = ck.st.arr(mt, u, v);
        let (d, d2) = (var(&mut ck, "al", t), var(&mut ck, "be", t));
        let mut r = vec![];
        for &p in &pis {
            let (a, a2) = (ck.whisk_r(d, p)?, ck.whisk_r(d2, p)?);
            let t = ck.eqv_of(a, a2)?;
            r.push(var(&mut ck, "r", t));
        }
        let e = ck.cu_cell(b, d, d2, &r)?;
        let want = ck.eqv_of(d, d2)?;
        assert_eq!(ck.infer(e)?, want);
        Ok(())
    }

    #[test]
    fn equalities() {
        for k in 0..4 {
            eqs(k).unwrap_or_else(|e| panic!("{} legs: {}", k, e));
        }
    }

    #[test]
    fn arrows() {
        for k in 0..4 {
            cells(k).unwrap_or_else(|e| panic!("{} legs: {}", k, e));
        }
    }
}
