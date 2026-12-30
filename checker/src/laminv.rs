//! (LAM-inv) at a cone, derived: Inv(Λ(m⃗)) from Inv(m_j) = (e_j : c_j ≡ c′_j,
//! d_j : |e_j| ≡ m_j) at every leg. Λ(m⃗) is mv(σ[i], κ₀, κ₁) with
//! σ = L₂ ∘ υ_m : (W⃗, I ▸ L) (`cone_lamc`). Let l := [c⃗] and
//!
//! ```text
//! P := [l, l, |refl_l|] : (W⃗, I ▸ L)        (arrow): the constant arrow at l
//! g_j : P ; π_j ≡ [c_j, c′_j, m_j]           (unit) of (arrow), from β_j, e_j and d_j
//! K   : σ ≡ P                                (unit) of T at the legs, then of the cone
//! a_ε := κ_ε^P⁻¹ ; K[x_ε]⁻¹ ; κ_ε : l ≡ [c⃗], l ≡ [c⃗′]
//! Z   : mv(|refl_l|, a₀, a₁) ≡ mv(σ[i], κ₀, κ₁)          one coherence
//! ```
//!
//! The left side of Z is a move of |refl_l|, so (coh) builds its Inv, and Z
//! carries it to Λ(m⃗). Every term is checked by the kernel's rules.

use crate::check::Checker;
use crate::syntax::*;

type R<T> = Result<T, String>;

impl Checker {
    /// H2 : mv(|refl_l| ▹ π, β, β ; e) ≡ m from β : l ; π ≡ c, e : c ≡ c′ and
    /// d : |e| ≡ m
    pub(crate) fn li_leg(&mut self, l: TmId, pi: TmId, be: TmId, e: TmId, d: TmId) -> R<TmId> {
        let (mt, c, c2) = self.eq_ends(e)?;
        let (ws, a) = self.io(mt)?;
        let (_, _, m) = self.eq_ends(d)?;
        let n = ws.len();
        let h = self.mf_head(&format!("li_leg{}", n), &mut |ck, g| {
            let s = ck.st.star;
            let ws = ck.objs_n(g, n, "W");
            let ll = g.v(ck, "L", s);
            let lt = ck.st.multi(ws.clone(), ll);
            let l = g.v(ck, "l", lt);
            let a = g.v(ck, "A", s);
            let pt = ck.st.arr(s, ll, a);
            let pi = g.v(ck, "p", pt);
            let mt = ck.st.multi(ws.clone(), a);
            let c = g.v(ck, "c", mt);
            let lp = ck.mcomp_canon(vec![pi, l])?;
            let t = ck.eqv_of(lp, c)?;
            let be = g.v(ck, "b", t);
            let c2 = g.v(ck, "c2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, c, c2));
            let e = g.v(ck, "e", t);
            let ct = ck.st.arr(mt, c, c2);
            let m = g.v(ck, "m", ct);
            let ae = ck.coh_abs(e)?;
            let t = ck.st.ty(Ty::Eqv(ct, ae, m));
            g.v(ck, "d", t);
            let rl = ck.refl_any(l)?;
            let q = ck.coh_abs(rl)?;
            let qp = ck.whisk_r(q, pi)?;
            let b2 = ck.etr_any(be, e)?;
            let lhs = ck.mv(qp, be, b2)?;
            ck.eqv_of(lhs, m)
        })?;
        let tl = self.infer(l)?;
        let (_, ll) = self.io(tl)?;
        let mut args = ws;
        args.extend([ll, l, a, pi, c, be, c2, e, m, d]);
        self.coh_at(h, args)
    }

    /// Z : mv(q, a₀, a₁) ≡ mv(X[i], κ₀, κ₁) for κ^P_ε : P[x_ε] ≡ q_ε,
    /// κ^P_i : mv(P[i], κ^P₀, κ^P₁) ≡ q, K : X ≡ P and κ_ε : X[x_ε] ≡ y_ε, with
    /// a_ε := κ^P_ε⁻¹ ; (K[x_ε]⁻¹ ; κ_ε). Returns the left side and Z.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn li_z(&mut self, ws: &[TmId], xs: [TmId; 3], kp: [TmId; 3], k: TmId, kap: [TmId; 2]) -> R<(TmId, TmId)> {
        let n = ws.len();
        let h = self.mf_head(&format!("li_z{}", n), &mut |ck, g| {
            let s = ck.st.star;
            let ws = ck.objs_n(g, n, "W");
            let j = g.v(ck, "J", s);
            let ll = g.v(ck, "L", s);
            let (x0, x1, xi) = ck.points(g, j, "z");
            let mk = ck.st.multi([ws.clone(), vec![j]].concat(), ll);
            let mt = ck.st.multi(ws.clone(), ll);
            let p = g.v(ck, "P", mk);
            let mut kp = vec![];
            for (e, z) in [x0, x1].into_iter().enumerate() {
                let q = g.v(ck, &format!("q{}", e), mt);
                let pz = ck.plug(p, &ws, &[z])?;
                let t = ck.st.ty(Ty::Eqv(mt, pz, q));
                kp.push((q, g.v(ck, &format!("k{}", e), t)));
            }
            let qt = ck.st.arr(mt, kp[0].0, kp[1].0);
            let q = g.v(ck, "q", qt);
            let pi = ck.plug(p, &ws, &[xi])?;
            let mpi = ck.mv(pi, kp[0].1, kp[1].1)?;
            let t = ck.eqv_of(mpi, q)?;
            g.v(ck, "ki", t);
            let x = g.v(ck, "X", mk);
            let t = ck.st.ty(Ty::Eqv(mk, x, p));
            let k = g.v(ck, "K", t);
            let mut ka = vec![];
            for (e, z) in [x0, x1].into_iter().enumerate() {
                let y = g.v(ck, &format!("y{}", e), mt);
                let xz = ck.plug(x, &ws, &[z])?;
                let t = ck.st.ty(Ty::Eqv(mt, xz, y));
                ka.push(g.v(ck, &format!("c{}", e), t));
            }
            let lhs = ck.li_lhs(&ws, [x0, x1], [kp[0].1, kp[1].1], q, k, [ka[0], ka[1]])?;
            let xx = ck.plug(x, &ws, &[xi])?;
            let rhs = ck.mv(xx, ka[0], ka[1])?;
            ck.eqv_of(lhs, rhs)
        })?;
        let (mk, x, p) = self.eq_ends(k)?;
        let (ins, ll) = self.io(mk)?;
        let (_, _, q0) = self.eq_ends(kp[0])?;
        let (_, _, q1) = self.eq_ends(kp[1])?;
        let (_, _, q) = self.eq_ends(kp[2])?;
        let (_, _, y0) = self.eq_ends(kap[0])?;
        let (_, _, y1) = self.eq_ends(kap[1])?;
        let lhs = self.li_lhs(ws, [xs[0], xs[1]], [kp[0], kp[1]], q, k, kap)?;
        let mut args = ws.to_vec();
        args.extend([ins[n], ll, xs[0], xs[1], xs[2], p, q0, kp[0], q1, kp[1], q, kp[2], x, k, y0, kap[0], y1, kap[1]]);
        let z = self.coh_at(h, args)?;
        Ok((lhs, z))
    }

    fn li_lhs(&mut self, ws: &[TmId], xs: [TmId; 2], kp: [TmId; 2], q: TmId, k: TmId, kap: [TmId; 2]) -> R<TmId> {
        let mut a = vec![];
        for e in 0..2 {
            let kz = self.acs_wz_pub(k, ws, xs[e])?;
            let kzs = self.esym1(kz)?;
            let r = self.etr_any(kzs, kap[e])?;
            let s = self.esym1(kp[e])?;
            a.push(self.etr_any(s, r)?);
        }
        self.mv(q, a[0], a[1])
    }

    /// g_j : P ; π_j ≡ [c_j, c′_j, m_j], for P := [l, l, |refl_l|] with its cells
    pub(crate) fn li_g(&mut self, xs: [TmId; 3], p: TmId, kp: [TmId; 3], l: TmId, pi: TmId, be: TmId, inv: (TmId, TmId)) -> R<TmId> {
        let (e, d) = inv;
        let (_, c, c2) = self.eq_ends(e)?;
        let (_, _, m) = self.eq_ends(d)?;
        let b2 = self.etr_any(be, e)?;
        let t0 = self.acs_thz(pi, p, xs[0], kp[0])?;
        let t1 = self.acs_thz(pi, p, xs[1], kp[1])?;
        let ti = self.acs_thi_pub(pi, p, xs[2], kp[0], kp[1], kp[2])?;
        // mv(x; t₀ ; β, t₁ ; (β ; e)) ≡ mv(mv(x; t₀, t₁); β, β ; e) ≡ mv(|refl| ▹ π; …) ≡ m
        let k0 = self.etr_any(t0, be)?;
        let k1 = self.etr_any(t1, b2)?;
        let pp = self.mcomp_canon(vec![pi, p])?;
        let tp = self.infer(p)?;
        let (ins, _) = self.io(tp)?;
        let ws = ins[..ins.len() - 1].to_vec();
        let x = self.plug(pp, &ws, &[xs[2]])?;
        let s1 = self.acc_mvmv(x, t0, t1, be, b2)?;
        let ki1 = self.acs_mvcong_pub(ti, be, b2)?;
        let ki2 = self.li_leg(l, pi, be, e, d)?;
        let (_, a1, b1) = self.eq_ends(s1)?;
        let want = self.mv(x, k0, k1)?;
        let s1 = if a1 == want {
            s1
        } else if b1 == want {
            self.mf_esym(s1)?
        } else {
            return Err("internal: (LAM-inv), the two moves".into());
        };
        let r = self.etr_any(s1, ki1)?;
        let ki = self.etr_any(r, ki2)?;
        let u = self.arr_uniq0(c, c2, m, pp, k0, k1, ki)?;
        self.mf_esym(u)
    }

    /// (L, W, c⃗, c⃗′, m⃗) of a term Λ(m⃗) into a cone, read off the term, so
    /// that an instance of a definition is recognised too. Λ(m⃗) is built
    /// again from what was read and compared with t
    pub(crate) fn lamc_read(&mut self, t: TmId) -> Option<(StructureId, TmId, Vec<TmId>, Vec<TmId>, Vec<TmId>)> {
        if let Some(r) = self.cone_lamc_of.get(&t) {
            return Some(r.clone());
        }
        let Tm::Coh(h, a) = self.st.tmd(t).clone() else { return None };
        if !self.st.head_named(h, &|n| n == "mv") || a.len() < 7 {
            return None;
        }
        // mv's last arguments are a, a′, k_a, b, b′, k_b, m
        let k = a.len();
        let lift = |ck: &Checker, x: TmId| match ck.st.tmd(x) {
            Tm::Sg(SgK::Lift(0), b, s) if !s.is_empty() => Some((*b, s.clone())),
            _ => None,
        };
        let (b, s0) = lift(self, a[k - 6])?;
        let (b1, s1) = lift(self, a[k - 3])?;
        if b != b1 || s0.len() != s1.len() || s0[0] != s1[0] {
            return None;
        }
        let arrows = self.is_arrow_cone(b);
        if !arrows && self.cone_legs(b)?.len() + 1 != s0.len() {
            return None;
        }
        // the first lift into the cone below m = (L₂ ∘ υ_m)[i], whose legs
        // are lifts out of T of the arrows [c_j, c′_j, m_j]
        let mut todo = vec![a[k - 1]];
        while let Some(x) = todo.pop() {
            if let Some((b2, l2)) = lift(self, x) {
                if b2 != b || l2.len() != s0.len() {
                    return None;
                }
                let mut m = vec![];
                for (j, &lj) in l2[1..].iter().enumerate() {
                    if arrows && self.cone_legs_at(b, j + 1).is_none() {
                        m.push(self.lamc_read_arrow(lj, s0[j + 1])?);
                        continue;
                    }
                    let (_, sj) = lift(self, lj)?;
                    let Tm::Sg(SgK::ArrL, _, f) = self.st.tmd(*sj.get(1)?).clone() else { return None };
                    if f.len() != 3 || f[0] != s0[j + 1] || f[1] != s1[j + 1] {
                        return None;
                    }
                    m.push(f[2]);
                }
                let (w, c, c2) = (s0[0], s0[1..].to_vec(), s1[1..].to_vec());
                // the reading is right if Λ on cells of it is t
                let phi = if arrows {
                    self.ac_lamc_parts(b, w, &c, &c2, &m).map(|p| p.phi)
                } else {
                    self.cone_lamc_view(b, w, &c, &c2, &m).map(|p| p.phi)
                };
                return if phi == Ok(t) { Some((b, w, c, c2, m)) } else { None };
            }
            match self.st.tmd(x) {
                Tm::Coh(_, xs) | Tm::MM(_, xs) => todo.extend(xs.iter().copied()),
                _ => {}
            }
        }
        None
    }

    /// m_f, read off â_f: the last argument of r′ in R = [P, Q; p′, q′, r′], for
    /// P = [c_y, θ c_x, c_f]
    fn lamc_read_arrow(&self, af: TmId, cf: TmId) -> Option<TmId> {
        let mut seen = crate::fxmap::HashSet::default();
        let mut todo = vec![af];
        while let Some(x) = todo.pop() {
            if !seen.insert(x) {
                continue;
            }
            if let Tm::Sg(SgK::ArrL, _, f) = self.st.tmd(x) {
                if f.len() == 5 && matches!(self.st.tmd(f[0]), Tm::Sg(SgK::ArrL, _, p) if p.len() == 3 && p[2] == cf) {
                    let Tm::Coh(_, r) = self.st.tmd(f[4]) else { return None };
                    return r.last().copied();
                }
            }
            match self.st.tmd(x) {
                Tm::Coh(_, xs) | Tm::MM(_, xs) | Tm::Sg(_, _, xs) => todo.extend(xs.iter().copied()),
                _ => {}
            }
        }
        None
    }

    /// Inv(Λ(m⃗)) at a cone, from Inv(m_j)
    pub(crate) fn lamc_inv(&mut self, phi: TmId) -> R<(TmId, TmId)> {
        let (b, w, c, c2, m) = self.lamc_read(phi).ok_or("not Λ on cells")?;
        if self.is_arrow_cone(b) {
            let r = self.lamc_inv_arrows(phi, b, w, &c, &c2, &m);
            if let (Err(e), true) = (&r, std::env::var("KDEBUG_HEAD").is_ok()) {
                eprintln!("(LAM-inv) at arrows: {}", e);
            }
            return r;
        }
        let legs = self.cone_legs(b).ok_or("Inv of Λ on cells: not a cone")?;
        let mut inv = vec![];
        for (j, &mj) in m.iter().enumerate() {
            inv.push(self.inv_coh(mj).map_err(|e| format!("Λ on cells: its component {} is not invertible: {}", j + 1, e))?);
        }
        let lp = self.cone_lamc_view(b, w, &c, &c2, &m)?;
        if lp.phi != phi {
            return Err("internal: Λ on cells is rebuilt as another term".into());
        }
        let bi = self.interval()?;
        let xs: Vec<TmId> = (1..=3).map(|x| self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]))).collect();
        let xs = [xs[0], xs[1], xs[2]];
        let mut sg = vec![w];
        sg.extend_from_slice(&c);
        let l = self.st.tm(Tm::Sg(SgK::Lift(0), b, sg.clone()));
        let rl = self.refl_any(l)?;
        let q = self.coh_abs(rl)?;
        let f = vec![l, l, q];
        let p = self.acs_sg_pub(SgK::ArrL, f.clone())?;
        let kp = [
            self.acs_sg_pub(SgK::ArrK0, f.clone())?,
            self.acs_sg_pub(SgK::ArrK1, f.clone())?,
            self.acs_sg_pub(SgK::ArrKi, f)?,
        ];
        let mut wsi = lp.ws.clone();
        let icar = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        wsi.push(icar);
        let (tb, tcar, um) = self.ac_tsig(&wsi)?;
        if um != lp.um {
            return Err("internal: (LAM-inv), T".into());
        }
        // P̂ : T → L with P̂ ∘ υ_m ≡ P
        let (ph, bp) = self.acs_tlift(tb, p)?;
        let mut es = vec![];
        for (j, &aj) in legs.iter().enumerate() {
            let pj = self.st.tm(Tm::Sg(SgK::Up(j as u32 + 1), b, vec![]));
            let be = self.cone_beta_eq(b, &sg, j + 1)?;
            let g = self.li_g(xs, p, kp, l, pj, be, inv[j]).map_err(|e| format!("[leg {}] {}", j + 1, e))?;
            // (P̂ ; π_j) ∘ υ_m ≡ π_j ∘ P ≡ [c_j, c′_j, m_j]
            let t = self.acs_tas(um, ph, pj, bp)?;
            let hh = self.mf_etr(t, g)?;
            let h0 = self.comp(ph, pj)?;
            let u = self.ac_tuniq(tb, &[aj, lp.p[j]], h0, hh)?;
            es.push(self.esym1(u)?);
        }
        let mut sgt = vec![tcar];
        sgt.extend(lp.lt.iter().copied());
        // L₂ ≡ P̂, then σ = L₂ ∘ υ_m ≡ P̂ ∘ υ_m ≡ P
        let u = self.cone_uniq(b, &sgt, ph, &es)?;
        let uw = self.eqv_whisk_pub(u, &[um])?;
        let k = self.mf_etr(uw, bp)?;
        let (lhs, z) = self.li_z(&lp.ws, xs, kp, k, [lp.kap[0], lp.kap[1]])?;
        let (_, _, r) = self.eq_ends(z)?;
        if r != phi {
            return Err("internal: (LAM-inv), Z does not end at Λ on cells".into());
        }
        let (cn, dn) = self.inv_coh(lhs)?;
        let d = self.etr_any(dn, z)?;
        Ok((cn, d))
    }
}
