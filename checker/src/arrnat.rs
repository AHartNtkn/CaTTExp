//! The cell σ_f of `ac_sigma` for components that come from one arrow
//! a : l → l′ of maps W → L (or multimaps), as an equation.
//!
//! For P := [l, l′, a] : (W⃗, I ▸ L), an arrow π_f : π_y → π_x ; θ between maps
//! out of L, and components
//!
//! ```text
//! β_v : l ; π_v ≡ c_v,  β′_v : l′ ; π_v ≡ c′_v,  ν_v : a ▹ π_v ≡ m_v   (moved along β_v, β′_v)
//! β_f : l ◃ π_f ≡ c_f,  β′_f : l′ ◃ π_f ≡ c′_f,  ν_f : na_f ≡ m_f
//! ```
//!
//! where na_f : c_f ; (m_x ▹ θ) → m_y ; c′_f is the interchange cell of a and
//! π_f, moved, let p_v := [c_v, c′_v, m_v] and G_v : p_v ≡ P ; π_v by (arrow).
//! `an_sigma` proves
//!
//! ```text
//! σ_f ≡ mv(P ◃ π_f; G_y⁻¹, G_x⁻¹ ▹ θ)
//! ```
//!
//! σ_f is M[–, i] for M := [P_f, Q_f, R], P_f := [c_y, θ c_x, c_f], Q_f the
//! same for ′. With F := [π_y, π_x ; θ, π_f] : (L, I ▸ C) and N := F ∘ (P, 1)
//! there are ρ : P_f ≡ F ∘ (l, 1), ρ′ : Q_f ≡ F ∘ (l′, 1), then
//! ρ_R : R ≡ N[i, –] by (arrow) at j = 1, and X : M ≡ N. The equation is then
//! X at i, once the ≡'s at its two ends agree, and these agree since an ≡ out
//! of [p, q, r] is determined by its values (`arrequal.rs`).

use crate::acsig::AcSigma;
use crate::arrequal::Arr;
use crate::check::Checker;
use crate::fxmap::{HashMap, New};
use crate::grpd::Gen;
use crate::syntax::*;

type R<T> = Result<T, String>;

/// the variables of a head's context, by name
struct Cx {
    n: usize,
    ws: Vec<TmId>,
    v: HashMap<String, TmId>,
}

impl Cx {
    fn t(&self, s: &str) -> TmId {
        *self.v.get(s).unwrap_or_else(|| panic!("internal: arrnat, no entry {}", s))
    }
}

/// π_v with β_v, β′_v and ν_v
#[derive(Clone, Copy)]
pub(crate) struct AnLeg {
    pub pi: TmId,
    pub be: TmId,
    pub be2: TmId,
    pub nu: TmId,
}

pub(crate) struct AnSigma {
    /// the data of G_y and G_x
    pub gy: Arr,
    pub gx: Arr,
    pub eq: TmId,
}

impl Checker {
    fn an_v(&mut self, g: &mut Gen, c: &mut Cx, nm: &str, t: TyId) -> TmId {
        let x = g.v(self, nm, t);
        c.v.insert(nm.to_string(), x);
        x
    }

    /// nm : a ≡ b
    fn an_e(&mut self, g: &mut Gen, c: &mut Cx, nm: &str, a: TmId, b: TmId) -> R<TmId> {
        let t = self.eqv_of(a, b)?;
        Ok(self.an_v(g, c, nm, t))
    }

    fn an_obj(&mut self, g: &mut Gen, c: &mut Cx, nm: &str) -> TmId {
        let s = self.st.star;
        self.an_v(g, c, nm, s)
    }

    /// W⃗ (as `k` inputs more than the caller's n, if it asks), L and l, l′, a
    fn an_c0(&mut self, g: &mut Gen, n: usize) -> Cx {
        let ws = self.objs_n(g, n, "W");
        Cx { n, ws, v: HashMap::new() }
    }

    /// J with j₀, j₁, je, L, P : (W⃗, J ▸ L) and its three cells over l, l′, a
    fn an_cp(&mut self, g: &mut Gen, c: &mut Cx) -> R<()> {
        let jj = self.an_obj(g, c, "J");
        let pt = self.st.multi(vec![], jj);
        let j0 = self.an_v(g, c, "j0", pt);
        let j1 = self.an_v(g, c, "j1", pt);
        let t = self.st.arr(pt, j0, j1);
        let je = self.an_v(g, c, "je", t);
        let l = self.an_obj(g, c, "L");
        let t = self.st.multi([c.ws.clone(), vec![jj]].concat(), l);
        let p = self.an_v(g, c, "P", t);
        let mt = self.st.multi(c.ws.clone(), l);
        for (z, q) in [(j0, ""), (j1, "'")] {
            let pz = self.plug(p, &c.ws.clone(), &[z])?;
            let l = self.an_v(g, c, &format!("l{}", q), mt);
            self.an_e(g, c, &format!("kP{}", q), pz, l)?;
        }
        let t = self.st.arr(mt, c.t("l"), c.t("l'"));
        let a = self.an_v(g, c, "a", t);
        let pe = self.plug(p, &c.ws.clone(), &[je])?;
        let m = self.mv(pe, c.t("kP"), c.t("kP'"))?;
        self.an_e(g, c, "kPi", m, a)?;
        Ok(())
    }

    /// L, l, l′, a alone
    fn an_cl(&mut self, g: &mut Gen, c: &mut Cx) {
        let l = self.an_obj(g, c, "L");
        let mt = self.st.multi(c.ws.clone(), l);
        self.an_v(g, c, "l", mt);
        self.an_v(g, c, "l'", mt);
        let t = self.st.arr(mt, c.t("l"), c.t("l'"));
        self.an_v(g, c, "a", t);
    }

    /// K, C, F : (L, K ▸ C) with F[z_e] ≡ π_e at the ends, and with `arr`
    /// ends y, q and π_f from F at the arrow ke
    fn an_ck(&mut self, g: &mut Gen, c: &mut Cx, arr: bool) -> R<()> {
        let kk = self.an_obj(g, c, "K");
        let pt = self.st.multi(vec![], kk);
        let ends: &[&str] = if arr { &["y", "q"] } else { &["y"] };
        for e in ends {
            self.an_v(g, c, &format!("z_{}", e), pt);
        }
        if arr {
            let t = self.st.arr(pt, c.t("z_y"), c.t("z_q"));
            self.an_v(g, c, "ke", t);
        }
        let l = c.t("L");
        let cc = self.an_obj(g, c, "C");
        let t = self.st.multi(vec![l, kk], cc);
        let f = self.an_v(g, c, "F", t);
        let s = self.st.star;
        let mt = self.st.arr(s, l, cc);
        for e in ends {
            let fz = self.plug(f, &[l], &[c.t(&format!("z_{}", e))])?;
            let pi = self.an_v(g, c, &format!("pi_{}", e), mt);
            self.an_e(g, c, &format!("f_{}", e), fz, pi)?;
        }
        if arr {
            let t = self.st.arr(mt, c.t("pi_y"), c.t("pi_q"));
            let pf = self.an_v(g, c, "pi_f", t);
            let fe = self.plug(f, &[l], &[c.t("ke")])?;
            let m = self.mv(fe, c.t("f_y"), c.t("f_q"))?;
            self.an_e(g, c, "f_i", m, pf)?;
        }
        Ok(())
    }

    /// C and π_e, π_f alone
    fn an_cpi(&mut self, g: &mut Gen, c: &mut Cx, arr: bool) {
        let cc = self.an_obj(g, c, "C");
        let s = self.st.star;
        let mt = self.st.arr(s, c.t("L"), cc);
        self.an_v(g, c, "pi_y", mt);
        if arr {
            self.an_v(g, c, "pi_q", mt);
            let t = self.st.arr(mt, c.t("pi_y"), c.t("pi_q"));
            self.an_v(g, c, "pi_f", t);
        }
    }

    /// c_e, β_e, c′_e, β′_e, m_e, ν_e at the ends
    fn an_cc(&mut self, g: &mut Gen, c: &mut Cx, e: &str) -> R<()> {
        let pi = c.t(&format!("pi_{}", e));
        for q in ["", "'"] {
            let lp = self.mcomp_canon(vec![pi, c.t(&format!("l{}", q))])?;
            let t = self.infer(lp)?;
            let x = self.an_v(g, c, &format!("c{}_{}", q, e), t);
            self.an_e(g, c, &format!("be{}_{}", q, e), lp, x)?;
        }
        let w = self.whisk_r(c.t("a"), pi)?;
        let w = self.mv(w, c.t(&format!("be_{}", e)), c.t(&format!("be'_{}", e)))?;
        let t = self.infer(w)?;
        let m = self.an_v(g, c, &format!("m_{}", e), t);
        self.an_e(g, c, &format!("nu_{}", e), w, m)?;
        Ok(())
    }

    /// c_f, β_f, c′_f, β′_f, and with `m` m_f, ν_f
    fn an_cf(&mut self, g: &mut Gen, c: &mut Cx, m: bool) -> R<()> {
        for q in ["", "'"] {
            let w = self.whisk_l(c.t(&format!("l{}", q)), c.t("pi_f"))?;
            let w = self.mv(w, c.t(&format!("be{}_y", q)), c.t(&format!("be{}_q", q)))?;
            let t = self.infer(w)?;
            let x = self.an_v(g, c, &format!("c{}_f", q), t);
            self.an_e(g, c, &format!("be{}_f", q), w, x)?;
        }
        if m {
            let na = self.an_na(c.n, &[
                ("a", c.t("a")), ("pi_f", c.t("pi_f")), ("nu_y", c.t("nu_y")), ("nu_q", c.t("nu_q")), ("be_f", c.t("be_f")), ("be'_f", c.t("be'_f")),
            ])?;
            let t = self.infer(na)?;
            let x = self.an_v(g, c, "m_f", t);
            self.an_e(g, c, "nu_f", na, x)?;
        }
        Ok(())
    }

    /// na_f : c_f ; m_q → m_y ; c′_f, the interchange of a and π_f moved
    pub(crate) fn an_na(&mut self, n: usize, known: &[(&str, TmId)]) -> R<TmId> {
        let h = self.rt_head(&format!("an_na{}", n), &mut |ck, g| {
            let mut c = ck.an_c0(g, n);
            ck.an_cl(g, &mut c);
            ck.an_cpi(g, &mut c, true);
            ck.an_cc(g, &mut c, "y")?;
            ck.an_cc(g, &mut c, "q")?;
            ck.an_cf(g, &mut c, false)?;
            let s = ck.comp(c.t("c_f"), c.t("m_q"))?;
            let t = ck.comp(c.t("m_y"), c.t("c'_f"))?;
            let ty = ck.infer(s)?;
            Ok(ck.st.arr(ty, s, t))
        })?;
        self.rt_inst(h, known)
    }

    /// F ∘ (x, 1_K)
    fn an_fl(&mut self, f: TmId, x: TmId) -> R<TmId> {
        let t = self.infer(f)?;
        let kk = self.io(t)?.0[1];
        let i = self.slot(kk)?;
        self.mcomp_canon(vec![f, x, i])
    }

    /// (F ∘ (l, 1))[z] ≡ c from φ : F[z] ≡ π and β : l ; π ≡ c
    fn an_qk(&mut self, n: usize, f: TmId, z: TmId, phi: TmId, be: TmId, l: TmId) -> R<TmId> {
        let h = self.rt_head(&format!("an_qk{}", n), &mut |ck, g| {
            let mut c = ck.an_c0(g, n);
            let ll = ck.an_obj(g, &mut c, "L");
            let mt = ck.st.multi(c.ws.clone(), ll);
            let l = ck.an_v(g, &mut c, "l", mt);
            ck.an_ck(g, &mut c, false)?;
            let lp = ck.mcomp_canon(vec![c.t("pi_y"), l])?;
            let t = ck.infer(lp)?;
            let x = ck.an_v(g, &mut c, "c", t);
            ck.an_e(g, &mut c, "be", lp, x)?;
            let fl = ck.an_fl(c.t("F"), l)?;
            let a = ck.plug(fl, &c.ws.clone(), &[c.t("z_y")])?;
            ck.eqv_of(a, x)
        })?;
        self.rt_inst(h, &[("F", f), ("z_y", z), ("f_y", phi), ("l", l), ("be", be)])
    }

    /// mv((F ∘ (l, 1))[e]; qk_y, qk_q) ≡ c_f from fᵢ and β_f
    #[allow(clippy::too_many_arguments)]
    fn an_qki(&mut self, n: usize, f: TmId, e: TmId, fk: [TmId; 3], l: TmId, be: [TmId; 3]) -> R<TmId> {
        let h = self.rt_head(&format!("an_qki{}", n), &mut |ck, g| {
            let mut c = ck.an_c0(g, n);
            let ll = ck.an_obj(g, &mut c, "L");
            let mt = ck.st.multi(c.ws.clone(), ll);
            let l = ck.an_v(g, &mut c, "l", mt);
            ck.an_ck(g, &mut c, true)?;
            let mut q = vec![];
            for e in ["y", "q"] {
                let lp = ck.mcomp_canon(vec![c.t(&format!("pi_{}", e)), l])?;
                let t = ck.infer(lp)?;
                let x = ck.an_v(g, &mut c, &format!("c_{}", e), t);
                let be = ck.an_e(g, &mut c, &format!("be_{}", e), lp, x)?;
                q.push(ck.an_qk(n, c.t("F"), c.t(&format!("z_{}", e)), c.t(&format!("f_{}", e)), be, l)?);
            }
            let w = ck.whisk_l(l, c.t("pi_f"))?;
            let w = ck.mv(w, c.t("be_y"), c.t("be_q"))?;
            let t = ck.infer(w)?;
            let x = ck.an_v(g, &mut c, "c_f", t);
            ck.an_e(g, &mut c, "be_f", w, x)?;
            let fl = ck.an_fl(c.t("F"), l)?;
            let a = ck.plug(fl, &c.ws.clone(), &[c.t("ke")])?;
            let m = ck.mv(a, q[0], q[1])?;
            ck.eqv_of(m, x)
        })?;
        self.rt_inst(h, &[
            ("F", f), ("ke", e), ("f_y", fk[0]), ("f_q", fk[1]), ("f_i", fk[2]), ("l", l), ("be_y", be[0]), ("be_q", be[1]), ("be_f", be[2]),
        ])
    }

    /// (F ∘ (P, 1))[j, –] ≡ F ∘ (l, 1) from κ : P[j] ≡ l
    fn an_qn(&mut self, n: usize, f: TmId, p: TmId, j: TmId, k: TmId) -> R<TmId> {
        let h = self.rt_head(&format!("an_qn{}", n), &mut |ck, g| {
            let mut c = ck.an_c0(g, n);
            let jj = ck.an_obj(g, &mut c, "J");
            let pt = ck.st.multi(vec![], jj);
            let j = ck.an_v(g, &mut c, "j", pt);
            let ll = ck.an_obj(g, &mut c, "L");
            let t = ck.st.multi([c.ws.clone(), vec![jj]].concat(), ll);
            let p = ck.an_v(g, &mut c, "P", t);
            let pj = ck.plug(p, &c.ws.clone(), &[j])?;
            let t = ck.infer(pj)?;
            let l = ck.an_v(g, &mut c, "l", t);
            ck.an_e(g, &mut c, "k", pj, l)?;
            let kk = ck.an_obj(g, &mut c, "K");
            let cc = ck.an_obj(g, &mut c, "C");
            let t = ck.st.multi(vec![ll, kk], cc);
            let f = ck.an_v(g, &mut c, "F", t);
            let nn = ck.an_fl(f, p)?;
            let a = ck.uq_plug(nn, &c.ws.clone(), j, &[kk])?;
            let b = ck.an_fl(f, l)?;
            ck.eqv_of(a, b)
        })?;
        self.rt_inst(h, &[("F", f), ("P", p), ("j", j), ("k", k)])
    }

    /// c_R := mv(N[je, –]; kN₀, kN₁) : P_f → Q_f, kN := qn ; ρ⁻¹; returns kN₀, kN₁, c_R
    #[allow(clippy::too_many_arguments)]
    fn an_cr(&mut self, ws: &[TmId], f: TmId, p: TmId, j: [TmId; 3], kp: [TmId; 2], r: [TmId; 2]) -> R<[TmId; 3]> {
        let mut k = vec![];
        for e in 0..2 {
            let q = self.an_qn(ws.len(), f, p, j[e], kp[e])?;
            let s = self.esym1(r[e])?;
            k.push(self.etr_any(q, s)?);
        }
        let nn = self.an_fl(f, p)?;
        let t = self.infer(f)?;
        let kk = self.io(t)?.0[1];
        let ne = self.uq_plug(nn, ws, j[2], &[kk])?;
        Ok([k[0], k[1], self.mv(ne, k[0], k[1])?])
    }

    fn an_cr_cx(&mut self, c: &Cx) -> R<[TmId; 3]> {
        self.an_cr(&c.ws.clone(), c.t("F"), c.t("P"), [c.t("j0"), c.t("j1"), c.t("je")], [c.t("kP"), c.t("kP'")], [c.t("rh"), c.t("rh'")])
    }

    /// P_f, ρ, Q_f, ρ′, their κ's at the ends with κ ≡ ρ[z] ; qk, and with
    /// `arr` their κᵢ
    fn an_cr0(&mut self, g: &mut Gen, c: &mut Cx, arr: bool) -> R<()> {
        let ends: &[&str] = if arr { &["y", "q"] } else { &["y"] };
        for (q, pn, kn) in [("", "Pf", "kp"), ("'", "Qf", "kq")] {
            let l = c.t(&format!("l{}", q));
            let fl = self.an_fl(c.t("F"), l)?;
            let t = self.infer(fl)?;
            let p = self.an_v(g, c, pn, t);
            let r = self.an_e(g, c, &format!("rh{}", q), p, fl)?;
            let mut o = vec![];
            for e in ends {
                let z = c.t(&format!("z_{}", e));
                let k = self.an_qk(c.n, c.t("F"), z, c.t(&format!("f_{}", e)), c.t(&format!("be{}_{}", q, e)), l)?;
                let r = self.uq_kb(c.n, r, z, k)?;
                let t = self.infer(r)?;
                let x = self.an_v(g, c, &format!("{}_{}", kn, e), t);
                let b = self.an_e(g, c, &format!("b{}_{}", kn, e), x, r)?;
                o.push((k, b));
            }
            if arr {
                let ki = self.an_qki(
                    c.n, c.t("F"), c.t("ke"), [c.t("f_y"), c.t("f_q"), c.t("f_i")], l,
                    [c.t(&format!("be{}_y", q)), c.t(&format!("be{}_q", q)), c.t(&format!("be{}_f", q))],
                )?;
                let r = self.uq_li(c.n, c.t("ke"), [o[0].0, o[1].0, ki], r, o[0].1, o[1].1)?;
                let t = self.infer(r)?;
                let x = self.an_v(g, c, &format!("{}_i", kn), t);
                self.an_e(g, c, &format!("b{}_i", kn), x, r)?;
            }
        }
        Ok(())
    }

    /// m moved to P_f[z] → Q_f[z]
    fn an_pp(&mut self, m: TmId, kp: TmId, kq: TmId) -> R<TmId> {
        let a = self.esym1(kp)?;
        let b = self.esym1(kq)?;
        self.mv(m, a, b)
    }

    /// c_R[z] ≡ mv(m; κ(P_f)⁻¹, κ(Q_f)⁻¹) at one end z
    fn an_kr(&mut self, n: usize, known: &[(&str, TmId)]) -> R<TmId> {
        let h = self.rt_head(&format!("an_kr{}", n), &mut |ck, g| {
            let mut c = ck.an_c0(g, n);
            ck.an_cp(g, &mut c)?;
            ck.an_ck(g, &mut c, false)?;
            ck.an_cc(g, &mut c, "y")?;
            ck.an_cr0(g, &mut c, false)?;
            let [_, _, cr] = ck.an_cr_cx(&c)?;
            let l = ck.plug(cr, &c.ws.clone(), &[c.t("z_y")])?;
            let r = ck.an_pp(c.t("m_y"), c.t("kp_y"), c.t("kq_y"))?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(h, known)
    }

    /// r′ := mv2(Ks, Kt; m_f), as `ac_sigma` has it
    #[allow(clippy::too_many_arguments)]
    fn an_rr(&mut self, ws: &[TmId], z: [TmId; 3], pf: TmId, qf: TmId, kp: [TmId; 3], kq: [TmId; 3], m: [TmId; 3]) -> R<TmId> {
        let n = ws.len();
        let (_, _, cy) = self.eq_ends(kp[0])?;
        let (_, _, cq) = self.eq_ends(kp[1])?;
        let (_, _, cf) = self.eq_ends(kp[2])?;
        let (_, _, cy2) = self.eq_ends(kq[0])?;
        let (_, _, cq2) = self.eq_ends(kq[1])?;
        let (_, _, cf2) = self.eq_ends(kq[2])?;
        let t = self.infer(pf)?;
        let c = self.io(t)?.1;
        let px: Vec<TmId> = z.iter().map(|&x| self.plug(pf, ws, &[x])).collect::<R<_>>()?;
        let qx: Vec<TmId> = z.iter().map(|&x| self.plug(qf, ws, &[x])).collect::<R<_>>()?;
        let h = self.h_ks(n)?;
        let ks = self.coh_at(h, [ws, &[c, px[0], px[1], px[2], cy, kp[0], cq, kp[1], cf, kp[2], qx[1], cq2, kq[1], m[1]]].concat())?;
        let h = self.h_kt(n)?;
        let kt = self.coh_at(h, [ws, &[c, px[0], cy, kp[0], qx[0], cy2, kq[0], m[0], qx[1], qx[2], cq2, kq[1], cf2, kq[2]]].concat())?;
        let e0 = self.esym1(kp[0])?;
        let e1 = self.esym1(kq[1])?;
        self.mv2_at(e0, e1, ks, kt, m[2])
    }

    /// c_R[i] moved along the two an_kr ≡ r′
    fn an_kri(&mut self, n: usize, known: &[(&str, TmId)]) -> R<TmId> {
        let h = self.rt_head(&format!("an_kri{}", n), &mut |ck, g| {
            let mut c = ck.an_c0(g, n);
            ck.an_cp(g, &mut c)?;
            ck.an_ck(g, &mut c, true)?;
            ck.an_cc(g, &mut c, "y")?;
            ck.an_cc(g, &mut c, "q")?;
            ck.an_cf(g, &mut c, true)?;
            ck.an_cr0(g, &mut c, true)?;
            let [_, _, cr] = ck.an_cr_cx(&c)?;
            let ky = ck.an_kr_cx(&c, "y")?;
            let kq = ck.an_kr_cx(&c, "q")?;
            let l = ck.gen_move_c(cr, c.t("ke"), ky, kq)?;
            let r = ck.an_rr(
                &c.ws.clone(), [c.t("z_y"), c.t("z_q"), c.t("ke")], c.t("Pf"), c.t("Qf"),
                [c.t("kp_y"), c.t("kp_q"), c.t("kp_i")], [c.t("kq_y"), c.t("kq_q"), c.t("kq_i")], [c.t("m_y"), c.t("m_q"), c.t("m_f")],
            )?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(h, known)
    }

    /// an_kr at the end e of the context
    fn an_kr_cx(&mut self, c: &Cx, e: &str) -> R<TmId> {
        let mut k: Vec<(&str, TmId)> = vec![];
        for s in ["j0", "j1", "je", "P", "kP", "kP'", "kPi", "F", "rh", "rh'"] {
            k.push((s, c.t(s)));
        }
        for s in ["z_y", "f_y", "be_y", "be'_y", "nu_y", "bkp_y", "bkq_y"] {
            k.push((s, c.t(&format!("{}{}", &s[..s.len() - 1], e))));
        }
        self.an_kr(c.n, &k)
    }

    /// (P ; π)[j] ≡ c from κ : P[j] ≡ l and β : l ; π ≡ c
    pub(crate) fn an_gk(&mut self, pi: TmId, p: TmId, j: TmId, k: TmId, be: TmId) -> R<TmId> {
        let t = self.acs_thz(pi, p, j, k)?;
        self.etr_any(t, be)
    }

    /// mv((P ; π)[e]; gk₀, gk₁) ≡ m from ν
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn an_gki(&mut self, n: usize, p: TmId, e: TmId, kp: [TmId; 3], v: &AnLeg) -> R<TmId> {
        let h = self.rt_head(&format!("an_gki{}", n), &mut |ck, g| {
            let mut c = ck.an_c0(g, n);
            ck.an_cp(g, &mut c)?;
            ck.an_cpi(g, &mut c, false);
            ck.an_cc(g, &mut c, "y")?;
            let (pi, p) = (c.t("pi_y"), c.t("P"));
            let k0 = ck.an_gk(pi, p, c.t("j0"), c.t("kP"), c.t("be_y"))?;
            let k1 = ck.an_gk(pi, p, c.t("j1"), c.t("kP'"), c.t("be'_y"))?;
            let pp = ck.mcomp_canon(vec![pi, p])?;
            let pe = ck.plug(pp, &c.ws.clone(), &[c.t("je")])?;
            let l = ck.mv(pe, k0, k1)?;
            ck.eqv_of(l, c.t("m_y"))
        })?;
        self.rt_inst(h, &[
            ("P", p), ("je", e), ("kP", kp[0]), ("kP'", kp[1]), ("kPi", kp[2]), ("pi_y", v.pi), ("be_y", v.be), ("be'_y", v.be2), ("nu_y", v.nu),
        ])
    }

    /// the data of G_v : [c_v, c′_v, m_v] ≡ P ; π_v
    pub(crate) fn an_g(&mut self, ws: &[TmId], p: TmId, x: [TmId; 3], kp: [TmId; 3], v: &AnLeg) -> R<Arr> {
        let (_, _, c) = self.eq_ends(v.be)?;
        let (_, _, c2) = self.eq_ends(v.be2)?;
        let (_, _, m) = self.eq_ends(v.nu)?;
        let pp = self.mcomp_canon(vec![v.pi, p])?;
        let k0 = self.an_gk(v.pi, p, x[0], kp[0], v.be)?;
        let k1 = self.an_gk(v.pi, p, x[1], kp[1], v.be2)?;
        let ki = self.an_gki(ws.len(), p, x[2], kp, v)?;
        Ok([c, c2, m, pp, k0, k1, ki])
    }

    /// N[–, z] ≡ P ; π from φ : F[z] ≡ π; P with all its inputs
    fn an_nz(&mut self, f: TmId, p: TmId, z: TmId, phi: TmId) -> R<TmId> {
        let t = self.infer(p)?;
        let n = self.io(t)?.0.len();
        let h = self.rt_head(&format!("an_nz{}", n), &mut |ck, g| {
            let mut c = ck.an_c0(g, n);
            let ll = ck.an_obj(g, &mut c, "L");
            let mt = ck.st.multi(c.ws.clone(), ll);
            let p = ck.an_v(g, &mut c, "P", mt);
            ck.an_ck(g, &mut c, false)?;
            let nn = ck.an_fl(c.t("F"), p)?;
            let a = ck.plug(nn, &c.ws.clone(), &[c.t("z_y")])?;
            let b = ck.mcomp_canon(vec![c.t("pi_y"), p])?;
            ck.eqv_of(a, b)
        })?;
        self.rt_inst(h, &[("F", f), ("P", p), ("z_y", z), ("f_y", phi)])
    }

    /// X_z := k ; (X[–, z] ; nz) : p ≡ P ; π for k : p ≡ M[–, z] and X : M ≡ N
    fn an_xz(&mut self, k: TmId, x: TmId, f: TmId, p: TmId, z: TmId, phi: TmId) -> R<TmId> {
        let t = self.infer(p)?;
        let (ins, _) = self.io(t)?;
        let w = self.acs_wz_pub(x, &ins, z)?;
        let nz = self.an_nz(f, p, z, phi)?;
        let r = self.etr_any(w, nz)?;
        self.etr_any(k, r)
    }

    /// M, X : M ≡ N, κ₀(M), κ₁(M), R, ρ_R : R ≡ c_R, κᵢ(M), κ(R) at z, and
    /// p_y, k : p_y ≡ M[–, z] with the cells of p_y; all with their laws
    fn an_cm(&mut self, g: &mut Gen, c: &mut Cx) -> R<()> {
        let ws = c.ws.clone();
        let n = c.n;
        let nn = self.an_fl(c.t("F"), c.t("P"))?;
        let [kn0, kn1, cr] = self.an_cr_cx(c)?;
        let t = self.infer(nn)?;
        let m = self.an_v(g, c, "M", t);
        let x = self.an_e(g, c, "X", m, nn)?;
        for (nm, j, kn) in [("kM0", "j0", kn0), ("kM1", "j1", kn1)] {
            let r = self.uq_kb(n, x, c.t(j), kn)?;
            let t = self.infer(r)?;
            let k = self.an_v(g, c, nm, t);
            self.an_e(g, c, &format!("b{}", nm), k, r)?;
        }
        let t = self.infer(cr)?;
        let r = self.an_v(g, c, "R", t);
        let rr = self.an_e(g, c, "rR", r, cr)?;
        let rs = self.uq1_esym(rr)?;
        let ki = self.uq_li(n, c.t("je"), [kn0, kn1, rs], x, c.t("bkM0"), c.t("bkM1"))?;
        let t = self.infer(ki)?;
        let kmi = self.an_v(g, c, "kMi", t);
        self.an_e(g, c, "bkMi", kmi, ki)?;
        let kz = self.an_kr_cx(c, "y")?;
        let w = self.uq1_wz(rr, n, c.t("z_y"))?;
        let k = self.mf_etr(w, kz)?;
        let t = self.infer(k)?;
        let kr = self.an_v(g, c, "kR", t);
        self.an_e(g, c, "bkR", kr, k)?;
        // p_y
        let jj = c.t("J");
        let ij = self.slot(jj)?;
        let cz = self.plug(m, &ws, &[ij, c.t("z_y")])?;
        let t = self.infer(cz)?;
        let p = self.an_v(g, c, "p", t);
        let ky = self.an_e(g, c, "k", p, cz)?;
        let (z, kp, kq) = (c.t("z_y"), c.t("kp_y"), c.t("kq_y"));
        let kz0 = self.acs_kend(&ws, m, c.t("j0"), z, c.t("kM0"), kp)?;
        let kz1 = self.acs_kend(&ws, m, c.t("j1"), z, c.t("kM1"), kq)?;
        let h1 = self.acs_ki(&ws, m, c.t("je"), z, c.t("Pf"), c.t("Qf"), c.t("kM0"), c.t("kM1"), r, kmi, kp, kq)?;
        let h2 = self.acs_mvcong_pub(kr, kp, kq)?;
        let h3 = self.acs_mvcancel(c.t("m_y"), kp, kq)?;
        let h23 = self.etr_any(h2, h3)?;
        let kzi = self.etr_any(h1, h23)?;
        self.an_ka(g, c, "", ky, [kz0, kz1, kzi])
    }

    /// κ₀, κ₁, κᵢ of p (named k0p, …) with κ_ε ≡ X[j_ε] ; k_ε and κᵢ ≡ uq_li(kᵢ)
    /// for X : p ≡ c
    fn an_ka(&mut self, g: &mut Gen, c: &mut Cx, q: &str, x: TmId, k: [TmId; 3]) -> R<()> {
        let n = c.n;
        let mut b = vec![];
        for e in 0..2 {
            let r = self.uq_kb(n, x, c.t(["j0", "j1"][e]), k[e])?;
            let t = self.infer(r)?;
            let y = self.an_v(g, c, &format!("K{}{}", e, q), t);
            b.push(self.an_e(g, c, &format!("bK{}{}", e, q), y, r)?);
        }
        let r = self.uq_li(n, c.t("je"), k, x, b[0], b[1])?;
        let t = self.infer(r)?;
        let y = self.an_v(g, c, &format!("Ki{}", q), t);
        self.an_e(g, c, &format!("bKi{}", q), y, r)?;
        Ok(())
    }

    /// the laws that `arr_uq` asks for: at the end `eps`, or at i (2)
    fn an_law(&mut self, n: usize, which: usize, known: &[(&str, TmId)]) -> R<TmId> {
        let h = self.rt_head(&format!("an_law{}_{}", which, n), &mut |ck, g| {
            let mut c = ck.an_c0(g, n);
            ck.an_cp(g, &mut c)?;
            ck.an_ck(g, &mut c, false)?;
            ck.an_cc(g, &mut c, "y")?;
            ck.an_cr0(g, &mut c, false)?;
            ck.an_cm(g, &mut c)?;
            let (pi, p) = (c.t("pi_y"), c.t("P"));
            let x = ck.an_xz(c.t("k"), c.t("X"), c.t("F"), p, c.t("z_y"), c.t("f_y"))?;
            if which < 2 {
                let (j, k, kp, be) = [("j0", "K0", "kP", "be_y"), ("j1", "K1", "kP'", "be'_y")][which];
                let l = ck.uq_k(n, x, c.t(j), c.t(k))?;
                let r = ck.an_gk(pi, p, c.t(j), c.t(kp), c.t(be))?;
                return ck.eqv_of(l, r);
            }
            let kn: Vec<(&str, TmId)> = LAW.iter().map(|&s| (s, c.t(s))).collect();
            let l0 = ck.an_law(n, 0, &kn)?;
            let l1 = ck.an_law(n, 1, &kn)?;
            let l = ck.uq_l(n, c.t("je"), [c.t("K0"), c.t("K1"), c.t("Ki")], x, l0, l1)?;
            let v = AnLeg { pi, be: c.t("be_y"), be2: c.t("be'_y"), nu: c.t("nu_y") };
            let r = ck.an_gki(n, p, c.t("je"), [c.t("kP"), c.t("kP'"), c.t("kPi")], &v)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(h, known)
    }

    /// (l ; (π ; θ)) ≡ c ; θ from β : l ; π ≡ c
    pub(crate) fn an_bq(&mut self, n: usize, th: TmId, pi: TmId, l: TmId, be: TmId) -> R<TmId> {
        let h = self.rt_head(&format!("an_bq{}", n), &mut |ck, g| {
            let mut c = ck.an_c0(g, n);
            let ll = ck.an_obj(g, &mut c, "L");
            let mt = ck.st.multi(c.ws.clone(), ll);
            let l = ck.an_v(g, &mut c, "l", mt);
            ck.an_th(g, &mut c, &[("", l)])?;
            let q = ck.comp(c.t("pi"), c.t("th"))?;
            let a = ck.mcomp_canon(vec![q, l])?;
            let b = ck.mcomp_canon(vec![c.t("th"), c.t("c")])?;
            ck.eqv_of(a, b)
        })?;
        self.rt_inst(h, &[("th", th), ("pi", pi), ("l", l), ("be", be)])
    }

    /// A, π : L → A, C, θ : A → C, and c, β : l ; π ≡ c for each l given
    fn an_th(&mut self, g: &mut Gen, c: &mut Cx, ls: &[(&str, TmId)]) -> R<()> {
        let s = self.st.star;
        let a = self.an_obj(g, c, "A");
        let t = self.st.arr(s, c.t("L"), a);
        let pi = self.an_v(g, c, "pi", t);
        for &(q, l) in ls {
            let lp = self.mcomp_canon(vec![pi, l])?;
            let t = self.infer(lp)?;
            let x = self.an_v(g, c, &format!("c{}", q), t);
            self.an_e(g, c, &format!("be{}", q), lp, x)?;
        }
        let cc = self.an_obj(g, c, "C");
        let t = self.st.arr(s, a, cc);
        self.an_v(g, c, "th", t);
        Ok(())
    }

    /// m : c → c′ with ν : mv(a ▹ π; β, β′) ≡ m
    fn an_cmx(&mut self, g: &mut Gen, c: &mut Cx) -> R<()> {
        let w = self.whisk_r(c.t("a"), c.t("pi"))?;
        let w = self.mv(w, c.t("be"), c.t("be'"))?;
        let t = self.infer(w)?;
        let m = self.an_v(g, c, "m", t);
        self.an_e(g, c, "nu", w, m)?;
        Ok(())
    }

    /// the leg π_x ; θ, from the leg π_x
    pub(crate) fn an_legq(&mut self, n: usize, th: TmId, v: &AnLeg) -> R<AnLeg> {
        let (_, a, _) = self.eq_ends(v.nu)?;
        // mv's last argument is a ▹ π, whose cell is a
        let Tm::Coh(_, x) = self.st.tmd(a).clone() else { return Err("internal: an_legq".into()) };
        let Tm::Coh(_, x) = self.st.tmd(x[x.len() - 1]).clone() else { return Err("internal: an_legq".into()) };
        let a = x[x.len() - 3];
        let (_, l, l2) = self.cell_of(a)?;
        let pi = self.comp(v.pi, th)?;
        let be = self.an_bq(n, th, v.pi, l, v.be)?;
        let be2 = self.an_bq(n, th, v.pi, l2, v.be2)?;
        let h = self.rt_head(&format!("an_nq{}", n), &mut |ck, g| {
            let mut c = ck.an_c0(g, n);
            ck.an_cl(g, &mut c);
            let ls = [("", c.t("l")), ("'", c.t("l'"))];
            ck.an_th(g, &mut c, &ls)?;
            ck.an_cmx(g, &mut c)?;
            let q = ck.comp(c.t("pi"), c.t("th"))?;
            let w = ck.whisk_r(c.t("a"), q)?;
            let b0 = ck.an_bq(n, c.t("th"), c.t("pi"), c.t("l"), c.t("be"))?;
            let b1 = ck.an_bq(n, c.t("th"), c.t("pi"), c.t("l'"), c.t("be'"))?;
            let w = ck.mv(w, b0, b1)?;
            let r = ck.whisk_r(c.t("m"), c.t("th"))?;
            ck.eqv_of(w, r)
        })?;
        let nu = self.rt_inst(h, &[("a", a), ("th", th), ("pi", v.pi), ("be", v.be), ("be'", v.be2), ("nu", v.nu)])?;
        Ok(AnLeg { pi, be, be2, nu })
    }

    /// P ; (π ; θ) ≡ θ ∘ p from G : p ≡ P ; π
    pub(crate) fn an_gt(&mut self, gx: TmId, pi: TmId, p: TmId, th: TmId) -> R<TmId> {
        let t = self.infer(p)?;
        let n = self.io(t)?.0.len();
        let h = self.rt_head(&format!("an_gt{}", n), &mut |ck, g| {
            let mut c = ck.an_c0(g, n);
            let ll = ck.an_obj(g, &mut c, "L");
            let mt = ck.st.multi(c.ws.clone(), ll);
            let p = ck.an_v(g, &mut c, "P", mt);
            ck.an_th(g, &mut c, &[])?;
            let pp = ck.mcomp_canon(vec![c.t("pi"), p])?;
            let t = ck.infer(pp)?;
            let x = ck.an_v(g, &mut c, "p", t);
            ck.an_e(g, &mut c, "G", x, pp)?;
            let q = ck.comp(c.t("pi"), c.t("th"))?;
            let a = ck.mcomp_canon(vec![q, p])?;
            let b = ck.mcomp_canon(vec![c.t("th"), x])?;
            ck.eqv_of(a, b)
        })?;
        self.rt_inst(h, &[("P", p), ("pi", pi), ("th", th), ("G", gx)])
    }

    /// the laws of G_q ; an_gt(G_x) against θ ∘ (the cells of p_x)
    fn an_lawt(&mut self, n: usize, which: usize, known: &[(&str, TmId)]) -> R<TmId> {
        let h = self.rt_head(&format!("an_lawt{}_{}", which, n), &mut |ck, g| {
            let mut c = ck.an_c0(g, n);
            ck.an_cp(g, &mut c)?;
            let ls = [("", c.t("l")), ("'", c.t("l'"))];
            ck.an_th(g, &mut c, &ls)?;
            ck.an_cmx(g, &mut c)?;
            let v = AnLeg { pi: c.t("pi"), be: c.t("be"), be2: c.t("be'"), nu: c.t("nu") };
            let vq = ck.an_legq(n, c.t("th"), &v)?;
            let j = [c.t("j0"), c.t("j1"), c.t("je")];
            let kp = [c.t("kP"), c.t("kP'"), c.t("kPi")];
            for (nm, q, v) in [("p", "", &v), ("q", "q", &vq)] {
                let d = ck.an_g(&c.ws.clone(), c.t("P"), j, kp, v)?;
                let t = ck.infer(d[3])?;
                let x = ck.an_v(g, &mut c, nm, t);
                let gg = ck.an_e(g, &mut c, &format!("G{}", nm), x, d[3])?;
                ck.an_ka(g, &mut c, q, gg, [d[4], d[5], d[6]])?;
            }
            let th = c.t("th");
            let gt = ck.an_gt(c.t("Gp"), v.pi, c.t("P"), th)?;
            let x = ck.etr_any(c.t("Gq"), gt)?;
            if which < 2 {
                let l = ck.uq_k(n, x, j[which], c.t(["K0q", "K1q"][which]))?;
                let r = ck.acs_thz(th, c.t("p"), j[which], c.t(["K0", "K1"][which]))?;
                return ck.eqv_of(l, r);
            }
            let kn: Vec<(&str, TmId)> = LAWT.iter().map(|&s| (s, c.t(s))).collect();
            let l0 = ck.an_lawt(n, 0, &kn)?;
            let l1 = ck.an_lawt(n, 1, &kn)?;
            let l = ck.uq_l(n, j[2], [c.t("K0q"), c.t("K1q"), c.t("Kiq")], x, l0, l1)?;
            let r = ck.acs_thi_pub(th, c.t("p"), j[2], c.t("K0"), c.t("K1"), c.t("Ki"))?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(h, known)
    }

    /// mv(M[–, e]; k_y⁻¹, k_q⁻¹ ; u) ≡ mv(P ◃ π_f; G_y⁻¹, t) from
    /// X : M ≡ N, G_v ≡ X_z(k_v) and u ≡ G_q ; t; P with all its inputs
    fn an_fin(&mut self, n: usize, known: &[(&str, TmId)]) -> R<TmId> {
        let h = self.rt_head(&format!("an_fin{}", n), &mut |ck, g| {
            let mut c = ck.an_c0(g, n);
            let ll = ck.an_obj(g, &mut c, "L");
            let mt = ck.st.multi(c.ws.clone(), ll);
            let p = ck.an_v(g, &mut c, "P", mt);
            ck.an_ck(g, &mut c, true)?;
            let (f, ke, pif) = (c.t("F"), c.t("ke"), c.t("pi_f"));
            let nn = ck.an_fl(f, p)?;
            let t = ck.infer(nn)?;
            let m = ck.an_v(g, &mut c, "M", t);
            let x = ck.an_e(g, &mut c, "X", m, nn)?;
            let mut o = vec![];
            for (e, z, phi) in [("y", c.t("z_y"), c.t("f_y")), ("q", c.t("z_q"), c.t("f_q"))] {
                let mz = ck.plug(m, &c.ws.clone(), &[z])?;
                let t = ck.infer(mz)?;
                let q = ck.an_v(g, &mut c, &format!("p_{}", e), t);
                let k = ck.an_e(g, &mut c, &format!("k_{}", e), q, mz)?;
                let r = ck.an_xz(k, x, f, p, z, phi)?;
                let t = ck.infer(r)?;
                let gg = ck.an_v(g, &mut c, &format!("G_{}", e), t);
                ck.an_e(g, &mut c, &format!("h_{}", e), gg, r)?;
                o.push((k, gg));
            }
            let pp = ck.mcomp_canon(vec![c.t("pi_q"), p])?;
            let t = ck.infer(pp)?;
            let tp = ck.an_v(g, &mut c, "t", t);
            let gt = ck.an_e(g, &mut c, "gt", pp, tp)?;
            let r = ck.etr_any(o[1].1, gt)?;
            let t = ck.infer(r)?;
            let u = ck.an_v(g, &mut c, "u", t);
            ck.an_e(g, &mut c, "h_u", u, r)?;
            let me = ck.plug(m, &c.ws.clone(), &[ke])?;
            let ks = ck.esym1(o[0].0)?;
            let kq = ck.esym1(o[1].0)?;
            let kq = ck.etr_any(kq, u)?;
            let l = ck.mv(me, ks, kq)?;
            let r = ck.an_rhs(p, pif, o[0].1, gt)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(h, known)
    }

    /// mv(P ◃ π_f; G_y⁻¹, g)
    pub(crate) fn an_rhs(&mut self, p: TmId, pif: TmId, gy: TmId, gt: TmId) -> R<TmId> {
        let w = self.whisk_l(p, pif)?;
        let a = self.esym1(gy)?;
        self.mv(w, a, gt)
    }

    /// σ_f ≡ mv(P ◃ π_f; G_y⁻¹, an_gt(G_x)); see the module comment. bf is
    /// (β_f, β′_f, ν_f), for the legs y and π_x ; θ
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn an_sigma(&mut self, sg: &AcSigma, ws: &[TmId], p: TmId, kp: [TmId; 3], th: TmId, pif: TmId, vx: &AnLeg, vy: &AnLeg, vq: &AnLeg, bf: [TmId; 3]) -> R<AnSigma> {
        let n = ws.len();
        let x = self.uq_pts()?;
        let (_, _, l0) = self.eq_ends(kp[0])?;
        let (_, _, l1) = self.eq_ends(kp[1])?;
        let [f, f0, f1, fi] = self.uq_cells(&[vy.pi, vq.pi, pif])?;
        // ρ, ρ′
        let mut rh = vec![];
        for (l, by, bq, b) in [(l0, vy.be, vq.be, bf[0]), (l1, vy.be2, vq.be2, bf[1])] {
            let (_, _, cy) = self.eq_ends(by)?;
            let (_, _, cq) = self.eq_ends(bq)?;
            let (_, _, cf) = self.eq_ends(b)?;
            let fl = self.an_fl(f, l)?;
            let k0 = self.an_qk(n, f, x[0], f0, by, l)?;
            let k1 = self.an_qk(n, f, x[1], f1, bq, l)?;
            let ki = self.an_qki(n, f, x[2], [f0, f1, fi], l, [by, bq, b])?;
            let a: Arr = [cy, cq, cf, fl, k0, k1, ki];
            rh.push((self.uq_u(&a)?, self.uq_akb(&a, 0)?, self.uq_akb(&a, 1)?, self.arr_aib(&a)?));
        }
        let (pf, qf) = (sg.ev[2], sg.ev[9]);
        let rp = sg.rparts.clone();
        let base = vec![
            ("j0", x[0]), ("j1", x[1]), ("je", x[2]), ("P", p), ("kP", kp[0]), ("kP'", kp[1]), ("kPi", kp[2]), ("F", f), ("rh", rh[0].0), ("rh'", rh[1].0),
        ];
        let end = |z: TmId, phi: TmId, v: &AnLeg, b: TmId, b2: TmId| {
            vec![("z_y", z), ("f_y", phi), ("be_y", v.be), ("be'_y", v.be2), ("nu_y", v.nu), ("bkp_y", b), ("bkq_y", b2)]
        };
        let ends = [end(x[0], f0, vy, rh[0].1, rh[1].1), end(x[1], f1, vq, rh[0].2, rh[1].2)];
        let kr0 = self.an_kr(n, &[base.clone(), ends[0].clone()].concat()).map_err(|e| format!("[κ₀ of R] {}", e))?;
        let kr1 = self.an_kr(n, &[base.clone(), ends[1].clone()].concat()).map_err(|e| format!("[κ₁ of R] {}", e))?;
        let all = [base.clone(), vec![
            ("z_y", x[0]), ("z_q", x[1]), ("ke", x[2]), ("f_y", f0), ("f_q", f1), ("f_i", fi), ("be_y", vy.be), ("be'_y", vy.be2), ("nu_y", vy.nu),
            ("be_q", vq.be), ("be'_q", vq.be2), ("nu_q", vq.nu), ("be_f", bf[0]), ("be'_f", bf[1]), ("nu_f", bf[2]),
            ("bkp_y", rh[0].1), ("bkp_q", rh[0].2), ("bkp_i", rh[0].3), ("bkq_y", rh[1].1), ("bkq_q", rh[1].2), ("bkq_i", rh[1].3),
        ]].concat();
        let kri = self.an_kri(n, &all).map_err(|e| format!("[κᵢ of R] {}", e))?;
        // ρ_R and X
        let [kn0, kn1, cr] = self.an_cr(ws, f, p, x, [kp[0], kp[1]], [rh[0].0, rh[1].0])?;
        let fr = [pf, qf, rp[4], rp[5], rp[7]];
        let krs = [kr0, kr1, kri];
        let rr = self.uq1_u(&fr, cr, krs).map_err(|e| format!("[ρ_R] {}", e))?;
        let rs = self.uq1_esym(rr)?;
        let nn = self.an_fl(f, p)?;
        let ax: Arr = [pf, qf, rp[0], nn, kn0, kn1, rs];
        let xx = self.uq_u(&ax).map_err(|e| format!("[X] {}", e))?;
        let bm0 = self.uq_akb(&ax, 0)?;
        let bm1 = self.uq_akb(&ax, 1)?;
        let bmi = self.arr_aib(&ax)?;
        // the ends of X
        let mut hs = vec![];
        let mut gs = vec![];
        for (e, v) in [(0, vy), (1, vq)] {
            let ak: Arr = sg.aks[e].clone().try_into().map_err(|_| "internal: an_sigma")?;
            let k = self.uq_u(&ak)?;
            let bkr = self.uq1_akb(&fr, cr, krs, e)?;
            let kn = [base.clone(), ends[e].clone(), vec![
                ("X", xx), ("bkM0", bm0), ("bkM1", bm1), ("rR", rr), ("bkMi", bmi), ("bkR", bkr), ("k", k),
                ("bK0", self.uq_akb(&ak, 0)?), ("bK1", self.uq_akb(&ak, 1)?), ("bKi", self.arr_aib(&ak)?),
            ]].concat();
            let l0 = self.an_law(n, 0, &kn).map_err(|x| format!("[end {}, law 0] {}", e, x))?;
            let l1 = self.an_law(n, 1, &kn).map_err(|x| format!("[end {}, law 1] {}", e, x))?;
            let li = self.an_law(n, 2, &kn).map_err(|x| format!("[end {}, law i] {}", e, x))?;
            let xz = self.an_xz(k, xx, f, p, x[e], [f0, f1][e])?;
            let ga = self.an_g(ws, p, x, kp, v)?;
            hs.push(self.arr_uq(&ga, xz, l0, l1, li).map_err(|x| format!("[end {}] {}", e, x))?);
            gs.push((ga, k));
        }
        // U_θ
        let gxa = self.an_g(ws, p, x, kp, vx)?;
        let (gx, gq) = (self.uq_u(&gxa)?, self.uq_u(&gs[1].0)?);
        let gt = self.an_gt(gx, vx.pi, p, th)?;
        let xt = self.etr_any(gq, gt)?;
        let kn = [
            ("j0", x[0]), ("j1", x[1]), ("je", x[2]), ("P", p), ("kP", kp[0]), ("kP'", kp[1]), ("kPi", kp[2]), ("th", th), ("pi", vx.pi),
            ("be", vx.be), ("be'", vx.be2), ("nu", vx.nu), ("Gp", gx), ("Gq", gq),
            ("bK0", self.uq_akb(&gxa, 0)?), ("bK1", self.uq_akb(&gxa, 1)?), ("bKi", self.arr_aib(&gxa)?),
            ("bK0q", self.uq_akb(&gs[1].0, 0)?), ("bK1q", self.uq_akb(&gs[1].0, 1)?), ("bKiq", self.arr_aib(&gs[1].0)?),
        ];
        let l0 = self.an_lawt(n, 0, &kn).map_err(|x| format!("[θ, law 0] {}", x))?;
        let l1 = self.an_lawt(n, 1, &kn).map_err(|x| format!("[θ, law 1] {}", x))?;
        let li = self.an_lawt(n, 2, &kn).map_err(|x| format!("[θ, law i] {}", x))?;
        let at: Arr = sg.aks[2].clone().try_into().map_err(|_| "internal: an_sigma")?;
        let hu = self.arr_uq(&at, xt, l0, l1, li).map_err(|x| format!("[θ] {}", x))?;
        let eq = self.an_fin(n + 1, &[
            ("P", p), ("ke", x[2]), ("F", f), ("f_y", f0), ("f_q", f1), ("f_i", fi), ("X", xx),
            ("k_y", gs[0].1), ("k_q", gs[1].1), ("h_y", hs[0]), ("h_q", hs[1]), ("gt", gt), ("h_u", hu),
        ]).map_err(|x| format!("[σ_f] {}", x))?;
        let (_, l, _) = self.eq_ends(eq)?;
        if l != sg.cell {
            return Err("internal: an_sigma, the equation is not at σ_f".into());
        }
        Ok(AnSigma { gy: gs[0].0, gx: gxa, eq })
    }
}

const LAW: &[&str] = &[
    "j0", "j1", "je", "P", "kP", "kP'", "kPi", "F", "rh", "rh'", "z_y", "f_y", "be_y", "be'_y", "nu_y", "bkp_y", "bkq_y",
    "X", "bkM0", "bkM1", "rR", "bkMi", "bkR", "k", "bK0", "bK1", "bKi",
];
const LAWT: &[&str] = &[
    "j0", "j1", "je", "P", "kP", "kP'", "kPi", "th", "pi", "be", "be'", "nu", "Gp", "Gq", "bK0", "bK1", "bKi", "bK0q", "bK1q", "bKiq",
];

#[cfg(test)]
mod tests {
    use super::*;

    /// generic l, l′, a, π_f and components
    fn sigma(n: usize) -> R<()> {
        let mut ck = Checker::new();
        let s = ck.st.star;
        fn var(ck: &mut Checker, n: &str, t: TyId) -> TmId {
            let v = ck.st.fresh_var(n, t);
            ck.st.var(v)
        }
        let ws: Vec<TmId> = (0..n).map(|i| var(&mut ck, &format!("W{}", i), s)).collect();
        let [ll, a, b, c] = ["L", "A", "B", "C"].map(|x| var(&mut ck, x, s));
        let _ = b;
        let mt = ck.st.multi(ws.clone(), ll);
        let (l, l2) = (var(&mut ck, "l", mt), var(&mut ck, "l'", mt));
        let t = ck.st.arr(mt, l, l2);
        let al = var(&mut ck, "a", t);
        let t = ck.st.arr(s, ll, a);
        let px = var(&mut ck, "px", t);
        let t = ck.st.arr(s, ll, c);
        let py = var(&mut ck, "py", t);
        let t = ck.st.arr(s, a, c);
        let th = var(&mut ck, "th", t);
        let pq = ck.comp(px, th)?;
        let mt = ck.infer(py)?;
        let t = ck.st.arr(mt, py, pq);
        let pif = var(&mut ck, "pf", t);
        let mut legs = vec![];
        for pi in [px, py] {
            let mut be = vec![];
            for l in [l, l2] {
                let lp = ck.mcomp_canon(vec![pi, l])?;
                let t = ck.infer(lp)?;
                let c = var(&mut ck, "c", t);
                let t = ck.eqv_of(lp, c)?;
                be.push(var(&mut ck, "be", t));
            }
            let w = ck.whisk_r(al, pi)?;
            let w = ck.mv(w, be[0], be[1])?;
            let t = ck.infer(w)?;
            let m = var(&mut ck, "m", t);
            let t = ck.eqv_of(w, m)?;
            legs.push(AnLeg { pi, be: be[0], be2: be[1], nu: var(&mut ck, "nu", t) });
        }
        let vq = ck.an_legq(n, th, &legs[0])?;
        let mut bf = vec![];
        for (l, y, q) in [(l, legs[1].be, vq.be), (l2, legs[1].be2, vq.be2)] {
            let w = ck.whisk_l(l, pif)?;
            let w = ck.mv(w, y, q)?;
            let t = ck.infer(w)?;
            let c = var(&mut ck, "cf", t);
            let t = ck.eqv_of(w, c)?;
            bf.push(var(&mut ck, "bf", t));
        }
        let na = ck.an_na(n, &[("a", al), ("pi_f", pif), ("nu_y", legs[1].nu), ("nu_q", vq.nu), ("be_f", bf[0]), ("be'_f", bf[1])])?;
        let t = ck.infer(na)?;
        let mf = var(&mut ck, "mf", t);
        let t = ck.eqv_of(na, mf)?;
        bf.push(var(&mut ck, "nf", t));
        let e = |ck: &mut Checker, k: TmId| -> R<TmId> { Ok(ck.eq_ends(k)?.2) };
        let (mx, my, cf, cf2) = (e(&mut ck, legs[0].nu)?, e(&mut ck, legs[1].nu)?, e(&mut ck, bf[0])?, e(&mut ck, bf[1])?);
        let sg = ck.ac_sigma(th, mx, my, cf, cf2, mf)?;
        let [p, k0, k1, ki] = ck.uq_cells(&[l, l2, al])?;
        let r = ck.an_sigma(&sg, &ws, p, [k0, k1, ki], th, pif, &legs[0], &legs[1], &vq, [bf[0], bf[1], bf[2]])?;
        ck.infer(r.eq)?;
        Ok(())
    }

    #[test]
    fn sigma_of_an_arrow() {
        for n in 1..3 {
            sigma(n).unwrap_or_else(|e| panic!("{} inputs: {}", n, e));
        }
    }
}
