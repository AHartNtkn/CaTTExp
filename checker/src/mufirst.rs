//! Rebuild item 4, slice 5: the old initial-model formers (`Mu{…}`, BREP's
//! ∀Δ.X) on a first structure N := First{ Δ } of sheet §6
//! (notes/checker-lim-mu-retirement.md, "Slice 5 in detail").
//!
//! A body under the binder is a term over generic variables for Δ's
//! entries; the bound model's projection rec(N; X, …) is the lift [X, …]_X
//! at those variables. Then
//!
//!   Λ(W; c)          := c[υ]                 (the body at the generic structure)
//!   rec(N; σ)        := [σ]_X                (lift)
//!   β(N; σ; W; c)    := |nat_c(σ)|,  nat_c(σ) : c[υ] ; [σ]_X ≡ c[σ]
//!   η(N; f)          := |f ◃ G ; ρ|,  G : [υ]_X ≡ 1_N   ((unit) at 1_υ)
//!   cone(N; σ; τ; h; c⃗) := |U⁻¹|,  U : [τ]_X ≡ [σ]_X ; h  ((unit) at the
//!                          composite morphism [σ] ; (h, c⃗) : υ → τ)
//!
//! nat_c is built by recursion on c: β of the first structure at an entry,
//! G at the projection, refl at a term that does not mention the binder,
//! and associators and whiskering at a composite or an identity. A body
//! whose maps have a source or target other than X or a fixed object is
//! refused (the reviewer's N-1); such bodies stay on the old former.

use crate::check::{Checker, R};
use crate::syntax::*;
use std::collections::HashMap;

/// A `Mu{…}` in the sheet's class elaborates as a first structure (slice 5,
/// the default); `KMU_LEGACY` turns the old former back on, for comparison
pub fn mu_sheet() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("KMU_LEGACY").is_err())
}

impl Checker {
    /// generic variables for the entries of a first signature (X first)
    pub(crate) fn mf_gens(&mut self, b: BrepId) -> R<Vec<VarId>> {
        if let Some(g) = self.mf_gen_vars.get(&b) {
            return Ok(g.clone());
        }
        let (last, es) = self.sig_entries(b)?;
        if last {
            return Err("the initial-model formers are for first structures".into());
        }
        let star = self.st.star;
        if es.is_empty() || es[0].ty != star || es[1..].iter().any(|e| e.ty == star) {
            return Err("the initial-model formers (slice 5): one carrier, first".into());
        }
        let names = self.st.brep_names.get(&b).cloned().unwrap_or_default();
        let mut vs: Vec<VarId> = vec![];
        let mut ts: Vec<TmId> = vec![];
        for (j, e) in es.iter().enumerate() {
            let ty = if e.ty == star { star } else { self.st.open_ty(e.ty, &ts) };
            let nm = names.get(j).cloned().unwrap_or(format!("^{}", j));
            let v = self.st.fresh_var(&nm, ty, Marks::default());
            vs.push(v);
            ts.push(self.st.var(v));
        }
        self.mf_gen_vars.insert(b, vs.clone());
        Ok(vs)
    }

    pub(crate) fn mf_gens_tm(&mut self, b: BrepId) -> R<Vec<TmId>> {
        let g = self.mf_gens(b)?;
        Ok(g.into_iter().map(|v| self.st.var(v)).collect())
    }

    /// a term over the generic variables, at the structure sg
    pub(crate) fn mf_inst(&mut self, b: BrepId, t: TmId, sg: &[TmId]) -> R<TmId> {
        let g = self.mf_gens(b)?;
        if g.len() != sg.len() {
            return Err("internal: mf_inst".into());
        }
        let m: HashMap<VarId, TmId> = g.iter().copied().zip(sg.iter().copied()).collect();
        Ok(self.st.subst_tm(t, &m, &mut HashMap::new()))
    }

    fn mf_lift(&mut self, b: BrepId, sg: &[TmId]) -> TmId {
        self.st.tm(Tm::Sg(SgK::Lift(0), b, sg.to_vec()))
    }

    /// Λ(W; c) := c[υ]
    pub(crate) fn mf_lam(&mut self, b: BrepId, w: TmId, c: TmId) -> R<TmId> {
        let ups = self.sig_upsilon(b)?;
        let t = self.mf_inst(b, c, &ups)?;
        let tt = self.infer(t)?;
        if let Ty::Arr(_, s, _) = self.st.tyd(tt).clone() {
            if s != w && self.st.ty_dim(tt) == 1 {
                return Err(format!("Λ: the body has source {}, expected {}", self.pp(s), self.pp(w)));
            }
        }
        Ok(t)
    }

    /// rec(N; σ) := [σ]_X
    pub(crate) fn mf_rec(&mut self, b: BrepId, sg: &[TmId]) -> R<TmId> {
        self.sig_structure(b, sg, "rec")?;
        Ok(self.mf_lift(b, sg))
    }

    // ---- ≡ coherences between composites of maps

    fn mf_head(&mut self, key: &str, build: &mut dyn FnMut(&mut Checker, &mut crate::grpd::Gen) -> R<TyId>) -> R<HeadId> {
        self.cone_gen_head(key, build)
    }

    fn ends3(&mut self, f: TmId) -> R<(TmId, TmId)> {
        let t = self.infer(f)?;
        let (_, x, y) = self.arr_parts(t, "a composite")?;
        Ok((x, y))
    }

    /// (f ; g) ; h ≡ f ; (g ; h)
    fn mf_as(&mut self, f: TmId, g: TmId, h: TmId) -> R<TmId> {
        let hd = self.mf_head("mf_as", &mut |ck, gn| {
            let s = ck.st.star;
            let x = gn.v(ck, "x", s);
            let y = gn.v(ck, "y", s);
            let ft = ck.st.arr(s, x, y);
            let f = gn.v(ck, "f", ft);
            let z = gn.v(ck, "z", s);
            let gt = ck.st.arr(s, y, z);
            let g = gn.v(ck, "g", gt);
            let w = gn.v(ck, "w", s);
            let ht = ck.st.arr(s, z, w);
            let h = gn.v(ck, "h", ht);
            let fg = ck.comp(f, g)?;
            let l = ck.comp(fg, h)?;
            let gh = ck.comp(g, h)?;
            let r = ck.comp(f, gh)?;
            let t = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(t, l, r)))
        })?;
        let (x, y) = self.ends3(f)?;
        let (_, z) = self.ends3(g)?;
        let (_, w) = self.ends3(h)?;
        self.coh_at(hd, vec![x, y, f, z, g, w, h])
    }

    /// f ; u ≡ f ; v from e : u ≡ v
    fn mf_wl(&mut self, f: TmId, e: TmId) -> R<TmId> {
        let hd = self.mf_head("mf_wl", &mut |ck, gn| {
            let s = ck.st.star;
            let x = gn.v(ck, "x", s);
            let y = gn.v(ck, "y", s);
            let ft = ck.st.arr(s, x, y);
            let f = gn.v(ck, "f", ft);
            let z = gn.v(ck, "z", s);
            let ut = ck.st.arr(s, y, z);
            let u = gn.v(ck, "u", ut);
            let v = gn.v(ck, "v", ut);
            let et = ck.st.ty(Ty::Eqv(ut, u, v));
            gn.v(ck, "e", et);
            let l = ck.comp(f, u)?;
            let r = ck.comp(f, v)?;
            let t = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(t, l, r)))
        })?;
        let (x, y) = self.ends3(f)?;
        let et = self.infer(e)?;
        let Ty::Eqv(ut, u, v) = self.st.tyd(et).clone() else { return Err("internal: mf_wl".into()) };
        let (_, _, z) = self.arr_parts(ut, "mf_wl")?;
        self.coh_at(hd, vec![x, y, f, z, u, v, e])
    }

    /// u ; h ≡ v ; h from e : u ≡ v
    fn mf_wr(&mut self, e: TmId, h: TmId) -> R<TmId> {
        let hd = self.mf_head("mf_wr", &mut |ck, gn| {
            let s = ck.st.star;
            let x = gn.v(ck, "x", s);
            let y = gn.v(ck, "y", s);
            let ut = ck.st.arr(s, x, y);
            let u = gn.v(ck, "u", ut);
            let v = gn.v(ck, "v", ut);
            let et = ck.st.ty(Ty::Eqv(ut, u, v));
            gn.v(ck, "e", et);
            let z = gn.v(ck, "z", s);
            let ht = ck.st.arr(s, y, z);
            let h = gn.v(ck, "h", ht);
            let l = ck.comp(u, h)?;
            let r = ck.comp(v, h)?;
            let t = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(t, l, r)))
        })?;
        let et = self.infer(e)?;
        let Ty::Eqv(ut, u, v) = self.st.tyd(et).clone() else { return Err("internal: mf_wr".into()) };
        let (_, x, y) = self.arr_parts(ut, "mf_wr")?;
        let (_, z) = self.ends3(h)?;
        self.coh_at(hd, vec![x, y, u, v, e, z, h])
    }

    /// f ; 1 ≡ f
    fn mf_ru(&mut self, f: TmId) -> R<TmId> {
        let hd = self.mf_head("mf_ru", &mut |ck, gn| {
            let s = ck.st.star;
            let x = gn.v(ck, "x", s);
            let y = gn.v(ck, "y", s);
            let ft = ck.st.arr(s, x, y);
            let f = gn.v(ck, "f", ft);
            let iy = ck.id(y)?;
            let l = ck.comp(f, iy)?;
            Ok(ck.st.ty(Ty::Eqv(ft, l, f)))
        })?;
        let (x, y) = self.ends3(f)?;
        self.coh_at(hd, vec![x, y, f])
    }

    fn mf_chain(&mut self, steps: Vec<TmId>) -> R<TmId> {
        let mut it = steps.into_iter();
        let mut cur = it.next().ok_or("internal: mf_chain")?;
        for s in it {
            cur = self.etr_any(cur, s)?;
        }
        Ok(cur)
    }

    fn eq_rhs_of(&mut self, k: TmId) -> R<TmId> {
        let t = self.infer(k)?;
        match self.st.tyd(t).clone() {
            Ty::Eqv(_, _, r) => Ok(r),
            _ => Err("internal: not an ≡".into()),
        }
    }

    fn mf_expect(&mut self, what: &str, k: TmId, l: TmId, r: TmId) -> R<()> {
        let t = self.infer(k)?;
        let Ty::Eqv(_, a, c) = self.st.tyd(t).clone() else { return Err(format!("internal: {}", what)) };
        if a != l || c != r {
            return Err(format!("internal: {}: built {} ≡ {}, expected {} ≡ {}", what, self.pp(a), self.pp(c), self.pp(l), self.pp(r)));
        }
        Ok(())
    }

    // ---- the cells of the first structure

    /// (unit) at C := ([τ]_X ≡ h_X), p := refl: [τ]_X ≡ k_X for a morphism
    /// k : υ → τ
    pub(crate) fn mf_unit(&mut self, b: BrepId, tau: &[TmId], k: &[TmId]) -> R<TmId> {
        let (_, es) = self.sig_entries(b)?;
        let n = es.len();
        if k.len() != n || tau.len() != n {
            return Err("internal: mf_unit".into());
        }
        let ups = self.sig_upsilon(b)?;
        self.sig_morphism(b, &ups, tau, k, "(unit) at a morphism out of υ")?;
        let mut hv: Vec<VarId> = vec![];
        let mut ht: Vec<TmId> = vec![];
        for j in 0..n {
            let ty = self.sig_mor_ty(b, &ups, tau, &ht, j)?;
            let v = self.st.fresh_var(&format!("h{}", j), ty, Marks::default());
            hv.push(v);
            ht.push(self.st.var(v));
        }
        let lift = self.mf_lift(b, tau);
        let lt = self.infer(lift)?;
        let body = self.st.ty(Ty::Eqv(lt, lift, ht[0]));
        let c = self.st.close_ty(body, &hv);
        let p = self.refl_any(lift)?;
        let mut a = tau.to_vec();
        a.extend_from_slice(k);
        a.push(p);
        let u = self.st.tm(Tm::Sg(SgK::Unit(c), b, a));
        self.infer(u)?;
        Ok(u)
    }

    /// G : [υ]_X ≡ 1_N, (unit) at the identity morphism
    pub(crate) fn mf_gen_id(&mut self, b: BrepId) -> R<TmId> {
        if let Some(&g) = self.mf_g_memo.get(&b) {
            return Ok(g);
        }
        let ups = self.sig_upsilon(b)?;
        let one = self.sig_id(b, &ups)?;
        let g = self.mf_unit(b, &ups, &one)?;
        self.mf_g_memo.insert(b, g);
        Ok(g)
    }

    /// p_j ; [σ]_X ≡ S_j([σ]_X) ; σ_j, from (lift) at j and (nat) at the
    /// lift (p_j := S_j(1) ; υ_j, the left side of a morphism's cell at j)
    fn mf_beta_p(&mut self, b: BrepId, sg: &[TmId], j: usize) -> R<TmId> {
        let n = self.sig_entries(b)?.1.len();
        let ups = self.sig_upsilon(b)?;
        let lifts: Vec<TmId> = (0..n).map(|k| self.st.tm(Tm::Sg(SgK::Lift(k as u32), b, sg.to_vec()))).collect();
        let d = self.cone_det_at(b, &ups, sg, &lifts, j, true)?;
        let ds = self.esym1(d)?;
        self.etr_any(ds, lifts[j])
    }

    /// β at an entry: υ_j ; [σ]_X ≡ S_j([σ]_X) ; σ_j
    pub(crate) fn mf_beta_entry(&mut self, b: BrepId, sg: &[TmId], j: usize) -> R<TmId> {
        let e = self.mf_beta_p(b, sg, j)?;
        let t = self.infer(e)?;
        let Ty::Eqv(_, l, _) = self.st.tyd(t).clone() else { return Err("internal: mf_beta_entry".into()) };
        let ups = self.sig_upsilon(b)?;
        let lift = self.mf_lift(b, sg);
        let want = self.comp(ups[j], lift)?;
        if l == want {
            return Ok(e);
        }
        // p_j = 1_N ; υ_j at a source X
        let id = self.id(ups[0])?;
        let p = self.comp(id, ups[j])?;
        let pl = self.comp(p, lift)?;
        if pl != l {
            return Err(format!("internal: β at an entry: left side {}", self.pp(l)));
        }
        let lu = self.cone_lueq(ups[j])?;
        let lus = self.esym1(lu)?;
        let pre = self.mf_wr(lus, lift)?;
        self.etr_any(pre, e)
    }

    /// nat_t(σ) : t[υ] ; T([σ]) ≡ S([σ]) ; t[σ] for t : S → T over the
    /// generic variables, S and T each X or a fixed object (a side that is
    /// a fixed object has no lift on it)
    pub(crate) fn mf_nat(&mut self, b: BrepId, sg: &[TmId], t: TmId) -> R<TmId> {
        let gens = self.mf_gens(b)?;
        let x = self.st.var(gens[0]);
        let ty = self.infer(t)?;
        let (base, s, tg) = self.arr_parts(ty, "a body of Λ")?;
        if base != self.st.star {
            return Err("nat: a body of Λ is a map (cells are slice 5's later part)".into());
        }
        if !self.st.mentions_var(t, &gens) {
            return self.refl_any(t);
        }
        let sx = s == x;
        let tx = tg == x;
        for (y, isx) in [(s, sx), (tg, tx)] {
            if !isx && self.st.mentions_var(y, &gens) {
                return Err(format!(
                    "nat: a body map with source or target {} (neither X nor a fixed object) is not on the sheet yet (review N-1)",
                    self.pp(y)
                ));
            }
        }
        let ups = self.sig_upsilon(b)?;
        let lift = self.mf_lift(b, sg);
        let tu = self.mf_inst(b, t, &ups)?;
        let ts = self.mf_inst(b, t, sg)?;
        let lhs = if tx { self.comp(tu, lift)? } else { tu };
        let rhs = if sx { self.comp(lift, ts)? } else { ts };
        let r = (|| -> R<TmId> {
            if let Tm::Var(v) = self.st.tmd(t).clone() {
                if let Some(j) = gens.iter().position(|&g| g == v) {
                    if j > 0 {
                        return self.mf_beta_entry(b, sg, j);
                    }
                }
                return Err("nat: a variable of the binder that is not an operation".into());
            }
            if let Tm::Sg(SgK::Lift(0), b2, a) = self.st.tmd(t).clone() {
                let gt: Vec<TmId> = gens.iter().map(|&v| self.st.var(v)).collect();
                if b2 == b && a == gt {
                    // the projection: [υ] ; [σ] ≡ 1 ; [σ] ≡ [σ]
                    let g = self.mf_gen_id(b)?;
                    let w = self.mf_wr(g, lift)?;
                    let l = self.cone_lueq(lift)?;
                    return self.etr_any(w, l);
                }
            }
            if let Tm::Coh(h, a) = self.st.tmd(t).clone() {
                if h == self.canon["comp0"] && a.len() == 5 {
                    let (m, f, g) = (a[1], a[2], a[4]);
                    return self.mf_nat_comp(b, sg, m, f, g, sx, tx, lift);
                }
                if h == self.canon["id0"] && a.len() == 1 && a[0] == x {
                    // 1 ; [σ] ≡ [σ] ≡ [σ] ; 1
                    let l = self.cone_lueq(lift)?;
                    let r = self.mf_ru(lift)?;
                    let rs = self.esym1(r)?;
                    return self.etr_any(l, rs);
                }
            }
            Err(format!("nat: the body {} is outside slice 5's grammar (entries, the projection, composites, identities)", self.pp(t)))
        })()?;
        self.mf_expect("nat", r, lhs, rhs)?;
        Ok(r)
    }

    #[allow(clippy::too_many_arguments)]
    fn mf_nat_comp(&mut self, b: BrepId, sg: &[TmId], m: TmId, f: TmId, g: TmId, sx: bool, tx: bool, lift: TmId) -> R<TmId> {
        let gens = self.mf_gens(b)?;
        let x = self.st.var(gens[0]);
        let mx = m == x;
        if !mx && self.st.mentions_var(m, &gens) {
            return Err(format!("nat: a composite through {} (neither X nor a fixed object) is not on the sheet yet (review N-1)", self.pp(m)));
        }
        let ups = self.sig_upsilon(b)?;
        let fu = self.mf_inst(b, f, &ups)?;
        let gu = self.mf_inst(b, g, &ups)?;
        let fs = self.mf_inst(b, f, sg)?;
        let gs = self.mf_inst(b, g, sg)?;
        let fm = self.st.mentions_var(f, &gens);
        let gm = self.st.mentions_var(g, &gens);
        let mut steps = vec![];
        if tx {
            steps.push(self.mf_as(fu, gu, lift)?);
        }
        if gm || tx {
            let ng = self.mf_nat(b, sg, g)?;
            steps.push(self.mf_wl(fu, ng)?);
        }
        let ngr = if mx { self.comp(lift, gs)? } else { gs };
        let _ = ngr;
        if mx {
            let a = self.mf_as(fu, lift, gs)?;
            steps.push(self.esym1(a)?);
        }
        if fm || mx {
            let nf = self.mf_nat(b, sg, f)?;
            steps.push(self.mf_wr(nf, gs)?);
        }
        if sx {
            let fs1 = fs;
            steps.push(self.mf_as(lift, fs1, gs)?);
        }
        if steps.is_empty() {
            let c = self.comp(fu, gu)?;
            return self.refl_any(c);
        }
        self.mf_chain(steps)
    }

    /// β(N; σ; W; c) := |nat_c(σ)| : Λ(W; c) ; rec(N; σ) → c[σ]
    pub(crate) fn mf_beta(&mut self, b: BrepId, sg: &[TmId], c: TmId, inv: bool) -> R<TmId> {
        self.sig_structure(b, sg, "β")?;
        let e = self.mf_nat(b, sg, c)?;
        let e = if inv { self.esym1(e)? } else { e };
        self.coh_abs(e)
    }

    /// η(N; f) := |f ◃ G ; ρ| : f ; [υ]_X → f
    pub(crate) fn mf_eta(&mut self, b: BrepId, f: TmId, inv: bool) -> R<TmId> {
        let g = self.mf_gen_id(b)?;
        let w = self.mf_wl(f, g)?;
        let r = self.mf_ru(f)?;
        let e = self.etr_any(w, r)?;
        let e = if inv { self.esym1(e)? } else { e };
        self.coh_abs(e)
    }

    /// cone(N; σ; τ; h; c⃗) : [σ]_X ; h → [τ]_X, from (unit) at the
    /// composite morphism [σ] ; (h, c⃗) : υ → τ (review N-2)
    pub(crate) fn mf_cone(&mut self, b: BrepId, sg: &[TmId], tau: &[TmId], h: TmId, cs: &[TmId], inv: bool) -> R<TmId> {
        let (_, es) = self.sig_entries(b)?;
        let n = es.len();
        if cs.len() + 1 != n {
            return Err("cone: one structure cell per operation of Δ".into());
        }
        self.sig_structure(b, sg, "cone")?;
        self.sig_structure(b, tau, "cone")?;
        let gens = self.mf_gens(b)?;
        let ups = self.sig_upsilon(b)?;
        let lift = self.mf_lift(b, sg);
        let kx = self.comp(lift, h)?;
        let mut k = vec![kx];
        for j in 1..n {
            // c_j as an ≡ : σ_j ; h ≡ τ_j, or σ_j ; h ≡ h ; τ_j
            let (ce, _) = self.inv_coh(cs[j - 1]).map_err(|e| format!("cone: structure cell {} must be invertible: {}", j, e))?;
            let d = self.cone_det_at(b, &ups, tau, &k, j, true)?;
            let p = {
                let t = self.infer(d)?;
                let Ty::Eqv(_, _, r) = self.st.tyd(t).clone() else { return Err("internal: cone det".into()) };
                // r = p_j ; k_X
                let Tm::Coh(_, a) = self.st.tmd(r).clone() else { return Err("internal: cone det".into()) };
                a[2]
            };
            let bp = self.mf_beta_p(b, sg, j)?; // p_j ; [σ] ≡ S([σ]) ; σ_j
            let a1 = self.mf_as(p, lift, h)?;
            let a1s = self.esym1(a1)?;
            let w1 = self.mf_wr(bp, h)?;
            let mut steps = vec![d, a1s, w1];
            let gt: Vec<TmId> = gens.iter().map(|&v| self.st.var(v)).collect();
            let opened = self.st.open_ty(es[j].ty, &gt);
            let (_, src, _) = self.arr_parts(opened, "cone")?;
            let x = self.st.var(gens[0]);
            if src == x {
                let a2 = self.mf_as(lift, sg[j], h)?;
                steps.push(a2);
                steps.push(self.mf_wl(lift, ce)?);
                let a3 = self.mf_as(lift, h, tau[j])?;
                steps.push(self.esym1(a3)?);
            } else if !self.st.mentions_var(src, &gens) {
                steps.push(ce);
            } else {
                return Err("cone: an operation whose source is neither X nor fixed is not on the sheet yet (review N-1)".into());
            }
            let kj = self.mf_chain(steps)?;
            let want = self.sig_mor_ty(b, &ups, tau, &k, j)?;
            let got = self.infer(kj)?;
            if got != want {
                return Err(format!("internal: cone: the morphism's cell {} has type {}, expected {}", j, self.pp_ty(got), self.pp_ty(want)));
            }
            k.push(kj);
        }
        let u = self.mf_unit(b, tau, &k)?; // [τ] ≡ [σ] ; h
        let _ = self.eq_rhs_of(u)?;
        let e = if inv { u } else { self.esym1(u)? };
        self.coh_abs(e)
    }

    /// etaTri(N; f; σ) : η(f) ▹ [σ]_X → β(N; σ; W; f ; π), one coherence
    /// over G generalised (u : N → N, G : u ≡ 1_N)
    pub(crate) fn mf_etatri(&mut self, b: BrepId, f: TmId, sg: &[TmId]) -> R<TmId> {
        self.sig_structure(b, sg, "etaTri")?;
        let hd = self.mf_head("mf_etatri", &mut |ck, gn| {
            let s = ck.st.star;
            let w = gn.v(ck, "W", s);
            let n = gn.v(ck, "N", s);
            let ft = ck.st.arr(s, w, n);
            let f = gn.v(ck, "f", ft);
            let ut = ck.st.arr(s, n, n);
            let u = gn.v(ck, "u", ut);
            let one = ck.id(n)?;
            let gt = ck.st.ty(Ty::Eqv(ut, u, one));
            let g = gn.v(ck, "G", gt);
            let a = gn.v(ck, "A", s);
            let lt = ck.st.arr(s, n, a);
            let l = gn.v(ck, "L", lt);
            let wl = ck.mf_wl(f, g)?;
            let ru = ck.mf_ru(f)?;
            let e1 = ck.etr_any(wl, ru)?;
            let eta = ck.coh_abs(e1)?;
            let lhs = ck.whisk_r(eta, l)?;
            let as_ = ck.mf_as(f, u, l)?;
            let wr = ck.mf_wr(g, l)?;
            let lu = ck.cone_lueq(l)?;
            let ng = ck.etr_any(wr, lu)?;
            let wl2 = ck.mf_wl(f, ng)?;
            let e2 = ck.etr_any(as_, wl2)?;
            let rhs = ck.coh_abs(e2)?;
            let t = ck.infer(lhs)?;
            Ok(ck.st.ty(Ty::Eqv(t, lhs, rhs)))
        })?;
        let ty = self.infer(f)?;
        let (_, w, nn) = self.arr_parts(ty, "etaTri")?;
        let ups = self.sig_upsilon(b)?;
        let lift_u = self.mf_lift(b, &ups);
        let g = self.mf_gen_id(b)?;
        let lift = self.mf_lift(b, sg);
        let lt = self.infer(lift)?;
        let (_, _, a) = self.arr_parts(lt, "etaTri")?;
        let e = self.coh_at(hd, vec![w, nn, f, lift_u, g, a, lift])?;
        self.coh_abs(e)
    }

    /// β on paths over a first structure: υ_j ; [σ]_X ⇒ S([σ]) ; σ_j, and
    /// [υ]_X ; [σ]_X ⇒ [σ]_X
    pub(crate) fn mf_path_redex(&mut self, l: TmId, r: TmId) -> Option<TmId> {
        let (Tm::Sg(k, b1, a1), Tm::Sg(SgK::Lift(0), b2, sg)) = (self.st.tmd(l).clone(), self.st.tmd(r).clone()) else { return None };
        if b1 != b2 || !matches!(self.st.breps.get(b1), Brep::Sig(false, _)) {
            return None;
        }
        let e = match k {
            SgK::Up(j) if a1.is_empty() => self.mf_beta_entry(b1, &sg, j as usize).ok()?,
            SgK::Lift(0) => {
                let ups = self.sig_upsilon(b1).ok()?;
                if a1 != ups {
                    return None;
                }
                let g = self.mf_gen_id(b1).ok()?;
                let lift = self.mf_lift(b1, &sg);
                let w = self.mf_wr(g, lift).ok()?;
                let lu = self.cone_lueq(lift).ok()?;
                self.etr_any(w, lu).ok()?
            }
            _ => return None,
        };
        Some(e)
    }
}
