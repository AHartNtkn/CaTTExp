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
        // p_j = q ; υ_j with q := 1_N (a source X) or S⟨1⟩ (a place S)
        let Tm::Coh(_, a) = self.st.tmd(l).clone() else { return Err("internal: β at an entry".into()) };
        let p = a[2];
        let Tm::Coh(_, pa) = self.st.tmd(p).clone() else { return Err("internal: β at an entry".into()) };
        let q = pa[2];
        let qt = self.infer(q)?;
        let (_, y, _) = self.arr_parts(qt, "β at an entry")?;
        let iy = self.id(y)?;
        let lu = self.cone_lueq(ups[j])?;
        let mut pre = self.esym1(lu)?; // υ_j ≡ 1 ; υ_j
        if q != iy {
            // q = S⟨1⟩, and (nat-β) : S⟨1⟩ ≡ 1
            let Tm::Sg(SgK::Nat(c), bj, na) = self.st.tmd(q).clone() else { return Err(format!("internal: β at an entry: {}", self.pp(q))) };
            let nb = self.st.tm(Tm::Sg(SgK::NatB(c), bj, vec![na[0], *na.last().unwrap()]));
            let nbs = self.esym1(nb)?;
            let w = self.mf_wr(nbs, ups[j])?;
            pre = self.etr_any(pre, w)?;
        }
        let pre = self.mf_wr(pre, lift)?;
        self.etr_any(pre, e)
    }

    /// S(h) : S(N) → S(A) for a place S over X (opened at the generic
    /// variables), the sheet's action 1_{S(N)}⟨h⟩ by (nat) over the carrier
    fn mf_act(&mut self, b: BrepId, y: TmId, h: TmId) -> R<TmId> {
        let gens = self.mf_gens(b)?;
        let ups = self.sig_upsilon(b)?;
        let ht = self.infer(h)?;
        let (_, _, a) = self.arr_parts(ht, "a source's action")?;
        let star = self.st.star;
        let tv = self.st.fresh_var("τ0", star, Marks::default());
        let tt = self.st.var(tv);
        let kty = self.sig_mor_ty(b, &ups, &[tt], &[], 0)?;
        let kv = self.st.fresh_var("h0", kty, Marks::default());
        let sub = |ck: &mut Checker, v: TmId| -> TmId {
            let m: HashMap<VarId, TmId> = [(gens[0], v)].into_iter().collect();
            ck.st.subst_tm(y, &m, &mut HashMap::new())
        };
        let xs = sub(self, ups[0]);
        let xt = sub(self, tt);
        let c = self.st.multi(vec![xs], xt);
        let cc = self.st.close_ty(c, &[tv, kv]);
        let bj = self.sig_prefix(b, 1)?;
        let ix = self.id(xs)?;
        let t = self.st.tm(Tm::Sg(SgK::Nat(cc), bj, vec![ups[0], a, h, ix]));
        self.infer(t)?;
        Ok(t)
    }

    /// (nat) over the carrier: from base : C′(N, 1_N), the cell C′(A, h)
    /// for h : N → A; C′ is built over (t, k : N → t)
    fn mf_carry(&mut self, b: BrepId, h: TmId, base: TmId, build: &mut dyn FnMut(&mut Checker, TmId, TmId) -> R<TyId>) -> R<TmId> {
        let ups = self.sig_upsilon(b)?;
        let ht = self.infer(h)?;
        let (_, _, a) = self.arr_parts(ht, "carry")?;
        let star = self.st.star;
        let tv = self.st.fresh_var("t0", star, Marks::default());
        let tt = self.st.var(tv);
        let kty = self.sig_mor_ty(b, &ups, &[tt], &[], 0)?;
        let kv = self.st.fresh_var("k0", kty, Marks::default());
        let kt = self.st.var(kv);
        let body = build(self, tt, kt)?;
        let c2 = self.st.close_ty(body, &[tv, kv]);
        let bj = self.sig_prefix(b, 1)?;
        let d = self.st.tm(Tm::Sg(SgK::Nat(c2), bj, vec![ups[0], a, h, base]));
        self.infer(d)?;
        Ok(d)
    }

    /// the legs of a cone place S over X: (its brep, the legs opened at the
    /// generic variables)
    fn mf_cone_place(&mut self, y: TmId) -> Option<(BrepId, Vec<TmId>)> {
        let Tm::Sg(SgK::Car(0), cb, a0) = self.st.tmd(y).clone() else { return None };
        if !a0.is_empty() {
            return None;
        }
        self.cone_legs(cb).map(|l| (cb, l))
    }

    /// S(h) ; π_k ≡ π_k ; ℓ_k(h) at a leg k of a cone place S (ℓ_k(h) := h
    /// at a leg X, nothing at a fixed leg)
    fn mf_act_leg(&mut self, b: BrepId, y: TmId, k: usize, h: TmId) -> R<TmId> {
        let gens = self.mf_gens(b)?;
        let x = self.st.var(gens[0]);
        let (cb, legs) = self.mf_cone_place(y).ok_or("internal: mf_act_leg")?;
        let lx = legs[k] == x;
        if !lx && self.st.mentions_var(legs[k], &gens) {
            return Err("a source whose cone has a leg other than X or a fixed object is not on the sheet yet (review N-1)".into());
        }
        let ups = self.sig_upsilon(b)?;
        let sub = |ck: &mut Checker, t: TmId, v: TmId| -> TmId {
            let m: HashMap<VarId, TmId> = [(gens[0], v)].into_iter().collect();
            ck.st.subst_tm(t, &m, &mut HashMap::new())
        };
        let yn = sub(self, y, ups[0]);
        let Tm::Sg(_, cbn, _) = self.st.tmd(yn).clone() else { unreachable!() };
        let _ = cb;
        let pin = self.st.tm(Tm::Sg(SgK::Up(k as u32 + 1), cbn, vec![]));
        // base at (N, 1): S⟨1⟩ ; π ≡ 1 ; π ≡ π (≡ π ; 1 at a leg X)
        let one = self.st.tm(Tm::Sg(SgK::Lift(0), b, vec![]));
        let _ = one;
        let id_n = self.id(ups[0])?;
        let s1 = self.mf_act(b, y, id_n)?;
        let Tm::Sg(SgK::Nat(c), bj, na) = self.st.tmd(s1).clone() else { unreachable!() };
        let nb = self.st.tm(Tm::Sg(SgK::NatB(c), bj, vec![na[0], *na.last().unwrap()]));
        let w = self.mf_wr(nb, pin)?;
        let lu = self.cone_lueq(pin)?;
        let mut base = self.etr_any(w, lu)?;
        if lx {
            let r = self.mf_ru(pin)?;
            let rs = self.esym1(r)?;
            base = self.etr_any(base, rs)?;
        }
        let yy = y;
        self.mf_carry(b, h, base, &mut |ck, t, kk| {
            let sk = ck.mf_act_at(b, yy, kk, t)?;
            let yt = {
                let m: HashMap<VarId, TmId> = [(gens[0], t)].into_iter().collect();
                ck.st.subst_tm(yy, &m, &mut HashMap::new())
            };
            let Tm::Sg(_, cbt, _) = ck.st.tmd(yt).clone() else { unreachable!() };
            let pit = ck.st.tm(Tm::Sg(SgK::Up(k as u32 + 1), cbt, vec![]));
            let l = ck.comp(sk, pit)?;
            let r = if lx { ck.comp(pin, kk)? } else { pin };
            let lt = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(lt, l, r)))
        })
    }

    /// mf_act with the target carrier given (for a variable map k : N → t)
    fn mf_act_at(&mut self, b: BrepId, y: TmId, h: TmId, _t: TmId) -> R<TmId> {
        self.mf_act(b, y, h)
    }

    /// the action of [σ] on a side Y of a body map: none at a fixed object,
    /// [σ] at X, S([σ]) at a place S over X
    fn mf_side(&mut self, b: BrepId, y: TmId, lift: TmId) -> R<Option<TmId>> {
        let gens = self.mf_gens(b)?;
        let x = self.st.var(gens[0]);
        if y == x {
            return Ok(Some(lift));
        }
        if !self.st.mentions_var(y, &gens) {
            return Ok(None);
        }
        if self.mf_cone_place(y).is_some() {
            return Ok(Some(self.mf_act(b, y, lift)?));
        }
        Err(format!(
            "nat: a body map with source or target {} (neither X, a fixed object nor a cone of these) is not on the sheet yet (review N-1)",
            self.pp(y)
        ))
    }

    /// nat_t(σ) : t[υ] ; T([σ]) ≡ S([σ]) ; t[σ] for t : S → T over the
    /// generic variables, S and T each X, a fixed object or a cone of these
    /// (a side that is a fixed object has no action on it)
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
        let ups = self.sig_upsilon(b)?;
        let lift = self.mf_lift(b, sg);
        let sa = self.mf_side(b, s, lift)?;
        let ta = self.mf_side(b, tg, lift)?;
        let tu = self.mf_inst(b, t, &ups)?;
        let ts = self.mf_inst(b, t, sg)?;
        let lhs = match ta { Some(a) => self.comp(tu, a)?, None => tu };
        let rhs = match sa { Some(a) => self.comp(a, ts)?, None => ts };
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
                if sa.is_none() && self.mf_cone_place(tg).is_some() {
                    return self.mf_nat_pair(b, sg, t, tg, &a, lift);
                }
            }
            if let Tm::Coh(h, a) = self.st.tmd(t).clone() {
                if h == self.canon["comp0"] && a.len() == 5 {
                    let (m, f, g) = (a[1], a[2], a[4]);
                    return self.mf_nat_comp(b, sg, m, f, g, sa, ta, lift);
                }
                if h == self.canon["id0"] && a.len() == 1 && a[0] == x {
                    // 1 ; [σ] ≡ [σ] ≡ [σ] ; 1
                    let l = self.cone_lueq(lift)?;
                    let r = self.mf_ru(lift)?;
                    let rs = self.esym1(r)?;
                    return self.etr_any(l, rs);
                }
            }
            Err(format!("nat: the body {} is outside slice 5's grammar (entries, the projection, composites, identities, pairings into a cone)", self.pp(t)))
        })()?;
        self.mf_expect("nat", r, lhs, rhs)?;
        Ok(r)
    }

    /// nat at a pairing c = [W; c⃗] into a cone place S: c[υ] ; S([σ]) ≡
    /// c[σ], by uniq at S(A) with e_k : c[υ] ; S([σ]) ; π_k ≡ c_k[σ]
    fn mf_nat_pair(&mut self, b: BrepId, sg: &[TmId], t: TmId, y: TmId, a: &[TmId], lift: TmId) -> R<TmId> {
        let gens = self.mf_gens(b)?;
        let x = self.st.var(gens[0]);
        let ups = self.sig_upsilon(b)?;
        let (_, legs) = self.mf_cone_place(y).ok_or("internal")?;
        let tu = self.mf_inst(b, t, &ups)?;
        let ts = self.mf_inst(b, t, sg)?;
        let Tm::Sg(_, cbu, au) = self.st.tmd(tu).clone() else { unreachable!() };
        let Tm::Sg(_, cbs, asg) = self.st.tmd(ts).clone() else { unreachable!() };
        let sl = self.mf_act(b, y, lift)?;
        let lhs = self.comp(tu, sl)?;
        let mut es = vec![];
        for k in 0..legs.len() {
            let piu = self.st.tm(Tm::Sg(SgK::Up(k as u32 + 1), cbu, vec![]));
            let pis = self.st.tm(Tm::Sg(SgK::Up(k as u32 + 1), cbs, vec![]));
            let lx = legs[k] == x;
            let mut steps = vec![self.mf_as(tu, sl, pis)?];
            let al = self.mf_act_leg(b, y, k, lift)?;
            steps.push(self.mf_wl(tu, al)?);
            let bu = self.cone_beta_eq(cbu, &au, k + 1)?; // [c⃗[υ]] ; π_k ≡ c_k[υ]
            if lx {
                let a2 = self.mf_as(tu, piu, lift)?;
                steps.push(self.esym1(a2)?);
                steps.push(self.mf_wr(bu, lift)?);
            } else {
                steps.push(bu);
            }
            steps.push(self.mf_nat(b, sg, a[k + 1])?);
            es.push(self.mf_chain(steps)?);
        }
        let u = self.cone_uniq(cbs, &asg, lhs, &es)?; // [c⃗[σ]] ≡ lhs
        let _ = ts;
        self.esym1(u)
    }

    #[allow(clippy::too_many_arguments)]
    fn mf_nat_comp(&mut self, b: BrepId, sg: &[TmId], m: TmId, f: TmId, g: TmId, sa: Option<TmId>, ta: Option<TmId>, lift: TmId) -> R<TmId> {
        let gens = self.mf_gens(b)?;
        let ma = self.mf_side(b, m, lift)?;
        let ups = self.sig_upsilon(b)?;
        let fu = self.mf_inst(b, f, &ups)?;
        let gu = self.mf_inst(b, g, &ups)?;
        let fs = self.mf_inst(b, f, sg)?;
        let gs = self.mf_inst(b, g, sg)?;
        let fm = self.st.mentions_var(f, &gens);
        let gm = self.st.mentions_var(g, &gens);
        let mut steps = vec![];
        if let Some(t) = ta {
            steps.push(self.mf_as(fu, gu, t)?);
        }
        if gm || ta.is_some() {
            let ng = self.mf_nat(b, sg, g)?;
            steps.push(self.mf_wl(fu, ng)?);
        }
        if let Some(mm) = ma {
            let a = self.mf_as(fu, mm, gs)?;
            steps.push(self.esym1(a)?);
        }
        if fm || ma.is_some() {
            let nf = self.mf_nat(b, sg, f)?;
            steps.push(self.mf_wr(nf, gs)?);
        }
        if let Some(s) = sa {
            steps.push(self.mf_as(s, fs, gs)?);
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
            } else if self.mf_cone_place(src).is_some() {
                // a cone place S: c_e : σ_e ; h ≡ q ; τ_e with q the user's S(h)
                let sl = self.mf_act(b, src, lift)?;
                steps.push(self.mf_as(sl, sg[j], h)?);
                steps.push(self.mf_wl(sl, ce)?);
                let cet = self.infer(ce)?;
                let Ty::Eqv(_, _, cr) = self.st.tyd(cet).clone() else { return Err("internal: cone".into()) };
                let Tm::Coh(_, cra) = self.st.tmd(cr).clone() else { return Err("cone: a structure cell's target must be S(h) ; τ_e".into()) };
                let q = cra[2];
                let a3 = self.mf_as(sl, q, tau[j])?;
                steps.push(self.esym1(a3)?);
                let e = self.mf_act_comp(b, src, lift, h, q)?;
                steps.push(self.mf_wr(e, tau[j])?);
            } else {
                return Err("cone: an operation whose source is neither X, fixed nor a cone of these is not on the sheet yet (review N-1)".into());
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

    /// two maps u, v into a cone are ≡ when their legs are: eu_k : u ; π_k
    /// ≡ w_k and ev_k : v ; π_k ≡ w_k give u ≡ v (uniq twice)
    fn mf_cone_ext(&mut self, cb: BrepId, u: TmId, v: TmId, w: &[TmId], eu: &[TmId], ev: &[TmId]) -> R<TmId> {
        let ut = self.infer(u)?;
        let (_, src, _) = self.arr_parts(ut, "a map into a cone")?;
        let mut sg = vec![src];
        sg.extend_from_slice(w);
        let uu = self.cone_uniq(cb, &sg, u, eu)?; // [w⃗] ≡ u
        let uv = self.cone_uniq(cb, &sg, v, ev)?; // [w⃗] ≡ v
        let s = self.esym1(uu)?;
        self.etr_any(s, uv)
    }

    /// S([σ]) ; q ≡ S([σ] ; h) for the user's action q : S(A) → S(B) of a
    /// cone place S on h (a pairing whose legs are π_k ; h, or π_k at a
    /// fixed leg)
    fn mf_act_comp(&mut self, b: BrepId, y: TmId, lift: TmId, h: TmId, q: TmId) -> R<TmId> {
        let gens = self.mf_gens(b)?;
        let x = self.st.var(gens[0]);
        let (_, legs) = self.mf_cone_place(y).ok_or("internal")?;
        let Tm::Sg(SgK::Lift(0), cbb, qa) = self.st.tmd(q).clone() else {
            return Err(format!("cone: the action of a cone source must be written as a pairing, got {}", self.pp(q)));
        };
        let ups = self.sig_upsilon(b)?;
        let sub = |ck: &mut Checker, t: TmId, v: TmId| -> TmId {
            let m: HashMap<VarId, TmId> = [(gens[0], v)].into_iter().collect();
            ck.st.subst_tm(t, &m, &mut HashMap::new())
        };
        let yn = sub(self, y, ups[0]);
        let Tm::Sg(_, cbn, _) = self.st.tmd(yn).clone() else { unreachable!() };
        let qt = self.infer(q)?;
        let (_, ya, _) = self.arr_parts(qt, "cone")?;
        let Tm::Sg(_, cba, _) = self.st.tmd(ya).clone() else { return Err("internal: cone".into()) };
        let sl = self.mf_act(b, y, lift)?;
        let lh = self.comp(lift, h)?;
        let slh = self.mf_act(b, y, lh)?;
        let u = self.comp(sl, q)?;
        let (mut w, mut eu, mut ev) = (vec![], vec![], vec![]);
        for k in 0..legs.len() {
            let lx = legs[k] == x;
            let pin = self.st.tm(Tm::Sg(SgK::Up(k as u32 + 1), cbn, vec![]));
            let pia = self.st.tm(Tm::Sg(SgK::Up(k as u32 + 1), cba, vec![]));
            let pib = self.st.tm(Tm::Sg(SgK::Up(k as u32 + 1), cbb, vec![]));
            let want_qk = if lx { self.comp(pia, h)? } else { pia };
            if qa[k + 1] != want_qk {
                return Err(format!("cone: the action of a cone source has leg {}, expected {}", self.pp(qa[k + 1]), self.pp(want_qk)));
            }
            let bq = self.cone_beta_eq(cbb, &qa, k + 1)?; // q ; π_k ≡ q_k
            let mut st = vec![self.mf_as(sl, q, pib)?, self.mf_wl(sl, bq)?];
            let al = self.mf_act_leg(b, y, k, lift)?; // S(L) ; π_k ≡ π_k ; L (or π_k)
            if lx {
                let a1 = self.mf_as(sl, pia, h)?;
                st.push(self.esym1(a1)?);
                st.push(self.mf_wr(al, h)?);
                st.push(self.mf_as(pin, lift, h)?);
                w.push(self.comp(pin, lh)?);
            } else {
                st.push(al);
                w.push(pin);
            }
            eu.push(self.mf_chain(st)?);
            ev.push(self.mf_act_leg(b, y, k, lh)?);
        }
        self.mf_cone_ext(cbb, u, slh, &w, &eu, &ev)
    }

    /// LamC(N; W; γ): the ends of γ at υ are maps out of the apex W (review W-1)
    pub(crate) fn mf_lamc_apex(&mut self, w: TmId, ty: TyId) -> R<()> {
        let mut t = ty;
        loop {
            match self.st.tyd(t).clone() {
                Ty::Arr(base, s, _) | Ty::Eqv(base, s, _) => {
                    if base == self.st.star {
                        if s != w {
                            return Err(format!("Λ on cells: the ends are maps out of {}, not out of the apex {}", self.pp(s), self.pp(w)));
                        }
                        return Ok(());
                    }
                    t = base;
                }
                _ => return Err("Λ on cells: the body is a cell between maps".into()),
            }
        }
    }
}
