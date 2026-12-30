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
use crate::fxmap::{HashMap, New};

impl Checker {
    /// generic variables for the entries of a first signature (X first)
    pub(crate) fn mf_gens(&mut self, b: StructureId) -> R<Vec<VarId>> {
        if let Some(g) = self.mf_gen_vars.get(&b) {
            return Ok(g.clone());
        }
        let (last, es) = self.sig_entries(b)?;
        if last {
            return Err("the initial-model formers are for first structures".into());
        }
        let star = self.st.star;
        if es.is_empty() || es[0].ty != star || es[1..].iter().any(|e| e.ty == star) {
            return Err("the initial-model formers: one carrier, first".into());
        }
        let names = self.st.structure_names.get(&b).cloned().unwrap_or_default();
        let mut vs: Vec<VarId> = vec![];
        let mut ts: Vec<TmId> = vec![];
        for (j, e) in es.iter().enumerate() {
            let ty = if e.ty == star { star } else { self.st.open_ty(e.ty, &ts) };
            let nm = names.get(j).cloned().unwrap_or(format!("^{}", j));
            let v = self.st.fresh_var(&nm, ty);
            vs.push(v);
            ts.push(self.st.var(v));
        }
        self.mf_gen_vars.insert(b, vs.clone());
        Ok(vs)
    }

    pub(crate) fn mf_gens_tm(&mut self, b: StructureId) -> R<Vec<TmId>> {
        let g = self.mf_gens(b)?;
        Ok(g.into_iter().map(|v| self.st.var(v)).collect())
    }

    /// a term over the generic variables, at the structure sg
    pub(crate) fn mf_inst(&mut self, b: StructureId, t: TmId, sg: &[TmId]) -> R<TmId> {
        let g = self.mf_gens(b)?;
        if g.len() != sg.len() {
            return Err("internal: mf_inst".into());
        }
        let m: HashMap<VarId, TmId> = g.iter().copied().zip(sg.iter().copied()).collect();
        Ok(self.st.subst_tm(t, &m, &mut HashMap::new()))
    }

    pub(crate) fn mf_lift(&mut self, b: StructureId, sg: &[TmId]) -> TmId {
        self.st.tm(Tm::Sg(SgK::Lift(0), b, sg.to_vec()))
    }

    /// Λ(W; c) := c[υ]
    pub(crate) fn mf_lam(&mut self, b: StructureId, w: TmId, c: TmId) -> R<TmId> {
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
    pub(crate) fn mf_rec(&mut self, b: StructureId, sg: &[TmId]) -> R<TmId> {
        self.sig_structure(b, sg, "rec")?;
        Ok(self.mf_lift(b, sg))
    }

    // ---- ≡ coherences between composites of maps

    pub(crate) fn mf_head(&mut self, key: &str, build: &mut dyn FnMut(&mut Checker, &mut crate::grpd::Gen) -> R<TyId>) -> R<HeadId> {
        self.cone_gen_head(key, build)
    }

    pub(crate) fn ends3(&mut self, f: TmId) -> R<(TmId, TmId)> {
        let t = self.infer(f)?;
        let (_, x, y) = self.arr_parts(t, "a composite")?;
        Ok((x, y))
    }

    /// (f ; g) ; h ≡ f ; (g ; h)
    pub(crate) fn mf_as(&mut self, f: TmId, g: TmId, h: TmId) -> R<TmId> {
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
    pub(crate) fn mf_wl(&mut self, f: TmId, e: TmId) -> R<TmId> {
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
    pub(crate) fn mf_wr(&mut self, e: TmId, h: TmId) -> R<TmId> {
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
    pub(crate) fn mf_ru(&mut self, f: TmId) -> R<TmId> {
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

    pub(crate) fn mf_chain(&mut self, steps: Vec<TmId>) -> R<TmId> {
        let mut it = steps.into_iter();
        let mut cur = it.next().ok_or("internal: mf_chain")?;
        for s in it {
            cur = self.mf_etr(cur, s)?;
        }
        Ok(cur)
    }

    /// etr and esym at any type (cells of type ≡ between cells too)
    pub(crate) fn mf_etr(&mut self, k: TmId, l: TmId) -> R<TmId> {
        match self.etr_any(k, l) {
            Ok(t) => Ok(t),
            Err(_) => self.cone_etr(k, l),
        }
    }
    pub(crate) fn mf_esym(&mut self, k: TmId) -> R<TmId> {
        match self.esym1(k) {
            Ok(t) => Ok(t),
            Err(_) => self.cone_esym(k),
        }
    }

    pub(crate) fn eq_rhs_of(&mut self, k: TmId) -> R<TmId> {
        let t = self.infer(k)?;
        match self.st.tyd(t).clone() {
            Ty::Eqv(_, _, r) => Ok(r),
            _ => Err("internal: not an ≡".into()),
        }
    }

    pub(crate) fn mf_expect(&mut self, what: &str, k: TmId, l: TmId, r: TmId) -> R<()> {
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
    pub(crate) fn mf_unit(&mut self, b: StructureId, tau: &[TmId], k: &[TmId]) -> R<TmId> {
        let (_, es) = self.sig_entries(b)?;
        let n = es.len();
        if k.len() != n || tau.len() != n {
            return Err("internal: mf_unit".into());
        }
        let ups = self.sig_upsilon(b)?;
        self.sig_morphism(b, &ups, tau, k, "(con) at (lift) at a morphism out of υ")?;
        let mut hv: Vec<VarId> = vec![];
        let mut ht: Vec<TmId> = vec![];
        for j in 0..n {
            let ty = self.sig_mor_ty(b, &ups, tau, &ht, j)?;
            let v = self.st.fresh_var(&format!("h{}", j), ty);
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
    pub(crate) fn mf_gen_id(&mut self, b: StructureId) -> R<TmId> {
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
    pub(crate) fn mf_beta_p(&mut self, b: StructureId, sg: &[TmId], j: usize) -> R<TmId> {
        let n = self.sig_entries(b)?.1.len();
        let ups = self.sig_upsilon(b)?;
        let lifts: Vec<TmId> = (0..n).map(|k| self.st.tm(Tm::Sg(SgK::Lift(k as u32), b, sg.to_vec()))).collect();
        let d = self.cone_det_at(b, &ups, sg, &lifts, j, true)?;
        let ds = self.esym1(d)?;
        self.etr_any(ds, lifts[j])
    }

    /// β at an entry: υ_j ; [σ]_X ≡ S_j([σ]_X) ; σ_j
    pub(crate) fn mf_beta_entry(&mut self, b: StructureId, sg: &[TmId], j: usize) -> R<TmId> {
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
    pub(crate) fn mf_act(&mut self, b: StructureId, y: TmId, h: TmId) -> R<TmId> {
        let gens = self.mf_gens(b)?;
        let ups = self.sig_upsilon(b)?;
        let ht = self.infer(h)?;
        let (_, _, a) = self.arr_parts(ht, "a source's action")?;
        let star = self.st.star;
        let tv = self.st.fresh_var("τ0", star);
        let tt = self.st.var(tv);
        let kty = self.sig_mor_ty(b, &ups, &[tt], &[], 0)?;
        let kv = self.st.fresh_var("h0", kty);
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
    pub(crate) fn mf_carry(&mut self, b: StructureId, h: TmId, base: TmId, build: &mut dyn FnMut(&mut Checker, TmId, TmId) -> R<TyId>) -> R<TmId> {
        let ups = self.sig_upsilon(b)?;
        let ht = self.infer(h)?;
        let (_, _, a) = self.arr_parts(ht, "carry")?;
        let star = self.st.star;
        let tv = self.st.fresh_var("t0", star);
        let tt = self.st.var(tv);
        let kty = self.sig_mor_ty(b, &ups, &[tt], &[], 0)?;
        let kv = self.st.fresh_var("k0", kty);
        let kt = self.st.var(kv);
        let body = build(self, tt, kt)?;
        let c2 = self.st.close_ty(body, &[tv, kv]);
        let bj = self.sig_prefix(b, 1)?;
        let d = self.st.tm(Tm::Sg(SgK::Nat(c2), bj, vec![ups[0], a, h, base]));
        self.infer(d)?;
        Ok(d)
    }

    /// the legs of a cone place S over X: (its structure, the legs opened at the
    /// generic variables)
    pub(crate) fn mf_cone_place(&mut self, y: TmId) -> Option<(StructureId, Vec<TmId>)> {
        let Tm::Sg(SgK::Car(0), cb, a0) = self.st.tmd(y).clone() else { return None };
        if !a0.is_empty() {
            return None;
        }
        self.cone_legs(cb).map(|l| (cb, l))
    }

    /// S(h) ; π_k ≡ π_k ; ℓ_k(h) at a leg k of a cone place S (ℓ_k(h) := h
    /// at a leg X, nothing at a fixed leg)
    pub(crate) fn mf_act_leg(&mut self, b: StructureId, y: TmId, k: usize, h: TmId) -> R<TmId> {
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
    pub(crate) fn mf_act_at(&mut self, b: StructureId, y: TmId, h: TmId, _t: TmId) -> R<TmId> {
        self.mf_act(b, y, h)
    }

    /// the action of [σ] on a side Y of a body map: none at a fixed object,
    /// [σ] at X, S([σ]) at a place S over X
    pub(crate) fn mf_side(&mut self, b: StructureId, y: TmId, lift: TmId) -> R<Option<TmId>> {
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
    pub(crate) fn mf_nat(&mut self, b: StructureId, sg: &[TmId], t: TmId) -> R<TmId> {
        let gens = self.mf_gens(b)?;
        let x = self.st.var(gens[0]);
        let ty = self.infer(t)?;
        let (base, s, tg) = self.arr_parts(ty, "a body of Λ")?;
        if base != self.st.star {
            return Err("nat: a body of Λ is a map (β on a cell is betaC)".into());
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
            if let Tm::MM(Mm::Comp, a) = self.st.tmd(t).clone() {
                if let Tm::Var(v) = self.st.tmd(a[0]).clone() {
                    if let Some(j) = gens.iter().position(|&g| g == v) {
                        if j > 0 && sa.is_none() && ta.is_some() {
                            return self.mf_nat_mcomp(b, sg, j, &a[1..], lift);
                        }
                    }
                }
            }
            Err(format!("nat: the body {} is outside the grammar (entries, the projection, composites, identities, pairings into a cone, substitutions into a multimap entry)", self.pp(t)))
        })()?;
        self.mf_expect("nat", r, lhs, rhs)?;
        Ok(r)
    }

    /// nat at a pairing c = [W; c⃗] into a cone place S: c[υ] ; S([σ]) ≡
    /// c[σ], by uniq at S(A) with e_k : c[υ] ; S([σ]) ; π_k ≡ c_k[σ]
    pub(crate) fn mf_nat_pair(&mut self, b: StructureId, sg: &[TmId], t: TmId, y: TmId, a: &[TmId], lift: TmId) -> R<TmId> {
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

    /// nat at a substitution e(f⃗) into a multimap entry e : (S⃗ ▸ X), for an
    /// apex that does not mention X: with s_i := [σ] at a source X (none at a
    /// fixed one), L := [σ]_X and an empty slot left alone,
    /// L(υ_e(f⃗[υ])) ≡ (L ∘ υ_e(1⃗))(f⃗[υ]) by a coherence, L ∘ υ_e(1⃗) ≡ σ_e(s⃗)
    /// by β at e, and σ_e(s⃗)(f⃗[υ]) ≡ σ_e(f⃗[σ]) by nat of each f_i
    pub(crate) fn mf_nat_mcomp(&mut self, b: StructureId, sg: &[TmId], j: usize, fs: &[TmId], lift: TmId) -> R<TmId> {
        let ups = self.sig_upsilon(b)?;
        let gens = self.mf_gens(b)?;
        let x = self.st.var(gens[0]);
        let (srcs, _) = {
            let v = self.st.var(gens[j]);
            let vt = self.infer(v)?;
            self.op_parts(vt).ok_or("nat: an entry with inputs")?
        };
        if srcs.len() != fs.len() {
            return Err("nat: a substitution fills each input of the entry".into());
        }
        // e0 : L ∘ p_e ≡ σ_e(s⃗), p_e = υ_e(1⃗)
        let e0 = self.mf_beta_p(b, sg, j)?;
        // per input: (moves with X, an argument stands there)
        let mut kind = vec![];
        for (&s, &f) in srcs.iter().zip(fs) {
            if s != x && self.st.mentions_var(s, &gens) {
                return Err("nat: an input of a multimap entry that is neither X nor fixed".into());
            }
            if s == x && self.is_slot(f) {
                return Err("nat: the apex mentions X".into());
            }
            kind.push((s == x, !self.is_slot(f)));
        }
        let n = srcs.len();
        let (n0, a) = (ups[0], sg[0]);
        let (mut fu, mut fsg, mut nf, mut ins) = (vec![], vec![], vec![], vec![]);
        for (i, &f) in fs.iter().enumerate() {
            fu.push(self.mf_inst(b, f, &ups)?);
            fsg.push(self.mf_inst(b, f, sg)?);
            if !kind[i].1 {
                nf.push(None);
                ins.push(vec![]);
                continue;
            }
            let ft = self.infer(fu[i])?;
            ins.push(self.op_parts(ft).ok_or("nat: an argument is a map")?.0);
            nf.push(if kind[i].0 { Some(self.mf_nat(b, sg, f)?) } else { None });
        }
        let key = format!("mf_nm{:?}_{:?}", kind, ins.iter().map(|v| v.len()).collect::<Vec<_>>());
        let star = self.st.star;
        // step 1, a coherence: the objects, f⃗, u and L are free
        let kd = kind.clone();
        let il: Vec<usize> = ins.iter().map(|v| v.len()).collect();
        let h1 = self.mf_head(&(key.clone() + "a"), &mut |ck, g| {
            let (mut ys, mut args, mut ones) = (vec![], vec![], vec![]);
            for i in 0..n {
                let vs = if kd[i].1 { ck.objs_n(g, il[i], "V") } else { vec![] };
                let y = g.v(ck, "Y", star);
                args.push(if kd[i].1 {
                    let ft = ck.st.multi(vs, y);
                    g.v(ck, "f", ft)
                } else {
                    ck.slot(y)?
                });
                ones.push(if kd[i].0 { ck.id(y)? } else { ck.slot(y)? });
                ys.push(y);
            }
            let nn = g.v(ck, "N", star);
            let ut = ck.st.multi(ys, nn);
            let u = g.v(ck, "u", ut);
            let a = g.v(ck, "A", star);
            let lt = ck.st.arr(star, nn, a);
            let l = g.v(ck, "L", lt);
            let uf = ck.mcomp_canon([vec![u], args.clone()].concat())?;
            let lhs = ck.mcomp_canon(vec![l, uf])?;
            let p = ck.mcomp_canon([vec![u], ones].concat())?;
            let lp = ck.mcomp_canon(vec![l, p])?;
            let rhs = ck.mcomp_canon([vec![lp], args].concat())?;
            let t = ck.infer(lhs)?;
            Ok(ck.st.ty(Ty::Eqv(t, lhs, rhs)))
        })?;
        let mut a1 = vec![];
        for i in 0..n {
            if kind[i].1 {
                a1.extend(ins[i].iter().copied());
            }
            a1.push(if kind[i].0 { n0 } else { srcs[i] });
            if kind[i].1 {
                a1.push(fu[i]);
            }
        }
        a1.extend([n0, ups[j], a, lift]);
        let s1 = self.coh_at(h1, a1)?;
        // step 2: e0 with f⃗[υ] put in
        let e0t = self.infer(e0)?;
        let Ty::Eqv(_, el, er) = self.st.tyd(e0t).clone() else { return Err("internal: nat at a multimap entry".into()) };
        let h2 = self.mf_head(&(key.clone() + "b"), &mut |ck, g| {
            let (mut ys, mut args) = (vec![], vec![]);
            for i in 0..n {
                let vs = if kd[i].1 { ck.objs_n(g, il[i], "V") } else { vec![] };
                let y = g.v(ck, "Y", star);
                args.push(if kd[i].1 {
                    let ft = ck.st.multi(vs, y);
                    g.v(ck, "f", ft)
                } else {
                    ck.slot(y)?
                });
                ys.push(y);
            }
            let a = g.v(ck, "A", star);
            let mt = ck.st.multi(ys, a);
            let k = g.v(ck, "k", mt);
            let k2 = g.v(ck, "l", mt);
            let et = ck.st.ty(Ty::Eqv(mt, k, k2));
            g.v(ck, "e", et);
            let lhs = ck.mcomp_canon([vec![k], args.clone()].concat())?;
            let rhs = ck.mcomp_canon([vec![k2], args].concat())?;
            let t = ck.infer(lhs)?;
            Ok(ck.st.ty(Ty::Eqv(t, lhs, rhs)))
        })?;
        let mut a2 = vec![];
        for i in 0..n {
            if kind[i].1 {
                a2.extend(ins[i].iter().copied());
            }
            a2.push(if kind[i].0 { n0 } else { srcs[i] });
            if kind[i].1 {
                a2.push(fu[i]);
            }
        }
        a2.extend([a, el, er, e0]);
        let s2 = self.coh_at(h2, a2)?;
        // step 3: w(s⃗)(f⃗) ≡ w(g⃗), from f_i ; s_i ≡ g_i where s_i stands
        let h3 = self.mf_head(&(key + "c"), &mut |ck, g| {
            let (mut zs, mut args, mut ss, mut gs) = (vec![], vec![], vec![], vec![]);
            for i in 0..n {
                let vs = if kd[i].1 { ck.objs_n(g, il[i], "V") } else { vec![] };
                let y = g.v(ck, "Y", star);
                let f = if kd[i].1 {
                    let ft = ck.st.multi(vs.clone(), y);
                    g.v(ck, "f", ft)
                } else {
                    ck.slot(y)?
                };
                args.push(f);
                if kd[i].0 {
                    let z = g.v(ck, "Z", star);
                    let st = ck.st.arr(star, y, z);
                    let s = g.v(ck, "s", st);
                    let gt = ck.st.multi(vs, z);
                    let gi = g.v(ck, "g", gt);
                    let c = ck.mcomp_canon(vec![s, f])?;
                    let nt = ck.st.ty(Ty::Eqv(gt, c, gi));
                    g.v(ck, "n", nt);
                    ss.push(s);
                    gs.push(gi);
                    zs.push(z);
                } else {
                    ss.push(ck.slot(y)?);
                    gs.push(f);
                    zs.push(y);
                }
            }
            let a = g.v(ck, "A", star);
            let wt = ck.st.multi(zs, a);
            let w = g.v(ck, "w", wt);
            let ws = ck.mcomp_canon([vec![w], ss].concat())?;
            let lhs = ck.mcomp_canon([vec![ws], args].concat())?;
            let rhs = ck.mcomp_canon([vec![w], gs].concat())?;
            let t = ck.infer(lhs)?;
            Ok(ck.st.ty(Ty::Eqv(t, lhs, rhs)))
        })?;
        let mut a3 = vec![];
        for i in 0..n {
            if kind[i].1 {
                a3.extend(ins[i].iter().copied());
            }
            a3.push(if kind[i].0 { n0 } else { srcs[i] });
            if kind[i].1 {
                a3.push(fu[i]);
            }
            if let Some(e) = nf[i] {
                a3.extend([a, lift, fsg[i], e]);
            }
        }
        a3.extend([a, sg[j]]);
        let s3 = self.coh_at(h3, a3)?;
        self.mf_chain(vec![s1, s2, s3])
    }

    /// β on the identity cell of a body c: (1_{Λc} ▹ [σ]) ; β → β ; 1_{c[σ]},
    /// one coherence over e : m ; L ≡ m′ (e = nat_c(σ))
    pub(crate) fn mf_betac_id(&mut self, b: StructureId, sg: &[TmId], c: TmId, inv: bool) -> R<TmId> {
        self.sig_structure(b, sg, "betaC")?;
        let e = self.mf_nat(b, sg, c)?;
        let ups = self.sig_upsilon(b)?;
        let m = self.mf_inst(b, c, &ups)?;
        let m2 = self.mf_inst(b, c, sg)?;
        let lift = self.mf_lift(b, sg);
        let mt = self.infer(m)?;
        let (ins, y) = self.op_parts(mt).ok_or("betaC: a cell between maps")?;
        let n = ins.len();
        let hd = self.mf_head(&format!("mf_bcid{}", n), &mut |ck, g| {
            let vs = ck.objs_n(g, n, "V");
            let y = g.v(ck, "Y", ck.st.star);
            let mt = ck.st.multi(vs.clone(), y);
            let m = g.v(ck, "m", mt);
            let z = g.v(ck, "Z", ck.st.star);
            let lt = ck.st.arr(ck.st.star, y, z);
            let l = g.v(ck, "L", lt);
            let m2t = ck.st.multi(vs, z);
            let m2 = g.v(ck, "k", m2t);
            let ml = ck.comp(m, l)?;
            let et = ck.st.ty(Ty::Eqv(m2t, ml, m2));
            let e = g.v(ck, "e", et);
            let i = ck.id(m)?;
            let w = ck.whisk_r(i, l)?;
            let ab = ck.coh_abs(e)?;
            let lhs = ck.comp(w, ab)?;
            let i2 = ck.id(m2)?;
            let rhs = ck.comp(ab, i2)?;
            let t = ck.infer(lhs)?;
            Ok(ck.st.ty(Ty::Eqv(t, lhs, rhs)))
        })?;
        let mut a = ins;
        a.extend([y, m, sg[0], lift, m2, e]);
        let r = self.coh_at(hd, a)?;
        let r = if inv { self.mf_esym(r)? } else { r };
        self.coh_abs(r)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn mf_nat_comp(&mut self, b: StructureId, sg: &[TmId], m: TmId, f: TmId, g: TmId, sa: Option<TmId>, ta: Option<TmId>, lift: TmId) -> R<TmId> {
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
    pub(crate) fn mf_beta(&mut self, b: StructureId, sg: &[TmId], c: TmId, inv: bool) -> R<TmId> {
        self.sig_structure(b, sg, "β")?;
        let e = self.mf_nat(b, sg, c)?;
        let e = if inv { self.esym1(e)? } else { e };
        self.coh_abs(e)
    }

    /// η(N; f) := |f ◃ G ; ρ| : f ; [υ]_X → f
    pub(crate) fn mf_eta(&mut self, b: StructureId, f: TmId, inv: bool) -> R<TmId> {
        let g = self.mf_gen_id(b)?;
        let w = self.mf_wl(f, g)?;
        let r = self.mf_ru(f)?;
        let e = self.etr_any(w, r)?;
        let e = if inv { self.esym1(e)? } else { e };
        self.coh_abs(e)
    }

    /// cone(N; σ; τ; h; c⃗) : [σ]_X ; h → [τ]_X, from (unit) at the
    /// composite morphism [σ] ; (h, c⃗) : υ → τ (review N-2)
    pub(crate) fn mf_cone(&mut self, b: StructureId, sg: &[TmId], tau: &[TmId], h: TmId, cs: &[TmId], inv: bool) -> R<TmId> {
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
        // per point entry with a fixed source: (ce_i, D_i : |ce_i| ≡ c_i)
        let mut pts: HashMap<usize, (TmId, TmId)> = HashMap::new();
        for j in 1..n {
            // c_j as an ≡ : σ_j ; h ≡ τ_j, or σ_j ; h ≡ h ; τ_j
            let (ce, dce) = self.inv_coh(cs[j - 1]).map_err(|e| format!("cone: structure cell {} must be invertible: {}", j, e))?;
            if self.mf_cell_ends(b, j).is_ok() {
                let kj = self.mf_cone_cell(b, sg, tau, h, &k, j, ce, &pts, cs)?;
                k.push(kj);
                continue;
            }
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
            let r = self.mf_chain(steps[1..].to_vec())?;
            if !self.st.mentions_var(src, &gens) {
                pts.insert(j, (ce, dce));
            }
            let kj = self.mf_etr(d, r)?;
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
    pub(crate) fn mf_etatri(&mut self, b: StructureId, f: TmId, sg: &[TmId]) -> R<TmId> {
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
        if b1 != b2 || !matches!(self.st.structures.get(b1), Structure::Sig(false, _, _, st) if st.is_empty()) {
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
    pub(crate) fn mf_cone_ext(&mut self, cb: StructureId, u: TmId, v: TmId, w: &[TmId], eu: &[TmId], ev: &[TmId]) -> R<TmId> {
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
    pub(crate) fn mf_act_comp(&mut self, b: StructureId, y: TmId, lift: TmId, h: TmId, q: TmId) -> R<TmId> {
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

    // ---- cell entries (l : u → v between point entries)

    /// conj(e, w, e′) := (|e⁻¹| ; w) ; |e′| for e : f ≡ g, e′ : f′ ≡ g′,
    /// w : f → f′
    pub(crate) fn mf_conj(&mut self, e: TmId, w: TmId, e2: TmId) -> R<TmId> {
        let es = self.esym1(e)?;
        let a = self.coh_abs(es)?;
        let b = self.coh_abs(e2)?;
        let aw = self.comp(a, w)?;
        self.comp(aw, b)
    }

    /// k′_i(τ, k) := det_i(k)⁻¹ ; k_i : υ_i ; k_X ≡ τ_i at a point entry i
    pub(crate) fn mf_kprime(&mut self, b: StructureId, tau: &[TmId], k: &[TmId], i: usize) -> R<TmId> {
        let ups = self.sig_upsilon(b)?;
        let d = self.cone_det_at(b, &ups, tau, k, i, true)?;
        let ds = self.esym1(d)?;
        self.etr_any(ds, k[i])
    }

    /// the point entries a cell entry j : u → v sits between
    pub(crate) fn mf_cell_ends(&mut self, b: StructureId, j: usize) -> R<(usize, usize)> {
        let (_, es) = self.sig_entries(b)?;
        let gens = self.mf_gens(b)?;
        let gt: Vec<TmId> = gens.iter().map(|&v| self.st.var(v)).collect();
        let ty = self.st.open_ty(es[j].ty, &gt);
        let (base, u, v) = self.arr_parts(ty, "a cell entry")?;
        let (bb, src, _) = self.arr_parts(base, "a cell entry")?;
        if bb != self.st.star || self.st.mentions_var(src, &gens) {
            return Err("a cell entry over maps with a fixed source only".into());
        }
        let idx = |x: TmId| gt.iter().position(|&g| g == x);
        match (idx(u), idx(v)) {
            (Some(a), Some(c)) if a > 0 && c > 0 && a < j && c < j => Ok((a, c)),
            _ => Err("a cell entry between two point entries only".into()),
        }
    }

    /// det at a cell entry j : u → v, for a morphism k : υ → τ:
    /// Nat⟨k⟩(υ_j) ≡ conj(k′_u, υ_j ▹ k_X, k′_v), by (nat) over the entries
    /// before j, with its value at 1_υ from (nat-β), coherences and (nat-β)
    /// of the points' det
    pub(crate) fn mf_det_cell(&mut self, b: StructureId, tau: &[TmId], k: &[TmId], j: usize) -> R<TmId> {
        let (_, es) = self.sig_entries(b)?;
        let (iu, iv) = self.mf_cell_ends(b, j)?;
        let ups = self.sig_upsilon(b)?;
        let star = self.st.star;
        let lhs_ty = self.sig_mor_ty(b, &ups, tau, k, j)?;
        let Ty::Eqv(_, lhs, _) = self.st.tyd(lhs_ty).clone() else { return Err("internal: det_cell".into()) };
        let (c, bj, pj) = match self.st.tmd(lhs).clone() {
            Tm::Sg(SgK::Nat(c), bj, a) => (c, bj, *a.last().unwrap()),
            _ => return Err("internal: det_cell, not a (con) at (mor) term".into()),
        };
        // C′ over generic (τ⃗, k⃗) of the first j entries
        let mut tv: Vec<VarId> = vec![];
        let mut tt: Vec<TmId> = vec![];
        for q in 0..j {
            let ty = if es[q].ty == star { star } else { self.st.open_ty(es[q].ty, &tt) };
            let v = self.st.fresh_var(&format!("t{}", q), ty);
            tv.push(v);
            tt.push(self.st.var(v));
        }
        let mut hv: Vec<VarId> = vec![];
        let mut ht: Vec<TmId> = vec![];
        for q in 0..j {
            let ty = self.sig_mor_ty(b, &ups, &tt, &ht, q)?;
            let v = self.st.fresh_var(&format!("k{}", q), ty);
            hv.push(v);
            ht.push(self.st.var(v));
        }
        let mut a = ups[..j].to_vec();
        a.extend_from_slice(&tt);
        a.extend_from_slice(&ht);
        a.push(pj);
        let inner = self.st.tm(Tm::Sg(SgK::Nat(c), bj, a));
        let ku = self.mf_kprime(b, &tt, &ht, iu)?;
        let kv = self.mf_kprime(b, &tt, &ht, iv)?;
        let w = self.whisk_r(ups[j], ht[0])?;
        let rhs = self.mf_conj(ku, w, kv)?;
        let it = self.infer(rhs)?;
        let body = self.st.ty(Ty::Eqv(it, inner, rhs));
        let mut blk = tv;
        blk.extend(hv);
        let c2 = self.st.close_ty(body, &blk);
        // its value at 1_υ
        let one = self.sig_id(b, &ups)?;
        let nb = self.st.tm(Tm::Sg(SgK::NatB(c), bj, [ups[..j].to_vec(), vec![pj]].concat())); // Nat⟨1⟩(υ_j) ≡ υ_j
        let h1 = self.mf_h1(ups[j])?; // υ_j ≡ conj(m_u⁻¹, υ_j ▹ 1, m_v⁻¹)
        let gu = self.mf_g3(b, &ups, &one, iu)?; // m_u⁻¹ ≡ k′_u(1)
        let gv = self.mf_g3(b, &ups, &one, iv)?;
        let w1 = self.whisk_r(ups[j], one[0])?;
        let h3 = self.mf_h3(gu, w1, gv)?;
        let base = self.mf_chain(vec![nb, h1, h3])?;
        let mut a = ups[..j].to_vec();
        a.extend_from_slice(&tau[..j]);
        a.extend_from_slice(&k[..j]);
        a.push(base);
        let d = self.st.tm(Tm::Sg(SgK::Nat(c2), bj, a));
        self.infer(d)?;
        Ok(d)
    }

    /// m(u) : u ≡ u ; 1 (cone_munit) at a map u
    pub(crate) fn mf_munit_s(&mut self, u: TmId) -> R<TmId> {
        let m = self.cone_munit_pub(u)?;
        self.esym1(m)
    }

    /// H1 : c ≡ conj(m(u)⁻¹, c ▹ 1, m(v)⁻¹) for c : u → v
    pub(crate) fn mf_h1(&mut self, c: TmId) -> R<TmId> {
        let hd = self.mf_head("mf_h1", &mut |ck, gn| {
            let s = ck.st.star;
            let p = gn.v(ck, "P", s);
            let n = gn.v(ck, "N", s);
            let mt = ck.st.arr(s, p, n);
            let u = gn.v(ck, "u", mt);
            let v = gn.v(ck, "v", mt);
            let ct = ck.st.arr(mt, u, v);
            let c = gn.v(ck, "c", ct);
            let mu = ck.mf_munit_s(u)?;
            let mv = ck.mf_munit_s(v)?;
            let idn = ck.id(n)?;
            let w = ck.whisk_r(c, idn)?;
            let r = ck.mf_conj(mu, w, mv)?;
            Ok(ck.st.ty(Ty::Eqv(ct, c, r)))
        })?;
        let ct = self.infer(c)?;
        let (mt, u, v) = self.arr_parts(ct, "H1")?;
        let (_, p, n) = self.arr_parts(mt, "H1")?;
        self.coh_at(hd, vec![p, n, u, v, c])
    }

    /// G3 : m(υ_i)⁻¹ ≡ k′_i(υ, 1_υ), from (nat-β) of det_i's C′
    pub(crate) fn mf_g3(&mut self, b: StructureId, ups: &[TmId], one: &[TmId], i: usize) -> R<TmId> {
        let d = self.cone_det_at(b, ups, ups, one, i, true)?; // det_i(1)
        let Tm::Sg(SgK::Nat(c2), bj, da) = self.st.tmd(d).clone() else { return Err("internal: g3".into()) };
        let base = *da.last().unwrap();
        let dd = self.st.tm(Tm::Sg(SgK::NatB(c2), bj, [ups[..i].to_vec(), vec![base]].concat())); // det_i(1) ≡ base
        self.infer(dd)?;
        // base = n ; m with n := (nat-β) at i, m := munit
        let Tm::Coh(_, ba) = self.st.tmd(base).clone() else { return Err("internal: g3 base".into()) };
        let _ = ba;
        let (n, m) = self.etr_parts(base)?;
        // H2 : (n : w ≡ u)(m : u ≡ v)(d : w ≡ v)(D : d ≡ n ; m) : m⁻¹ ≡ d⁻¹ ; n
        let hd = self.mf_head("mf_h2", &mut |ck, gn| {
            let s = ck.st.star;
            let p = gn.v(ck, "P", s);
            let nn = gn.v(ck, "N", s);
            let mt = ck.st.arr(s, p, nn);
            let u = gn.v(ck, "u", mt);
            let w = gn.v(ck, "w", mt);
            let nt = ck.st.ty(Ty::Eqv(mt, w, u));
            let n = gn.v(ck, "n", nt);
            let v = gn.v(ck, "v", mt);
            let mty = ck.st.ty(Ty::Eqv(mt, u, v));
            let m = gn.v(ck, "m", mty);
            let dt = ck.st.ty(Ty::Eqv(mt, w, v));
            let d = gn.v(ck, "d", dt);
            let nm = ck.etr_any(n, m)?;
            let ddt = ck.st.ty(Ty::Eqv(dt, d, nm));
            gn.v(ck, "D", ddt);
            let l = ck.esym1(m)?;
            let ds = ck.esym1(d)?;
            let r = ck.etr_any(ds, n)?;
            let lt = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(lt, l, r)))
        })?;
        let nt = self.infer(n)?;
        let Ty::Eqv(mt, w, u) = self.st.tyd(nt).clone() else { return Err("internal: g3".into()) };
        let mtt = self.infer(m)?;
        let Ty::Eqv(_, _, v) = self.st.tyd(mtt).clone() else { return Err("internal: g3".into()) };
        let (_, p, nn) = self.arr_parts(mt, "G3")?;
        self.coh_at(hd, vec![p, nn, u, w, n, v, m, d, dd])
    }

    /// the two halves of etr_any(k, l)
    pub(crate) fn etr_parts(&mut self, t: TmId) -> R<(TmId, TmId)> {
        let Tm::Coh(_, a) = self.st.tmd(t).clone() else { return Err("internal: etr_parts".into()) };
        let n = a.len();
        Ok((a[n - 3], a[n - 1]))
    }

    /// H3 : conj(ks, w, kt) ≡ conj(ks′, w, kt′) from Gs : ks ≡ ks′, Gt : kt ≡ kt′
    pub(crate) fn mf_h3(&mut self, gs: TmId, w: TmId, gt: TmId) -> R<TmId> {
        let hd = self.mf_head("mf_h3", &mut |ck, gn| {
            let s = ck.st.star;
            let p = gn.v(ck, "P", s);
            let n = gn.v(ck, "N", s);
            let mt = ck.st.arr(s, p, n);
            let u = gn.v(ck, "u", mt);
            let u2 = gn.v(ck, "u2", mt);
            let kt_ = ck.st.ty(Ty::Eqv(mt, u, u2));
            let ks = gn.v(ck, "ks", kt_);
            let ks2 = gn.v(ck, "ks2", kt_);
            let gst = ck.st.ty(Ty::Eqv(kt_, ks, ks2));
            gn.v(ck, "Gs", gst);
            let v = gn.v(ck, "v", mt);
            let v2 = gn.v(ck, "v2", mt);
            let ktt = ck.st.ty(Ty::Eqv(mt, v, v2));
            let kt = gn.v(ck, "kt", ktt);
            let kt2 = gn.v(ck, "kt2", ktt);
            let gtt = ck.st.ty(Ty::Eqv(ktt, kt, kt2));
            gn.v(ck, "Gt", gtt);
            let wt = ck.st.arr(mt, u, v);
            let w = gn.v(ck, "w", wt);
            let l = ck.mf_conj(ks, w, kt)?;
            let r = ck.mf_conj(ks2, w, kt2)?;
            let lt = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(lt, l, r)))
        })?;
        let (p, n, u, u2, ks, ks2) = self.mf_eq2_parts(gs)?;
        let (_, _, v, v2, kt, kt2) = self.mf_eq2_parts(gt)?;
        self.coh_at(hd, vec![p, n, u, u2, ks, ks2, gs, v, v2, kt, kt2, gt, w])
    }

    /// G : k ≡ k′ with k, k′ : u ≡ u′ between maps P → N
    pub(crate) fn mf_eq2_parts(&mut self, g: TmId) -> R<(TmId, TmId, TmId, TmId, TmId, TmId)> {
        let gt = self.infer(g)?;
        let Ty::Eqv(kt, k, k2) = self.st.tyd(gt).clone() else { return Err("internal: eq2".into()) };
        let Ty::Eqv(mt, u, u2) = self.st.tyd(kt).clone() else { return Err("internal: eq2".into()) };
        let (_, p, n) = self.arr_parts(mt, "eq2")?;
        Ok((p, n, u, u2, k, k2))
    }

    /// betaC at a cell entry j : u → v: (υ_j ▹ [σ]) ; β_v → β_u ; σ_j
    pub(crate) fn mf_betac_entry(&mut self, b: StructureId, sg: &[TmId], j: usize, inv: bool) -> R<TmId> {
        self.sig_structure(b, sg, "betaC")?;
        if self.mf_cell_ends(b, j).is_err() {
            return Err("betaC: the body must be a cell entry between points (at a point entry, β is the cell)".into());
        }
        let n = self.sig_entries(b)?.1.len();
        let lifts: Vec<TmId> = (0..n).map(|q| self.st.tm(Tm::Sg(SgK::Lift(q as u32), b, sg.to_vec()))).collect();
        let dl = self.mf_det_cell(b, sg, &lifts, j)?;
        let ds = self.mf_esym(dl)?;
        let x = self.mf_etr(ds, lifts[j])?; // conj(e_u, υ_j ▹ L, e_v) ≡ σ_j
        let hd = self.mf_head("mf_h4", &mut |ck, gn| {
            let s = ck.st.star;
            let p = gn.v(ck, "P", s);
            let nn = gn.v(ck, "N", s);
            let mt = ck.st.arr(s, p, nn);
            let f = gn.v(ck, "f", mt);
            let g = gn.v(ck, "g", mt);
            let et = ck.st.ty(Ty::Eqv(mt, f, g));
            let e = gn.v(ck, "e", et);
            let f2 = gn.v(ck, "f2", mt);
            let g2 = gn.v(ck, "g2", mt);
            let et2 = ck.st.ty(Ty::Eqv(mt, f2, g2));
            let e2 = gn.v(ck, "e2", et2);
            let wt = ck.st.arr(mt, f, f2);
            let w = gn.v(ck, "w", wt);
            let mty = ck.st.arr(mt, g, g2);
            let m = gn.v(ck, "m", mty);
            let cj = ck.mf_conj(e, w, e2)?;
            let xt = ck.st.ty(Ty::Eqv(mty, cj, m));
            gn.v(ck, "X", xt);
            let a2 = ck.coh_abs(e2)?;
            let l = ck.comp(w, a2)?;
            let a1 = ck.coh_abs(e)?;
            let r = ck.comp(a1, m)?;
            let lt = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(lt, l, r)))
        })?;
        let xt = self.infer(x)?;
        let Ty::Eqv(_, cj, m) = self.st.tyd(xt).clone() else { return Err("internal: betaC".into()) };
        // cj = (|e⁻¹| ; w) ; |e′|
        let Tm::Coh(_, o) = self.st.tmd(cj).clone() else { return Err("internal: betaC".into()) };
        let (inner, ae2) = (o[o.len() - 3], o[o.len() - 1]);
        let Tm::Coh(_, ia) = self.st.tmd(inner).clone() else { return Err("internal: betaC".into()) };
        let w = ia[ia.len() - 1];
        let (iu, iv) = self.mf_cell_ends(b, j)?;
        let e = self.mf_beta_p(b, sg, iu)?;
        let e2 = self.mf_beta_p(b, sg, iv)?;
        let _ = ae2;
        let et = self.infer(e)?;
        let Ty::Eqv(mt, f, g) = self.st.tyd(et).clone() else { return Err("internal".into()) };
        let e2t = self.infer(e2)?;
        let Ty::Eqv(_, f2, g2) = self.st.tyd(e2t).clone() else { return Err("internal".into()) };
        let (_, p, nn) = self.arr_parts(mt, "betaC")?;
        let r = self.coh_at(hd, vec![p, nn, f, g, e, f2, g2, e2, w, m, x])?;
        let r = if inv { self.mf_esym(r)? } else { r };
        self.coh_abs(r)
    }

    /// the cone's morphism cell at a cell entry j : u → v (points with fixed
    /// sources): det_cell, the points' cancellation, and coherences that
    /// carry betaC of σ at j and the user's cell d_j (review N-2's (unit)
    /// at the composite morphism, at a cell entry)
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn mf_cone_cell(&mut self, b: StructureId, sg: &[TmId], tau: &[TmId], h: TmId, k: &[TmId], j: usize, de: TmId, pts: &HashMap<usize, (TmId, TmId)>, cs: &[TmId]) -> R<TmId> {
        let (iu, iv) = self.mf_cell_ends(b, j)?;
        let (&(ceu, du), &(cev, dv)) = match (pts.get(&iu), pts.get(&iv)) {
            (Some(a), Some(c)) => (a, c),
            _ => return Err("cone: a cell entry between points with fixed sources only".into()),
        };
        let ups = self.sig_upsilon(b)?;
        let n = self.sig_entries(b)?.1.len();
        let lift = self.mf_lift(b, sg);
        // the user's cell must be d_j : (σ_j ▹ h) ; c_v → c_u ; τ_j
        {
            let wr = self.whisk_r(sg[j], h)?;
            let l = self.comp(wr, cs[iv - 1])?;
            let r = self.comp(cs[iu - 1], tau[j])?;
            let lt = self.infer(l)?;
            let want = self.st.arr(lt, l, r);
            let got = self.infer(cs[j - 1])?;
            if got != want {
                return Err(format!("cone: structure cell {} has type {}, expected {}", j, self.pp_ty(got), self.pp_ty(want)));
            }
        }
        let dc = self.mf_det_cell(b, tau, k, j)?; // Nat⟨k⟩(υ_j) ≡ conj(k′_u, υ_j ▹ k_X, k′_v)
        // k′_i ≡ r_i
        let ku = self.mf_cancel(b, tau, k, iu)?;
        let kv = self.mf_cancel(b, tau, k, iv)?;
        let w = self.whisk_r(ups[j], k[0])?;
        let h3 = self.mf_h3(ku, w, kv)?;
        // betaC of σ at j as an ≡: conj(e_u, υ_j ▹ [σ], e_v) ≡ σ_j
        let lifts: Vec<TmId> = (0..n).map(|q| self.st.tm(Tm::Sg(SgK::Lift(q as u32), b, sg.to_vec()))).collect();
        let dl = self.mf_det_cell(b, sg, &lifts, j)?;
        let ds = self.mf_esym(dl)?;
        let xs = self.mf_etr(ds, lifts[j])?;
        let eu = self.mf_beta_p(b, sg, iu)?;
        let ev = self.mf_beta_p(b, sg, iv)?;
        // H6 : conj(r_u, υ_j ▹ ([σ] ; h), r_v) ≡ |ce_u⁻¹| ; ((σ_j ▹ h) ; c_v)
        let h6 = self.mf_h6(ups[j], lift, h, eu, ev, sg[j], xs, ceu, cev, cs[iv - 1], dv)?;
        // T : |ce_u⁻¹| ; ((σ_j ▹ h) ; c_v) ≡ τ_j, from d_j's ≡ and D_u
        let t = self.mf_cone_t(ceu, du, de)?;
        let kj = self.mf_chain(vec![dc, h3, h6, t])?;
        let want = self.sig_mor_ty(b, &ups, tau, k, j)?;
        let got = self.infer(kj)?;
        if got != want {
            return Err(format!("internal: cone: the morphism's cell {} has type {}, expected {}", j, self.pp_ty(got), self.pp_ty(want)));
        }
        Ok(kj)
    }

    /// k′_i(τ, k) ≡ r_i for k_i = det_i(k) ; r_i
    pub(crate) fn mf_cancel(&mut self, b: StructureId, tau: &[TmId], k: &[TmId], i: usize) -> R<TmId> {
        let ups = self.sig_upsilon(b)?;
        let d = self.cone_det_at(b, &ups, tau, k, i, true)?;
        let (_, r) = self.etr_parts(k[i])?;
        let hd = self.mf_head("mf_cancel", &mut |ck, gn| {
            let s = ck.st.star;
            let p = gn.v(ck, "P", s);
            let q = gn.v(ck, "Q", s);
            let mt = ck.st.arr(s, p, q);
            let x = gn.v(ck, "x", mt);
            let y = gn.v(ck, "y", mt);
            let dt = ck.st.ty(Ty::Eqv(mt, x, y));
            let d = gn.v(ck, "d", dt);
            let z = gn.v(ck, "z", mt);
            let rt = ck.st.ty(Ty::Eqv(mt, y, z));
            let r = gn.v(ck, "r", rt);
            let ds = ck.esym1(d)?;
            let dr = ck.etr_any(d, r)?;
            let l = ck.etr_any(ds, dr)?;
            Ok(ck.st.ty(Ty::Eqv(rt, l, r)))
        })?;
        let dt = self.infer(d)?;
        let Ty::Eqv(mt, x, y) = self.st.tyd(dt).clone() else { return Err("internal: cancel".into()) };
        let rt = self.infer(r)?;
        let Ty::Eqv(_, _, z) = self.st.tyd(rt).clone() else { return Err("internal: cancel".into()) };
        let (_, p, q) = self.arr_parts(mt, "cancel")?;
        let c = self.coh_at(hd, vec![p, q, x, y, d, z, r])?;
        // its left side must be k′_i as mf_kprime builds it
        let kp = self.mf_kprime(b, tau, k, i)?;
        self.mf_expect("cancel", c, kp, r)?;
        Ok(c)
    }

    /// H6, one coherence: conj(r_u, j0 ▹ (L ; h), r_v) ≡ |ce_u⁻¹| ; ((s_j ▹ h) ; c_v),
    /// r_i := α⁻¹ ; (e_i ▹ h) ; ce_i, over X : conj(e_u, j0 ▹ L, e_v) ≡ s_j and
    /// D_v : |ce_v| ≡ c_v
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn mf_h6(&mut self, j0: TmId, l: TmId, h: TmId, eu: TmId, ev: TmId, sj: TmId, x: TmId, ceu: TmId, cev: TmId, cv: TmId, dv: TmId) -> R<TmId> {
        let hd = self.mf_head("mf_h6", &mut |ck, gn| {
            let s = ck.st.star;
            let p = gn.v(ck, "P", s);
            let nn = gn.v(ck, "N", s);
            let mt = ck.st.arr(s, p, nn);
            let u = gn.v(ck, "u", mt);
            let v = gn.v(ck, "v", mt);
            let jt = ck.st.arr(mt, u, v);
            let j0 = gn.v(ck, "j0", jt);
            let a = gn.v(ck, "A", s);
            let lt = ck.st.arr(s, nn, a);
            let l = gn.v(ck, "L", lt);
            let bo = gn.v(ck, "B", s);
            let ht = ck.st.arr(s, a, bo);
            let h = gn.v(ck, "h", ht);
            let pa = ck.st.arr(s, p, a);
            let su = gn.v(ck, "su", pa);
            let ul = ck.comp(u, l)?;
            let eut = ck.st.ty(Ty::Eqv(pa, ul, su));
            let eu = gn.v(ck, "eu", eut);
            let sv = gn.v(ck, "sv", pa);
            let vl = ck.comp(v, l)?;
            let evt = ck.st.ty(Ty::Eqv(pa, vl, sv));
            let ev = gn.v(ck, "ev", evt);
            let sjt = ck.st.arr(pa, su, sv);
            let sj = gn.v(ck, "sj", sjt);
            let wl = ck.whisk_r(j0, l)?;
            let cj = ck.mf_conj(eu, wl, ev)?;
            let xt = ck.st.ty(Ty::Eqv(sjt, cj, sj));
            gn.v(ck, "X", xt);
            let pb = ck.st.arr(s, p, bo);
            let tu = gn.v(ck, "tu", pb);
            let suh = ck.comp(su, h)?;
            let ceut = ck.st.ty(Ty::Eqv(pb, suh, tu));
            let ceu = gn.v(ck, "ceu", ceut);
            let tv = gn.v(ck, "tv", pb);
            let svh = ck.comp(sv, h)?;
            let cevt = ck.st.ty(Ty::Eqv(pb, svh, tv));
            let cev = gn.v(ck, "cev", cevt);
            let cvt = ck.st.arr(pb, svh, tv);
            let cv = gn.v(ck, "cv", cvt);
            let acev = ck.coh_abs(cev)?;
            let dvt = ck.st.ty(Ty::Eqv(cvt, acev, cv));
            gn.v(ck, "Dv", dvt);
            let lh = ck.comp(l, h)?;
            let r_of = |ck: &mut Checker, m: TmId, e: TmId, ce: TmId| -> R<TmId> {
                let a = ck.mf_as(m, l, h)?;
                let a = ck.esym1(a)?;
                let w = ck.mf_wr(e, h)?;
                let aw = ck.etr_any(a, w)?;
                ck.etr_any(aw, ce)
            };
            let ru = r_of(ck, u, eu, ceu)?;
            let rv = r_of(ck, v, ev, cev)?;
            let wlh = ck.whisk_r(j0, lh)?;
            let lhs = ck.mf_conj(ru, wlh, rv)?;
            let ceus = ck.esym1(ceu)?;
            let a = ck.coh_abs(ceus)?;
            let sjh = ck.whisk_r(sj, h)?;
            let sc = ck.comp(sjh, cv)?;
            let rhs = ck.comp(a, sc)?;
            let t = ck.infer(lhs)?;
            Ok(ck.st.ty(Ty::Eqv(t, lhs, rhs)))
        })?;
        let jt = self.infer(j0)?;
        let (mt, u, v) = self.arr_parts(jt, "H6")?;
        let (_, p, nn) = self.arr_parts(mt, "H6")?;
        let (_, a) = self.ends3(l)?;
        let (_, bo) = self.ends3(h)?;
        let (_, su) = { let t = self.infer(eu)?; match self.st.tyd(t).clone() { Ty::Eqv(_, x, y) => (x, y), _ => return Err("internal".into()) } };
        let (_, sv) = { let t = self.infer(ev)?; match self.st.tyd(t).clone() { Ty::Eqv(_, x, y) => (x, y), _ => return Err("internal".into()) } };
        let tu = self.eq_rhs_of(ceu)?;
        let tv = self.eq_rhs_of(cev)?;
        self.coh_at(hd, vec![p, nn, u, v, j0, a, l, bo, h, su, eu, sv, ev, sj, x, tu, ceu, tv, cev, cv, dv])
    }

    /// T : |ce_u⁻¹| ; ((s_j ▹ h) ; c_v) ≡ τ_j from d's ≡ De : (s_j ▹ h) ; c_v ≡
    /// c_u ; τ_j and D_u : |ce_u| ≡ c_u
    pub(crate) fn mf_cone_t(&mut self, ceu: TmId, du: TmId, de: TmId) -> R<TmId> {
        let ceus = self.esym1(ceu)?;
        let a = self.coh_abs(ceus)?;
        let w = self.mf_vwl(a, de)?; // a ; ((s_j▹h) ; c_v) ≡ a ; (c_u ; τ_j)
        let det = self.infer(de)?;
        let Ty::Eqv(_, _, cr) = self.st.tyd(det).clone() else { return Err("internal: T".into()) };
        let Tm::Coh(_, ca) = self.st.tmd(cr).clone() else { return Err("internal: T".into()) };
        let (cu, tj) = (ca[ca.len() - 3], ca[ca.len() - 1]);
        let hd = self.mf_head("mf_hk", &mut |ck, gn| {
            let s = ck.st.star;
            let p = gn.v(ck, "P", s);
            let bo = gn.v(ck, "B", s);
            let mt = ck.st.arr(s, p, bo);
            let m = gn.v(ck, "m", mt);
            let tu = gn.v(ck, "tu", mt);
            let cet = ck.st.ty(Ty::Eqv(mt, m, tu));
            let ce = gn.v(ck, "ce", cet);
            let cut = ck.st.arr(mt, m, tu);
            let cu = gn.v(ck, "cu", cut);
            let ace = ck.coh_abs(ce)?;
            let dut = ck.st.ty(Ty::Eqv(cut, ace, cu));
            gn.v(ck, "Du", dut);
            let tv = gn.v(ck, "tv", mt);
            let tjt = ck.st.arr(mt, tu, tv);
            let tj = gn.v(ck, "tj", tjt);
            let ces = ck.esym1(ce)?;
            let a = ck.coh_abs(ces)?;
            let ct = ck.comp(cu, tj)?;
            let l = ck.comp(a, ct)?;
            Ok(ck.st.ty(Ty::Eqv(tjt, l, tj)))
        })?;
        let cet = self.infer(ceu)?;
        let Ty::Eqv(mt, m, tu) = self.st.tyd(cet).clone() else { return Err("internal: T".into()) };
        let (_, p, bo) = self.arr_parts(mt, "T")?;
        let tjt = self.infer(tj)?;
        let (_, _, tv) = self.arr_parts(tjt, "T")?;
        let k = self.coh_at(hd, vec![p, bo, m, tu, ceu, cu, du, tv, tj])?;
        self.mf_etr(w, k)
    }

    /// a ; f ≡ a ; g from e : f ≡ g, for 2-cells a : x → y, f, g : y → z
    pub(crate) fn mf_vwl(&mut self, a: TmId, e: TmId) -> R<TmId> {
        let hd = self.mf_head("mf_vwl", &mut |ck, gn| {
            let s = ck.st.star;
            let p = gn.v(ck, "P", s);
            let q = gn.v(ck, "Q", s);
            let mt = ck.st.arr(s, p, q);
            let x = gn.v(ck, "x", mt);
            let y = gn.v(ck, "y", mt);
            let at = ck.st.arr(mt, x, y);
            let a = gn.v(ck, "a", at);
            let z = gn.v(ck, "z", mt);
            let ft = ck.st.arr(mt, y, z);
            let f = gn.v(ck, "f", ft);
            let g = gn.v(ck, "g", ft);
            let et = ck.st.ty(Ty::Eqv(ft, f, g));
            gn.v(ck, "e", et);
            let l = ck.comp(a, f)?;
            let r = ck.comp(a, g)?;
            let t = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(t, l, r)))
        })?;
        let at = self.infer(a)?;
        let (mt, x, y) = self.arr_parts(at, "vwl")?;
        let (_, p, q) = self.arr_parts(mt, "vwl")?;
        let et = self.infer(e)?;
        let Ty::Eqv(ft, f, g) = self.st.tyd(et).clone() else { return Err("internal: vwl".into()) };
        let (_, _, z) = self.arr_parts(ft, "vwl")?;
        self.coh_at(hd, vec![p, q, x, y, a, z, f, g, e])
    }
}
