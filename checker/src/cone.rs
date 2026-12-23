//! Rebuild item 4, slice 0 (`notes/checker-lim-mu-retirement.md`): the
//! old cone formers as the sheet's terms, for a last signature whose
//! entries after the carrier W are operations a_j : W → A_j (a discrete
//! cone). Every cell here is (lift), (unit), (nat), (nat-β) or a
//! coherence; no label is read.
//!
//! ```text
//! det_j(σ, τ, h)   : (1 ; σ_j)⟨h⟩ ≡ 1 ; σ_j        (nat) at C′ := (p⟨k⟩ ≡ p), from (nat-β)
//! e_j(σ)           : [σ]_W ; υ_j ≡ σ_j            esym([σ]_j) ; det_j ; λ
//! uniq(σ, k, e⃗)    : [σ]_W ≡ k                    (unit) at C := ([σ]_W ≡ h_W), p := refl,
//!                                                 for k with e_j : k ; υ_j ≡ σ_j
//! η(h)             : [h ; υ⃗]_W ≡ h                uniq at e_j := refl
//! ```
//!
//! `beta` is |e_j|⁻¹-free: |e_j| : [σ] ; π_j → σ_j, and `beta'` is |e_j⁻¹|.
//! The same terms are written in the surface in the probes of vignette 75.

use crate::check::Checker;
use crate::grpd::Gen;
use crate::syntax::*;

type R<T> = Result<T, String>;

impl Checker {
    /// the targets A_j of a discrete cone, or None
    pub(crate) fn cone_legs(&self, b: BrepId) -> Option<Vec<TmId>> {
        let Brep::Sig(true, es) = self.st.breps.get(b) else { return None };
        if es.is_empty() || es[0].ty != self.st.star {
            return None;
        }
        let mut out = vec![];
        for e in &es[1..] {
            match self.st.tyd(e.ty) {
                Ty::Arr(s0, x, a) if *s0 == self.st.star && matches!(self.st.tmd(*x), Tm::BVar(0, 0)) => out.push(*a),
                _ => return None,
            }
        }
        Some(out)
    }

    /// the cone Last{ (W : *) (a_v : W -> A_v) … } of a discrete diagram,
    /// with its vertex names
    pub(crate) fn cone_brep(&mut self, th: &[TmId], names: &[String]) -> R<BrepId> {
        let star = self.st.star;
        let wv = self.st.fresh_var("W", star, Marks::default());
        let wt = self.st.var(wv);
        let mut ses = vec![Entry { ty: star, marks: Marks::default() }];
        for &t in th {
            let ty = self.st.arr(star, wt, t);
            ses.push(Entry { ty: self.st.close_ty(ty, &[wv]), marks: Marks::default() });
        }
        let b = self.st.breps.intern(Brep::Sig(true, ses));
        let mut nm = vec!["W".to_string()];
        nm.extend(names.iter().cloned());
        self.st.brep_names.entry(b).or_insert(nm);
        let al = self.st.sig_alias.entry(b).or_default();
        if !al.iter().any(|a| a == names) {
            al.push(names.to_vec());
        }
        self.check_brep(b)?;
        self.sig_table(b)?;
        Ok(b)
    }

    /// is t the carrier of a discrete cone with no legs (⊤)?
    pub(crate) fn is_top_cone(&self, t: TmId) -> Option<BrepId> {
        match self.st.tmd(t) {
            Tm::Sg(SgK::Car(0), b, a) if a.is_empty() && self.cone_legs(*b).map_or(false, |l| l.is_empty()) => Some(*b),
            _ => None,
        }
    }

    /// λ : comp(id(x), f) ≡ f, for f : x → y
    fn cone_lueq(&mut self, f: TmId) -> R<TmId> {
        let ty = self.infer(f)?;
        let (_, x, y) = self.arr_parts(ty, "cone")?;
        let h = match self.cone_lueq_head {
            Some(h) => h,
            None => {
                let mut g = Gen { vs: vec![] };
                let star = self.st.star;
                let gx = g.v(self, "x", star);
                let gy = g.v(self, "y", star);
                let ft = self.st.arr(star, gx, gy);
                let gf = g.v(self, "f", ft);
                let ix = self.id(gx)?;
                let l = self.comp(ix, gf)?;
                let lt = self.infer(l)?;
                let t = self.st.ty(Ty::Eqv(lt, l, gf));
                let h = self.gen_head(&g, t, "λ≡")?;
                self.cone_lueq_head = Some(h);
                h
            }
        };
        self.coh_at(h, vec![x, y, f])
    }

    /// a discrete cone: a last signature W, a_1 : W → A_1, …, a_n : W → A_n
    fn cone_check(&mut self, b: BrepId) -> R<usize> {
        let (last, es) = self.sig_entries(b)?;
        let star = self.st.star;
        if !last || es.is_empty() || es[0].ty != star {
            return Err("a cone: a last signature whose first entry is its carrier".into());
        }
        for e in &es[1..] {
            let Some((ins, out)) = self.op_parts(e.ty) else {
                return Err("a cone with entries other than legs W → A (arrows of the diagram: not in this slice)".into());
            };
            if ins.len() != 1 || !matches!(self.st.tmd(ins[0]), Tm::BVar(0, 0)) || self.st.has_dangling_bvar(out) {
                return Err("a cone with entries other than legs W → A (arrows of the diagram: not in this slice)".into());
            }
        }
        Ok(es.len())
    }

    /// det_j : (1 ; σ_j)⟨h⟩ ≡ 1 ; σ_j for h : σ → τ given before j, the
    /// target of entry j fixed: (nat) at C′(τ⃗, h⃗) := (p⟨h⟩ ≡ p) with p := 1 ; σ_j,
    /// whose value at h = 1_σ is (nat-β)
    pub(crate) fn cone_det(&mut self, b: BrepId, sg: &[TmId], tau: &[TmId], h: &[TmId], j: usize) -> R<TmId> {
        self.cone_det_at(b, sg, tau, h, j, false)
    }

    /// as `cone_det`; with `post`, entry j's target is the carrier at entry
    /// 0 and the cell is p⟨h⟩ ≡ h_X ; p, from (nat-β) and a unit law
    pub(crate) fn cone_det_at(&mut self, b: BrepId, sg: &[TmId], tau: &[TmId], h: &[TmId], j: usize, post: bool) -> R<TmId> {
        let (_, es) = self.sig_entries(b)?;
        let star = self.st.star;
        let lhs_ty = self.sig_mor_ty(b, sg, tau, h, j)?;
        let Ty::Eqv(pt, lhs, _) = self.st.tyd(lhs_ty).clone() else { return Err("internal: cone_det".into()) };
        let (c, bj, pj) = match self.st.tmd(lhs).clone() {
            Tm::Sg(SgK::Nat(c), bj, a) => (c, bj, *a.last().ok_or("internal: cone_det")?),
            _ => return Err("internal: cone_det, not a (nat) term".into()),
        };
        // C′ over (τ⃗, h⃗) of the first j entries
        let mut tv: Vec<VarId> = vec![];
        let mut tt: Vec<TmId> = vec![];
        for k in 0..j {
            let ty = if es[k].ty == star { star } else { self.st.open_ty(es[k].ty, &tt) };
            let v = self.st.fresh_var(&format!("t{}", k), ty, Marks::default());
            tv.push(v);
            tt.push(self.st.var(v));
        }
        let mut hv: Vec<VarId> = vec![];
        let mut ht: Vec<TmId> = vec![];
        for k in 0..j {
            let ty = self.sig_mor_ty(b, sg, &tt, &ht, k)?;
            let v = self.st.fresh_var(&format!("k{}", k), ty, Marks::default());
            hv.push(v);
            ht.push(self.st.var(v));
        }
        let mut a = sg[..j].to_vec();
        a.extend_from_slice(&tt);
        a.extend_from_slice(&ht);
        a.push(pj);
        let inner = self.st.tm(Tm::Sg(SgK::Nat(c), bj, a));
        let rhs = if post { self.mcomp_canon(vec![ht[0], pj])? } else { pj };
        let it = if post { self.infer(rhs)? } else { pt };
        let body = self.st.ty(Ty::Eqv(it, inner, rhs));
        let mut blk = tv;
        blk.extend(hv);
        let c2 = self.st.close_ty(body, &blk);
        let mut ab = sg[..j].to_vec();
        ab.push(pj);
        let mut base = self.st.tm(Tm::Sg(SgK::NatB(c), bj, ab));
        if post {
            let u = self.cone_munit(pj)?;
            base = self.etr_any(base, u)?;
        }
        let mut a = sg[..j].to_vec();
        a.extend_from_slice(&tau[..j]);
        a.extend_from_slice(&h[..j]);
        a.push(base);
        let d = self.st.tm(Tm::Sg(SgK::Nat(c2), bj, a));
        self.infer(d)?;
        Ok(d)
    }

    /// [σ] at every entry, and υ
    fn cone_lifts(&mut self, b: BrepId, sg: &[TmId], n: usize) -> (Vec<TmId>, Vec<TmId>) {
        let lifts = (0..n).map(|k| self.st.tm(Tm::Sg(SgK::Lift(k as u32), b, sg.to_vec()))).collect();
        let ups = (0..n).map(|k| {
            let kk = if k == 0 { SgK::Car(0) } else { SgK::Up(k as u32) };
            self.st.tm(Tm::Sg(kk, b, vec![]))
        }).collect();
        (lifts, ups)
    }

    /// e_j : [σ]_W ; υ_j ≡ σ_j
    pub(crate) fn cone_beta_eq(&mut self, b: BrepId, sg: &[TmId], j: usize) -> R<TmId> {
        let n = self.cone_check(b)?;
        if j == 0 || j >= n {
            return Err("β of a cone: at a leg".into());
        }
        self.sig_structure(b, sg, "β of a cone")?;
        let (lifts, ups) = self.cone_lifts(b, sg, n);
        let d = self.cone_det(b, sg, &ups, &lifts, j)?;
        let s = self.esym1(lifts[j])?;
        let lam = {
            let tl = self.infer(d)?;
            let Ty::Eqv(_, _, p) = self.st.tyd(tl).clone() else { return Err("internal".into()) };
            let _ = p;
            self.cone_lueq(sg[j])?
        };
        let dl = self.etr_any(d, lam)?;
        self.etr_any(s, dl)
    }

    /// (unit) at C := ([σ]_W ≡ h_W), p := refl: [σ]_W ≡ k for any k with
    /// e_j : k ; υ_j ≡ σ_j at each leg
    pub(crate) fn cone_uniq(&mut self, b: BrepId, sg: &[TmId], k: TmId, e: &[TmId]) -> R<TmId> {
        let n = self.cone_check(b)?;
        if e.len() + 1 != n {
            return Err("internal: cone_uniq".into());
        }
        self.sig_structure(b, sg, "a map into a cone")?;
        let (lifts, ups) = self.cone_lifts(b, sg, n);
        let mut h = vec![k];
        for j in 1..n {
            let d = self.cone_det(b, sg, &ups, &h, j)?;
            let lam = self.cone_lueq(sg[j])?;
            let se = self.esym1(e[j - 1])?;
            let l2 = self.etr_any(lam, se)?;
            h.push(self.etr_any(d, l2)?);
        }
        // C over h⃗
        let mut hv: Vec<VarId> = vec![];
        let mut ht: Vec<TmId> = vec![];
        for j in 0..n {
            let ty = self.sig_mor_ty(b, sg, &ups, &ht, j)?;
            let v = self.st.fresh_var(&format!("h{}", j), ty, Marks::default());
            hv.push(v);
            ht.push(self.st.var(v));
        }
        let lt = self.infer(lifts[0])?;
        let body = self.st.ty(Ty::Eqv(lt, lifts[0], ht[0]));
        let c = self.st.close_ty(body, &hv);
        let p = self.refl(lifts[0])?;
        let mut a = sg.to_vec();
        a.extend(h);
        a.push(p);
        let u = self.st.tm(Tm::Sg(SgK::Unit(c), b, a));
        self.infer(u)?;
        Ok(u)
    }

    /// η : [h ; υ⃗]_W ≡ h
    pub(crate) fn cone_eta_eq(&mut self, b: BrepId, h: TmId) -> R<TmId> {
        let n = self.cone_check(b)?;
        let (_, ups) = self.cone_lifts(b, &[], n);
        let ht = self.infer(h)?;
        let (_, v, _) = self.arr_parts(ht, "η of a cone")?;
        let mut sg = vec![v];
        let mut e = vec![];
        for j in 1..n {
            let s = self.comp(h, ups[j])?;
            sg.push(s);
            e.push(self.refl(s)?);
        }
        self.cone_uniq(b, &sg, h, &e)
    }

    // ---------------------------------------------------------------
    // (lift→) for a cone (slice 0): an arrow [c⃗] → [c⃗′] from legs
    // m_j : c_j → c′_j, through (lift) in the multimaps (V, I ▸ –)
    //
    //   p_j := [c_j, c′_j, m_j] : (V, I ▸ A_j)                (arrow), j = 0
    //   T := First{ (X : *) (m : (V, I ▸ X)) },  â_j := [A_j, p_j]_X
    //   σ := [T; â⃗]_W ∘ υ_m : (V, I ▸ L)
    //   κ_z : σ[z] ≡ [c⃗] (z = x₀), [c⃗′] (z = x₁)           uniq, at the legs
    //       σ[z] ; π_j ≡ υ_m[z] ; ([â⃗] ; π_j) ≡ υ_m[z] ; â_j ≡ (â_j ∘ υ_m)[z] ≡ p_j[z] ≡ c_j
    //   result := mv(σ[i], κ₀, κ₁)

    fn cone_gen_head(&mut self, key: &str, build: &mut dyn FnMut(&mut Checker, &mut Gen) -> R<TyId>) -> R<HeadId> {
        if let Some(&h) = self.cone_heads.get(key) {
            return Ok(h);
        }
        let mut g = Gen { vs: vec![] };
        let ty = build(self, &mut g)?;
        let h = self.gen_head(&g, ty, key)?;
        self.cone_heads.insert(key.to_string(), h);
        Ok(h)
    }

    /// u ≡ 1 ∘ u for u : (V, J ▸ X)
    fn cone_munit(&mut self, u: TmId) -> R<TmId> {
        let ut = self.infer(u)?;
        let (ins, out) = self.op_parts(ut).ok_or("internal: cone_munit")?;
        let n = ins.len();
        let h = self.cone_gen_head(&format!("munit{}", n), &mut |ck, g| {
            let ws = ck.objs_n(g, n, "W");
            let x = g.v(ck, "X", ck.st.star);
            let mt = ck.st.multi(ws, x);
            let gu = g.v(ck, "u", mt);
            let ix = ck.id(x)?;
            let r = ck.mcomp_canon(vec![ix, gu])?;
            Ok(ck.st.ty(Ty::Eqv(mt, gu, r)))
        })?;
        let mut a = ins;
        a.extend([out, u]);
        self.coh_at(h, a)
    }

    /// the contexts of A1 and A2: V J T0 : *, u : (V, J ▸ T0), z : ( ▸ J)
    fn cone_vjz(ck: &mut Checker, g: &mut Gen) -> (TmId, TmId, TmId, TmId, TmId) {
        let star = ck.st.star;
        let v = g.v(ck, "V", star);
        let j = g.v(ck, "J", star);
        let t0 = g.v(ck, "T0", star);
        let ut = ck.st.multi(vec![v, j], t0);
        let u = g.v(ck, "u", ut);
        let pt = ck.st.multi(vec![], j);
        let z = g.v(ck, "z", pt);
        (v, j, t0, u, z)
    }

    /// A1 : ((L ∘ u)[z]) ; pa ≡ u[z] ; (L ; pa)
    fn cone_a1(&mut self, v: TmId, jj: TmId, t0: TmId, u: TmId, z: TmId, l: TmId, pa: TmId) -> R<TmId> {
        let h = self.cone_gen_head("A1", &mut |ck, g| {
            let (v, _, t0, u, z) = Checker::cone_vjz(ck, g);
            let star = ck.st.star;
            let p = g.v(ck, "P", star);
            let a = g.v(ck, "A", star);
            let lt = ck.st.arr(star, t0, p);
            let l = g.v(ck, "L", lt);
            let pt = ck.st.arr(star, p, a);
            let pa = g.v(ck, "pa", pt);
            let lu = ck.mcomp_canon(vec![l, u])?;
            let iv = ck.id(v)?;
            let luz = ck.mcomp_canon(vec![lu, iv, z])?;
            let lhs = ck.comp(luz, pa)?;
            let uz = ck.mcomp_canon(vec![u, iv, z])?;
            let lp = ck.comp(l, pa)?;
            let rhs = ck.comp(uz, lp)?;
            let t = ck.infer(lhs)?;
            Ok(ck.st.ty(Ty::Eqv(t, lhs, rhs)))
        })?;
        let (_, p) = self.ends_of(l)?;
        let (_, a) = self.ends_of(pa)?;
        self.coh_at(h, vec![v, jj, t0, u, z, p, a, l, pa])
    }

    /// A2 : u[z] ; g ≡ (g ∘ u)[z]
    fn cone_a2(&mut self, v: TmId, jj: TmId, t0: TmId, u: TmId, z: TmId, gm: TmId) -> R<TmId> {
        let h = self.cone_gen_head("A2", &mut |ck, g| {
            let (v, _, t0, u, z) = Checker::cone_vjz(ck, g);
            let star = ck.st.star;
            let a = g.v(ck, "A", star);
            let gt = ck.st.arr(star, t0, a);
            let gg = g.v(ck, "g", gt);
            let iv = ck.id(v)?;
            let uz = ck.mcomp_canon(vec![u, iv, z])?;
            let lhs = ck.comp(uz, gg)?;
            let gu = ck.mcomp_canon(vec![gg, u])?;
            let rhs = ck.mcomp_canon(vec![gu, iv, z])?;
            let t = ck.infer(lhs)?;
            Ok(ck.st.ty(Ty::Eqv(t, lhs, rhs)))
        })?;
        let (_, a) = self.ends_of(gm)?;
        self.coh_at(h, vec![v, jj, t0, u, z, a, gm])
    }

    /// apm : u[z] ≡ u′[z] from w : u ≡ u′, u, u′ : (V, J ▸ A)
    fn cone_apm(&mut self, v: TmId, jj: TmId, z: TmId, w: TmId) -> R<TmId> {
        let h = self.cone_gen_head("apm", &mut |ck, g| {
            let star = ck.st.star;
            let v = g.v(ck, "V", star);
            let j = g.v(ck, "J", star);
            let a = g.v(ck, "A", star);
            let pt = ck.st.multi(vec![], j);
            let z = g.v(ck, "z", pt);
            let ut = ck.st.multi(vec![v, j], a);
            let u = g.v(ck, "u", ut);
            let u2 = g.v(ck, "u2", ut);
            let wt = ck.st.ty(Ty::Eqv(ut, u, u2));
            g.v(ck, "w", wt);
            let iv = ck.id(v)?;
            let l = ck.mcomp_canon(vec![u, iv, z])?;
            let r = ck.mcomp_canon(vec![u2, iv, z])?;
            let t = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(t, l, r)))
        })?;
        let wt = self.infer(w)?;
        let Ty::Eqv(ut, u, u2) = self.st.tyd(wt).clone() else { return Err("internal: cone_apm".into()) };
        let (_, a) = self.op_parts(ut).ok_or("internal: cone_apm")?;
        self.coh_at(h, vec![v, jj, a, z, u, u2, w])
    }

    fn ends_of(&mut self, f: TmId) -> R<(TmId, TmId)> {
        let t = self.infer(f)?;
        let (_, x, y) = self.arr_parts(t, "cone")?;
        Ok((x, y))
    }

    /// Λ on cells into a cone: [c⃗] → [c⃗′] from m_j : c_j → c′_j
    pub(crate) fn cone_lamc(&mut self, b: BrepId, w: TmId, c: &[TmId], c2: &[TmId], m: &[TmId]) -> R<TmId> {
        let n = self.cone_check(b)?;
        let legs = self.cone_legs(b).ok_or("internal: cone_lamc")?;
        if c.len() + 1 != n || c2.len() + 1 != n || m.len() + 1 != n {
            return Err(format!("Λ on cells into a cone: {} legs", n - 1));
        }
        let star = self.st.star;
        let bi = self.interval()?;
        let icar = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        let x0 = self.st.tm(Tm::Sg(SgK::Up(1), bi, vec![]));
        let x1 = self.st.tm(Tm::Sg(SgK::Up(2), bi, vec![]));
        let ii = self.st.tm(Tm::Sg(SgK::Up(3), bi, vec![]));
        // T := First{ (X : *) (m : (V, I ▸ X)) }
        let xv = self.st.fresh_var("X", star, Marks::default());
        let xt = self.st.var(xv);
        let mty = self.st.multi(vec![w, icar], xt);
        let es = vec![Entry { ty: star, marks: Marks::default() }, Entry { ty: self.st.close_ty(mty, &[xv]), marks: Marks::default() }];
        let tb = self.st.breps.intern(Brep::Sig(false, es));
        self.st.brep_names.entry(tb).or_insert(vec!["X".into(), "m".into()]);
        self.check_brep(tb)?;
        self.sig_table(tb)?;
        let tcar = self.st.tm(Tm::Sg(SgK::Car(0), tb, vec![]));
        let um = self.st.tm(Tm::Sg(SgK::Up(1), tb, vec![]));
        let ups_t = vec![tcar, um];
        let mut p = vec![];
        let mut lt = vec![];
        let mut tbeta = vec![];
        for j in 0..n - 1 {
            let pj = self.st.tm(Tm::Sg(SgK::ArrL, bi, vec![c[j], c2[j], m[j]]));
            self.infer(pj)?;
            let sgj = vec![legs[j], pj];
            let l = self.st.tm(Tm::Sg(SgK::Lift(0), tb, sgj.clone()));
            self.infer(l)?;
            // â_j ∘ υ_m ≡ p_j
            let d = self.cone_det_at(tb, &ups_t, &sgj, &[l], 1, true)?;
            let ds = self.esym1(d)?;
            let l1 = self.st.tm(Tm::Sg(SgK::Lift(1), tb, sgj));
            self.infer(l1)?;
            tbeta.push(self.etr_any(ds, l1)?);
            p.push(pj);
            lt.push(l);
        }
        let mut sgc = vec![tcar];
        sgc.extend(lt.iter().copied());
        let l2 = self.st.tm(Tm::Sg(SgK::Lift(0), b, sgc.clone()));
        self.infer(l2)?;
        let sig = self.mcomp_canon(vec![l2, um])?;
        self.infer(sig)?;
        let iw = self.id(w)?;
        let mut kap = vec![];
        for (z, ends, k) in [(x0, c, SgK::ArrK0), (x1, c2, SgK::ArrK1)] {
            let cz = self.mcomp_canon(vec![sig, iw, z])?;
            self.infer(cz)?;
            let mut e = vec![];
            for j in 0..n - 1 {
                let pij = self.st.tm(Tm::Sg(SgK::Up(j as u32 + 1), b, vec![]));
                let s1 = self.cone_a1(w, icar, tcar, um, z, l2, pij)?;
                let be = self.cone_beta_eq(b, &sgc, j + 1)?;
                let uz = self.mcomp_canon(vec![um, iw, z])?;
                let s2 = self.eqv_whisk_pub(be, &[uz])?;
                let s3 = self.cone_a2(w, icar, tcar, um, z, lt[j])?;
                let s4 = self.cone_apm(w, icar, z, tbeta[j])?;
                let s5 = self.st.tm(Tm::Sg(k, bi, vec![c[j], c2[j], m[j]]));
                self.infer(s5)?;
                let r = self.etr_any(s4, s5)?;
                let r = self.etr_any(s3, r)?;
                let r = self.etr_any(s2, r)?;
                e.push(self.etr_any(s1, r)?);
            }
            let mut sg = vec![w];
            sg.extend_from_slice(ends);
            let u = self.cone_uniq(b, &sg, cz, &e)?;
            kap.push(self.esym1(u)?);
        }
        let ci = self.mcomp_canon(vec![sig, iw, ii])?;
        self.infer(ci)?;
        self.mv(ci, kap[0], kap[1])
    }

    /// σ[i] of `cone_lamc`: the legs m⃗ it was built from
    pub(crate) fn cone_lamc_cyl(&self, t: TmId) -> Option<Vec<TmId>> {
        let Tm::MM(Mm::Comp, a) = self.st.tmd(t) else { return None };
        if a.len() != 3 || !matches!(self.st.tmd(a[2]), Tm::Sg(SgK::Up(3), _, x) if x.is_empty()) {
            return None;
        }
        // L2 ∘ υ_m, which the kernel spells comp(υ_m, L2)
        let (l2, um) = match self.st.tmd(a[0]) {
            Tm::MM(Mm::Comp, s) if s.len() == 2 => (s[0], s[1]),
            Tm::Coh(h, s) if Some(h) == self.canon.get("comp0") && s.len() == 5 => (s[4], s[2]),
            _ => return None,
        };
        if !matches!(self.st.tmd(um), Tm::Sg(SgK::Up(1), _, x) if x.is_empty()) {
            return None;
        }
        let Tm::Sg(SgK::Lift(0), b, sgc) = self.st.tmd(l2) else { return None };
        self.cone_legs(*b)?;
        let mut out = vec![];
        for &l in &sgc[1..] {
            let Tm::Sg(SgK::Lift(0), _, x) = self.st.tmd(l) else { return None };
            let Tm::Sg(SgK::ArrL, _, r) = self.st.tmd(*x.get(1)?) else { return None };
            out.push(*r.get(2)?);
        }
        Some(out)
    }
}
