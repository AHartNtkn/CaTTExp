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

/// the pieces of Λ on cells into a cone, for its β
pub(crate) struct LamcParts {
    pub(crate) phi: TmId,
    pub(crate) c: Vec<TmId>,
    pub(crate) c2: Vec<TmId>,
    pub(crate) ci: TmId,
    pub(crate) kap: Vec<TmId>,
    pub(crate) us: Vec<(TmId, TmId)>,
    pub(crate) steps: Vec<Vec<[TmId; 5]>>,
    #[allow(dead_code)]
    pub(crate) es: Vec<Vec<TmId>>,
    pub(crate) icar: TmId,
    pub(crate) tcar: TmId,
    pub(crate) um: TmId,
    pub(crate) ii: TmId,
    pub(crate) iws: Vec<TmId>,
    pub(crate) ws: Vec<TmId>,
    pub(crate) l2: TmId,
    pub(crate) lt: Vec<TmId>,
    pub(crate) p: Vec<TmId>,
    pub(crate) bi: StructureId,
}

impl Checker {
    /// the targets A_j of a discrete cone, or None
    pub(crate) fn cone_legs(&self, b: StructureId) -> Option<Vec<TmId>> {
        let legs = self.cone_legs_raw(b)?;
        // review A-2 (slice 2): a leg's target is over Γ
        if legs.iter().any(|&a| self.bvar_free_ro(a)) {
            return None;
        }
        Some(legs)
    }

    /// does t mention a bound variable of the enclosing signature, through
    /// coherence and multimap arguments (read-only, for review A-2)
    pub(crate) fn bvar_free_ro(&self, t: TmId) -> bool {
        match self.st.tmd(t) {
            Tm::BVar(..) => true,
            Tm::Coh(_, a) | Tm::MM(_, a) => a.iter().any(|&x| self.bvar_free_ro(x)),
            _ => false,
        }
    }

    fn cone_legs_raw(&self, b: StructureId) -> Option<Vec<TmId>> {
        let Structure::Sig(true, es, _, st) = self.st.structures.get(b) else { return None };
        if !st.is_empty() || es.is_empty() || es[0].ty != self.st.star {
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
    pub(crate) fn cone_structure(&mut self, th: &[TmId], names: &[String]) -> R<StructureId> {
        let es = vec![Entry { ty: self.st.star }; th.len()];
        self.cone_structure_of(&es, th, names)
    }

    /// the cone of a diagram of dimension ≤ 2 with lax cells (sheet §6):
    /// Last{ (W : *) (a_v : W -> A_v) … (r_f : a_y -> comp(a_x, θ_f)) …
    /// (r_α : P(v) -> vcomp(P(u), whiskL(a_x, θ_α))) … }, for the arrows
    /// f : x → y and the 2-cells α : u → v of the diagram, u and v paths from
    /// x to y (`cone_path`). The diagram's entries are in level form and θ
    /// is its image, one term per entry
    pub(crate) fn cone_structure_of(&mut self, es: &[Entry], th: &[TmId], names: &[String]) -> R<StructureId> {
        let star = self.st.star;
        let wv = self.st.fresh_var("W", star);
        let wt = self.st.var(wv);
        let mut vs = vec![wv];
        let mut ses = vec![Entry { ty: star }];
        // the diagram over fresh variables, and the cone's entry at each
        let mut dv: Vec<TmId> = vec![];
        let mut leg: Vec<TmId> = vec![];
        for (i, e) in es.iter().enumerate() {
            let dty = self.st.inst_ty(e.ty, &dv);
            let ty = if dty == star {
                self.st.arr(star, wt, th[i])
            } else {
                let Ty::Arr(a0, u, v) = self.st.tyd(dty).clone() else {
                    return Err("Lim{ Θ | θ }: a diagram has objects, arrows and 2-cells in the last gap; a cell of type ≡ in the cone is written as an entry of Last{…}".into());
                };
                if a0 == star {
                    let (ax, ay) = (self.cone_at(&dv, &leg, u)?, self.cone_at(&dv, &leg, v)?);
                    let r = self.comp(ax, th[i])?;
                    let base = self.infer(r)?;
                    self.st.arr(base, ay, r)
                } else {
                    let (a00, x, _) = self.arr_parts(a0, "Lim{ Θ | θ }: a 2-cell of the diagram")?;
                    if a00 != star {
                        return Err("Lim{ Θ | θ }: a diagram of dimension 3 or more; write its cone as Last{…}".into());
                    }
                    let ax = self.cone_at(&dv, &leg, x)?;
                    let (pu, _) = self.cone_path(&dv, &leg, th, u)?;
                    let (pv, _) = self.cone_path(&dv, &leg, th, v)?;
                    let w = self.whisk_l(ax, th[i])?;
                    let r = self.comp(pu, w)?;
                    let base = self.infer(r)?;
                    self.st.arr(base, pv, r)
                }
            };
            let v = self.st.fresh_var(&names[i], ty);
            ses.push(Entry { ty: self.st.close_ty(ty, &vs) });
            vs.push(v);
            leg.push(self.st.var(v));
            let d = self.st.fresh_var(&names[i], dty);
            dv.push(self.st.var(d));
        }
        let b = self.sig_mk(true, ses);
        let mut nm = vec!["W".to_string()];
        nm.extend(names.iter().cloned());
        let al = self.st.sig_names.entry(b).or_default();
        if !al.contains(&nm) {
            al.push(nm.clone());
        }
        self.st.structure_names.entry(b).or_insert(nm);
        self.check_structure(b)?;
        self.sig_table(b)?;
        Ok(b)
    }

    /// the cone's entry at a variable of the diagram
    fn cone_at(&self, dv: &[TmId], leg: &[TmId], x: TmId) -> R<TmId> {
        dv.iter().position(|&d| d == x).map(|i| leg[i]).ok_or("Lim{ Θ | θ }: the ends of an arrow of the diagram are its objects".into())
    }

    /// The cone at a path u : x → y of the diagram, P(u) : a_y → a_x ; θ(u),
    /// and θ(u) (spec §5.4.2): the entry r_f at an arrow f, ru′ at an
    /// identity, and at u ; v the paste P(v) ; (P(u) ▹ θ(v)) ; assoc
    fn cone_path(&mut self, dv: &[TmId], leg: &[TmId], th: &[TmId], u: TmId) -> R<(TmId, TmId)> {
        if let Some(i) = dv.iter().position(|&d| d == u) {
            return Ok((leg[i], th[i]));
        }
        let ty = self.infer(u)?;
        let (_, x, y) = self.arr_parts(ty, "Lim{ Θ | θ }: a path of the diagram")?;
        let ax = self.cone_at(dv, leg, x)?;
        if x == y && self.id(x)? == u {
            let i = dv.iter().position(|&d| d == x).ok_or("internal: cone_path")?;
            let t = self.id(th[i])?;
            return Ok((self.ru_inv(ax)?, t));
        }
        if let Tm::Coh(_, a) = self.st.tmd(u).clone() {
            // comp's arguments x, y, f, z, g
            if a.len() == 5 && self.comp(a[2], a[4]).ok() == Some(u) {
                let (pf, tf) = self.cone_path(dv, leg, th, a[2])?;
                let (pg, tg) = self.cone_path(dv, leg, th, a[4])?;
                let w = self.whisk_r(pf, tg)?;
                let pw = self.comp(pg, w)?;
                let k = self.assoc_fwd(ax, tf, tg)?;
                return Ok((self.comp(pw, k)?, self.comp(tf, tg)?));
            }
        }
        Err(format!("Lim{{ Θ | θ }}: the path {} of the diagram is not built from its arrows by comp and id", self.pp(u)))
    }

    /// λ : comp(id(x), f) ≡ f, for f : x → y
    pub(crate) fn cone_lueq(&mut self, f: TmId) -> R<TmId> {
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

    /// a limit, or any last structure of one carrier W whose other entries
    /// are legs W → A, A fixed, and cells between maps out of W: the number
    /// of its entries. Formation, legs, (lift) and β at a leg need no more
    pub(crate) fn lim_check(&mut self, b: StructureId) -> R<usize> {
        if !self.is_lim(b) {
            return Err("a limit: a last signature with one carrier W, legs W → A and cells between maps out of W".into());
        }
        Ok(self.sig_entries(b)?.1.len())
    }

    pub(crate) fn is_lim(&mut self, b: StructureId) -> bool {
        let Structure::Sig(true, es, _, st) = self.st.structures.get(b).clone() else { return false };
        let star = self.st.star;
        if !st.is_empty() || es.first().map_or(true, |e| e.ty != star) {
            return false;
        }
        es[1..].iter().all(|e| {
            // down to the maps that the cells of the entry run between
            let mut t = e.ty;
            while let Ty::Arr(a, ..) | Ty::Eqv(a, ..) = self.st.tyd(t) {
                if *a == star {
                    break;
                }
                t = *a;
            }
            match self.st.tyd(t).clone() {
                Ty::Arr(_, x, y) => matches!(self.st.tmd(x), Tm::BVar(0, 0)) && !self.st.has_dangling_bvar(y),
                _ => false,
            }
        })
    }

    /// a discrete cone: a last signature W, a_1 : W → A_1, …, a_n : W → A_n
    pub(crate) fn cone_check(&mut self, b: StructureId) -> R<usize> {
        let (last, es) = self.sig_entries(b)?;
        let star = self.st.star;
        if !last || es.is_empty() || es[0].ty != star {
            return Err("a cone: a last signature whose first entry is its carrier".into());
        }
        let arrows = self.is_arrow_cone(b);
        for e in &es[1..] {
            if arrows && matches!(self.st.tyd(e.ty), Ty::Arr(a0, _, _) if *a0 != star) {
                continue;
            }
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
    pub(crate) fn cone_det(&mut self, b: StructureId, sg: &[TmId], tau: &[TmId], h: &[TmId], j: usize) -> R<TmId> {
        self.cone_det_at(b, sg, tau, h, j, false)
    }

    /// as `cone_det`; with `post`, entry j's target is the carrier at entry
    /// 0 and the cell is p⟨h⟩ ≡ h_X ; p, from (nat-β) and a unit law
    pub(crate) fn cone_det_at(&mut self, b: StructureId, sg: &[TmId], tau: &[TmId], h: &[TmId], j: usize, post: bool) -> R<TmId> {
        let (_, es) = self.sig_entries(b)?;
        let star = self.st.star;
        let lhs_ty = self.sig_mor_ty(b, sg, tau, h, j)?;
        let Ty::Eqv(pt, lhs, _) = self.st.tyd(lhs_ty).clone() else { return Err("internal: cone_det".into()) };
        let (c, bj, pj) = match self.st.tmd(lhs).clone() {
            Tm::Sg(SgK::Nat(c), bj, a) => (c, bj, *a.last().ok_or("internal: cone_det")?),
            _ => return Err("internal: cone_det, not a (con) at (mor) term".into()),
        };
        // C′ over (τ⃗, h⃗) of the first j entries
        let mut tv: Vec<VarId> = vec![];
        let mut tt: Vec<TmId> = vec![];
        for k in 0..j {
            let ty = if es[k].ty == star { star } else { self.st.open_ty(es[k].ty, &tt) };
            let v = self.st.fresh_var(&format!("t{}", k), ty);
            tv.push(v);
            tt.push(self.st.var(v));
        }
        let mut hv: Vec<VarId> = vec![];
        let mut ht: Vec<TmId> = vec![];
        for k in 0..j {
            let ty = self.sig_mor_ty(b, sg, &tt, &ht, k)?;
            let v = self.st.fresh_var(&format!("k{}", k), ty);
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
    fn cone_lifts(&mut self, b: StructureId, sg: &[TmId], n: usize) -> (Vec<TmId>, Vec<TmId>) {
        let lifts = (0..n).map(|k| self.st.tm(Tm::Sg(SgK::Lift(k as u32), b, sg.to_vec()))).collect();
        let ups = (0..n).map(|k| {
            let kk = if k == 0 { SgK::Car(0) } else { SgK::Up(k as u32) };
            self.st.tm(Tm::Sg(kk, b, vec![]))
        }).collect();
        (lifts, ups)
    }

    /// e_j : [σ]_W ; υ_j ≡ σ_j
    pub(crate) fn cone_beta_eq(&mut self, b: StructureId, sg: &[TmId], j: usize) -> R<TmId> {
        let n = self.lim_check(b)?;
        if j >= n || self.cone_legs_at(b, j).is_none() {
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
    pub(crate) fn cone_uniq(&mut self, b: StructureId, sg: &[TmId], k: TmId, e: &[TmId]) -> R<TmId> {
        Ok(self.cone_uniq_parts(b, sg, k, e)?.0)
    }

    /// uniq, with its C and h⃗
    fn cone_uniq_parts(&mut self, b: StructureId, sg: &[TmId], k: TmId, e: &[TmId]) -> R<(TmId, TyId, Vec<TmId>)> {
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
            let v = self.st.fresh_var(&format!("h{}", j), ty);
            hv.push(v);
            ht.push(self.st.var(v));
        }
        let lt = self.infer(lifts[0])?;
        let body = self.st.ty(Ty::Eqv(lt, lifts[0], ht[0]));
        let c = self.st.close_ty(body, &hv);
        let p = self.refl_any(lifts[0])?;
        let mut a = sg.to_vec();
        a.extend(h.iter().copied());
        a.push(p);
        let u = self.st.tm(Tm::Sg(SgK::Unit(c), b, a));
        self.infer(u)?;
        Ok((u, c, h))
    }

    /// η : [h ; υ⃗]_W ≡ h
    pub(crate) fn cone_eta_eq(&mut self, b: StructureId, h: TmId) -> R<TmId> {
        if self.is_arrow_cone(b) {
            return self.ac_eta_eq(b, h);
        }
        let n = self.cone_check(b)?;
        let (_, ups) = self.cone_lifts(b, &[], n);
        let ht = self.infer(h)?;
        let (_, v, _) = self.arr_parts(ht, "η of a cone")?;
        let mut sg = vec![v];
        let mut e = vec![];
        for j in 1..n {
            let s = self.comp(h, ups[j])?;
            sg.push(s);
            e.push(self.refl_any(s)?);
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

    pub(crate) fn cone_gen_head(&mut self, key: &str, build: &mut dyn FnMut(&mut Checker, &mut Gen) -> R<TyId>) -> R<HeadId> {
        if let Some(&h) = self.cone_heads.get(key) {
            return Ok(h);
        }
        let mut g = Gen { vs: vec![] };
        let ty = build(self, &mut g)?;
        let h = self.gen_head(&g, ty, key)?;
        self.cone_heads.insert(key.to_string(), h);
        Ok(h)
    }

    pub(crate) fn cone_munit_pub(&mut self, u: TmId) -> R<TmId> {
        self.cone_munit(u)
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
    fn cone_vjz(ck: &mut Checker, g: &mut Gen, n: usize) -> (Vec<TmId>, TmId, TmId, TmId, TmId) {
        let star = ck.st.star;
        let v: Vec<TmId> = (0..n).map(|i| g.v(ck, &format!("V{}", i), star)).collect();
        let j = g.v(ck, "J", star);
        let t0 = g.v(ck, "T0", star);
        let ut = ck.st.multi([v.clone(), vec![j]].concat(), t0);
        let u = g.v(ck, "u", ut);
        let pt = ck.st.multi(vec![], j);
        let z = g.v(ck, "z", pt);
        (v, j, t0, u, z)
    }

    /// A1 : ((L ∘ u)[z]) ; pa ≡ u[z] ; (L ; pa)
    pub(crate) fn cone_a1(&mut self, vs: &[TmId], jj: TmId, t0: TmId, u: TmId, z: TmId, l: TmId, pa: TmId) -> R<TmId> {
        let n = vs.len();
        let h = self.cone_gen_head(&format!("A1_{}", n), &mut |ck, g| {
            let (v, _, t0, u, z) = Checker::cone_vjz(ck, g, n);
            let star = ck.st.star;
            let p = g.v(ck, "P", star);
            let a = g.v(ck, "A", star);
            let lt = ck.st.arr(star, t0, p);
            let l = g.v(ck, "L", lt);
            let pt = ck.st.arr(star, p, a);
            let pa = g.v(ck, "pa", pt);
            let lu = ck.mcomp_canon(vec![l, u])?;
            let iv: Vec<TmId> = v.iter().map(|x| ck.slot(*x)).collect::<R<Vec<_>>>()?;
            let luz = ck.mcomp_canon([vec![lu], iv.clone(), vec![z]].concat())?;
            let lhs = ck.comp(luz, pa)?;
            let uz = ck.mcomp_canon([vec![u], iv.clone(), vec![z]].concat())?;
            let lp = ck.comp(l, pa)?;
            let rhs = ck.comp(uz, lp)?;
            let t = ck.infer(lhs)?;
            Ok(ck.st.ty(Ty::Eqv(t, lhs, rhs)))
        })?;
        let (_, p) = self.ends_of(l)?;
        let (_, a) = self.ends_of(pa)?;
        self.coh_at(h, [vs.to_vec(), vec![jj, t0, u, z, p, a, l, pa]].concat())
    }

    /// A2 : u[z] ; g ≡ (g ∘ u)[z]
    pub(crate) fn cone_a2(&mut self, vs: &[TmId], jj: TmId, t0: TmId, u: TmId, z: TmId, gm: TmId) -> R<TmId> {
        let n = vs.len();
        let h = self.cone_gen_head(&format!("A2_{}", n), &mut |ck, g| {
            let (v, _, t0, u, z) = Checker::cone_vjz(ck, g, n);
            let star = ck.st.star;
            let a = g.v(ck, "A", star);
            let gt = ck.st.arr(star, t0, a);
            let gg = g.v(ck, "g", gt);
            let iv: Vec<TmId> = v.iter().map(|x| ck.slot(*x)).collect::<R<Vec<_>>>()?;
            let uz = ck.mcomp_canon([vec![u], iv.clone(), vec![z]].concat())?;
            let lhs = ck.comp(uz, gg)?;
            let gu = ck.mcomp_canon(vec![gg, u])?;
            let rhs = ck.mcomp_canon([vec![gu], iv.clone(), vec![z]].concat())?;
            let t = ck.infer(lhs)?;
            Ok(ck.st.ty(Ty::Eqv(t, lhs, rhs)))
        })?;
        let (_, a) = self.ends_of(gm)?;
        self.coh_at(h, [vs.to_vec(), vec![jj, t0, u, z, a, gm]].concat())
    }

    /// apm : u[z] ≡ u′[z] from w : u ≡ u′, u, u′ : (V, J ▸ A)
    pub(crate) fn cone_apm(&mut self, vs: &[TmId], jj: TmId, z: TmId, w: TmId) -> R<TmId> {
        let n = vs.len();
        let h = self.cone_gen_head(&format!("apm_{}", n), &mut |ck, g| {
            let star = ck.st.star;
            let v: Vec<TmId> = (0..n).map(|i| g.v(ck, &format!("V{}", i), star)).collect();
            let j = g.v(ck, "J", star);
            let a = g.v(ck, "A", star);
            let pt = ck.st.multi(vec![], j);
            let z = g.v(ck, "z", pt);
            let ut = ck.st.multi([v.clone(), vec![j]].concat(), a);
            let u = g.v(ck, "u", ut);
            let u2 = g.v(ck, "u2", ut);
            let wt = ck.st.ty(Ty::Eqv(ut, u, u2));
            g.v(ck, "w", wt);
            let iv: Vec<TmId> = v.iter().map(|x| ck.slot(*x)).collect::<R<Vec<_>>>()?;
            let l = ck.mcomp_canon([vec![u], iv.clone(), vec![z]].concat())?;
            let r = ck.mcomp_canon([vec![u2], iv.clone(), vec![z]].concat())?;
            let t = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(t, l, r)))
        })?;
        let wt = self.infer(w)?;
        let Ty::Eqv(ut, u, u2) = self.st.tyd(wt).clone() else { return Err("internal: cone_apm".into()) };
        let (_, a) = self.op_parts(ut).ok_or("internal: cone_apm")?;
        self.coh_at(h, [vs.to_vec(), vec![jj, a, z, u, u2, w]].concat())
    }

    fn ends_of(&mut self, f: TmId) -> R<(TmId, TmId)> {
        let t = self.infer(f)?;
        let (_, x, y) = self.arr_parts(t, "cone")?;
        Ok((x, y))
    }

    /// Λ on cells into a cone: [c⃗] → [c⃗′] from m_j : c_j → c′_j
    pub(crate) fn cone_lamc(&mut self, b: StructureId, w: TmId, c: &[TmId], c2: &[TmId], m: &[TmId]) -> R<TmId> {
        let phi = self.cone_lamc_parts(b, w, c, c2, m)?.phi;
        self.cone_lamc_of.insert(phi, (b, w, c.to_vec(), c2.to_vec(), m.to_vec()));
        Ok(phi)
    }

    /// the pieces of Λ on cells, for its Inv (laminv.rs)
    pub(crate) fn cone_lamc_view(&mut self, b: StructureId, w: TmId, c: &[TmId], c2: &[TmId], m: &[TmId]) -> R<LamcParts> {
        self.cone_lamc_parts(b, w, c, c2, m)
    }

    fn cone_lamc_parts(&mut self, b: StructureId, w: TmId, c: &[TmId], c2: &[TmId], m: &[TmId]) -> R<LamcParts> {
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
        let xv = self.st.fresh_var("X", star);
        let xt = self.st.var(xv);
        // the apex's inputs: a list object ⟪A, B⟫ gives (A, B, I ▸ X)
        let ws: Vec<TmId> = match self.st.tmd(w).clone() {
            Tm::MM(Mm::Lst, xs) => xs,
            _ => vec![w],
        };
        let mty = self.st.multi([ws.clone(), vec![icar]].concat(), xt);
        let es = vec![Entry { ty: star }, Entry { ty: self.st.close_ty(mty, &[xv]) }];
        let tb = self.sig_mk(false, es);
        self.st.structure_names.entry(tb).or_insert(vec!["X".into(), "m".into()]);
        self.check_structure(tb)?;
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
        let iws: Vec<TmId> = ws.iter().map(|x| self.slot(*x)).collect::<R<Vec<_>>>()?;
        let mut kap = vec![];
        let mut steps: Vec<Vec<[TmId; 5]>> = vec![];
        let mut es: Vec<Vec<TmId>> = vec![];
        let mut us = vec![];
        for (z, ends, k) in [(x0, c, SgK::ArrK0), (x1, c2, SgK::ArrK1)] {
            let cz = self.mcomp_canon([vec![sig], iws.clone(), vec![z]].concat())?;
            self.infer(cz)?;
            let mut e = vec![];
            let mut st5 = vec![];
            for j in 0..n - 1 {
                let pij = self.st.tm(Tm::Sg(SgK::Up(j as u32 + 1), b, vec![]));
                let s1 = self.cone_a1(&ws, icar, tcar, um, z, l2, pij)?;
                let be = self.cone_beta_eq(b, &sgc, j + 1)?;
                let uz = self.mcomp_canon([vec![um], iws.clone(), vec![z]].concat())?;
                let s2 = self.eqv_whisk_pub(be, &[uz])?;
                let s3 = self.cone_a2(&ws, icar, tcar, um, z, lt[j])?;
                let s4 = self.cone_apm(&ws, icar, z, tbeta[j])?;
                let s5 = self.st.tm(Tm::Sg(k, bi, vec![c[j], c2[j], m[j]]));
                self.infer(s5)?;
                let r = self.etr_any(s4, s5)?;
                let r = self.etr_any(s3, r)?;
                let r = self.etr_any(s2, r)?;
                e.push(self.etr_any(s1, r)?);
                st5.push([s1, s2, s3, s4, s5]);
            }
            let mut sg = vec![w];
            sg.extend_from_slice(ends);
            let u = self.cone_uniq(b, &sg, cz, &e)?;
            kap.push(self.esym1(u)?);
            us.push((u, cz));
            steps.push(st5);
            es.push(e);
        }
        let ci = self.mcomp_canon([vec![sig], iws.clone(), vec![ii]].concat())?;
        self.infer(ci)?;
        let phi = self.mv(ci, kap[0], kap[1])?;
        Ok(LamcParts { phi, c: c.to_vec(), c2: c2.to_vec(), ci, kap, us, steps, es, icar, tcar, um, ii, iws, ws: ws.clone(), l2, lt, p, bi })
    }

    // ---------------------------------------------------------------
    // β of Λ on cells into a cone (betaC), at leg v:
    //
    //   vcomp(Φ ▹ π_v, |e′_v|) ≡ mv(σ[i] ▹ π_v, κ₀ ▹ π_v, (κ₁ ▹ π_v) ; e′_v)     C12
    //     ≡ mv(σ[i] ▹ π_v, E₀ ; e_v⁻¹, E₁ ; refl)                             C6, from Lk
    //     ≡ mv(mv(σ[i] ▹ π_v, E₀, E₁), e_v⁻¹, refl)                           C5
    //     ≡ mv(m_v, e_v⁻¹, refl)                                              C7, the chain Q
    //     ≡ vcomp(|e_v|, m_v)                                                 C3
    //
    // Q : mv(σ[i] ▹ π_v, E₀, E₁) ≡ m_v runs through the five steps of E at
    // the cell i (A1, whiskering by β, A2, β of T at m, κᵢ of (arrow)).
    // Lk : (uniq ▹ π_v)⁻¹ ; e_v ≡ E is (unit) at the type of that ≡, whose
    // value at the lift is (unit-β).

    /// generic variables for the boundary of a type, and the actual terms
    fn cone_tower(&mut self, g: &mut Gen, ty: TyId, args: &mut Vec<TmId>) -> R<TyId> {
        let star = self.st.star;
        if ty != star {
            if let Some((ins, out)) = self.op_parts(ty) {
                let mut ws = vec![];
                for (i, x) in ins.into_iter().enumerate() {
                    ws.push(g.v(self, &format!("W{}", i), star));
                    args.push(x);
                }
                let c = g.v(self, "C", star);
                args.push(out);
                return Ok(self.st.multi(ws, c));
            }
        }
        match self.st.tyd(ty).clone() {
            Ty::Arr(b, x, y) | Ty::Eqv(b, x, y) => {
                let gb = self.cone_tower(g, b, args)?;
                let gx = g.v(self, "x", gb);
                args.push(x);
                let gy = g.v(self, "y", gb);
                args.push(y);
                Ok(match self.st.tyd(ty) {
                    Ty::Arr(..) => self.st.arr(gb, gx, gy),
                    _ => self.st.ty(Ty::Eqv(gb, gx, gy)),
                })
            }
            _ => Err("internal: cone_tower".into()),
        }
    }

    /// esym at any type: k : x ≡ y ⟹ y ≡ x
    pub(crate) fn cone_esym(&mut self, k: TmId) -> R<TmId> {
        let kt = self.infer(k)?;
        let mut g = Gen { vs: vec![] };
        let mut args = vec![];
        let gt = self.cone_tower(&mut g, kt, &mut args)?;
        let gk = g.v(self, "k", gt);
        let _ = gk;
        args.push(k);
        let Ty::Eqv(b, x, y) = self.st.tyd(gt).clone() else { return Err("internal: cone_esym".into()) };
        let ty = self.st.ty(Ty::Eqv(b, y, x));
        let h = self.gen_head(&g, ty, "esym")?;
        self.coh_at(h, args)
    }

    /// etr at any type: k : x ≡ y, l : y ≡ z ⟹ x ≡ z
    pub(crate) fn cone_etr(&mut self, k: TmId, l: TmId) -> R<TmId> {
        let kt = self.infer(k)?;
        let lt = self.infer(l)?;
        let Ty::Eqv(_, _, z) = self.st.tyd(lt).clone() else { return Err("internal: cone_etr".into()) };
        let mut g = Gen { vs: vec![] };
        let mut args = vec![];
        let gt = self.cone_tower(&mut g, kt, &mut args)?;
        let Ty::Eqv(b, _, y) = self.st.tyd(gt).clone() else { return Err("internal: cone_etr".into()) };
        g.v(self, "k", gt);
        args.push(k);
        let gz = g.v(self, "z", b);
        args.push(z);
        let x = match self.st.tyd(gt) { Ty::Eqv(_, x, _) => *x, _ => unreachable!() };
        let t2 = self.st.ty(Ty::Eqv(b, y, gz));
        g.v(self, "l", t2);
        args.push(l);
        let ty = self.st.ty(Ty::Eqv(b, x, gz));
        let h = self.gen_head(&g, ty, "etr")?;
        self.coh_at(h, args)
    }

    /// apl : comp(u, g) ≡ comp(v, g) from t : u ≡ v, u, v : x → y, g : y → z
    fn cone_apl(&mut self, t: TmId, gm: TmId) -> R<TmId> {
        let tt = self.infer(t)?;
        let Ty::Eqv(b, u, v) = self.st.tyd(tt).clone() else { return Err("internal: cone_apl".into()) };
        let (_, x, y) = self.arr_parts(b, "apl")?;
        let (_, z) = self.ends_of(gm)?;
        let xs = self.cone_ins(x);
        let nx = xs.len();
        let h = self.cone_gen_head(&format!("apl_{}", nx), &mut |ck, g| {
            let star = ck.st.star;
            let x: Vec<TmId> = (0..nx).map(|i| g.v(ck, &format!("x{}", i), star)).collect();
            let y = g.v(ck, "y", star);
            let mt = ck.st.multi(x.clone(), y);
            let u = g.v(ck, "u", mt);
            let v = g.v(ck, "v", mt);
            let et = ck.st.ty(Ty::Eqv(mt, u, v));
            g.v(ck, "t", et);
            let z = g.v(ck, "z", star);
            let gt = ck.st.arr(star, y, z);
            let gg = g.v(ck, "g", gt);
            let l = ck.comp(u, gg)?;
            let r = ck.comp(v, gg)?;
            let lt = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(lt, l, r)))
        })?;
        self.coh_at(h, [xs.clone(), vec![y, u, v, t, z, gm]].concat())
    }

    /// the generic context (V A : *) (f g : V → A) (y : f → g) of the mv coherences
    fn cone_vfgy(ck: &mut Checker, g: &mut Gen, n: usize) -> (Vec<TmId>, TmId, TmId, TmId, TmId, TyId) {
        let star = ck.st.star;
        let v: Vec<TmId> = (0..n).map(|i| g.v(ck, &format!("V{}", i), star)).collect();
        let a = g.v(ck, "A", star);
        let mt = ck.st.multi(v.clone(), a);
        let f = g.v(ck, "f", mt);
        let gg = g.v(ck, "g", mt);
        let ct = ck.st.arr(mt, f, gg);
        let y = g.v(ck, "y", ct);
        (v, a, f, gg, y, mt)
    }

    /// The inputs of a map out of v: a list object's items, else [v]
    fn cone_ins(&self, v: TmId) -> Vec<TmId> {
        match self.st.tmd(v) {
            Tm::MM(Mm::Lst, xs) => xs.clone(),
            _ => vec![v],
        }
    }

    fn cone_cell_ends(&mut self, y: TmId) -> R<(TmId, TmId, TmId, TmId)> {
        let yt = self.infer(y)?;
        let (mt, f, gg) = self.arr_parts(yt, "cone")?;
        let (_, v, a) = self.arr_parts(mt, "cone")?;
        Ok((v, a, f, gg))
    }

    fn eq_rhs(&mut self, k: TmId) -> R<TmId> {
        let t = self.infer(k)?;
        match self.st.tyd(t).clone() {
            Ty::Eqv(_, _, y) => Ok(y),
            _ => Err("internal: an ≡ expected".into()),
        }
    }

    /// C5 : mv(mv(y, a, b), a₂, b₂) ≡ mv(y, a ; a₂, b ; b₂)
    pub(crate) fn cone_c5(&mut self, y: TmId, a: TmId, b: TmId, a2: TmId, b2: TmId) -> R<TmId> {
        let (v, aa, f, gg) = self.cone_cell_ends(y)?;
        let (f1, g1, f2, g2) = (self.eq_rhs(a)?, self.eq_rhs(b)?, self.eq_rhs(a2)?, self.eq_rhs(b2)?);
        let vs = self.cone_ins(v);
        let n = vs.len();
        let h = self.cone_gen_head(&format!("C5_{}", n), &mut |ck, g| {
            let (_, _, f, gg, y, mt) = Checker::cone_vfgy(ck, g, n);
            let f1 = g.v(ck, "f1", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f, f1));
            let a = g.v(ck, "a", t);
            let g1 = g.v(ck, "g1", mt);
            let t = ck.st.ty(Ty::Eqv(mt, gg, g1));
            let b = g.v(ck, "b", t);
            let f2 = g.v(ck, "f2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f1, f2));
            let a2 = g.v(ck, "a2", t);
            let g2 = g.v(ck, "g2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, g1, g2));
            let b2 = g.v(ck, "b2", t);
            let m1 = ck.mv(y, a, b)?;
            let l = ck.mv(m1, a2, b2)?;
            let aa2 = ck.etr_any(a, a2)?;
            let bb2 = ck.etr_any(b, b2)?;
            let r = ck.mv(y, aa2, bb2)?;
            let lt = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(lt, l, r)))
        })?;
        self.coh_at(h, [vs.clone(), vec![aa, f, gg, y, f1, a, g1, b, f2, a2, g2, b2]].concat())
    }

    /// C7 : mv(y, a, b) ≡ mv(y₂, a, b) from r : y ≡ y₂
    pub(crate) fn cone_c7(&mut self, r: TmId, a: TmId, b: TmId) -> R<TmId> {
        let rt = self.infer(r)?;
        let Ty::Eqv(_, y, y2) = self.st.tyd(rt).clone() else { return Err("internal: cone_c7".into()) };
        let (v, aa, f, gg) = self.cone_cell_ends(y)?;
        let (f1, g1) = (self.eq_rhs(a)?, self.eq_rhs(b)?);
        let vs = self.cone_ins(v);
        let n = vs.len();
        let h = self.cone_gen_head(&format!("C7_{}", n), &mut |ck, g| {
            let (_, _, f, gg, y, mt) = Checker::cone_vfgy(ck, g, n);
            let ct = ck.st.arr(mt, f, gg);
            let y2 = g.v(ck, "y2", ct);
            let t = ck.st.ty(Ty::Eqv(ct, y, y2));
            g.v(ck, "r", t);
            let f1 = g.v(ck, "f1", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f, f1));
            let a = g.v(ck, "a", t);
            let g1 = g.v(ck, "g1", mt);
            let t = ck.st.ty(Ty::Eqv(mt, gg, g1));
            let b = g.v(ck, "b", t);
            let l = ck.mv(y, a, b)?;
            let rr = ck.mv(y2, a, b)?;
            let lt = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(lt, l, rr)))
        })?;
        self.coh_at(h, [vs.clone(), vec![aa, f, gg, y, y2, r, f1, a, g1, b]].concat())
    }

    /// C6 : mv(y, a, b) ≡ mv(y, a₂, b₂) from p : a ≡ a₂, q : b ≡ b₂
    pub(crate) fn cone_c6(&mut self, y: TmId, p: TmId, q: TmId) -> R<TmId> {
        let (v, aa, f, gg) = self.cone_cell_ends(y)?;
        let pt = self.infer(p)?;
        let Ty::Eqv(_, a, a2) = self.st.tyd(pt).clone() else { return Err("internal: cone_c6".into()) };
        let qt = self.infer(q)?;
        let Ty::Eqv(_, b, b2) = self.st.tyd(qt).clone() else { return Err("internal: cone_c6".into()) };
        let (f1, g1) = (self.eq_rhs(a)?, self.eq_rhs(b)?);
        let vs = self.cone_ins(v);
        let n = vs.len();
        let h = self.cone_gen_head(&format!("C6_{}", n), &mut |ck, g| {
            let (_, _, f, gg, y, mt) = Checker::cone_vfgy(ck, g, n);
            let f1 = g.v(ck, "f1", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f, f1));
            let a = g.v(ck, "a", t);
            let a2 = g.v(ck, "a2", t);
            let t2 = ck.st.ty(Ty::Eqv(t, a, a2));
            g.v(ck, "p", t2);
            let g1 = g.v(ck, "g1", mt);
            let t = ck.st.ty(Ty::Eqv(mt, gg, g1));
            let b = g.v(ck, "b", t);
            let b2 = g.v(ck, "b2", t);
            let t2 = ck.st.ty(Ty::Eqv(t, b, b2));
            g.v(ck, "q", t2);
            let l = ck.mv(y, a, b)?;
            let r = ck.mv(y, a2, b2)?;
            let lt = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(lt, l, r)))
        })?;
        self.coh_at(h, [vs.clone(), vec![aa, f, gg, y, f1, a, a2, p, g1, b, b2, q]].concat())
    }

    /// C12 : vcomp(mv(y, k₀, k₁) ▹ pa, |e|) ≡ mv(y ▹ pa, k₀ ▹ pa, (k₁ ▹ pa) ; e)
    fn cone_c12(&mut self, y: TmId, k0: TmId, k1: TmId, pa: TmId, e: TmId) -> R<TmId> {
        let (v, l, f, gg) = self.cone_cell_ends(y)?;
        let (f2, g2) = (self.eq_rhs(k0)?, self.eq_rhs(k1)?);
        let (_, a) = self.ends_of(pa)?;
        let hh = self.eq_rhs(e)?;
        let vs = self.cone_ins(v);
        let n = vs.len();
        let h = self.cone_gen_head(&format!("C12_{}", n), &mut |ck, g| {
            let (_, _, f, gg, y, mt) = Checker::cone_vfgy(ck, g, n);
            let f2 = g.v(ck, "f2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f, f2));
            let k0 = g.v(ck, "k0", t);
            let g2 = g.v(ck, "g2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, gg, g2));
            let k1 = g.v(ck, "k1", t);
            let star = ck.st.star;
            let a = g.v(ck, "A2", star);
            let lt = match ck.st.tyd(mt).clone() { Ty::Arr(_, _, l) => l, _ => unreachable!() };
            let pt = ck.st.arr(star, lt, a);
            let pa = g.v(ck, "pa", pt);
            let v = match ck.st.tyd(mt).clone() { Ty::Arr(_, v, _) => v, _ => unreachable!() };
            let ht = ck.st.arr(star, v, a);
            let hh = g.v(ck, "h", ht);
            let g2p = ck.comp(g2, pa)?;
            let et = ck.st.ty(Ty::Eqv(ht, g2p, hh));
            let e = g.v(ck, "e", et);
            let m = ck.mv(y, k0, k1)?;
            let mw = ck.whisk_r(m, pa)?;
            let ae = ck.coh_abs(e)?;
            let lhs = ck.comp(mw, ae)?;
            let yw = ck.whisk_r(y, pa)?;
            let a0 = ck.cone_apl(k0, pa)?;
            let a1 = ck.cone_apl(k1, pa)?;
            let a1e = ck.etr_any(a1, e)?;
            let rhs = ck.mv(yw, a0, a1e)?;
            let t = ck.infer(lhs)?;
            Ok(ck.st.ty(Ty::Eqv(t, lhs, rhs)))
        })?;
        self.coh_at(h, [vs.clone(), vec![l, f, gg, y, f2, k0, g2, k1, a, pa, hh, e]].concat())
    }

    /// C3 : vcomp(|e|, m) ≡ mv(m, e⁻¹, refl)
    fn cone_c3(&mut self, e: TmId, m: TmId) -> R<TmId> {
        let et = self.infer(e)?;
        let Ty::Eqv(mt, f, gg) = self.st.tyd(et).clone() else { return Err("internal: cone_c3".into()) };
        let (_, v, a) = self.arr_parts(mt, "cone")?;
        let mtt = self.infer(m)?;
        let (_, _, hh) = self.arr_parts(mtt, "cone")?;
        let vs = self.cone_ins(v);
        let n = vs.len();
        let h = self.cone_gen_head(&format!("C3_{}", n), &mut |ck, g| {
            let star = ck.st.star;
            let v: Vec<TmId> = (0..n).map(|i| g.v(ck, &format!("V{}", i), star)).collect();
            let a = g.v(ck, "A", star);
            let mt = ck.st.multi(v.clone(), a);
            let f = g.v(ck, "f", mt);
            let gg = g.v(ck, "g", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f, gg));
            let e = g.v(ck, "e", t);
            let hh = g.v(ck, "h", mt);
            let ct = ck.st.arr(mt, gg, hh);
            let m = g.v(ck, "m", ct);
            let ae = ck.coh_abs(e)?;
            let l = ck.comp(ae, m)?;
            let es = ck.esym1(e)?;
            let rf = ck.refl_any(hh)?;
            let r = ck.mv(m, es, rf)?;
            let lt = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(lt, l, r)))
        })?;
        self.coh_at(h, [vs.clone(), vec![a, f, gg, e, hh, m]].concat())
    }

    /// C8 : apl(k⁻¹, pa) ≡ apl(k, pa)⁻¹
    pub(crate) fn cone_c8(&mut self, k: TmId, pa: TmId) -> R<TmId> {
        let kt = self.infer(k)?;
        let Ty::Eqv(mt, f, f2) = self.st.tyd(kt).clone() else { return Err("internal: cone_c8".into()) };
        let (_, v, l) = self.arr_parts(mt, "cone")?;
        let (_, a) = self.ends_of(pa)?;
        let vs = self.cone_ins(v);
        let n = vs.len();
        let h = self.cone_gen_head(&format!("C8_{}", n), &mut |ck, g| {
            let star = ck.st.star;
            let v: Vec<TmId> = (0..n).map(|i| g.v(ck, &format!("V{}", i), star)).collect();
            let l = g.v(ck, "L", star);
            let mt = ck.st.multi(v.clone(), l);
            let f = g.v(ck, "f", mt);
            let f2 = g.v(ck, "f2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f, f2));
            let k = g.v(ck, "k", t);
            let a = g.v(ck, "A", star);
            let pt = ck.st.arr(star, l, a);
            let pa = g.v(ck, "pa", pt);
            let ks = ck.esym1(k)?;
            let lhs = ck.cone_apl(ks, pa)?;
            let ak = ck.cone_apl(k, pa)?;
            let rhs = ck.esym1(ak)?;
            let lt = ck.infer(lhs)?;
            Ok(ck.st.ty(Ty::Eqv(lt, lhs, rhs)))
        })?;
        self.coh_at(h, [vs.clone(), vec![l, f, f2, k, a, pa]].concat())
    }

    /// C9 : from L : c⁻¹ ; e ≡ E, c⁻¹ ≡ E ; e⁻¹
    pub(crate) fn cone_c9(&mut self, c: TmId, e: TmId, ee: TmId, lk: TmId) -> R<TmId> {
        let ct = self.infer(c)?;
        let Ty::Eqv(mt, n, p) = self.st.tyd(ct).clone() else { return Err("internal: cone_c9".into()) };
        let (_, x, y) = self.arr_parts(mt, "cone")?;
        let q = self.eq_rhs(e)?;
        let xs = self.cone_ins(x);
        let nx = xs.len();
        let h = self.cone_gen_head(&format!("C9_{}", nx), &mut |ck, g| {
            let star = ck.st.star;
            let x: Vec<TmId> = (0..nx).map(|i| g.v(ck, &format!("x{}", i), star)).collect();
            let y = g.v(ck, "y", star);
            let mt = ck.st.multi(x.clone(), y);
            let n = g.v(ck, "n", mt);
            let p = g.v(ck, "p", mt);
            let t = ck.st.ty(Ty::Eqv(mt, n, p));
            let c = g.v(ck, "c", t);
            let q = g.v(ck, "q", mt);
            let t = ck.st.ty(Ty::Eqv(mt, n, q));
            let e = g.v(ck, "e", t);
            let t = ck.st.ty(Ty::Eqv(mt, p, q));
            let ee = g.v(ck, "E", t);
            let cs = ck.esym1(c)?;
            let l0 = ck.etr_any(cs, e)?;
            let t0 = ck.infer(l0)?;
            let t = ck.st.ty(Ty::Eqv(t0, l0, ee));
            g.v(ck, "L", t);
            let es = ck.esym1(e)?;
            let r = ck.etr_any(ee, es)?;
            let tc = ck.infer(cs)?;
            Ok(ck.st.ty(Ty::Eqv(tc, cs, r)))
        })?;
        self.coh_at(h, [xs.clone(), vec![y, n, p, c, q, e, ee, lk]].concat())
    }

    /// C11 : E ; refl ≡ E
    pub(crate) fn cone_c11(&mut self, ee: TmId) -> R<TmId> {
        let et = self.infer(ee)?;
        let Ty::Eqv(mt, p, q) = self.st.tyd(et).clone() else { return Err("internal: cone_c11".into()) };
        let (_, x, y) = self.arr_parts(mt, "cone")?;
        let xs = self.cone_ins(x);
        let nx = xs.len();
        let h = self.cone_gen_head(&format!("C11_{}", nx), &mut |ck, g| {
            let star = ck.st.star;
            let x: Vec<TmId> = (0..nx).map(|i| g.v(ck, &format!("x{}", i), star)).collect();
            let y = g.v(ck, "y", star);
            let mt = ck.st.multi(x.clone(), y);
            let p = g.v(ck, "p", mt);
            let q = g.v(ck, "q", mt);
            let t = ck.st.ty(Ty::Eqv(mt, p, q));
            let ee = g.v(ck, "E", t);
            let rq = ck.refl_any(q)?;
            let l = ck.etr_any(ee, rq)?;
            Ok(ck.st.ty(Ty::Eqv(t, l, ee)))
        })?;
        self.coh_at(h, [xs.clone(), vec![y, p, q, ee]].concat())
    }

    /// C13 : a ; e ≡ a₂ ; e from r : a ≡ a₂
    fn cone_c13(&mut self, r: TmId, e: TmId) -> R<TmId> {
        let rt = self.infer(r)?;
        let Ty::Eqv(at, a, a2) = self.st.tyd(rt).clone() else { return Err("internal: cone_c13".into()) };
        let Ty::Eqv(mt, n, p) = self.st.tyd(at).clone() else { return Err("internal: cone_c13".into()) };
        let (_, x, y) = self.arr_parts(mt, "cone")?;
        let q = self.eq_rhs(e)?;
        let xs = self.cone_ins(x);
        let nx = xs.len();
        let h = self.cone_gen_head(&format!("C13_{}", nx), &mut |ck, g| {
            let star = ck.st.star;
            let x: Vec<TmId> = (0..nx).map(|i| g.v(ck, &format!("x{}", i), star)).collect();
            let y = g.v(ck, "y", star);
            let mt = ck.st.multi(x.clone(), y);
            let n = g.v(ck, "n", mt);
            let p = g.v(ck, "p", mt);
            let t = ck.st.ty(Ty::Eqv(mt, n, p));
            let a = g.v(ck, "a", t);
            let a2 = g.v(ck, "a2", t);
            let t2 = ck.st.ty(Ty::Eqv(t, a, a2));
            g.v(ck, "r", t2);
            let q = g.v(ck, "q", mt);
            let t = ck.st.ty(Ty::Eqv(mt, p, q));
            let e = g.v(ck, "e", t);
            let l = ck.etr_any(a, e)?;
            let rr = ck.etr_any(a2, e)?;
            let lt = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(lt, l, rr)))
        })?;
        self.coh_at(h, [xs.clone(), vec![y, n, p, a, a2, r, q, e]].concat())
    }

    /// the generic points z₀, z₁ : ( ▸ J) and z : z₀ → z₁
    fn cone_zcell(ck: &mut Checker, g: &mut Gen, j: TmId) -> (TmId, TmId, TmId) {
        let pt = ck.st.multi(vec![], j);
        let z0 = g.v(ck, "z0", pt);
        let z1 = g.v(ck, "z1", pt);
        let zt = ck.st.arr(pt, z0, z1);
        let z = g.v(ck, "z", zt);
        (z0, z1, z)
    }

    /// A1 at a cell: mv(((L ∘ u)[z]) ▹ pa, A1(z₀), A1(z₁)) ≡ u[z] ▹ (L ; pa)
    fn cone_a1c(&mut self, vs: &[TmId], jj: TmId, t0: TmId, u: TmId, z0: TmId, z1: TmId, z: TmId, l: TmId, pa: TmId) -> R<TmId> {
        let n = vs.len();
        let h = self.cone_gen_head(&format!("A1c_{}", n), &mut |ck, g| {
            let star = ck.st.star;
            let v: Vec<TmId> = (0..n).map(|i| g.v(ck, &format!("V{}", i), star)).collect();
            let j = g.v(ck, "J", star);
            let t0 = g.v(ck, "T0", star);
            let p = g.v(ck, "P", star);
            let a = g.v(ck, "A", star);
            let ut = ck.st.multi([v.clone(), vec![j]].concat(), t0);
            let u = g.v(ck, "u", ut);
            let (z0, z1, z) = Checker::cone_zcell(ck, g, j);
            let lt = ck.st.arr(star, t0, p);
            let l = g.v(ck, "L", lt);
            let pt = ck.st.arr(star, p, a);
            let pa = g.v(ck, "pa", pt);
            let lu = ck.mcomp_canon(vec![l, u])?;
            let iv: Vec<TmId> = v.iter().map(|x| ck.slot(*x)).collect::<R<Vec<_>>>()?;
            let luz = ck.mcomp_canon([vec![lu], iv.clone(), vec![z]].concat())?;
            let w = ck.whisk_r(luz, pa)?;
            let a0 = ck.cone_a1(&v, j, t0, u, z0, l, pa)?;
            let a1 = ck.cone_a1(&v, j, t0, u, z1, l, pa)?;
            let lhs = ck.mv(w, a0, a1)?;
            let uz = ck.mcomp_canon([vec![u], iv.clone(), vec![z]].concat())?;
            let lp = ck.comp(l, pa)?;
            let rhs = ck.whisk_r(uz, lp)?;
            let t = ck.infer(lhs)?;
            Ok(ck.st.ty(Ty::Eqv(t, lhs, rhs)))
        })?;
        let (_, p) = self.ends_of(l)?;
        let (_, a) = self.ends_of(pa)?;
        self.coh_at(h, [vs.to_vec(), vec![jj, t0, p, a, u, z0, z1, z, l, pa]].concat())
    }

    /// whiskering by an ≡ at a cell: mv(Y ▹ g, W(f₀), W(f₁)) ≡ Y ▹ g₂, W(f) := f ◃ w
    fn cone_aprc(&mut self, y: TmId, w: TmId) -> R<TmId> {
        let yt = self.infer(y)?;
        let (mt, f0, f1) = self.arr_parts(yt, "cone")?;
        let (_, x, yy) = self.arr_parts(mt, "cone")?;
        let wt = self.infer(w)?;
        let Ty::Eqv(gt, gg, g2) = self.st.tyd(wt).clone() else { return Err("internal: cone_aprc".into()) };
        let (_, _, z) = self.arr_parts(gt, "cone")?;
        let xs = self.cone_ins(x);
        let nx = xs.len();
        let h = self.cone_gen_head(&format!("aprc_{}", nx), &mut |ck, g| {
            let star = ck.st.star;
            let x: Vec<TmId> = (0..nx).map(|i| g.v(ck, &format!("x{}", i), star)).collect();
            let y = g.v(ck, "y", star);
            let mt = ck.st.multi(x.clone(), y);
            let f0 = g.v(ck, "f0", mt);
            let f1 = g.v(ck, "f1", mt);
            let ct = ck.st.arr(mt, f0, f1);
            let yy = g.v(ck, "Y", ct);
            let z = g.v(ck, "z", star);
            let gt = ck.st.arr(star, y, z);
            let gg = g.v(ck, "g", gt);
            let g2 = g.v(ck, "g2", gt);
            let wt = ck.st.ty(Ty::Eqv(gt, gg, g2));
            let w = g.v(ck, "w", wt);
            let yg = ck.whisk_r(yy, gg)?;
            let w0 = ck.eqv_whisk_pub(w, &[f0])?;
            let w1 = ck.eqv_whisk_pub(w, &[f1])?;
            let lhs = ck.mv(yg, w0, w1)?;
            let rhs = ck.whisk_r(yy, g2)?;
            let t = ck.infer(lhs)?;
            Ok(ck.st.ty(Ty::Eqv(t, lhs, rhs)))
        })?;
        self.coh_at(h, [xs.clone(), vec![yy, f0, f1, y, z, gg, g2, w]].concat())
    }

    /// A2 at a cell: mv(u[z] ▹ g, A2(z₀), A2(z₁)) ≡ (g ∘ u)[z]
    fn cone_a2c(&mut self, vs: &[TmId], jj: TmId, t0: TmId, u: TmId, z0: TmId, z1: TmId, z: TmId, gm: TmId) -> R<TmId> {
        let n = vs.len();
        let h = self.cone_gen_head(&format!("A2c_{}", n), &mut |ck, g| {
            let star = ck.st.star;
            let v: Vec<TmId> = (0..n).map(|i| g.v(ck, &format!("V{}", i), star)).collect();
            let j = g.v(ck, "J", star);
            let t0 = g.v(ck, "T0", star);
            let a = g.v(ck, "A", star);
            let ut = ck.st.multi([v.clone(), vec![j]].concat(), t0);
            let u = g.v(ck, "u", ut);
            let (z0, z1, z) = Checker::cone_zcell(ck, g, j);
            let gt = ck.st.arr(star, t0, a);
            let gg = g.v(ck, "g", gt);
            let iv: Vec<TmId> = v.iter().map(|x| ck.slot(*x)).collect::<R<Vec<_>>>()?;
            let uz = ck.mcomp_canon([vec![u], iv.clone(), vec![z]].concat())?;
            let w = ck.whisk_r(uz, gg)?;
            let a0 = ck.cone_a2(&v, j, t0, u, z0, gg)?;
            let a1 = ck.cone_a2(&v, j, t0, u, z1, gg)?;
            let lhs = ck.mv(w, a0, a1)?;
            let gu = ck.mcomp_canon(vec![gg, u])?;
            let rhs = ck.mcomp_canon([vec![gu], iv.clone(), vec![z]].concat())?;
            let t = ck.infer(lhs)?;
            Ok(ck.st.ty(Ty::Eqv(t, lhs, rhs)))
        })?;
        let (_, a) = self.ends_of(gm)?;
        self.coh_at(h, [vs.to_vec(), vec![jj, t0, a, u, z0, z1, z, gm]].concat())
    }

    /// apm at a cell: mv(u[z], apm(z₀), apm(z₁)) ≡ u′[z]
    fn cone_apmc(&mut self, vs: &[TmId], jj: TmId, z0: TmId, z1: TmId, z: TmId, w: TmId) -> R<TmId> {
        let n = vs.len();
        let h = self.cone_gen_head(&format!("apmc_{}", n), &mut |ck, g| {
            let star = ck.st.star;
            let v: Vec<TmId> = (0..n).map(|i| g.v(ck, &format!("V{}", i), star)).collect();
            let j = g.v(ck, "J", star);
            let a = g.v(ck, "A", star);
            let (z0, z1, z) = Checker::cone_zcell(ck, g, j);
            let ut = ck.st.multi([v.clone(), vec![j]].concat(), a);
            let u = g.v(ck, "u", ut);
            let u2 = g.v(ck, "u2", ut);
            let wt = ck.st.ty(Ty::Eqv(ut, u, u2));
            let w = g.v(ck, "w", wt);
            let iv: Vec<TmId> = v.iter().map(|x| ck.slot(*x)).collect::<R<Vec<_>>>()?;
            let uz = ck.mcomp_canon([vec![u], iv.clone(), vec![z]].concat())?;
            let a0 = ck.cone_apm(&v, j, z0, w)?;
            let a1 = ck.cone_apm(&v, j, z1, w)?;
            let lhs = ck.mv(uz, a0, a1)?;
            let rhs = ck.mcomp_canon([vec![u2], iv.clone(), vec![z]].concat())?;
            let t = ck.infer(lhs)?;
            Ok(ck.st.ty(Ty::Eqv(t, lhs, rhs)))
        })?;
        let wt = self.infer(w)?;
        let Ty::Eqv(ut, u, u2) = self.st.tyd(wt).clone() else { return Err("internal: cone_apmc".into()) };
        let (_, a) = self.op_parts(ut).ok_or("internal: cone_apmc")?;
        self.coh_at(h, [vs.to_vec(), vec![jj, a, z0, z1, z, u, u2, w]].concat())
    }

    /// L1b : (apl(X, pa))⁻¹ ; b ≡ b from u : X ≡ refl(s)
    pub(crate) fn cone_l1b(&mut self, s: TmId, pa: TmId, b: TmId, x: TmId, u: TmId) -> R<TmId> {
        let (v, p) = self.ends_of(s)?;
        let (_, a) = self.ends_of(pa)?;
        let sa = self.eq_rhs(b)?;
        let vs = self.cone_ins(v);
        let n = vs.len();
        let h = self.cone_gen_head(&format!("L1b_{}", n), &mut |ck, g| {
            let star = ck.st.star;
            let v: Vec<TmId> = (0..n).map(|i| g.v(ck, &format!("V{}", i), star)).collect();
            let p = g.v(ck, "P", star);
            let st = ck.st.multi(v.clone(), p);
            let s = g.v(ck, "s", st);
            let a = g.v(ck, "A", star);
            let pt = ck.st.arr(star, p, a);
            let pa = g.v(ck, "pa", pt);
            let sat = ck.st.multi(v.clone(), a);
            let sa = g.v(ck, "sa", sat);
            let sp = ck.comp(s, pa)?;
            let bt = ck.st.ty(Ty::Eqv(sat, sp, sa));
            let b = g.v(ck, "b", bt);
            let xt = ck.st.ty(Ty::Eqv(st, s, s));
            let x = g.v(ck, "X", xt);
            let rs = ck.refl_any(s)?;
            let ut = ck.st.ty(Ty::Eqv(xt, x, rs));
            g.v(ck, "u", ut);
            let ax = ck.cone_apl(x, pa)?;
            let axs = ck.esym1(ax)?;
            let l = ck.etr_any(axs, b)?;
            Ok(ck.st.ty(Ty::Eqv(bt, l, b)))
        })?;
        self.coh_at(h, [vs.clone(), vec![p, s, a, pa, sa, b, x, u]].concat())
    }

    /// L2 : (D ; (l ; e⁻¹))⁻¹ ; (D ; l) ≡ e
    fn cone_l2(&mut self, d: TmId, l: TmId, e: TmId) -> R<TmId> {
        let dt = self.infer(d)?;
        let Ty::Eqv(mt, n, p) = self.st.tyd(dt).clone() else { return Err("internal: cone_l2".into()) };
        let (_, x, y) = self.arr_parts(mt, "cone")?;
        let q = self.eq_rhs(l)?;
        let et = self.infer(e)?;
        let Ty::Eqv(_, r, _) = self.st.tyd(et).clone() else { return Err("internal: cone_l2".into()) };
        let xs = self.cone_ins(x);
        let nx = xs.len();
        let h = self.cone_gen_head(&format!("L2_{}", nx), &mut |ck, g| {
            let star = ck.st.star;
            let x: Vec<TmId> = (0..nx).map(|i| g.v(ck, &format!("x{}", i), star)).collect();
            let y = g.v(ck, "y", star);
            let mt = ck.st.multi(x.clone(), y);
            let n = g.v(ck, "n", mt);
            let p = g.v(ck, "p", mt);
            let t = ck.st.ty(Ty::Eqv(mt, n, p));
            let d = g.v(ck, "D", t);
            let q = g.v(ck, "q", mt);
            let t = ck.st.ty(Ty::Eqv(mt, p, q));
            let l = g.v(ck, "l", t);
            let r = g.v(ck, "r", mt);
            let t = ck.st.ty(Ty::Eqv(mt, r, q));
            let e = g.v(ck, "e", t);
            let es = ck.esym1(e)?;
            let le = ck.etr_any(l, es)?;
            let dle = ck.etr_any(d, le)?;
            let s1 = ck.esym1(dle)?;
            let dl = ck.etr_any(d, l)?;
            let lhs = ck.etr_any(s1, dl)?;
            let lt = ck.infer(lhs)?;
            Ok(ck.st.ty(Ty::Eqv(lt, lhs, e)))
        })?;
        self.coh_at(h, [xs.clone(), vec![y, n, p, d, q, l, r, e]].concat())
    }

    /// Lk : (uniq(σ, k, e⃗) ▹ π_j)⁻¹ ; e_j(σ) ≡ e_j, by (unit) at the type of
    /// that ≡, with (unit-β) and L1b at the lift
    pub(crate) fn cone_lk(&mut self, b: StructureId, sg: &[TmId], k: TmId, e: &[TmId], j: usize) -> R<TmId> {
        let n = self.cone_check(b)?;
        let (_, c0, h) = self.cone_uniq_parts(b, sg, k, e)?;
        let (lifts, ups) = self.cone_lifts(b, sg, n);
        let bj = self.cone_beta_eq(b, sg, j)?;
        // C(h⃗) over the morphisms σ → υ
        let mut hv: Vec<VarId> = vec![];
        let mut ht: Vec<TmId> = vec![];
        for i in 0..n {
            let ty = self.sig_mor_ty(b, sg, &ups, &ht, i)?;
            let v = self.st.fresh_var(&format!("h{}", i), ty);
            hv.push(v);
            ht.push(self.st.var(v));
        }
        let rl = self.refl_any(lifts[0])?;
        let mut ua = sg.to_vec();
        ua.extend(ht.iter().copied());
        ua.push(rl);
        let uh = self.st.tm(Tm::Sg(SgK::Unit(c0), b, ua));
        self.infer(uh)?;
        let au = self.cone_apl(uh, ups[j])?;
        let aus = self.esym1(au)?;
        let lhs = self.etr_any(aus, bj)?;
        let hjs = self.esym1(ht[j])?;
        let dj = self.cone_det(b, sg, &ups, &ht, j)?;
        let lam = self.cone_lueq(sg[j])?;
        let dl = self.etr_any(dj, lam)?;
        let rhs = self.etr_any(hjs, dl)?;
        let lt = self.infer(lhs)?;
        let body = self.st.ty(Ty::Eqv(lt, lhs, rhs));
        let cj = self.st.close_ty(body, &hv);
        // its value at the lift
        let mut ul = sg.to_vec();
        ul.extend(lifts.iter().copied());
        ul.push(rl);
        let ulift = self.st.tm(Tm::Sg(SgK::Unit(c0), b, ul));
        self.infer(ulift)?;
        let mut ub = sg.to_vec();
        ub.push(rl);
        let ubeta = self.st.tm(Tm::Sg(SgK::UnitB(c0), b, ub));
        self.infer(ubeta)?;
        let base = self.cone_l1b(lifts[0], ups[j], bj, ulift, ubeta)?;
        let mut a = sg.to_vec();
        a.extend(h.iter().copied());
        a.push(base);
        let raw = self.st.tm(Tm::Sg(SgK::Unit(cj), b, a));
        self.infer(raw)?;
        // E_j(h⃗) at h_j := det ; λ ; e⁻¹ is e
        let d = self.cone_det(b, sg, &ups, &h, j)?;
        let l2 = self.cone_l2(d, lam, e[j - 1])?;
        self.cone_etr(raw, l2)
    }

    /// Lk for a cone with arrows, at a leg j: (ac_uniq(σ, k, e⃗, B⃗) ▹ π_j)⁻¹ ;
    /// e_j(σ) ≡ e_j, the same (unit) argument as cone_lk
    pub(crate) fn ac_lk(&mut self, b: StructureId, sg: &[TmId], k: TmId, e: &[Option<TmId>], bf: &[Option<TmId>], j: usize) -> R<TmId> {
        let n = self.sig_entries(b)?.1.len();
        let ej = e[j - 1].ok_or("internal: Lk at a leg")?;
        let (_, c0, h) = self.ac_uniq_parts(b, sg, k, e, bf)?;
        let (lifts, ups) = self.cone_lifts(b, sg, n);
        let bj = self.cone_beta_eq(b, sg, j)?;
        let mut hv: Vec<VarId> = vec![];
        let mut ht: Vec<TmId> = vec![];
        for i in 0..n {
            let ty = self.sig_mor_ty(b, sg, &ups, &ht, i)?;
            let v = self.st.fresh_var(&format!("h{}", i), ty);
            hv.push(v);
            ht.push(self.st.var(v));
        }
        let rl = self.refl_any(lifts[0])?;
        let mut ua = sg.to_vec();
        ua.extend(ht.iter().copied());
        ua.push(rl);
        let uh = self.st.tm(Tm::Sg(SgK::Unit(c0), b, ua));
        self.infer(uh)?;
        let au = self.cone_apl(uh, ups[j])?;
        let aus = self.esym1(au)?;
        let lhs = self.etr_any(aus, bj)?;
        let hjs = self.esym1(ht[j])?;
        let dj = self.cone_det(b, sg, &ups, &ht, j)?;
        let lam = self.cone_lueq(sg[j])?;
        let dl = self.etr_any(dj, lam)?;
        let rhs = self.etr_any(hjs, dl)?;
        let lt = self.infer(lhs)?;
        let body = self.st.ty(Ty::Eqv(lt, lhs, rhs));
        let cj = self.st.close_ty(body, &hv);
        let mut ul = sg.to_vec();
        ul.extend(lifts.iter().copied());
        ul.push(rl);
        let ulift = self.st.tm(Tm::Sg(SgK::Unit(c0), b, ul));
        self.infer(ulift)?;
        let mut ub = sg.to_vec();
        ub.push(rl);
        let ubeta = self.st.tm(Tm::Sg(SgK::UnitB(c0), b, ub));
        self.infer(ubeta)?;
        let base = self.cone_l1b(lifts[0], ups[j], bj, ulift, ubeta)?;
        let mut a = sg.to_vec();
        a.extend(h.iter().copied());
        a.push(base);
        let raw = self.st.tm(Tm::Sg(SgK::Unit(cj), b, a));
        self.infer(raw)?;
        let d = self.cone_det(b, sg, &ups, &h, j)?;
        let l2 = self.cone_l2(d, lam, ej)?;
        self.cone_etr(raw, l2)
    }

    pub(crate) fn cone_apl_pub(&mut self, t: TmId, gm: TmId) -> R<TmId> {
        self.cone_apl(t, gm)
    }

    /// the t of apl(t, g)
    pub(crate) fn cone_apl_arg(&mut self, a: TmId) -> R<TmId> {
        match self.st.tmd(a).clone() {
            Tm::Coh(_, v) if v.len() >= 3 => Ok(v[v.len() - 3]),
            _ => Err("internal: apl expected".into()),
        }
    }

    /// betaC at leg j (an entry of the cone, from 1), as a cell of type ≡:
    /// vcomp(LamC ▹ π_j, β_j(c⃗′)) ≡ vcomp(β_j(c⃗), m_j)
    pub(crate) fn cone_betac_eq(&mut self, b: StructureId, w: TmId, c: &[TmId], c2: &[TmId], m: &[TmId], j: usize) -> R<TmId> {
        let n = self.cone_check(b)?;
        if j == 0 || j >= n {
            return Err("β of Λ on cells into a cone: at a leg".into());
        }
        let lp = self.cone_lamc_parts(b, w, c, c2, m)?;
        let jj = j - 1;
        let pij = self.st.tm(Tm::Sg(SgK::Up(j as u32), b, vec![]));
        let (q, wc, t00, t01) = self.cone_q(b, &lp, m, j)?;
        let t: Vec<[TmId; 2]> = vec![[t00, t01]];
        // Lk at both ends
        let mut sg0 = vec![w];
        sg0.extend_from_slice(c);
        let mut sg1 = vec![w];
        sg1.extend_from_slice(c2);
        let e_j = self.cone_beta_eq(b, &sg0, j)?;
        let e2_j = self.cone_beta_eq(b, &sg1, j)?;
        let (u0, cz0) = lp.us[0];
        let (u1, cz1) = lp.us[1];
        let lk0 = self.cone_lk(b, &sg0, cz0, &lp.es[0], j)?;
        let lk1 = self.cone_lk(b, &sg1, cz1, &lp.es[1], j)?;
        // P₀ : apl(κ₀) ≡ E₀ ; e_j⁻¹,   P₁ : apl(κ₁) ; e′_j ≡ E₁ ; refl
        let c80 = self.cone_c8(u0, pij)?;
        let au0 = self.cone_apl(u0, pij)?;
        let c9 = self.cone_c9(au0, e_j, t[0][0], lk0)?;
        let p0 = self.cone_etr(c80, c9)?;
        let c81 = self.cone_c8(u1, pij)?;
        let c13 = self.cone_c13(c81, e2_j)?;
        let c11 = self.cone_c11(t[0][1])?;
        let c11s = self.cone_esym(c11)?;
        let p1a = self.cone_etr(lk1, c11s)?;
        let p1 = self.cone_etr(c13, p1a)?;
        // the assembly
        let ae2 = e2_j;
        let g1 = self.cone_c12(lp.ci, lp.kap[0], lp.kap[1], pij, ae2)?;
        let g2 = self.cone_c6(wc, p0, p1)?;
        let ejs = self.esym1(e_j)?;
        let rf = self.refl_any(c2[jj])?;
        let c5 = self.cone_c5(wc, t[0][0], t[0][1], ejs, rf)?;
        let g3 = self.cone_esym(c5)?;
        let g4 = self.cone_c7(q, ejs, rf)?;
        let c3 = self.cone_c3(e_j, m[jj])?;
        let g5 = self.cone_esym(c3)?;
        let mut gg = self.cone_etr(g1, g2)?;
        for x in [g3, g4, g5] {
            gg = self.cone_etr(gg, x)?;
        }
        Ok(gg)
    }

    // ---------------------------------------------------------------
    // LamCU, betaCU and etaTri at a cone: Λ on cells between any maps

    /// C1 : mv(y, k₀, k₁) ▹ pa ≡ mv(y ▹ pa, k₀ ▹ pa, k₁ ▹ pa)
    fn cone_c1(&mut self, y: TmId, k0: TmId, k1: TmId, pa: TmId) -> R<TmId> {
        let (v, l, f, gg) = self.cone_cell_ends(y)?;
        let (f2, g2) = (self.eq_rhs(k0)?, self.eq_rhs(k1)?);
        let (_, a) = self.ends_of(pa)?;
        let vs = self.cone_ins(v);
        let n = vs.len();
        let h = self.cone_gen_head(&format!("C1_{}", n), &mut |ck, g| {
            let (_, _, f, gg, y, mt) = Checker::cone_vfgy(ck, g, n);
            let f2 = g.v(ck, "f2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f, f2));
            let k0 = g.v(ck, "k0", t);
            let g2 = g.v(ck, "g2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, gg, g2));
            let k1 = g.v(ck, "k1", t);
            let star = ck.st.star;
            let a = g.v(ck, "A2", star);
            let lt = match ck.st.tyd(mt).clone() { Ty::Arr(_, _, l) => l, _ => unreachable!() };
            let pt = ck.st.arr(star, lt, a);
            let pa = g.v(ck, "pa", pt);
            let m = ck.mv(y, k0, k1)?;
            let lhs = ck.whisk_r(m, pa)?;
            let yw = ck.whisk_r(y, pa)?;
            let a0 = ck.cone_apl(k0, pa)?;
            let a1 = ck.cone_apl(k1, pa)?;
            let rhs = ck.mv(yw, a0, a1)?;
            let t = ck.infer(lhs)?;
            Ok(ck.st.ty(Ty::Eqv(t, lhs, rhs)))
        })?;
        self.coh_at(h, [vs.clone(), vec![l, f, gg, y, f2, k0, g2, k1, a, pa]].concat())
    }

    /// C17 : apl(a ; b, pa) ≡ apl(a, pa) ; apl(b, pa)
    pub(crate) fn cone_c17(&mut self, a: TmId, b: TmId, pa: TmId) -> R<TmId> {
        let at = self.infer(a)?;
        let Ty::Eqv(mt, f, f1) = self.st.tyd(at).clone() else { return Err("internal: cone_c17".into()) };
        let f2 = self.eq_rhs(b)?;
        let (_, v, l) = self.arr_parts(mt, "cone")?;
        let (_, aa) = self.ends_of(pa)?;
        let vs = self.cone_ins(v);
        let n = vs.len();
        let h = self.cone_gen_head(&format!("C17_{}", n), &mut |ck, g| {
            let star = ck.st.star;
            let v: Vec<TmId> = (0..n).map(|i| g.v(ck, &format!("V{}", i), star)).collect();
            let l = g.v(ck, "L", star);
            let mt = ck.st.multi(v.clone(), l);
            let f = g.v(ck, "f", mt);
            let f1 = g.v(ck, "f1", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f, f1));
            let a = g.v(ck, "a", t);
            let f2 = g.v(ck, "f2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f1, f2));
            let b = g.v(ck, "b", t);
            let aa = g.v(ck, "A", star);
            let pt = ck.st.arr(star, l, aa);
            let pa = g.v(ck, "pa", pt);
            let ab = ck.etr_any(a, b)?;
            let lhs = ck.cone_apl(ab, pa)?;
            let x = ck.cone_apl(a, pa)?;
            let y = ck.cone_apl(b, pa)?;
            let rhs = ck.etr_any(x, y)?;
            let t = ck.infer(lhs)?;
            Ok(ck.st.ty(Ty::Eqv(t, lhs, rhs)))
        })?;
        self.coh_at(h, [vs.clone(), vec![l, f, f1, a, f2, b, aa, pa]].concat())
    }

    /// from L : c⁻¹ ; e ≡ refl, c ≡ e (c, e : n ≡ p):
    /// c ≡ c ; refl ≡ c ; (c⁻¹ ; e) ≡ e   (C11, C21 at L⁻¹, C22)
    pub(crate) fn cone_c16(&mut self, c: TmId, e: TmId, lk: TmId) -> R<TmId> {
        let c11 = self.cone_c11(c)?;
        let a = self.cone_esym(c11)?;
        let ls = self.cone_esym(lk)?;
        let b = self.cone_c21(c, ls)?;
        let d = self.cone_c22(c, e)?;
        let bd = self.cone_etr(b, d)?;
        self.cone_etr(a, bd)
    }

    /// C21 : c ; X ≡ c ; Y from r : X ≡ Y
    fn cone_c21(&mut self, c: TmId, r: TmId) -> R<TmId> {
        let ct = self.infer(c)?;
        let Ty::Eqv(mt, n, p) = self.st.tyd(ct).clone() else { return Err("internal: cone_c21".into()) };
        let (_, x, y) = self.arr_parts(mt, "cone")?;
        let rt = self.infer(r)?;
        let Ty::Eqv(_, xx, yy) = self.st.tyd(rt).clone() else { return Err("internal: cone_c21".into()) };
        let q = self.eq_rhs(xx)?;
        let xs = self.cone_ins(x);
        let nx = xs.len();
        let h = self.cone_gen_head(&format!("C21_{}", nx), &mut |ck, g| {
            let star = ck.st.star;
            let x: Vec<TmId> = (0..nx).map(|i| g.v(ck, &format!("x{}", i), star)).collect();
            let y = g.v(ck, "y", star);
            let mt = ck.st.multi(x.clone(), y);
            let n = g.v(ck, "n", mt);
            let p = g.v(ck, "p", mt);
            let t = ck.st.ty(Ty::Eqv(mt, n, p));
            let c = g.v(ck, "c", t);
            let q = g.v(ck, "q", mt);
            let t = ck.st.ty(Ty::Eqv(mt, p, q));
            let xx = g.v(ck, "X", t);
            let yy = g.v(ck, "Y", t);
            let t2 = ck.st.ty(Ty::Eqv(t, xx, yy));
            g.v(ck, "r", t2);
            let l = ck.etr_any(c, xx)?;
            let rr = ck.etr_any(c, yy)?;
            let lt = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(lt, l, rr)))
        })?;
        self.coh_at(h, [xs.clone(), vec![y, n, p, c, q, xx, yy, r]].concat())
    }

    /// C22 : c ; (c⁻¹ ; e) ≡ e
    fn cone_c22(&mut self, c: TmId, e: TmId) -> R<TmId> {
        let ct = self.infer(c)?;
        let Ty::Eqv(mt, n, p) = self.st.tyd(ct).clone() else { return Err("internal: cone_c22".into()) };
        let (_, x, y) = self.arr_parts(mt, "cone")?;
        let q = self.eq_rhs(e)?;
        let xs = self.cone_ins(x);
        let nx = xs.len();
        let h = self.cone_gen_head(&format!("C22_{}", nx), &mut |ck, g| {
            let star = ck.st.star;
            let x: Vec<TmId> = (0..nx).map(|i| g.v(ck, &format!("x{}", i), star)).collect();
            let y = g.v(ck, "y", star);
            let mt = ck.st.multi(x.clone(), y);
            let n = g.v(ck, "n", mt);
            let p = g.v(ck, "p", mt);
            let t = ck.st.ty(Ty::Eqv(mt, n, p));
            let c = g.v(ck, "c", t);
            let q = g.v(ck, "q", mt);
            let t = ck.st.ty(Ty::Eqv(mt, n, q));
            let e = g.v(ck, "e", t);
            let cs = ck.esym1(c)?;
            let ce = ck.etr_any(cs, e)?;
            let l = ck.etr_any(c, ce)?;
            Ok(ck.st.ty(Ty::Eqv(t, l, e)))
        })?;
        self.coh_at(h, [xs.clone(), vec![y, n, p, c, q, e]].concat())
    }

    /// C19 : a ; b ≡ E from P : a ≡ E ; e⁻¹ and R : b ≡ e
    pub(crate) fn cone_c19(&mut self, pp: TmId, rr: TmId) -> R<TmId> {
        let pt = self.infer(pp)?;
        let Ty::Eqv(at, a, ee_es) = self.st.tyd(pt).clone() else { return Err("internal: cone_c19".into()) };
        let Ty::Eqv(mt, p, n) = self.st.tyd(at).clone() else { return Err("internal: cone_c19".into()) };
        let _ = ee_es;
        let rt = self.infer(rr)?;
        let Ty::Eqv(_, b, e) = self.st.tyd(rt).clone() else { return Err("internal: cone_c19".into()) };
        let q = self.eq_rhs(e)?;
        // E from P's right side E ; e⁻¹
        let ee = match self.st.tmd(ee_es).clone() {
            Tm::Coh(_, args) if args.len() >= 2 => args[args.len() - 3],
            _ => return Err("internal: cone_c19, E".into()),
        };
        let (_, x, y) = self.arr_parts(mt, "cone")?;
        let xs = self.cone_ins(x);
        let nx = xs.len();
        let h = self.cone_gen_head(&format!("C19_{}", nx), &mut |ck, g| {
            let star = ck.st.star;
            let x: Vec<TmId> = (0..nx).map(|i| g.v(ck, &format!("x{}", i), star)).collect();
            let y = g.v(ck, "y", star);
            let mt = ck.st.multi(x.clone(), y);
            let p = g.v(ck, "p", mt);
            let n = g.v(ck, "n", mt);
            let q = g.v(ck, "q", mt);
            let t = ck.st.ty(Ty::Eqv(mt, p, q));
            let ee = g.v(ck, "E", t);
            let t = ck.st.ty(Ty::Eqv(mt, n, q));
            let e = g.v(ck, "e", t);
            let ta = ck.st.ty(Ty::Eqv(mt, p, n));
            let a = g.v(ck, "a", ta);
            let es = ck.esym1(e)?;
            let r0 = ck.etr_any(ee, es)?;
            let tp = ck.st.ty(Ty::Eqv(ta, a, r0));
            g.v(ck, "P", tp);
            let b = g.v(ck, "b", t);
            let tr = ck.st.ty(Ty::Eqv(t, b, e));
            g.v(ck, "R", tr);
            let ab = ck.etr_any(a, b)?;
            let tab = ck.infer(ab)?;
            Ok(ck.st.ty(Ty::Eqv(tab, ab, ee)))
        })?;
        self.coh_at(h, [xs.clone(), vec![y, p, n, q, ee, e, a, pp, b, rr]].concat())
    }

    /// apl(η_u, π_j) ≡ e_j(u ; π⃗), from Lk at e⃗ := refl
    pub(crate) fn cone_eta_leg(&mut self, b: StructureId, u: TmId, j: usize) -> R<(TmId, TmId)> {
        let n = self.cone_check(b)?;
        let (_, ups) = self.cone_lifts(b, &[], n);
        let (_, w, _) = { let t = self.infer(u)?; self.arr_parts(t, "cone")? };
        let mut sg = vec![w];
        let mut e = vec![];
        for i in 1..n {
            let s = self.comp(u, ups[i])?;
            sg.push(s);
            e.push(self.refl_any(s)?);
        }
        let eta = self.cone_uniq(b, &sg, u, &e)?;
        let lk = self.cone_lk(b, &sg, u, &e, j)?;
        let ej = self.cone_beta_eq(b, &sg, j)?;
        let ae = self.cone_apl(eta, ups[j])?;
        let r = self.cone_c16(ae, ej, lk)?;
        Ok((eta, r))
    }

    /// Λ on cells between u, v : V → L, from m_j : u ; π_j → v ; π_j, and
    /// the parts for its β
    pub(crate) fn cone_lamcu_parts(&mut self, b: StructureId, u: TmId, v: TmId, m: &[TmId]) -> R<(TmId, LamcParts, TmId, TmId)> {
        let n = self.cone_check(b)?;
        let (_, ups) = self.cone_lifts(b, &[], n);
        let (_, w, _) = { let t = self.infer(u)?; self.arr_parts(t, "Λ on cells")? };
        let mut c = vec![];
        let mut c2 = vec![];
        for i in 1..n {
            c.push(self.comp(u, ups[i])?);
            c2.push(self.comp(v, ups[i])?);
        }
        let lp = self.cone_lamc_parts(b, w, &c, &c2, m)?;
        let eu = self.cone_eta_eq(b, u)?;
        let ev = self.cone_eta_eq(b, v)?;
        let k0 = self.etr_any(lp.kap[0], eu)?;
        let k1 = self.etr_any(lp.kap[1], ev)?;
        let phi = self.mv(lp.ci, k0, k1)?;
        Ok((phi, lp, k0, k1))
    }

    pub(crate) fn cone_lamcu(&mut self, b: StructureId, u: TmId, v: TmId, m: &[TmId]) -> R<TmId> {
        Ok(self.cone_lamcu_parts(b, u, v, m)?.0)
    }

    /// betaCU at leg j: LamCU ▹ π_j ≡ m_j
    pub(crate) fn cone_betacu_eq(&mut self, b: StructureId, u: TmId, v: TmId, m: &[TmId], j: usize) -> R<TmId> {
        let n = self.cone_check(b)?;
        if j == 0 || j >= n {
            return Err("β of Λ on cells into a cone: at a leg".into());
        }
        let (_, lp, k0, k1) = self.cone_lamcu_parts(b, u, v, m)?;
        let pij = self.st.tm(Tm::Sg(SgK::Up(j as u32), b, vec![]));
        let (q, wc, t0, t1) = self.cone_q(b, &lp, m, j)?;
        let mut ends = vec![];
        for (z, end) in [(0usize, u), (1usize, v)] {
            let (uz, cz) = lp.us[z];
            let (w, _) = self.ends_of(end)?;
            let mut sg = vec![w];
            for i in 1..n {
                let up = self.st.tm(Tm::Sg(SgK::Up(i as u32), b, vec![]));
                sg.push(self.comp(end, up)?);
            }
            let ez = self.cone_beta_eq(b, &sg, j)?;
            let lk = self.cone_lk(b, &sg, cz, &lp.es[z], j)?;
            let c8 = self.cone_c8(uz, pij)?;
            let au = self.cone_apl(uz, pij)?;
            let tz = if z == 0 { t0 } else { t1 };
            let c9 = self.cone_c9(au, ez, tz, lk)?;
            let pz = self.cone_etr(c8, c9)?;
            let (_, rz) = self.cone_eta_leg(b, end, j)?;
            let kz = if z == 0 { k0 } else { k1 };
            let kap = lp.kap[z];
            let eta = match self.st.tmd(kz).clone() { Tm::Coh(_, a) => *a.last().unwrap(), _ => return Err("internal".into()) };
            let c17 = self.cone_c17(kap, eta, pij)?;
            let c19 = self.cone_c19(pz, rz)?;
            ends.push(self.cone_etr(c17, c19)?);
        }
        let c1 = self.cone_c1(lp.ci, k0, k1, pij)?;
        let c6 = self.cone_c6(wc, ends[0], ends[1])?;
        let g = self.cone_etr(c1, c6)?;
        self.cone_etr(g, q)
    }

    /// the chain Q : mv(σ[i] ▹ π_j, E₀, E₁) ≡ m_j, with σ[i] ▹ π_j and E₀, E₁
    pub(crate) fn cone_q(&mut self, b: StructureId, lp: &LamcParts, m: &[TmId], j: usize) -> R<(TmId, TmId, TmId, TmId)> {
        let jj = j - 1;
        let pij = self.st.tm(Tm::Sg(SgK::Up(j as u32), b, vec![]));
        let x0 = self.st.tm(Tm::Sg(SgK::Up(1), lp.bi, vec![]));
        let x1 = self.st.tm(Tm::Sg(SgK::Up(2), lp.bi, vec![]));
        let s0 = lp.steps[0][jj];
        let s1 = lp.steps[1][jj];
        let mut t: Vec<[TmId; 2]> = vec![[s0[4], s1[4]]; 5];
        for k in (0..4).rev() {
            t[k] = [self.etr_any(s0[k], t[k + 1][0])?, self.etr_any(s1[k], t[k + 1][1])?];
        }
        let wc = self.whisk_r(lp.ci, pij)?;
        let ui = self.mcomp_canon([vec![lp.um], lp.iws.clone(), vec![lp.ii]].concat())?;
        let lpj = self.comp(lp.l2, pij)?;
        let r1 = self.whisk_r(ui, lpj)?;
        let r2 = self.whisk_r(ui, lp.lt[jj])?;
        let gu = self.mcomp_canon(vec![lp.lt[jj], lp.um])?;
        let r3 = self.mcomp_canon([vec![gu], lp.iws.clone(), vec![lp.ii]].concat())?;
        let r4 = self.mcomp_canon([vec![lp.p[jj]], lp.iws.clone(), vec![lp.ii]].concat())?;
        let ii = lp.ii;

        let h1 = self.cone_a1c(&lp.ws, lp.icar, lp.tcar, lp.um, x0, x1, ii, lp.l2, pij)?;
        let mut sgc = vec![lp.tcar];
        sgc.extend(lp.lt.iter().copied());
        let be = self.cone_beta_eq(b, &sgc, j)?;
        let h2 = self.cone_aprc(ui, be)?;
        let h3 = self.cone_a2c(&lp.ws, lp.icar, lp.tcar, lp.um, x0, x1, ii, lp.lt[jj])?;
        let tb = match self.st.tmd(s0[3]).clone() {
            Tm::Coh(_, a) => *a.last().ok_or("internal: cone_q")?,
            _ => return Err("internal: cone_q, step 4".into()),
        };
        let h4 = self.cone_apmc(&lp.ws, lp.icar, x0, x1, ii, tb)?;
        let (c, c2) = (lp.c[jj], lp.c2[jj]);
        let h5 = self.st.tm(Tm::Sg(SgK::ArrKi, lp.bi, vec![c, c2, m[jj]]));
        self.infer(h5)?;
        let rs = [wc, r1, r2, r3, r4];
        let hs = [h1, h2, h3, h4];
        let mut q: Option<TmId> = None;
        for k in 0..4 {
            let c5 = self.cone_c5(rs[k], s0[k], s1[k], t[k + 1][0], t[k + 1][1])?;
            let c5s = self.cone_esym(c5)?;
            let c7 = self.cone_c7(hs[k], t[k + 1][0], t[k + 1][1])?;
            let st = self.cone_etr(c5s, c7)?;
            q = Some(match q { None => st, Some(a) => self.cone_etr(a, st)? });
        }
        let q = self.cone_etr(q.unwrap(), h5)?;
        Ok((q, wc, t[0][0], t[0][1]))
    }

    /// etaTri at leg j: η_f ▹ π_j ≡ β_j, as cells
    pub(crate) fn cone_etatri_eq(&mut self, b: StructureId, f: TmId, j: usize) -> R<TmId> {
        let pij = self.st.tm(Tm::Sg(SgK::Up(j as u32), b, vec![]));
        let (eta, r) = self.cone_eta_leg(b, f, j)?;
        let c14 = self.cone_c14(eta, pij)?;
        let c15 = self.cone_c15(r)?;
        self.cone_etr(c14, c15)
    }

    /// C14 : |k| ▹ pa ≡ |apl(k, pa)|
    fn cone_c14(&mut self, k: TmId, pa: TmId) -> R<TmId> {
        let kt = self.infer(k)?;
        let Ty::Eqv(mt, f, f2) = self.st.tyd(kt).clone() else { return Err("internal: cone_c14".into()) };
        let (_, v, l) = self.arr_parts(mt, "cone")?;
        let (_, a) = self.ends_of(pa)?;
        let vs = self.cone_ins(v);
        let n = vs.len();
        let h = self.cone_gen_head(&format!("C14_{}", n), &mut |ck, g| {
            let star = ck.st.star;
            let v: Vec<TmId> = (0..n).map(|i| g.v(ck, &format!("V{}", i), star)).collect();
            let l = g.v(ck, "L", star);
            let mt = ck.st.multi(v.clone(), l);
            let f = g.v(ck, "f", mt);
            let f2 = g.v(ck, "f2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f, f2));
            let k = g.v(ck, "k", t);
            let a = g.v(ck, "A", star);
            let pt = ck.st.arr(star, l, a);
            let pa = g.v(ck, "pa", pt);
            let ak = ck.coh_abs(k)?;
            let lhs = ck.whisk_r(ak, pa)?;
            let ap = ck.cone_apl(k, pa)?;
            let rhs = ck.coh_abs(ap)?;
            let t = ck.infer(lhs)?;
            Ok(ck.st.ty(Ty::Eqv(t, lhs, rhs)))
        })?;
        self.coh_at(h, [vs.clone(), vec![l, f, f2, k, a, pa]].concat())
    }

    /// C15 : |x| ≡ |y| from r : x ≡ y
    pub(crate) fn cone_c15(&mut self, r: TmId) -> R<TmId> {
        let rt = self.infer(r)?;
        let Ty::Eqv(et, x, y) = self.st.tyd(rt).clone() else { return Err("internal: cone_c15".into()) };
        let Ty::Eqv(mt, f, f2) = self.st.tyd(et).clone() else { return Err("internal: cone_c15".into()) };
        let (_, v, a) = self.arr_parts(mt, "cone")?;
        let vs = self.cone_ins(v);
        let n = vs.len();
        let h = self.cone_gen_head(&format!("C15_{}", n), &mut |ck, g| {
            let star = ck.st.star;
            let v: Vec<TmId> = (0..n).map(|i| g.v(ck, &format!("V{}", i), star)).collect();
            let a = g.v(ck, "A", star);
            let mt = ck.st.multi(v.clone(), a);
            let f = g.v(ck, "f", mt);
            let f2 = g.v(ck, "f2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f, f2));
            let x = g.v(ck, "x", t);
            let y = g.v(ck, "y", t);
            let t2 = ck.st.ty(Ty::Eqv(t, x, y));
            g.v(ck, "r", t2);
            let ax = ck.coh_abs(x)?;
            let ay = ck.coh_abs(y)?;
            let tx = ck.infer(ax)?;
            Ok(ck.st.ty(Ty::Eqv(tx, ax, ay)))
        })?;
        self.coh_at(h, [vs.clone(), vec![a, f, f2, x, y, r]].concat())
    }
}


impl Checker {
    /// uniq's (unit) family C₀ := ([σ] ≡ h₀) over the morphisms h⃗ : σ → υ
    pub(crate) fn ac_c0(&mut self, b: StructureId, sg: &[TmId]) -> R<TyId> {
        let n = self.sig_entries(b)?.1.len();
        let ups = self.sig_upsilon(b)?;
        let lift0 = self.st.tm(Tm::Sg(SgK::Lift(0), b, sg.to_vec()));
        let mut hv: Vec<VarId> = vec![];
        let mut htm: Vec<TmId> = vec![];
        for j in 0..n {
            let ty = self.sig_mor_ty(b, sg, &ups, &htm, j)?;
            let vv = self.st.fresh_var(&format!("h{}", j), ty);
            hv.push(vv);
            htm.push(self.st.var(vv));
        }
        let lt = self.infer(lift0)?;
        let body = self.st.ty(Ty::Eqv(lt, lift0, htm[0]));
        Ok(self.st.close_ty(body, &hv))
    }

    /// Lk's (unit) family at a leg j and its base at the lifts (as `ac_lk`)
    pub(crate) fn ac_lk_fam(&mut self, b: StructureId, sg: &[TmId], j: usize) -> R<(TyId, TmId)> {
        let n = self.sig_entries(b)?.1.len();
        let c0 = self.ac_c0(b, sg)?;
        let (lifts, ups) = self.cone_lifts(b, sg, n);
        let bj = self.cone_beta_eq(b, sg, j)?;
        let mut hv: Vec<VarId> = vec![];
        let mut ht: Vec<TmId> = vec![];
        for i in 0..n {
            let ty = self.sig_mor_ty(b, sg, &ups, &ht, i)?;
            let v = self.st.fresh_var(&format!("h{}", i), ty);
            hv.push(v);
            ht.push(self.st.var(v));
        }
        let rl = self.refl_any(lifts[0])?;
        let mut ua = sg.to_vec();
        ua.extend(ht.iter().copied());
        ua.push(rl);
        let uh = self.st.tm(Tm::Sg(SgK::Unit(c0), b, ua));
        self.infer(uh)?;
        let au = self.cone_apl(uh, ups[j])?;
        let aus = self.esym1(au)?;
        let lhs = self.etr_any(aus, bj)?;
        let hjs = self.esym1(ht[j])?;
        let dj = self.cone_det(b, sg, &ups, &ht, j)?;
        let lam = self.cone_lueq(sg[j])?;
        let dl = self.etr_any(dj, lam)?;
        let rhs = self.etr_any(hjs, dl)?;
        let lt = self.infer(lhs)?;
        let body = self.st.ty(Ty::Eqv(lt, lhs, rhs));
        let cj = self.st.close_ty(body, &hv);
        let mut ul = sg.to_vec();
        ul.extend(lifts.iter().copied());
        ul.push(rl);
        let ulift = self.st.tm(Tm::Sg(SgK::Unit(c0), b, ul));
        self.infer(ulift)?;
        let mut ub = sg.to_vec();
        ub.push(rl);
        let ubeta = self.st.tm(Tm::Sg(SgK::UnitB(c0), b, ub));
        self.infer(ubeta)?;
        let base = self.cone_l1b(lifts[0], ups[j], bj, ulift, ubeta)?;
        Ok((cj, base))
    }
}
