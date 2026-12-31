//! Limits whose diagram has lax arrows, as the
//! sheet's cone L := Last{ (W : *) (a_v : W -> A_v) … (r_f : a_y -> comp(a_x, θ_f)) … }
//!
//! pi, Lam and β at a vertex are those of a discrete cone (cone.rs). β at
//! an arrow f : x → y,
//!
//!   (Λc ◃ π_f) ; assoc(Λc, π_x, θ_f) ; (β_x ▹ θ_f)  →  β_y ; c_f,
//!
//! is read off (lift)'s cell at the entry r_f, Nat⟨[σ]⟩(1 ◃ c_f) ≡ [σ] ◃ υ_f,
//! with det at the cell, Nat⟨k⟩(1 ◃ c_f) ≡ conj(k′_y, 1 ◃ c_f, K_x(k′_x)),
//! built by (nat) over the entries before r_f, and coherence heads over
//! contexts that contract to pasting contexts.

use crate::check::{Checker, R};
use crate::syntax::*;

/// the ends of an arrow entry a_y ; θ′ → a_x ; θ of a cone
#[derive(Clone, Copy)]
pub(crate) struct CellEnds {
    pub y: usize,
    pub thy: Option<TmId>,
    pub x: usize,
    pub thx: Option<TmId>,
}

impl Checker {
    /// a last signature W, legs a_v : W → A_v, and at least one cell entry
    /// a_y → a_x ; θ between earlier legs (the cone of a diagram with lax
    /// arrows)
    pub(crate) fn is_arrow_cone(&mut self, b: StructureId) -> bool {
        let Structure::Sig(true, es, _, st) = self.st.structures.get(b).clone() else { return false };
        let mut thetas = vec![];
        let star = self.st.star;
        if !st.is_empty() || es.is_empty() || es[0].ty != star {
            return false;
        }
        let mut cells = 0;
        for (j, e) in es.iter().enumerate().skip(1) {
            match self.st.tyd(e.ty) {
                Ty::Arr(s0, x, a) if *s0 == star => {
                    if !matches!(self.st.tmd(*x), Tm::BVar(0, 0)) {
                        return false;
                    }
                    thetas.push(*a);
                }
                Ty::Arr(base, uy, r) => {
                    let Ty::Arr(s0, x, _) = self.st.tyd(*base) else { return false };
                    if *s0 != star || !matches!(self.st.tmd(*x), Tm::BVar(0, 0)) {
                        return false;
                    }
                    let leg = |t: TmId| match self.st.tmd(t) {
                        Tm::BVar(0, i) => (*i as usize) >= 1 && (*i as usize) < j && matches!(self.st.tyd(es[*i as usize].ty), Ty::Arr(s1, _, _) if *s1 == star),
                        _ => false,
                    };
                    let Tm::Coh(_, ra) = self.st.tmd(*r) else { return false };
                    if ra.len() < 3 || !leg(*uy) || !leg(ra[ra.len() - 3]) {
                        return false;
                    }
                    thetas.push(ra[ra.len() - 1]);
                    cells += 1;
                }
                _ => return false,
            }
        }
        cells > 0 && thetas.into_iter().all(|t| !self.st.has_dangling_bvar(t))
    }

    /// a last signature W, legs a_v : W → A_v, and cell entries between
    /// earlier legs, each end alone or followed by a map: a_y ; θ′ → a_x ; θ
    /// (the cone of a diagram of maps and 2-cells between them, such as a
    /// comma object). `is_arrow_cone` is the case with a θ at x only.
    pub(crate) fn is_cell_cone(&mut self, b: StructureId) -> bool {
        let Structure::Sig(true, es, _, st) = self.st.structures.get(b).clone() else { return false };
        let star = self.st.star;
        if !st.is_empty() || es.is_empty() || es[0].ty != star {
            return false;
        }
        let mut cells = 0;
        for (j, e) in es.iter().enumerate().skip(1) {
            let Ty::Arr(base, x, a) = self.st.tyd(e.ty).clone() else { return false };
            if base == star {
                if !matches!(self.st.tmd(x), Tm::BVar(0, 0)) || self.st.has_dangling_bvar(a) {
                    return false;
                }
                continue;
            }
            if !matches!(self.st.tyd(base), Ty::Arr(s0, ..) if *s0 == star) || self.ac_ends(b, j).is_err() {
                return false;
            }
            cells += 1;
        }
        cells > 0
    }

    /// the ends of an arrow entry j : a_y ; θ′ → a_x ; θ
    pub(crate) fn ac_ends(&mut self, b: StructureId, j: usize) -> R<CellEnds> {
        let (_, es) = self.sig_entries(b)?;
        let ups = self.sig_upsilon(b)?;
        let ty = self.st.open_ty(es[j].ty, &ups);
        let (_, uy, ux) = self.arr_parts(ty, "an arrow entry")?;
        let (y, thy) = self.ac_end(b, &ups[..j], uy)?;
        let (x, thx) = self.ac_end(b, &ups[..j], ux)?;
        Ok(CellEnds { y, thy, x, thx })
    }

    /// t read as a leg υ_v, or as υ_v ; θ with no υ in θ
    fn ac_end(&mut self, b: StructureId, ups: &[TmId], t: TmId) -> R<(usize, Option<TmId>)> {
        let bad = "an end of an arrow entry is a leg, or a leg followed by a map";
        let leg = |ck: &Checker, t: TmId| (1..ups.len()).find(|&v| ups[v] == t && ck.cone_legs_at(b, v).is_some());
        if let Some(v) = leg(self, t) {
            return Ok((v, None));
        }
        let Tm::Coh(_, a) = self.st.tmd(t).clone() else { return Err(bad.into()) };
        if a.len() < 3 {
            return Err(bad.into());
        }
        let (u, th) = (a[a.len() - 3], a[a.len() - 1]);
        let v = leg(self, u).ok_or(bad)?;
        if self.comp(u, th).ok() != Some(t) || self.mentions_sig(th, b) {
            return Err(bad.into());
        }
        Ok((v, Some(th)))
    }

    /// whether t contains a term of the signature b itself
    fn mentions_sig(&self, t: TmId, b: StructureId) -> bool {
        let mut seen = crate::fxmap::HashSet::default();
        let mut todo = vec![t];
        while let Some(x) = todo.pop() {
            if !seen.insert(x) {
                continue;
            }
            match self.st.tmd(x) {
                Tm::Sg(_, b2, _) if *b2 == b => return true,
                Tm::Coh(_, xs) | Tm::MM(_, xs) | Tm::Sg(_, _, xs) => todo.extend(xs.iter().copied()),
                _ => {}
            }
        }
        false
    }

    /// Some(A_v) when entry j of a cone is a leg W → A_v
    pub(crate) fn cone_legs_at(&self, b: StructureId, j: usize) -> Option<TmId> {
        let Structure::Sig(true, es, ..) = self.st.structures.get(b) else { return None };
        match self.st.tyd(es.get(j)?.ty) {
            Ty::Arr(s0, _, a) if *s0 == self.st.star => Some(*a),
            _ => None,
        }
    }

    /// the vertex entries an arrow entry j : a_y → a_x ; θ sits between, and θ
    pub(crate) fn ac_arrow_ends(&mut self, b: StructureId, j: usize) -> R<(usize, usize, TmId)> {
        let (_, es) = self.sig_entries(b)?;
        let ups = self.sig_upsilon(b)?;
        let ty = self.st.open_ty(es[j].ty, &ups);
        let (_, uy, r) = self.arr_parts(ty, "an arrow entry")?;
        let Tm::Coh(_, ra) = self.st.tmd(r).clone() else { return Err("internal: arrow entry".into()) };
        let (ux, th) = (ra[ra.len() - 3], ra[ra.len() - 1]);
        let idx = |t: TmId| ups.iter().position(|&u| u == t);
        match (idx(ux), idx(uy)) {
            (Some(x), Some(y)) if x > 0 && y > 0 && x < j && y < j => Ok((x, y, th)),
            _ => Err("internal: an arrow entry between two vertex entries".into()),
        }
    }

    /// k′_v := det_v(k)⁻¹ ; k_v : 1 ; σ_v ≡ k_W ; τ_v
    pub(crate) fn ac_kprime(&mut self, b: StructureId, sg: &[TmId], tau: &[TmId], k: &[TmId], v: usize) -> R<TmId> {
        let d = self.cone_det_at(b, sg, tau, k, v, false)?;
        let ds = self.esym1(d)?;
        self.etr_any(ds, k[v])
    }

    /// K(e) := as(1, c_x, θ)⁻¹ ; (e ▹ θ) ; as(k, u_x, θ) : 1 ; (c_x ; θ) ≡ k ; (u_x ; θ)
    /// for e : 1 ; c_x ≡ k ; u_x
    fn ac_k(&mut self, e: TmId, th: TmId) -> R<TmId> {
        let et = self.infer(e)?;
        let Ty::Eqv(_, l, r) = self.st.tyd(et).clone() else { return Err("internal: ac_k".into()) };
        let (Tm::Coh(_, la), Tm::Coh(_, ra)) = (self.st.tmd(l).clone(), self.st.tmd(r).clone()) else { return Err("internal: ac_k".into()) };
        let (i, cx) = (la[la.len() - 3], la[la.len() - 1]);
        let (k, ux) = (ra[ra.len() - 3], ra[ra.len() - 1]);
        let a1 = self.mf_as(i, cx, th)?;
        let a1 = self.esym1(a1)?;
        let w = self.mf_wr(e, th)?;
        let a2 = self.mf_as(k, ux, th)?;
        let aw = self.etr_any(a1, w)?;
        self.etr_any(aw, a2)
    }

    /// K(e) at an end: e itself when no map follows the leg
    pub(crate) fn ac_k_end(&mut self, e: TmId, th: Option<TmId>) -> R<TmId> {
        match th { Some(th) => self.ac_k(e, th), None => Ok(e) }
    }

    /// det at an arrow entry j for a morphism k : σ → τ:
    /// Nat⟨k⟩(p) ≡ conj(K(k′_y), p, K(k′_x)), p := 1 ◃ σ_j, by (nat) over the
    /// entries before j; its value at 1_σ is (nat-β) and coherences
    pub(crate) fn ac_det_cell(&mut self, b: StructureId, sg: &[TmId], tau: &[TmId], k: &[TmId], j: usize) -> R<TmId> {
        let (_, es) = self.sig_entries(b)?;
        let CellEnds { y: iy, thy, x: ix, thx } = self.ac_ends(b, j)?;
        let star = self.st.star;
        let lhs_ty = self.sig_mor_ty(b, sg, tau, k, j)?;
        let Ty::Eqv(_, lhs, _) = self.st.tyd(lhs_ty).clone() else { return Err("internal: ac_det_cell".into()) };
        let (c, bj, pj) = match self.st.tmd(lhs).clone() {
            Tm::Sg(SgK::Nat(c), bj, a) => (c, bj, *a.last().unwrap()),
            _ => return Err("internal: ac_det_cell, not a (con) at (mor) term".into()),
        };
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
            let ty = self.sig_mor_ty(b, sg, &tt, &ht, q)?;
            let v = self.st.fresh_var(&format!("k{}", q), ty);
            hv.push(v);
            ht.push(self.st.var(v));
        }
        let mut a = sg[..j].to_vec();
        a.extend_from_slice(&tt);
        a.extend_from_slice(&ht);
        a.push(pj);
        let inner = self.st.tm(Tm::Sg(SgK::Nat(c), bj, a));
        let ky = self.ac_kprime(b, sg, &tt, &ht, iy)?;
        let kky = self.ac_k_end(ky, thy)?;
        let kx = self.ac_kprime(b, sg, &tt, &ht, ix)?;
        let kk = self.ac_k_end(kx, thx)?;
        let rhs = self.mf_conj(kky, pj, kk)?;
        let it = self.infer(rhs)?;
        let body = self.st.ty(Ty::Eqv(it, inner, rhs));
        let mut blk = tv;
        blk.extend(hv);
        let c2 = self.st.close_ty(body, &blk);
        // its value at 1_σ: Nat⟨1⟩(p) ≡ p ≡ conj(refl, p, refl) ≡ conj(k′_y(1), p, K(k′_x(1)))
        let one = self.sig_id(b, sg)?;
        let nb = self.st.tm(Tm::Sg(SgK::NatB(c), bj, [sg[..j].to_vec(), vec![pj]].concat()));
        let hr = self.ac_hr(pj)?;
        let mut g = vec![];
        for (v, th) in [(iy, thy), (ix, thx)] {
            let g0 = self.ac_g1(b, sg, &one, v)?; // refl ≡ k′_v(1)
            g.push(match th { Some(th) => self.ac_gk(g0, th)?, None => g0 }); // refl ≡ K(k′_v(1))
        }
        let (gy, gx) = (g[0], g[1]);
        let h3 = self.mf_h3(gy, pj, gx)?;
        let base = self.mf_chain(vec![nb, hr, h3])?;
        let mut a = sg[..j].to_vec();
        a.extend_from_slice(&tau[..j]);
        a.extend_from_slice(&k[..j]);
        a.push(base);
        let d = self.st.tm(Tm::Sg(SgK::Nat(c2), bj, a));
        self.infer(d)?;
        Ok(d)
    }

    /// Hr : p ≡ conj(refl(a), p, refl(b)) for p : a → b
    fn ac_hr(&mut self, p: TmId) -> R<TmId> {
        let hd = self.mf_head("ac_hr", &mut |ck, gn| {
            let s = ck.st.star;
            let x = gn.v(ck, "P", s);
            let y = gn.v(ck, "N", s);
            let mt = ck.st.arr(s, x, y);
            let a = gn.v(ck, "a", mt);
            let bb = gn.v(ck, "b", mt);
            let pt = ck.st.arr(mt, a, bb);
            let p = gn.v(ck, "p", pt);
            let ra = ck.refl_any(a)?;
            let rb = ck.refl_any(bb)?;
            let r = ck.mf_conj(ra, p, rb)?;
            Ok(ck.st.ty(Ty::Eqv(pt, p, r)))
        })?;
        let pt = self.infer(p)?;
        let (mt, a, bb) = self.arr_parts(pt, "Hr")?;
        let (_, x, y) = self.arr_parts(mt, "Hr")?;
        self.coh_at(hd, vec![x, y, a, bb, p])
    }

    /// G1 : refl ≡ k′_v(1_σ), from (nat-β) of det_v's C′ (det_v(1) ≡ (nat-β))
    pub(crate) fn ac_g1(&mut self, b: StructureId, sg: &[TmId], one: &[TmId], v: usize) -> R<TmId> {
        let d = self.cone_det_at(b, sg, sg, one, v, false)?;
        let Tm::Sg(SgK::Nat(c2), bj, da) = self.st.tmd(d).clone() else { return Err("internal: ac_g1".into()) };
        let base = *da.last().unwrap();
        let dd = self.st.tm(Tm::Sg(SgK::NatB(c2), bj, [sg[..v].to_vec(), vec![base]].concat())); // det_v(1) ≡ base
        self.infer(dd)?;
        if base != one[v] {
            return Err("internal: ac_g1, the identity morphism's cell is not det's base".into());
        }
        // (n d : w ≡ u)(D : d ≡ n) : refl(u) ≡ d⁻¹ ; n
        let hd = self.mf_head("ac_g1", &mut |ck, gn| {
            let s = ck.st.star;
            let p = gn.v(ck, "P", s);
            let nn = gn.v(ck, "N", s);
            let mt = ck.st.arr(s, p, nn);
            let w = gn.v(ck, "w", mt);
            let u = gn.v(ck, "u", mt);
            let et = ck.st.ty(Ty::Eqv(mt, w, u));
            let n = gn.v(ck, "n", et);
            let d = gn.v(ck, "d", et);
            let ddt = ck.st.ty(Ty::Eqv(et, d, n));
            gn.v(ck, "D", ddt);
            let l = ck.refl_any(u)?;
            let ds = ck.esym1(d)?;
            let r = ck.etr_any(ds, n)?;
            let lt = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(lt, l, r)))
        })?;
        let bt = self.infer(base)?;
        let Ty::Eqv(mt, w, u) = self.st.tyd(bt).clone() else { return Err("internal: ac_g1".into()) };
        let (_, p, nn) = self.arr_parts(mt, "G1")?;
        let g = self.coh_at(hd, vec![p, nn, w, u, base, d, dd])?;
        let want = self.ac_kprime(b, sg, sg, one, v)?;
        if self.eq_rhs_of(g)? != want {
            return Err("internal: ac_g1 does not end at k′_v(1)".into());
        }
        Ok(g)
    }

    /// GK : refl(1 ; (c_x ; θ)) ≡ K(e) from G : refl(1 ; c_x) ≡ e
    fn ac_gk(&mut self, g: TmId, th: TmId) -> R<TmId> {
        let gt = self.infer(g)?;
        let Ty::Eqv(_, rf, e) = self.st.tyd(gt).clone() else { return Err("internal: ac_gk".into()) };
        let ke = self.ac_k(e, th)?;
        let kr = self.ac_k(rf, th)?;
        // Krefl : refl(b) ≡ etr(etr(A⁻¹, refl(m) ▹ θ), A) for A : m ; θ ≡ b
        let hd = self.mf_head("ac_krefl", &mut |ck, gn| {
            let s = ck.st.star;
            let v = gn.v(ck, "V", s);
            let ax = gn.v(ck, "Ax", s);
            let mt = ck.st.arr(s, v, ax);
            let m = gn.v(ck, "m", mt);
            let ay = gn.v(ck, "Ay", s);
            let tht = ck.st.arr(s, ax, ay);
            let th = gn.v(ck, "th", tht);
            let bt = ck.st.arr(s, v, ay);
            let bb = gn.v(ck, "b", bt);
            let mth = ck.comp(m, th)?;
            let at = ck.st.ty(Ty::Eqv(bt, mth, bb));
            let a = gn.v(ck, "A", at);
            let l = ck.refl_any(bb)?;
            let rm = ck.refl_any(m)?;
            let asym = ck.esym1(a)?;
            let w = ck.mf_wr(rm, th)?;
            let aw = ck.etr_any(asym, w)?;
            let r = ck.etr_any(aw, a)?;
            let lt = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(lt, l, r)))
        })?;
        // kr = etr(etr(A1⁻¹, refl ▹ θ), A2) with A1 = A2 = as(1, c_x, θ)
        let (kr1, a2) = self.etr_parts(kr)?;
        let (a1s, _) = self.etr_parts(kr1)?;
        let _ = a1s;
        let a2t = self.infer(a2)?;
        let Ty::Eqv(bt, mth, bb) = self.st.tyd(a2t).clone() else { return Err("internal: ac_gk".into()) };
        let (_, v, ay) = self.arr_parts(bt, "GK")?;
        let Tm::Coh(_, ma) = self.st.tmd(mth).clone() else { return Err("internal: ac_gk".into()) };
        let m = ma[ma.len() - 3];
        let (_, ax) = self.ends3(m)?;
        let kref = self.coh_at(hd, vec![v, ax, m, ay, th, bb, a2])?;
        let kc = self.ac_kcong(g, th, rf, e, kr, ke)?;
        self.mf_etr(kref, kc)
    }

    /// Kcong : K(e) ≡ K(e2) from G : e ≡ e2 (the two K's given, to read A, A2)
    fn ac_kcong(&mut self, g: TmId, th: TmId, e: TmId, e2: TmId, ke: TmId, ke2: TmId) -> R<TmId> {
        let hd = self.mf_head("ac_kcong", &mut |ck, gn| {
            let s = ck.st.star;
            let v = gn.v(ck, "V", s);
            let ax = gn.v(ck, "Ax", s);
            let mt = ck.st.arr(s, v, ax);
            let m = gn.v(ck, "m", mt);
            let m2 = gn.v(ck, "m2", mt);
            let et = ck.st.ty(Ty::Eqv(mt, m, m2));
            let e = gn.v(ck, "e", et);
            let e2 = gn.v(ck, "e2", et);
            let gt = ck.st.ty(Ty::Eqv(et, e, e2));
            gn.v(ck, "G", gt);
            let ay = gn.v(ck, "Ay", s);
            let tht = ck.st.arr(s, ax, ay);
            let th = gn.v(ck, "th", tht);
            let bt = ck.st.arr(s, v, ay);
            let bb = gn.v(ck, "b", bt);
            let mth = ck.comp(m, th)?;
            let at = ck.st.ty(Ty::Eqv(bt, mth, bb));
            let a = gn.v(ck, "A", at);
            let bb2 = gn.v(ck, "b2", bt);
            let m2th = ck.comp(m2, th)?;
            let a2t = ck.st.ty(Ty::Eqv(bt, m2th, bb2));
            let a2 = gn.v(ck, "A2", a2t);
            let kof = |ck: &mut Checker, e: TmId| -> R<TmId> {
                let asym = ck.esym1(a)?;
                let w = ck.mf_wr(e, th)?;
                let aw = ck.etr_any(asym, w)?;
                ck.etr_any(aw, a2)
            };
            let l = kof(ck, e)?;
            let r = kof(ck, e2)?;
            let lt = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(lt, l, r)))
        })?;
        let et = self.infer(e)?;
        let Ty::Eqv(mt, m, m2) = self.st.tyd(et).clone() else { return Err("internal: kcong".into()) };
        let (_, v, ax) = self.arr_parts(mt, "Kcong")?;
        let (k1, a2) = self.etr_parts(ke)?;
        let (a1s, _) = self.etr_parts(k1)?;
        let a = self.esym_arg(a1s)?;
        let _ = ke2;
        let at = self.infer(a)?;
        let Ty::Eqv(bt, _, bb) = self.st.tyd(at).clone() else { return Err("internal: kcong".into()) };
        let (_, _, ay) = self.arr_parts(bt, "Kcong")?;
        let a2t = self.infer(a2)?;
        let Ty::Eqv(_, _, bb2) = self.st.tyd(a2t).clone() else { return Err("internal: kcong".into()) };
        self.coh_at(hd, vec![v, ax, m, m2, e, e2, g, ay, th, bb, a, bb2, a2])
    }

    /// the e of esym1(e)
    pub(crate) fn esym_arg_pub(&mut self, t: TmId) -> R<TmId> {
        self.esym_arg(t)
    }

    fn esym_arg(&mut self, t: TmId) -> R<TmId> {
        let Tm::Coh(_, a) = self.st.tmd(t).clone() else { return Err("internal: esym_arg".into()) };
        Ok(*a.last().unwrap())
    }

    /// L1 : k′_v ≡ λ ; e_v⁻¹, for k′_v = d⁻¹ ; l and e_v = l⁻¹ ; (d ; λ)
    pub(crate) fn ac_l1(&mut self, d: TmId, l: TmId, lam: TmId) -> R<TmId> {
        let hd = self.mf_head("ac_l1", &mut |ck, gn| {
            let s = ck.st.star;
            let p = gn.v(ck, "P", s);
            let q = gn.v(ck, "Q", s);
            let mt = ck.st.arr(s, p, q);
            let n = gn.v(ck, "N", mt);
            let m = gn.v(ck, "M", mt);
            let dt = ck.st.ty(Ty::Eqv(mt, n, m));
            let d = gn.v(ck, "d", dt);
            let k = gn.v(ck, "K", mt);
            let lt = ck.st.ty(Ty::Eqv(mt, n, k));
            let l = gn.v(ck, "l", lt);
            let c = gn.v(ck, "c", mt);
            let lamt = ck.st.ty(Ty::Eqv(mt, m, c));
            let lam = gn.v(ck, "lam", lamt);
            let ds = ck.esym1(d)?;
            let kp = ck.etr_any(ds, l)?;
            let ls = ck.esym1(l)?;
            let dl = ck.etr_any(d, lam)?;
            let e = ck.etr_any(ls, dl)?;
            let es = ck.esym1(e)?;
            let r = ck.etr_any(lam, es)?;
            let t = ck.infer(kp)?;
            Ok(ck.st.ty(Ty::Eqv(t, kp, r)))
        })?;
        let dt = self.infer(d)?;
        let Ty::Eqv(mt, n, m) = self.st.tyd(dt).clone() else { return Err("internal: l1".into()) };
        let (_, p, q) = self.arr_parts(mt, "L1")?;
        let k = self.eq_rhs_of(l)?;
        let c = self.eq_rhs_of(lam)?;
        self.coh_at(hd, vec![p, q, n, m, d, k, l, c, lam])
    }

    /// β at an arrow entry j : a_y → a_x ; θ of the cone, as an ≡:
    /// (Λc ◃ π_j) ; assoc(Λc, π_x, θ) ; (β_x ▹ θ) ≡ β_y ; c_j
    /// X′ : Λc ◃ π_j ≡ conj(k′_y, c_j, K(k′_x)) at an arrow entry j
    pub(crate) fn ac_det_conj(&mut self, b: StructureId, sg: &[TmId], j: usize) -> R<TmId> {
        self.sig_structure(b, sg, "β of a cone")?;
        let n = self.sig_entries(b)?.1.len();
        let lifts: Vec<TmId> = (0..n).map(|q| self.st.tm(Tm::Sg(SgK::Lift(q as u32), b, sg.to_vec()))).collect();
        let ups = self.sig_upsilon(b)?;
        let dc = self.ac_det_cell(b, sg, &ups, &lifts, j)?;
        let dcs = self.mf_esym(lifts[j])?;
        self.mf_etr(dcs, dc)
    }

    pub(crate) fn ac_beta_arrow(&mut self, b: StructureId, sg: &[TmId], j: usize) -> R<TmId> {
        self.sig_structure(b, sg, "β of a cone")?;
        let n = self.sig_entries(b)?.1.len();
        let lifts: Vec<TmId> = (0..n).map(|q| self.st.tm(Tm::Sg(SgK::Lift(q as u32), b, sg.to_vec()))).collect();
        self.ac_beta_arrow_at(b, sg, &lifts, j)
    }

    /// βB(h⃗): the β-shaped cell at an arrow entry j of a morphism h⃗ : σ → υ
    /// (`ac_beta_arrow` is its value at the lifts), with e_v(h⃗) := h_v⁻¹ ;
    /// (det_v(h⃗) ; λ): comp3(h₀ ◃ υ_j, assoc(h₀, υ_x, θ), |e_x| ▹ θ) ≡ |e_y| ; σ_j
    pub(crate) fn ac_beta_arrow_at(&mut self, b: StructureId, sg: &[TmId], hm: &[TmId], j: usize) -> R<TmId> {
        let (ix, iy, th) = self.ac_arrow_ends(b, j)?;
        let ups = self.sig_upsilon(b)?;
        let k = hm[0];
        // X′ : k ◃ υ_j ≡ conj(k′_y, p, K(k′_x))
        let dc = self.ac_det_cell(b, sg, &ups, hm, j)?;
        let dcs = self.mf_esym(hm[j])?;
        let xp = self.mf_etr(dcs, dc)?;
        let ky = self.ac_kprime(b, sg, &ups, hm, iy)?;
        let kx = self.ac_kprime(b, sg, &ups, hm, ix)?;
        let kk = self.ac_k(kx, th)?;
        let w = self.whisk_l(k, ups[j])?;
        let p = {
            let xt = self.infer(dc)?;
            let Ty::Eqv(_, l, _) = self.st.tyd(xt).clone() else { return Err("internal".into()) };
            let Tm::Sg(_, _, a) = self.st.tmd(l).clone() else { return Err("internal".into()) };
            *a.last().unwrap()
        };
        // X2 : conj(k′_y⁻¹, w, K⁻¹) ≡ p
        let x2 = self.ac_invconj(xp)?;
        // Z : w ; |K⁻¹| ≡ |k′_y⁻¹| ; p   (mf_h4)
        let kys = self.esym1(ky)?;
        let kks = self.esym1(kk)?;
        let z = self.ac_h4(kys, w, kks, p, x2)?;
        // the β's: e_v : k ; υ_v ≡ σ_v, and k′_v ≡ λ ; e_v⁻¹
        let ev = |ck: &mut Checker, v: usize| -> R<(TmId, TmId)> {
            let d = ck.cone_det(b, sg, &ups, hm, v)?;
            let lam = ck.cone_lueq(sg[v])?;
            let s = ck.esym1(hm[v])?;
            let dl = ck.etr_any(d, lam)?;
            let e = ck.etr_any(s, dl)?;
            let l = ck.ac_l1(d, hm[v], lam)?;
            Ok((e, l))
        };
        let (ex, lx) = ev(self, ix)?;
        let (ey, ly) = ev(self, iy)?;
        // the final step, one head over e_x, e_y and the cells
        self.ac_fin(z, ex, ey, lx, ly, th, sg[j], w)
    }

    /// conj(e⁻¹, w, e2⁻¹) ≡ m from Y : w ≡ conj(e, m, e2)
    fn ac_invconj(&mut self, y: TmId) -> R<TmId> {
        let hd = self.mf_head("ac_invconj", &mut |ck, gn| {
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
            let mty = ck.st.arr(mt, f, f2);
            let m = gn.v(ck, "m", mty);
            let wt = ck.st.arr(mt, g, g2);
            let w = gn.v(ck, "w", wt);
            let cj = ck.mf_conj(e, m, e2)?;
            let yt = ck.st.ty(Ty::Eqv(wt, w, cj));
            gn.v(ck, "Y", yt);
            let es = ck.esym1(e)?;
            let e2s = ck.esym1(e2)?;
            let l = ck.mf_conj(es, w, e2s)?;
            Ok(ck.st.ty(Ty::Eqv(mty, l, m)))
        })?;
        let yt = self.infer(y)?;
        let Ty::Eqv(wt, w, cj) = self.st.tyd(yt).clone() else { return Err("internal: invconj".into()) };
        let (mt, g, g2) = self.arr_parts(wt, "invconj")?;
        let (_, p, nn) = self.arr_parts(mt, "invconj")?;
        let Tm::Coh(_, o) = self.st.tmd(cj).clone() else { return Err("internal: invconj".into()) };
        let (inner, ae2) = (o[o.len() - 3], o[o.len() - 1]);
        let Tm::Coh(_, ia) = self.st.tmd(inner).clone() else { return Err("internal: invconj".into()) };
        let (aes, m) = (ia[ia.len() - 3], ia[ia.len() - 1]);
        let e = { let es = self.abs_arg(aes)?; self.esym_arg(es)? };
        let e2 = self.abs_arg(ae2)?;
        let (f, _) = { let t = self.infer(e)?; match self.st.tyd(t).clone() { Ty::Eqv(_, a, c) => (a, c), _ => return Err("internal".into()) } };
        let (f2, _) = { let t = self.infer(e2)?; match self.st.tyd(t).clone() { Ty::Eqv(_, a, c) => (a, c), _ => return Err("internal".into()) } };
        self.coh_at(hd, vec![p, nn, f, g, e, f2, g2, e2, m, w, y])
    }

    /// (e, m, e2) of conj(e, m, e2)
    pub(crate) fn ac_conj_parts(&mut self, cj: TmId) -> R<(TmId, TmId, TmId)> {
        let Tm::Coh(_, o) = self.st.tmd(cj).clone() else { return Err("internal: conj parts".into()) };
        let (inner, ae2) = (o[o.len() - 3], o[o.len() - 1]);
        let Tm::Coh(_, ia) = self.st.tmd(inner).clone() else { return Err("internal: conj parts".into()) };
        let (aes, m) = (ia[ia.len() - 3], ia[ia.len() - 1]);
        let e = { let es = self.abs_arg(aes)?; self.esym_arg(es)? };
        let e2 = self.abs_arg(ae2)?;
        Ok((e, m, e2))
    }

    /// the e of coh_abs(e)
    pub(crate) fn abs_arg(&mut self, t: TmId) -> R<TmId> {
        let Tm::Coh(_, a) = self.st.tmd(t).clone() else { return Err("internal: abs_arg".into()) };
        Ok(*a.last().unwrap())
    }

    /// mf_h4 at given parts: w ; |e2| ≡ |e| ; m from X : conj(e, w, e2) ≡ m
    fn ac_h4(&mut self, e: TmId, w: TmId, e2: TmId, m: TmId, x: TmId) -> R<TmId> {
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
        let et = self.infer(e)?;
        let Ty::Eqv(mt, f, g) = self.st.tyd(et).clone() else { return Err("internal: h4".into()) };
        let e2t = self.infer(e2)?;
        let Ty::Eqv(_, f2, g2) = self.st.tyd(e2t).clone() else { return Err("internal: h4".into()) };
        let (_, p, nn) = self.arr_parts(mt, "h4")?;
        self.coh_at(hd, vec![p, nn, f, g, e, f2, g2, e2, w, m, x])
    }

    /// from Z : w ; |K(k′_x)⁻¹| ≡ |k′_y⁻¹| ; (1 ◃ c_j) and L_v : k′_v ≡ λ ; e_v⁻¹,
    /// β at the arrow: comp3(w, assoc(k, υ_x, θ), |e_x| ▹ θ) ≡ |e_y| ; c_j,
    /// by generic steps (associativity and whiskering of ≡ for 2-cells) and
    /// two heads E1, E2 whose contexts contract to pasting contexts
    #[allow(clippy::too_many_arguments)]
    fn ac_fin(&mut self, z: TmId, ex: TmId, ey: TmId, lx: TmId, ly: TmId, th: TmId, cj: TmId, w: TmId) -> R<TmId> {
        let ext = self.infer(ex)?;
        let Ty::Eqv(_, kux, _) = self.st.tyd(ext).clone() else { return Err("internal: fin".into()) };
        let Tm::Coh(_, ka) = self.st.tmd(kux).clone() else { return Err("internal: fin".into()) };
        let (k, ux) = (ka[ka.len() - 3], ka[ka.len() - 1]);
        let a = self.assoc_r(k, ux, th)?;
        let aex = self.coh_abs(ex)?;
        let bx = self.whisk_r(aex, th)?;
        let e1 = self.ac_e1(ex, lx, th)?; // a ; bx ≡ |K⁻¹| ; |λ|
        let s1 = self.ac_v3(w, a, bx)?; // comp3(w, a, bx) ≡ w ; (a ; bx)
        let s2 = self.mf_vwl(w, e1)?; // w ; (a ; bx) ≡ w ; (|K⁻¹| ; |λ|)
        let e1t = self.infer(e1)?;
        let Ty::Eqv(_, _, kl) = self.st.tyd(e1t).clone() else { return Err("internal: fin".into()) };
        let Tm::Coh(_, kla) = self.st.tmd(kl).clone() else { return Err("internal: fin".into()) };
        let (akk, alam) = (kla[kla.len() - 3], kla[kla.len() - 1]);
        let s3 = self.ac_va(w, akk, alam)?; // w ; (A ; λ) ≡ (w ; A) ; λ
        let s4 = self.ac_vwr(z, alam)?; // (w ; A) ; λ ≡ (B ; p) ; λ
        let s5 = self.ac_e2(ey, ly, cj)?; // (B ; p) ; λ ≡ |e_y| ; c_j
        self.mf_chain(vec![s1, s2, s3, s4, s5])
    }

    pub(crate) fn ac_2cells(ck: &mut Checker, gn: &mut crate::grpd::Gen, n: usize) -> (TyId, Vec<TmId>) {
        let s = ck.st.star;
        let p = gn.v(ck, "P", s);
        let q = gn.v(ck, "Q", s);
        let mt = ck.st.arr(s, p, q);
        let mut out = vec![gn.v(ck, "f0", mt)];
        for i in 0..n {
            let fi = gn.v(ck, &format!("f{}", i + 1), mt);
            let at = ck.st.arr(mt, out[2 * i], fi);
            let a = gn.v(ck, &format!("a{}", i), at);
            out.push(a);
            out.push(fi);
        }
        (mt, out)
    }

    pub(crate) fn ac_2args(&mut self, cells: &[TmId]) -> R<Vec<TmId>> {
        let t = self.infer(cells[0])?;
        let (mt, f0, _) = self.arr_parts(t, "2-cells")?;
        let (_, p, q) = self.arr_parts(mt, "2-cells")?;
        let mut a = vec![p, q, f0];
        for &c in cells {
            let t = self.infer(c)?;
            let (_, _, y) = self.arr_parts(t, "2-cells")?;
            a.push(y);
            a.push(c);
        }
        Ok(a)
    }

    /// comp3(a, b, c) ≡ a ; (b ; c) for 2-cells
    pub(crate) fn ac_v3(&mut self, a: TmId, b: TmId, c: TmId) -> R<TmId> {
        let hd = self.mf_head("ac_v3", &mut |ck, gn| {
            let (_, v) = Self::ac_2cells(ck, gn, 3);
            let l = ck.comp3(v[1], v[3], v[5])?;
            let bc = ck.comp(v[3], v[5])?;
            let r = ck.comp(v[1], bc)?;
            let t = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(t, l, r)))
        })?;
        let args = self.ac_2args(&[a, b, c])?;
        self.coh_at(hd, args)
    }

    /// a ; (b ; c) ≡ (a ; b) ; c for 2-cells
    pub(crate) fn ac_va(&mut self, a: TmId, b: TmId, c: TmId) -> R<TmId> {
        let hd = self.mf_head("ac_va", &mut |ck, gn| {
            let (_, v) = Self::ac_2cells(ck, gn, 3);
            let bc = ck.comp(v[3], v[5])?;
            let l = ck.comp(v[1], bc)?;
            let ab = ck.comp(v[1], v[3])?;
            let r = ck.comp(ab, v[5])?;
            let t = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(t, l, r)))
        })?;
        let args = self.ac_2args(&[a, b, c])?;
        self.coh_at(hd, args)
    }

    /// f ; a ≡ g ; a from e : f ≡ g, for 2-cells
    pub(crate) fn ac_vwr(&mut self, e: TmId, a: TmId) -> R<TmId> {
        let hd = self.mf_head("ac_vwr", &mut |ck, gn| {
            let s = ck.st.star;
            let p = gn.v(ck, "P", s);
            let q = gn.v(ck, "Q", s);
            let mt = ck.st.arr(s, p, q);
            let x = gn.v(ck, "x", mt);
            let y = gn.v(ck, "y", mt);
            let ft = ck.st.arr(mt, x, y);
            let f = gn.v(ck, "f", ft);
            let g = gn.v(ck, "g", ft);
            let et = ck.st.ty(Ty::Eqv(ft, f, g));
            gn.v(ck, "e", et);
            let z = gn.v(ck, "z", mt);
            let at = ck.st.arr(mt, y, z);
            let a = gn.v(ck, "a", at);
            let l = ck.comp(f, a)?;
            let r = ck.comp(g, a)?;
            let t = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(t, l, r)))
        })?;
        let et = self.infer(e)?;
        let Ty::Eqv(ft, f, g) = self.st.tyd(et).clone() else { return Err("internal: vwr".into()) };
        let (mt, x, y) = self.arr_parts(ft, "vwr")?;
        let (_, p, q) = self.arr_parts(mt, "vwr")?;
        let at = self.infer(a)?;
        let (_, _, z) = self.arr_parts(at, "vwr")?;
        self.coh_at(hd, vec![p, q, x, y, f, g, e, z, a])
    }

    /// E1 : assoc(k, u_x, θ) ; (|e_x| ▹ θ) ≡ |K(k′_x)⁻¹| ; |λ_{c_x ; θ}|,
    /// over e_x : k ; u_x ≡ c_x and L_x : k′_x ≡ λ ; e_x⁻¹
    fn ac_e1(&mut self, ex: TmId, lx: TmId, th: TmId) -> R<TmId> {
        let hd = self.mf_head("ac_e1", &mut |ck, gn| {
            let s = ck.st.star;
            let v = gn.v(ck, "V", s);
            let l = gn.v(ck, "L", s);
            let kt = ck.st.arr(s, v, l);
            let k = gn.v(ck, "k", kt);
            let ax = gn.v(ck, "Ax", s);
            let uxt = ck.st.arr(s, l, ax);
            let ux = gn.v(ck, "ux", uxt);
            let ay = gn.v(ck, "Ay", s);
            let tht = ck.st.arr(s, ax, ay);
            let th = gn.v(ck, "th", tht);
            let vx = ck.st.arr(s, v, ax);
            let cx = gn.v(ck, "cx", vx);
            let kux = ck.comp(k, ux)?;
            let ext = ck.st.ty(Ty::Eqv(vx, kux, cx));
            let ex = gn.v(ck, "ex", ext);
            let iv = ck.id(v)?;
            let icx = ck.comp(iv, cx)?;
            let kxt = ck.st.ty(Ty::Eqv(vx, icx, kux));
            let kx = gn.v(ck, "kx", kxt);
            let lamx = ck.cone_lueq(cx)?;
            let exs = ck.esym1(ex)?;
            let rx = ck.etr_any(lamx, exs)?;
            let lxt = ck.st.ty(Ty::Eqv(kxt, kx, rx));
            gn.v(ck, "Lx", lxt);
            let a = ck.assoc_r(k, ux, th)?;
            let aex = ck.coh_abs(ex)?;
            let bx = ck.whisk_r(aex, th)?;
            let lhs = ck.comp(a, bx)?;
            let kk = ck.ac_k(kx, th)?;
            let kks = ck.esym1(kk)?;
            let akk = ck.coh_abs(kks)?;
            let cxth = ck.comp(cx, th)?;
            let lam = ck.cone_lueq(cxth)?;
            let alam = ck.coh_abs(lam)?;
            let rhs = ck.comp(akk, alam)?;
            let t = ck.infer(lhs)?;
            Ok(ck.st.ty(Ty::Eqv(t, lhs, rhs)))
        })?;
        let ext = self.infer(ex)?;
        let Ty::Eqv(vx, kux, cx) = self.st.tyd(ext).clone() else { return Err("internal: e1".into()) };
        let Tm::Coh(_, ka) = self.st.tmd(kux).clone() else { return Err("internal: e1".into()) };
        let (k, ux) = (ka[ka.len() - 3], ka[ka.len() - 1]);
        let (_, v, ax) = self.arr_parts(vx, "E1")?;
        let (_, l) = self.ends3(k)?;
        let (_, ay) = self.ends3(th)?;
        let lxt = self.infer(lx)?;
        let Ty::Eqv(_, kx, _) = self.st.tyd(lxt).clone() else { return Err("internal: e1".into()) };
        self.coh_at(hd, vec![v, l, k, ax, ux, ay, th, cx, ex, kx, lx])
    }

    /// E2 : (|k′_y⁻¹| ; (1 ◃ c_j)) ; |λ_s| ≡ |e| ; c_j, over e : f ≡ c,
    /// L : k′_y ≡ λ ; e⁻¹ and c_j : c → s
    fn ac_e2(&mut self, e: TmId, ly: TmId, cj: TmId) -> R<TmId> {
        let hd = self.mf_head("ac_e2", &mut |ck, gn| {
            let st = ck.st.star;
            let v = gn.v(ck, "V", st);
            let a = gn.v(ck, "A", st);
            let mt = ck.st.arr(st, v, a);
            let f = gn.v(ck, "f", mt);
            let c = gn.v(ck, "c", mt);
            let et = ck.st.ty(Ty::Eqv(mt, f, c));
            let e = gn.v(ck, "e", et);
            let iv = ck.id(v)?;
            let ic = ck.comp(iv, c)?;
            let kt = ck.st.ty(Ty::Eqv(mt, ic, f));
            let ky = gn.v(ck, "ky", kt);
            let lam = ck.cone_lueq(c)?;
            let es = ck.esym1(e)?;
            let r = ck.etr_any(lam, es)?;
            let lt = ck.st.ty(Ty::Eqv(kt, ky, r));
            gn.v(ck, "Ly", lt);
            let s = gn.v(ck, "s", mt);
            let cjt = ck.st.arr(mt, c, s);
            let cj = gn.v(ck, "cj", cjt);
            let kys = ck.esym1(ky)?;
            let aky = ck.coh_abs(kys)?;
            let p = ck.whisk_l(iv, cj)?;
            let bp = ck.comp(aky, p)?;
            let lams = ck.cone_lueq(s)?;
            let al = ck.coh_abs(lams)?;
            let lhs = ck.comp(bp, al)?;
            let ae = ck.coh_abs(e)?;
            let rhs = ck.comp(ae, cj)?;
            let t = ck.infer(lhs)?;
            Ok(ck.st.ty(Ty::Eqv(t, lhs, rhs)))
        })?;
        let et = self.infer(e)?;
        let Ty::Eqv(mt, f, c) = self.st.tyd(et).clone() else { return Err("internal: e2".into()) };
        let (_, v, a) = self.arr_parts(mt, "E2")?;
        let lyt = self.infer(ly)?;
        let Ty::Eqv(_, ky, _) = self.st.tyd(lyt).clone() else { return Err("internal: e2".into()) };
        let cjt = self.infer(cj)?;
        let (_, _, s) = self.arr_parts(cjt, "E2")?;
        self.coh_at(hd, vec![v, a, f, c, e, ky, ly, s, cj])
    }

    // ---- uniqueness into a cone with arrows

    /// hom data for the generic 2-cell heads: P, Q and the map type
    fn acu_hom(ck: &mut Checker, gn: &mut crate::grpd::Gen) -> TyId {
        let s = ck.st.star;
        let p = gn.v(ck, "P", s);
        let q = gn.v(ck, "Q", s);
        ck.st.arr(s, p, q)
    }


    /// C1 : f ≡ (f ; |l|) ; |l⁻¹| for f : x → y, l : y ≡ z
    fn acu_c1(&mut self, f: TmId, l: TmId) -> R<TmId> {
        let hd = self.mf_head("acu_c1", &mut |ck, gn| {
            let mt = Self::acu_hom(ck, gn);
            let x = gn.v(ck, "x", mt);
            let y = gn.v(ck, "y", mt);
            let ft = ck.st.arr(mt, x, y);
            let f = gn.v(ck, "f", ft);
            let z = gn.v(ck, "z", mt);
            let lt = ck.st.ty(Ty::Eqv(mt, y, z));
            let l = gn.v(ck, "l", lt);
            let al = ck.coh_abs(l)?;
            let ls = ck.esym1(l)?;
            let als = ck.coh_abs(ls)?;
            let fl = ck.comp(f, al)?;
            let r = ck.comp(fl, als)?;
            Ok(ck.st.ty(Ty::Eqv(ft, f, r)))
        })?;
        let ft = self.infer(f)?;
        let (mt, x, y) = self.arr_parts(ft, "C1")?;
        let (_, p, q) = self.arr_parts(mt, "C1")?;
        let z = self.eq_rhs_of(l)?;
        self.coh_at(hd, vec![p, q, x, y, f, z, l])
    }

    /// C4 : (|e⁻¹| ; |e|) ; m ≡ m for e : f ≡ g, m : g → g2
    fn acu_c4(&mut self, e: TmId, m: TmId) -> R<TmId> {
        let hd = self.mf_head("acu_c4", &mut |ck, gn| {
            let mt = Self::acu_hom(ck, gn);
            let f = gn.v(ck, "f", mt);
            let g = gn.v(ck, "g", mt);
            let et = ck.st.ty(Ty::Eqv(mt, f, g));
            let e = gn.v(ck, "e", et);
            let g2 = gn.v(ck, "g2", mt);
            let mty = ck.st.arr(mt, g, g2);
            let m = gn.v(ck, "m", mty);
            let es = ck.esym1(e)?;
            let a = ck.coh_abs(es)?;
            let b = ck.coh_abs(e)?;
            let ab = ck.comp(a, b)?;
            let l = ck.comp(ab, m)?;
            Ok(ck.st.ty(Ty::Eqv(mty, l, m)))
        })?;
        let et = self.infer(e)?;
        let Ty::Eqv(mt, f, g) = self.st.tyd(et).clone() else { return Err("internal: C4".into()) };
        let (_, p, q) = self.arr_parts(mt, "C4")?;
        let mty = self.infer(m)?;
        let (_, _, g2) = self.arr_parts(mty, "C4")?;
        self.coh_at(hd, vec![p, q, f, g, e, g2, m])
    }

    /// C5 : conj(e, conj(e⁻¹, w, e2⁻¹), e2) ≡ w for e : f ≡ g, e2 : f2 ≡ g2, w : g → g2
    fn acu_c5(&mut self, e: TmId, w: TmId, e2: TmId) -> R<TmId> {
        let hd = self.mf_head("acu_c5", &mut |ck, gn| {
            let mt = Self::acu_hom(ck, gn);
            let f = gn.v(ck, "f", mt);
            let g = gn.v(ck, "g", mt);
            let et = ck.st.ty(Ty::Eqv(mt, f, g));
            let e = gn.v(ck, "e", et);
            let f2 = gn.v(ck, "f2", mt);
            let g2 = gn.v(ck, "g2", mt);
            let et2 = ck.st.ty(Ty::Eqv(mt, f2, g2));
            let e2 = gn.v(ck, "e2", et2);
            let wt = ck.st.arr(mt, g, g2);
            let w = gn.v(ck, "w", wt);
            let es = ck.esym1(e)?;
            let e2s = ck.esym1(e2)?;
            let inner = ck.mf_conj(es, w, e2s)?;
            let l = ck.mf_conj(e, inner, e2)?;
            Ok(ck.st.ty(Ty::Eqv(wt, l, w)))
        })?;
        let et = self.infer(e)?;
        let Ty::Eqv(mt, f, g) = self.st.tyd(et).clone() else { return Err("internal: C5".into()) };
        let et2 = self.infer(e2)?;
        let Ty::Eqv(_, f2, g2) = self.st.tyd(et2).clone() else { return Err("internal: C5".into()) };
        let (_, p, q) = self.arr_parts(mt, "C5")?;
        self.coh_at(hd, vec![p, q, f, g, e, f2, g2, e2, w])
    }

    /// C6 : conj(e, x, e2) ≡ conj(e, y, e2) from X : x ≡ y
    fn acu_c6(&mut self, e: TmId, xx: TmId, e2: TmId) -> R<TmId> {
        let hd = self.mf_head("acu_c6", &mut |ck, gn| {
            let mt = Self::acu_hom(ck, gn);
            let f = gn.v(ck, "f", mt);
            let g = gn.v(ck, "g", mt);
            let et = ck.st.ty(Ty::Eqv(mt, f, g));
            let e = gn.v(ck, "e", et);
            let f2 = gn.v(ck, "f2", mt);
            let g2 = gn.v(ck, "g2", mt);
            let et2 = ck.st.ty(Ty::Eqv(mt, f2, g2));
            let e2 = gn.v(ck, "e2", et2);
            let xt = ck.st.arr(mt, f, f2);
            let x = gn.v(ck, "x", xt);
            let y = gn.v(ck, "y", xt);
            let t = ck.st.ty(Ty::Eqv(xt, x, y));
            gn.v(ck, "X", t);
            let l = ck.mf_conj(e, x, e2)?;
            let r = ck.mf_conj(e, y, e2)?;
            let lt = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(lt, l, r)))
        })?;
        let et = self.infer(e)?;
        let Ty::Eqv(mt, f, g) = self.st.tyd(et).clone() else { return Err("internal: C6".into()) };
        let et2 = self.infer(e2)?;
        let Ty::Eqv(_, f2, g2) = self.st.tyd(et2).clone() else { return Err("internal: C6".into()) };
        let (_, p, q) = self.arr_parts(mt, "C6")?;
        let xt = self.infer(xx)?;
        let Ty::Eqv(_, x, y) = self.st.tyd(xt).clone() else { return Err("internal: C6".into()) };
        self.coh_at(hd, vec![p, q, f, g, e, f2, g2, e2, x, y, xx])
    }

    /// the morphism's cell at an arrow entry for uniq, from the β-shaped
    /// B_f : comp3(k ◃ υ_f, assoc(k, υ_x, θ), |e_x| ▹ θ) ≡ |e_y| ; σ_f:
    /// step 1's chain for β run backwards, Nat⟨k⟩(1 ◃ σ_f) ≡ k ◃ υ_f
    #[allow(clippy::too_many_arguments)]
    fn acu_cell(&mut self, b: StructureId, sg: &[TmId], ups: &[TmId], hm: &[TmId], e: &[Option<TmId>], j: usize, bf: TmId) -> R<TmId> {
        if !self.is_arrow_cone(b) {
            return self.ace_cell(b, sg, ups, hm, e, j, bf);
        }
        let (ix, iy, th) = self.ac_arrow_ends(b, j)?;
        let k = hm[0];
        let ex = e[ix - 1].ok_or("internal: uniq, e_x")?;
        let ey = e[iy - 1].ok_or("internal: uniq, e_y")?;
        let dc = self.ac_det_cell(b, sg, ups, hm, j)?;
        let p = {
            let t = self.infer(dc)?;
            let Ty::Eqv(_, l, _) = self.st.tyd(t).clone() else { return Err("internal".into()) };
            let Tm::Sg(_, _, a) = self.st.tmd(l).clone() else { return Err("internal".into()) };
            *a.last().unwrap()
        };
        let ky = self.ac_kprime(b, sg, ups, hm, iy)?;
        let kx = self.ac_kprime(b, sg, ups, hm, ix)?;
        let kk = self.ac_k(kx, th)?;
        let lv = |ck: &mut Checker, v: usize| -> R<TmId> {
            let (d, r) = ck.etr_parts(hm[v])?;
            ck.ac_cancel(d, r)
        };
        let lx = lv(self, ix)?;
        let ly = lv(self, iy)?;
        let w = self.whisk_l(k, ups[j])?;
        let a = self.assoc_r(k, ups[ix], th)?;
        let aex = self.coh_abs(ex)?;
        let bx = self.whisk_r(aex, th)?;
        let e1 = self.ac_e1(ex, lx, th)?;
        let s1 = self.ac_v3(w, a, bx)?;
        let s2 = self.mf_vwl(w, e1)?;
        let e1r = self.eq_rhs_of(e1)?;
        let Tm::Coh(_, kla) = self.st.tmd(e1r).clone() else { return Err("internal: uniq".into()) };
        let (akk, alam) = (kla[kla.len() - 3], kla[kla.len() - 1]);
        let s3 = self.ac_va(w, akk, alam)?;
        let s123 = self.mf_chain(vec![s1, s2, s3])?;
        let s5 = self.ac_e2(ey, ly, sg[j])?;
        let s123s = self.mf_esym(s123)?;
        let s5s = self.mf_esym(s5)?;
        let v = self.mf_chain(vec![s123s, bf, s5s])?;
        // cancel |λ|: w ; A ≡ B ; p
        let lam = self.abs_arg(alam)?;
        let wa = self.comp(w, akk)?;
        let s5l = { let t = self.infer(s5)?; match self.st.tyd(t).clone() { Ty::Eqv(_, l, _) => l, _ => return Err("internal".into()) } };
        let Tm::Coh(_, bpa) = self.st.tmd(s5l).clone() else { return Err("internal: uniq".into()) };
        let bp = bpa[bpa.len() - 3];
        let c1 = self.acu_c1(wa, lam)?;
        let lams = self.esym1(lam)?;
        let alams = self.coh_abs(lams)?;
        let vr = self.ac_vwr(v, alams)?;
        let c1b = self.acu_c1(bp, lam)?;
        let c1bs = self.mf_esym(c1b)?;
        let z = self.mf_chain(vec![c1, vr, c1bs])?;
        // h4 backwards: conj(k′_y⁻¹, w, K⁻¹) ≡ p
        let kys = self.esym1(ky)?;
        let kks = self.esym1(kk)?;
        let ae = self.coh_abs(ky)?; // |(k′_y⁻¹)⁻¹| is |k′_y| up to esym esym; use the spelled one
        let _ = ae;
        let kyss = self.esym1(kys)?;
        let a0 = self.coh_abs(kyss)?;
        let ae2 = self.coh_abs(kks)?;
        let x1 = self.ac_va(a0, w, ae2)?;
        let x1 = self.mf_esym(x1)?;
        let x2 = self.mf_vwl(a0, z)?;
        let ab = self.coh_abs(kys)?;
        let x3 = self.ac_va(a0, ab, p)?;
        let x4 = self.acu_c4(kys, p)?;
        let xx = self.mf_chain(vec![x1, x2, x3, x4])?;
        // invconj backwards: w ≡ conj(k′_y, p, K)
        let c5 = self.acu_c5(ky, w, kk)?;
        let c5s = self.mf_esym(c5)?;
        let c6 = self.acu_c6(ky, xx, kk)?;
        let xp = self.mf_etr(c5s, c6)?;
        let xps = self.mf_esym(xp)?;
        self.mf_etr(dc, xps)
    }

    /// uniq into a cone with arrows: [σ] ≡ k from e_v : k ; υ_v ≡ σ_v at
    /// the legs and the β-shaped B_f at the arrows (`e` by entry, from 1)
    pub(crate) fn ac_uniq(&mut self, b: StructureId, sg: &[TmId], k: TmId, e: &[Option<TmId>], bf: &[Option<TmId>]) -> R<TmId> {
        Ok(self.ac_uniq_parts(b, sg, k, e, bf)?.0)
    }

    /// ac_uniq's (unit) term, its type family C and the morphism h⃗
    pub(crate) fn ac_uniq_parts(&mut self, b: StructureId, sg: &[TmId], k: TmId, e: &[Option<TmId>], bf: &[Option<TmId>]) -> R<(TmId, TyId, Vec<TmId>)> {
        let n = self.sig_entries(b)?.1.len();
        if e.len() + 1 != n || bf.len() + 1 != n {
            return Err("internal: ac_uniq".into());
        }
        self.sig_structure(b, sg, "a map into a cone")?;
        let ups = self.sig_upsilon(b)?;
        let mut hm = vec![k];
        for j in 1..n {
            if self.cone_legs_at(b, j).is_some() {
                let ev = e[j - 1].ok_or("uniq: a leg needs its e_v")?;
                let d = self.cone_det(b, sg, &ups, &hm, j)?;
                let lam = self.cone_lueq(sg[j])?;
                let se = self.esym1(ev)?;
                let r = self.etr_any(lam, se)?;
                hm.push(self.etr_any(d, r)?);
            } else {
                let bj = bf[j - 1].ok_or("uniq: an arrow needs its B_f")?;
                let hf = self.acu_cell(b, sg, &ups, &hm, e, j, bj)?;
                hm.push(hf);
            }
        }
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
        let c = self.st.close_ty(body, &hv);
        let p = self.refl_any(lift0)?;
        let mut a = sg.to_vec();
        a.extend(hm.iter().copied());
        a.push(p);
        let u = self.st.tm(Tm::Sg(SgK::Unit(c), b, a));
        self.infer(u)?;
        Ok((u, c, hm))
    }

    // ---- η: (unit) with a cell at each arrow entry

    /// η : [h ; υ⃗, (h ◃ υ_f) ; assoc(h, υ_x, θ_f) …]_W ≡ h for a cone with arrows
    pub(crate) fn ac_eta_eq(&mut self, b: StructureId, h: TmId) -> R<TmId> {
        let n = self.sig_entries(b)?.1.len();
        let ups = self.sig_upsilon(b)?;
        let ht = self.infer(h)?;
        let (_, v, _) = self.arr_parts(ht, "η of a cone")?;
        let mut sg = vec![v];
        for j in 1..n {
            if self.cone_legs_at(b, j).is_some() {
                sg.push(self.comp(h, ups[j])?);
            } else {
                let (ix, _, th) = self.ac_arrow_ends(b, j)?;
                let w = self.whisk_l(h, ups[j])?;
                let a = self.assoc_r(h, ups[ix], th)?;
                sg.push(self.comp(w, a)?);
            }
        }
        self.sig_structure(b, &sg, "η of a cone")?;
        let mut hm = vec![h];
        for j in 1..n {
            if self.cone_legs_at(b, j).is_some() {
                let d = self.cone_det(b, &sg, &ups, &hm, j)?;
                let lam = self.cone_lueq(sg[j])?;
                let r = self.refl_any(sg[j])?;
                let se = self.esym1(r)?;
                let l2 = self.etr_any(lam, se)?;
                hm.push(self.etr_any(d, l2)?);
            } else {
                let hf = self.ac_eta_cell(b, &sg, &ups, &hm, j)?;
                hm.push(hf);
            }
        }
        let lift0 = self.st.tm(Tm::Sg(SgK::Lift(0), b, sg.clone()));
        let mut hv: Vec<VarId> = vec![];
        let mut htm: Vec<TmId> = vec![];
        for j in 0..n {
            let ty = self.sig_mor_ty(b, &sg, &ups, &htm, j)?;
            let vv = self.st.fresh_var(&format!("h{}", j), ty);
            hv.push(vv);
            htm.push(self.st.var(vv));
        }
        let lt = self.infer(lift0)?;
        let body = self.st.ty(Ty::Eqv(lt, lift0, htm[0]));
        let c = self.st.close_ty(body, &hv);
        let p = self.refl_any(lift0)?;
        let mut a = sg.clone();
        a.extend(hm.iter().copied());
        a.push(p);
        let u = self.st.tm(Tm::Sg(SgK::Unit(c), b, a));
        self.infer(u)?;
        Ok(u)
    }

    /// the morphism's cell at an arrow entry for η: Nat⟨h⟩(1 ◃ σ_f) ≡ h ◃ υ_f
    fn ac_eta_cell(&mut self, b: StructureId, sg: &[TmId], ups: &[TmId], hm: &[TmId], j: usize) -> R<TmId> {
        let (ix, iy, th) = self.ac_arrow_ends(b, j)?;
        let h = hm[0];
        let dc = self.ac_det_cell(b, sg, ups, hm, j)?;
        let p = {
            let t = self.infer(dc)?;
            let Ty::Eqv(_, l, _) = self.st.tyd(t).clone() else { return Err("internal".into()) };
            let Tm::Sg(_, _, a) = self.st.tmd(l).clone() else { return Err("internal".into()) };
            *a.last().unwrap()
        };
        // k′_v ≡ λ_{σ_v}
        let gv = |ck: &mut Checker, v: usize| -> R<TmId> {
            let d = ck.cone_det(b, sg, ups, hm, v)?;
            let (_, r) = ck.etr_parts(hm[v])?; // h_v = d ; (λ ; refl⁻¹)
            let c1 = ck.ac_cancel(d, r)?; // d⁻¹ ; (d ; r) ≡ r
            let c2 = ck.ac_unrefl(r)?; // λ ; refl⁻¹ ≡ λ
            ck.mf_etr(c1, c2)
        };
        let gy = gv(self, iy)?;
        let gx0 = gv(self, ix)?;
        let kx = self.ac_kprime(b, sg, ups, hm, ix)?;
        let kk = self.ac_k(kx, th)?;
        let lamx = self.eq_rhs_of(gx0)?;
        let kl = self.ac_k(lamx, th)?;
        let gx1 = self.ac_kcong(gx0, th, kx, lamx, kk, kl)?;
        let ux = ups[ix];
        let gx2 = self.ac_kl(h, ux, th)?; // K(λ) ≡ λ′ ; as
        let gx = self.mf_etr(gx1, gx2)?;
        let q1 = self.mf_h3(gy, p, gx)?;
        let q1r = self.eq_rhs_of(q1)?;
        let q2 = self.ac_conj_split(q1r)?;
        // conj(λ, 1 ◃ σ_f, λ) ≡ σ_f, inside the composite with |as|
        let q2r = self.eq_rhs_of(q2)?;
        let Tm::Coh(_, o) = self.st.tmd(q2r).clone() else { return Err("internal: eta cell".into()) };
        let (cj, aas) = (o[o.len() - 3], o[o.len() - 1]);
        let u5 = self.ac_unitw(cj)?;
        let q3 = self.ac_vwr(u5, aas)?;
        let sf = sg[j];
        let Tm::Coh(_, sa) = self.st.tmd(sf).clone() else { return Err("internal: eta cell".into()) };
        let (w, a) = (sa[sa.len() - 3], sa[sa.len() - 1]);
        let va = self.ac_va(w, a, aas)?;
        let q4 = self.mf_esym(va)?;
        let ac = self.ac_acancel(h, ux, th)?;
        let q5 = self.mf_vwl(w, ac)?;
        let q6 = self.ac_ru2(w)?;
        let q = self.mf_chain(vec![q1, q2, q3, q4, q5, q6])?;
        self.mf_etr(dc, q)
    }

    /// d⁻¹ ; (d ; r) ≡ r
    pub(crate) fn ac_cancel(&mut self, d: TmId, r: TmId) -> R<TmId> {
        let hd = self.mf_head("ac_cancel", &mut |ck, gn| {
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
        let z = self.eq_rhs_of(r)?;
        let (_, p, q) = self.arr_parts(mt, "cancel")?;
        self.coh_at(hd, vec![p, q, x, y, d, z, r])
    }

    /// l ; refl(c)⁻¹ ≡ l
    fn ac_unrefl(&mut self, t: TmId) -> R<TmId> {
        let (l, rs) = self.etr_parts(t)?;
        let _ = rs;
        let hd = self.mf_head("ac_unrefl", &mut |ck, gn| {
            let s = ck.st.star;
            let p = gn.v(ck, "P", s);
            let q = gn.v(ck, "Q", s);
            let mt = ck.st.arr(s, p, q);
            let m = gn.v(ck, "m", mt);
            let c = gn.v(ck, "c", mt);
            let lt = ck.st.ty(Ty::Eqv(mt, m, c));
            let l = gn.v(ck, "l", lt);
            let r = ck.refl_any(c)?;
            let rs = ck.esym1(r)?;
            let lhs = ck.etr_any(l, rs)?;
            Ok(ck.st.ty(Ty::Eqv(lt, lhs, l)))
        })?;
        let lt = self.infer(l)?;
        let Ty::Eqv(mt, m, c) = self.st.tyd(lt).clone() else { return Err("internal: unrefl".into()) };
        let (_, p, q) = self.arr_parts(mt, "unrefl")?;
        self.coh_at(hd, vec![p, q, m, c, l])
    }

    /// K(λ_{h ; u}) ≡ λ_{(h ; u) ; θ} ; as(h, u, θ)
    fn ac_kl(&mut self, h: TmId, u: TmId, th: TmId) -> R<TmId> {
        let hd = self.mf_head("ac_kl", &mut |ck, gn| {
            let s = ck.st.star;
            let v = gn.v(ck, "V", s);
            let l = gn.v(ck, "L", s);
            let ht = ck.st.arr(s, v, l);
            let h = gn.v(ck, "h", ht);
            let ax = gn.v(ck, "Ax", s);
            let ut = ck.st.arr(s, l, ax);
            let u = gn.v(ck, "u", ut);
            let ay = gn.v(ck, "Ay", s);
            let tt = ck.st.arr(s, ax, ay);
            let th = gn.v(ck, "th", tt);
            let hu = ck.comp(h, u)?;
            let lam = ck.cone_lueq(hu)?;
            let lhs = ck.ac_k(lam, th)?;
            let hut = ck.comp(hu, th)?;
            let lam2 = ck.cone_lueq(hut)?;
            let a = ck.mf_as(h, u, th)?;
            let rhs = ck.etr_any(lam2, a)?;
            let t = ck.infer(lhs)?;
            Ok(ck.st.ty(Ty::Eqv(t, lhs, rhs)))
        })?;
        let (v, l) = self.ends3(h)?;
        let (_, ax) = self.ends3(u)?;
        let (_, ay) = self.ends3(th)?;
        self.coh_at(hd, vec![v, l, h, ax, u, ay, th])
    }

    /// conj(e, w, e2 ; e3) ≡ conj(e, w, e2) ; |e3|
    fn ac_conj_split(&mut self, cj: TmId) -> R<TmId> {
        let hd = self.mf_head("ac_conj_split", &mut |ck, gn| {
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
            let g3 = gn.v(ck, "g3", mt);
            let et3 = ck.st.ty(Ty::Eqv(mt, g2, g3));
            let e3 = gn.v(ck, "e3", et3);
            let wt = ck.st.arr(mt, f, f2);
            let w = gn.v(ck, "w", wt);
            let e23 = ck.etr_any(e2, e3)?;
            let l = ck.mf_conj(e, w, e23)?;
            let c = ck.mf_conj(e, w, e2)?;
            let a3 = ck.coh_abs(e3)?;
            let r = ck.comp(c, a3)?;
            let t = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(t, l, r)))
        })?;
        let Tm::Coh(_, o) = self.st.tmd(cj).clone() else { return Err("internal: split".into()) };
        let (inner, ae23) = (o[o.len() - 3], o[o.len() - 1]);
        let Tm::Coh(_, ia) = self.st.tmd(inner).clone() else { return Err("internal: split".into()) };
        let (aes, w) = (ia[ia.len() - 3], ia[ia.len() - 1]);
        let e = { let es = self.abs_arg(aes)?; self.esym_arg(es)? };
        let e23 = self.abs_arg(ae23)?;
        let (e2, e3) = self.etr_parts(e23)?;
        let et = self.infer(e)?;
        let Ty::Eqv(mt, f, g) = self.st.tyd(et).clone() else { return Err("internal: split".into()) };
        let e2t = self.infer(e2)?;
        let Ty::Eqv(_, f2, g2) = self.st.tyd(e2t).clone() else { return Err("internal: split".into()) };
        let g3 = self.eq_rhs_of(e3)?;
        let (_, p, nn) = self.arr_parts(mt, "split")?;
        self.coh_at(hd, vec![p, nn, f, g, e, f2, g2, e2, g3, e3, w])
    }

    /// conj(λ_f, 1 ◃ w, λ_g) ≡ w
    fn ac_unitw(&mut self, cj: TmId) -> R<TmId> {
        let hd = self.mf_head("ac_unitw", &mut |ck, gn| {
            let s = ck.st.star;
            let v = gn.v(ck, "V", s);
            let a = gn.v(ck, "A", s);
            let mt = ck.st.arr(s, v, a);
            let f = gn.v(ck, "f", mt);
            let g = gn.v(ck, "g", mt);
            let wt = ck.st.arr(mt, f, g);
            let w = gn.v(ck, "w", wt);
            let lf = ck.cone_lueq(f)?;
            let lg = ck.cone_lueq(g)?;
            let iv = ck.id(v)?;
            let p = ck.whisk_l(iv, w)?;
            let l = ck.mf_conj(lf, p, lg)?;
            Ok(ck.st.ty(Ty::Eqv(wt, l, w)))
        })?;
        let Tm::Coh(_, o) = self.st.tmd(cj).clone() else { return Err("internal: unitw".into()) };
        let inner = o[o.len() - 3];
        let Tm::Coh(_, ia) = self.st.tmd(inner).clone() else { return Err("internal: unitw".into()) };
        let p = ia[ia.len() - 1];
        let Tm::Coh(_, pa) = self.st.tmd(p).clone() else { return Err("internal: unitw".into()) };
        let w = *pa.last().unwrap();
        let wt = self.infer(w)?;
        let (mt, f, g) = self.arr_parts(wt, "unitw")?;
        let (_, v, a) = self.arr_parts(mt, "unitw")?;
        let r = self.coh_at(hd, vec![v, a, f, g, w])?;
        let rt = self.infer(r)?;
        let Ty::Eqv(_, l, _) = self.st.tyd(rt).clone() else { return Err("internal".into()) };
        if l != cj {
            return Err(format!("internal: unitw at {}, expected {}", self.pp(l), self.pp(cj)));
        }
        Ok(r)
    }

    /// assoc(h, u, θ) ; |as(h, u, θ)| ≡ 1
    fn ac_acancel(&mut self, h: TmId, u: TmId, th: TmId) -> R<TmId> {
        let hd = self.mf_head("ac_acancel", &mut |ck, gn| {
            let s = ck.st.star;
            let v = gn.v(ck, "V", s);
            let l = gn.v(ck, "L", s);
            let ht = ck.st.arr(s, v, l);
            let h = gn.v(ck, "h", ht);
            let ax = gn.v(ck, "Ax", s);
            let ut = ck.st.arr(s, l, ax);
            let u = gn.v(ck, "u", ut);
            let ay = gn.v(ck, "Ay", s);
            let tt = ck.st.arr(s, ax, ay);
            let th = gn.v(ck, "th", tt);
            let a = ck.assoc_r(h, u, th)?;
            let e = ck.mf_as(h, u, th)?;
            let ae = ck.coh_abs(e)?;
            let lhs = ck.comp(a, ae)?;
            let ut2 = ck.comp(u, th)?;
            let hut = ck.comp(h, ut2)?;
            let rhs = ck.id(hut)?;
            let t = ck.infer(lhs)?;
            Ok(ck.st.ty(Ty::Eqv(t, lhs, rhs)))
        })?;
        let (v, l) = self.ends3(h)?;
        let (_, ax) = self.ends3(u)?;
        let (_, ay) = self.ends3(th)?;
        self.coh_at(hd, vec![v, l, h, ax, u, ay, th])
    }

    /// w ; 1 ≡ w for a 2-cell w
    pub(crate) fn ac_ru2(&mut self, w: TmId) -> R<TmId> {
        let hd = self.mf_head("ac_ru2", &mut |ck, gn| {
            let s = ck.st.star;
            let p = gn.v(ck, "P", s);
            let q = gn.v(ck, "Q", s);
            let mt = ck.st.arr(s, p, q);
            let x = gn.v(ck, "x", mt);
            let y = gn.v(ck, "y", mt);
            let wt = ck.st.arr(mt, x, y);
            let w = gn.v(ck, "w", wt);
            let iy = ck.id(y)?;
            let l = ck.comp(w, iy)?;
            Ok(ck.st.ty(Ty::Eqv(wt, l, w)))
        })?;
        let wt = self.infer(w)?;
        let (mt, x, y) = self.arr_parts(wt, "ru2")?;
        let (_, p, q) = self.arr_parts(mt, "ru2")?;
        self.coh_at(hd, vec![p, q, x, y, w])
    }

    // ---- 2-cells out of T := First{ (X : *) (m : (W⃗ ▸ X)) }

    /// T := First{ (X : *) (m : (W⃗ ▸ X)) }, its carrier and υ_m
    pub(crate) fn ac_tsig(&mut self, ws: &[TmId]) -> R<(StructureId, TmId, TmId)> {
        let star = self.st.star;
        let xv = self.st.fresh_var("X", star);
        let xt = self.st.var(xv);
        let mty = self.st.multi(ws.to_vec(), xt);
        let es = vec![Entry { ty: star }, Entry { ty: self.st.close_ty(mty, &[xv]) }];
        let tb = self.sig_mk(false, es);
        self.st.structure_names.entry(tb).or_insert(vec!["X".into(), "m".into()]);
        self.check_structure(tb)?;
        self.sig_table(tb)?;
        let tcar = self.st.tm(Tm::Sg(SgK::Car(0), tb, vec![]));
        let um = self.st.tm(Tm::Sg(SgK::Up(1), tb, vec![]));
        Ok((tb, tcar, um))
    }

    /// Cut(s) : [T; Z, b] → [T; Z, c] for s : b → c between multimaps
    /// (W⃗ ▸ Z), through the residual Z/I: A := [b, c, s] by (arrow),
    /// g := [T; Z/I, cutc(r; A)], M := evr ∘ (g, 1_I), and Cut(s) :=
    /// mv(M[i], κ₀, κ₁) with κ_ε : M[x_ε] ≡ [T; Z, b or c] by T's (unit).
    /// Returns Cut(s), M and the κ's.
    pub(crate) fn ac_cut(&mut self, tb: StructureId, s: TmId) -> R<(TmId, TmId, TmId, TmId)> {
        let st = self.infer(s)?;
        let (mty, b, c) = self.cell_parts(st, "Cut")?;
        let (ws, z) = self.op_parts(mty).ok_or("Cut: a cell between multimaps")?;
        if self.cell_gap(st)? as usize != ws.len() {
            return Err("tcut: the cell must be in the last gap (a 2-cell out of T is a cell after the last input)".into());
        }
        let bi = self.interval()?;
        let icar = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        let x0 = self.st.tm(Tm::Sg(SgK::Up(1), bi, vec![]));
        let x1 = self.st.tm(Tm::Sg(SgK::Up(2), bi, vec![]));
        let ii = self.st.tm(Tm::Sg(SgK::Up(3), bi, vec![]));
        let a = self.st.tm(Tm::Sg(SgK::ArrL, bi, vec![b, c, s]));
        self.infer(a)?;
        let rz = self.st.tm(Tm::MM(Mm::RRes, vec![z, icar]));
        let mp = self.st.tm(Tm::MM(Mm::CutC(Row::R), vec![a]));
        self.infer(mp)?;
        let g = self.st.tm(Tm::Sg(SgK::Lift(0), tb, vec![rz, mp]));
        self.infer(g)?;
        let evr = self.st.tm(Tm::MM(Mm::EvR, vec![icar, z]));
        let ii_d = self.slot(icar)?;
        let m = self.mcomp_canon(vec![evr, g, ii_d])?;
        self.infer(m)?;
        let tcar = self.st.tm(Tm::Sg(SgK::Car(0), tb, vec![]));
        let it = self.slot(tcar)?;
        let mut kap = vec![];
        for (xe, end, kk) in [(x0, b, SgK::ArrK0), (x1, c, SgK::ArrK1)] {
            let h0 = self.mcomp_canon(vec![m, it, xe])?;
            self.infer(h0)?;
            let ke = self.st.tm(Tm::Sg(kk, bi, vec![b, c, s]));
            self.infer(ke)?;
            let rc = self.st.tm(Tm::Res(ResK::Cell(Row::R), vec![a]));
            self.infer(rc)?;
            let u = self.ac_tunit(tb, z, end, h0, g, mp, rc, ke, evr, xe)?; // [T; Z, end] ≡ h0
            kap.push(self.esym1(u)?);
        }
        let mi = self.mcomp_canon(vec![m, it, ii])?;
        self.infer(mi)?;
        let cut = self.mv(mi, kap[0], kap[1])?;
        self.infer(cut)?;
        Ok((cut, m, kap[0], kap[1]))
    }

    /// [T; Z, e] ≡ h0 for h0 := (evr ∘ (g, 1)) ∘ (1, x_ε), by (unit) at
    /// C := ([τ] ≡ k_X) with the morphism (h0, det_m ; H) and H the head
    /// ((e′ ∘ (g, 1)) ∘ (1, z)) ∘ u ≡ b over gb : g ∘ u ≡ m′,
    /// rc : e′ ∘ (m′, 1) ≡ A and ke : A ∘ (1⃗, z) ≡ b
    #[allow(clippy::too_many_arguments)]
    fn ac_tunit(&mut self, tb: StructureId, z: TmId, e: TmId, h0: TmId, g: TmId, mp: TmId, rc: TmId, ke: TmId, ev: TmId, xe: TmId) -> R<TmId> {
        let ups = self.sig_upsilon(tb)?;
        let tau = vec![z, e];
        // g ∘ υ_m ≡ m′ (lift at m)
        let sgj = {
            let t = self.infer(g)?;
            let (_, _, rz) = self.arr_parts(t, "Cut")?;
            vec![rz, mp]
        };
        let gb = {
            let d = self.cone_det_at(tb, &ups, &sgj, &[g], 1, true)?;
            let ds = self.esym1(d)?;
            let l1 = self.st.tm(Tm::Sg(SgK::Lift(1), tb, sgj.clone()));
            self.infer(l1)?;
            self.etr_any(ds, l1)?
        };
        let ut = self.infer(ups[1])?;
        let (ws, t0) = self.op_parts(ut).ok_or("internal: Cut, υ_m")?;
        let n = ws.len();
        let hd = self.cone_gen_head(&format!("ac_tunit_{}", n), &mut |ck, gn| {
            let star = ck.st.star;
            let v: Vec<TmId> = (0..n).map(|i| gn.v(ck, &format!("V{}", i), star)).collect();
            let j = gn.v(ck, "J", star);
            let zz = gn.v(ck, "Z", star);
            let t0 = gn.v(ck, "T0", star);
            let r = gn.v(ck, "R", star);
            let ut = ck.st.multi(v.clone(), t0);
            let u = gn.v(ck, "u", ut);
            let gt = ck.st.arr(star, t0, r);
            let g = gn.v(ck, "g", gt);
            let et = ck.st.multi(vec![r, j], zz);
            let e = gn.v(ck, "e", et);
            let mpt = ck.st.multi(v.clone(), r);
            let mp = gn.v(ck, "mp", mpt);
            let gu = ck.mcomp_canon(vec![g, u])?;
            let gbt = ck.st.ty(Ty::Eqv(mpt, gu, mp));
            gn.v(ck, "gb", gbt);
            let at = ck.st.multi([v.clone(), vec![j]].concat(), zz);
            let a = gn.v(ck, "A", at);
            let ij = ck.slot(j)?;
            let emp = ck.mcomp_canon(vec![e, mp, ij])?;
            let rct = ck.st.ty(Ty::Eqv(at, emp, a));
            gn.v(ck, "rc", rct);
            let pt = ck.st.multi(vec![], j);
            let zp = gn.v(ck, "z", pt);
            let bt = ck.st.multi(v.clone(), zz);
            let b = gn.v(ck, "b", bt);
            let iv: Vec<TmId> = v.iter().map(|x| ck.slot(*x)).collect::<R<Vec<_>>>()?;
            let az = ck.mcomp_canon([vec![a], iv.clone(), vec![zp]].concat())?;
            let ket = ck.st.ty(Ty::Eqv(bt, az, b));
            gn.v(ck, "ke", ket);
            let eg = ck.mcomp_canon(vec![e, g, ij])?;
            let it0 = ck.slot(t0)?;
            let egz = ck.mcomp_canon(vec![eg, it0, zp])?;
            let lhs = ck.mcomp_canon(vec![egz, u])?;
            Ok(ck.st.ty(Ty::Eqv(bt, lhs, b)))
        })?;
        let icar = { let t = self.infer(xe)?; let (_, o) = self.op_parts(t).ok_or("internal")?; o };
        let gt = self.infer(g)?;
        let (_, _, r) = self.arr_parts(gt, "Cut")?;
        let a = self.eq_rhs_of(rc)?;
        let hh = self.coh_at(hd, [ws.clone(), vec![icar, z, t0, r, ups[1], g, ev, mp, gb, a, rc, xe, e, ke]].concat())?;
        self.ac_tuniq(tb, &tau, h0, hh)
    }

    /// [τ] ≡ h0 for τ = (Z, e) over T, from H : h0 ∘ υ_m ≡ e, by T's (unit)
    /// at C := ([τ] ≡ k_X) with the morphism (h0, det_m ; H)
    pub(crate) fn ac_tuniq(&mut self, tb: StructureId, tau: &[TmId], h0: TmId, hh: TmId) -> R<TmId> {
        let ups = self.sig_upsilon(tb)?;
        let tau = tau.to_vec();
        // the morphism υ → τ: (h0, det_m(h) ; H)
        let mut k = vec![h0];
        let d = self.cone_det_at(tb, &ups, &tau, &k, 1, true)?;
        k.push(self.etr_any(d, hh)?);
        // (unit) at C := ([τ] ≡ k_X)
        let mut hv: Vec<VarId> = vec![];
        let mut ht: Vec<TmId> = vec![];
        for q in 0..2 {
            let ty = self.sig_mor_ty(tb, &ups, &tau, &ht, q)?;
            let vv = self.st.fresh_var(&format!("h{}", q), ty);
            hv.push(vv);
            ht.push(self.st.var(vv));
        }
        let lift = self.st.tm(Tm::Sg(SgK::Lift(0), tb, tau.clone()));
        let lt = self.infer(lift)?;
        let body = self.st.ty(Ty::Eqv(lt, lift, ht[0]));
        let cc = self.st.close_ty(body, &hv);
        let p = self.refl_any(lift)?;
        let mut args = tau.clone();
        args.extend(k);
        args.push(p);
        let u = self.st.tm(Tm::Sg(SgK::Unit(cc), tb, args));
        self.infer(u)?;
        Ok(u)
    }

    /// Tk, T's analogue of cone.rs's Lk: for tu := ac_tuniq(tb, τ, h₀, H),
    /// etr((tu ▹ υ_m)⁻¹, β_τ) ≡ H with β_τ : [τ] ∘ υ_m ≡ e T's β at m;
    /// by (unit) at the type of that ≡, with (unit-β) and L1t at the lift
    pub(crate) fn ac_tlk(&mut self, tb: StructureId, tu: TmId) -> R<TmId> {
        let Tm::Sg(SgK::Unit(cc), _, args) = self.st.tmd(tu).clone() else { return Err("internal: Tk".into()) };
        let tau = args[..2].to_vec();
        let k = args[2..4].to_vec();
        let ups = self.sig_upsilon(tb)?;
        let um = ups[1];
        let lift = self.st.tm(Tm::Sg(SgK::Lift(0), tb, tau.clone()));
        self.infer(lift)?;
        let l1 = self.st.tm(Tm::Sg(SgK::Lift(1), tb, tau.clone()));
        self.infer(l1)?;
        let bt = self.ac_tbeta(tb, &tau)?;
        let mut hv: Vec<VarId> = vec![];
        let mut ht: Vec<TmId> = vec![];
        for q in 0..2 {
            let ty = self.sig_mor_ty(tb, &ups, &tau, &ht, q)?;
            let vv = self.st.fresh_var(&format!("h{}", q), ty);
            hv.push(vv);
            ht.push(self.st.var(vv));
        }
        let rl = self.refl_any(lift)?;
        let uh = self.st.tm(Tm::Sg(SgK::Unit(cc), tb, [tau.clone(), ht.clone(), vec![rl]].concat()));
        self.infer(uh)?;
        let au = self.eqv_whisk_pub(uh, &[um])?;
        let aus = self.esym1(au)?;
        let lhs = self.etr_any(aus, bt)?;
        let dh = self.cone_det_at(tb, &ups, &tau, &[ht[0]], 1, true)?;
        let dhs = self.esym1(dh)?;
        let rhs = self.etr_any(dhs, ht[1])?;
        let lt = self.infer(lhs)?;
        let body = self.st.ty(Ty::Eqv(lt, lhs, rhs));
        let cj = self.st.close_ty(body, &hv);
        let ulift = self.st.tm(Tm::Sg(SgK::Unit(cc), tb, [tau.clone(), vec![lift, l1, rl]].concat()));
        self.infer(ulift)?;
        let ubeta = self.st.tm(Tm::Sg(SgK::UnitB(cc), tb, [tau.clone(), vec![rl]].concat()));
        self.infer(ubeta)?;
        let base = self.ac_l1t(lift, um, bt, ulift, ubeta)?;
        let raw = self.st.tm(Tm::Sg(SgK::Unit(cj), tb, [tau.clone(), k.clone(), vec![base]].concat()));
        self.infer(raw)?;
        let (d, hh) = match self.etr_parts(k[1]) { Ok(x) => x, Err(e) => { {} return Err(e); } };
        let c = self.acn_cancel(d, hh)?;
        self.mf_etr(raw, c)
    }

    /// β_τ : [τ] ∘ υ_m ≡ e, T's β at m (det at the lift, then (lift)'s cell)
    pub(crate) fn ac_tbeta(&mut self, tb: StructureId, tau: &[TmId]) -> R<TmId> {
        let ups = self.sig_upsilon(tb)?;
        let lift = self.st.tm(Tm::Sg(SgK::Lift(0), tb, tau.to_vec()));
        self.infer(lift)?;
        let l1 = self.st.tm(Tm::Sg(SgK::Lift(1), tb, tau.to_vec()));
        self.infer(l1)?;
        let dl = self.cone_det_at(tb, &ups, tau, &[lift], 1, true)?;
        let dls = self.esym1(dl)?;
        self.etr_any(dls, l1)
    }

    /// L1t : etr((X ▹ υ)⁻¹, b) ≡ b from u : X ≡ refl(s), b : s ∘ υ ≡ e,
    /// υ : (V⃗ ▸ T₀) with n inputs
    fn ac_l1t(&mut self, s: TmId, um: TmId, b: TmId, x: TmId, u: TmId) -> R<TmId> {
        let umt = self.infer(um)?;
        let (vs, t0) = self.op_parts(umt).ok_or("internal: L1t")?;
        let n = vs.len();
        let hd = self.mf_head(&format!("ac_l1t{}", n), &mut |ck, gn| {
            let st = ck.st.star;
            let v = ck.objs_n(gn, n, "V");
            let t0 = gn.v(ck, "T0", st);
            let ut = ck.st.multi(v.clone(), t0);
            let um = gn.v(ck, "um", ut);
            let z = gn.v(ck, "Z", st);
            let sty = ck.st.arr(st, t0, z);
            let s = gn.v(ck, "s", sty);
            let et = ck.st.multi(v.clone(), z);
            let e = gn.v(ck, "e", et);
            let su = ck.comp(um, s)?;
            let bt = ck.st.ty(Ty::Eqv(et, su, e));
            let b = gn.v(ck, "b", bt);
            let xt = ck.st.ty(Ty::Eqv(sty, s, s));
            let x = gn.v(ck, "X", xt);
            let rs = ck.refl_any(s)?;
            let utt = ck.st.ty(Ty::Eqv(xt, x, rs));
            gn.v(ck, "u", utt);
            let ax = ck.eqv_whisk_pub(x, &[um])?;
            let axs = ck.esym1(ax)?;
            let l = ck.etr_any(axs, b)?;
            Ok(ck.st.ty(Ty::Eqv(bt, l, b)))
        })?;
        let st = self.infer(s)?;
        let (_, _, z) = self.arr_parts(st, "L1t")?;
        let e = self.eq_rhs_of(b)?;
        let mut args = vs;
        args.extend([t0, um, z, s, e, b, x, u]);
        self.coh_at(hd, args)
    }

    /// d⁻¹ ; (d ; r) ≡ r, between multimaps with n inputs
    pub(crate) fn acn_cancel(&mut self, d: TmId, r: TmId) -> R<TmId> {
        let dt = self.infer(d)?;
        let Ty::Eqv(mt, x, y) = self.st.tyd(dt).clone() else { return Err("internal: cancel".into()) };
        let (vs, q) = self.op_parts(mt).ok_or("internal: cancel")?;
        let n = vs.len();
        let hd = self.mf_head(&format!("acn_cancel{}", n), &mut |ck, gn| {
            let st = ck.st.star;
            let v = ck.objs_n(gn, n, "V");
            let q = gn.v(ck, "Q", st);
            let mt = ck.st.multi(v, q);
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
        let z = self.eq_rhs_of(r)?;
        let mut args = vs;
        args.extend([q, x, y, d, z, r]);
        self.coh_at(hd, args)
    }
}

impl Checker {
    pub(crate) fn ac_h4_pub(&mut self, e: TmId, w: TmId, e2: TmId, m: TmId, x: TmId) -> R<TmId> {
        self.ac_h4(e, w, e2, m, x)
    }
    pub(crate) fn acu_c1_pub(&mut self, f: TmId, l: TmId) -> R<TmId> {
        self.acu_c1(f, l)
    }
    pub(crate) fn acu_c4_pub(&mut self, e: TmId, m: TmId) -> R<TmId> {
        self.acu_c4(e, m)
    }

    /// RT, piece 1: invconj((dc ; xp⁻¹)⁻¹ ; dc) ≡ X for xp = c5⁻¹ ; c6(X),
    /// X : conj(e⁻¹, w, e2⁻¹) ≡ m, dc : L ≡ conj(e, m, e2): βB's X2 at the
    /// morphism whose cell is acu_cell's (dc ; xp⁻¹), against acu_cell's X.
    /// CANC, then the congruence of invconj, then INV56.
    pub(crate) fn ac_rt1(&mut self, dc: TmId, xpa: TmId) -> R<TmId> {
        let xps = self.mf_esym(xpa)?;
        let hj = self.mf_etr(dc, xps)?;
        let hjs = self.mf_esym(hj)?;
        let xb = self.mf_etr(hjs, dc)?;
        let canc = self.ac_rt_canc(dc, xpa).map_err(|x| format!("[CANC] {}", x))?;
        let _ = xb;
        let ic = self.ac_rt_invc(canc).map_err(|x| format!("[INVC] {}", x))?;
        let i56 = self.ac_rt_inv56(xpa).map_err(|x| format!("[INV56] {}", x))?;
        self.mf_etr(ic, i56)
    }

    /// CANC : (dc ; x⁻¹)⁻¹ ; dc ≡ x, for dc : L ≡ C and x : w ≡ C (2-cells)
    fn ac_rt_canc(&mut self, dc: TmId, x: TmId) -> R<TmId> {
        let hd = self.mf_head("ac_rt_canc", &mut |ck, gn| {
            let mt = Self::acu_hom(ck, gn);
            let f = gn.v(ck, "f", mt);
            let g = gn.v(ck, "g", mt);
            let ct = ck.st.arr(mt, f, g);
            let c = gn.v(ck, "C", ct);
            let l = gn.v(ck, "L", ct);
            let dt = ck.st.ty(Ty::Eqv(ct, l, c));
            let dc = gn.v(ck, "dc", dt);
            let w = gn.v(ck, "w", ct);
            let xt = ck.st.ty(Ty::Eqv(ct, w, c));
            let x = gn.v(ck, "x", xt);
            let xs = ck.mf_esym(x)?;
            let hj = ck.mf_etr(dc, xs)?;
            let hjs = ck.mf_esym(hj)?;
            let lhs = ck.mf_etr(hjs, dc)?;
            ck.eqv_of(lhs, x)
        })?;
        let (ct, l, c) = self.eq_ends(dc)?;
        let (_, w, _) = self.eq_ends(x)?;
        let Ty::Arr(mt, f, g) = self.st.tyd(ct).clone() else { return Err("CANC".into()) };
        let (_, p, q) = self.arr_parts(mt, "CANC")?;
        self.coh_at(hd, vec![p, q, f, g, c, l, dc, w, x])
    }

    /// invconj(Y) ≡ invconj(Y2) from S : Y ≡ Y2, Y : w ≡ conj(e, m, e2)
    fn ac_rt_invc(&mut self, s: TmId) -> R<TmId> {
        let (_, y, y2) = self.eq_ends(s)?;
        let hd = self.mf_head("ac_rt_invc", &mut |ck, gn| {
            let mt = Self::acu_hom(ck, gn);
            let f = gn.v(ck, "f", mt);
            let g = gn.v(ck, "g", mt);
            let et = ck.st.ty(Ty::Eqv(mt, f, g));
            let e = gn.v(ck, "e", et);
            let f2 = gn.v(ck, "f2", mt);
            let g2 = gn.v(ck, "g2", mt);
            let et2 = ck.st.ty(Ty::Eqv(mt, f2, g2));
            let e2 = gn.v(ck, "e2", et2);
            let mty = ck.st.arr(mt, f, f2);
            let m = gn.v(ck, "m", mty);
            let wt = ck.st.arr(mt, g, g2);
            let w = gn.v(ck, "w", wt);
            let cj = ck.mf_conj(e, m, e2)?;
            let yt = ck.st.ty(Ty::Eqv(wt, w, cj));
            let y = gn.v(ck, "Y", yt);
            let y2 = gn.v(ck, "Y2", yt);
            let st = ck.st.ty(Ty::Eqv(yt, y, y2));
            gn.v(ck, "S", st);
            let l = ck.ac_invconj(y)?;
            let r = ck.ac_invconj(y2)?;
            ck.eqv_of(l, r)
        })?;
        let (wt, w, cj) = self.eq_ends(y)?;
        let _ = wt;
        let (e, m, e2) = self.ac_conj_parts(cj)?;
        let (mt, f, g) = self.eq_ends(e)?;
        let (_, f2, g2) = self.eq_ends(e2)?;
        let (_, p, q) = self.arr_parts(mt, "INVC")?;
        self.coh_at(hd, vec![p, q, f, g, e, f2, g2, e2, m, w, y, y2, s])
    }

    /// INV56 : invconj(c5(e, w, e2)⁻¹ ; c6(e, X, e2)) ≡ X, X : conj(e⁻¹, w, e2⁻¹) ≡ m
    fn ac_rt_inv56(&mut self, xpa: TmId) -> R<TmId> {
        let (_, c6) = self.etr_parts(xpa)?;
        let Tm::Coh(_, c6a) = self.st.tmd(c6).clone() else { return Err("not C6".into()) };
        let xx = *c6a.last().unwrap();
        let (e, e2) = (c6a[4], c6a[7]);
        let c5 = { let (c5s, _) = self.etr_parts(xpa)?; self.esym_arg(c5s)? };
        let Tm::Coh(_, c5a) = self.st.tmd(c5).clone() else { return Err("not C5".into()) };
        let w = *c5a.last().unwrap();
        let hd = self.mf_head("ac_rt_inv56", &mut |ck, gn| {
            let mt = Self::acu_hom(ck, gn);
            let f = gn.v(ck, "f", mt);
            let g = gn.v(ck, "g", mt);
            let et = ck.st.ty(Ty::Eqv(mt, f, g));
            let e = gn.v(ck, "e", et);
            let f2 = gn.v(ck, "f2", mt);
            let g2 = gn.v(ck, "g2", mt);
            let et2 = ck.st.ty(Ty::Eqv(mt, f2, g2));
            let e2 = gn.v(ck, "e2", et2);
            let wt = ck.st.arr(mt, g, g2);
            let w = gn.v(ck, "w", wt);
            let es = ck.esym1(e)?;
            let e2s = ck.esym1(e2)?;
            let inner = ck.mf_conj(es, w, e2s)?;
            let mty = ck.st.arr(mt, f, f2);
            let m = gn.v(ck, "m", mty);
            let xt = ck.st.ty(Ty::Eqv(mty, inner, m));
            let x = gn.v(ck, "X", xt);
            let c5 = ck.acu_c5(e, w, e2)?;
            let c5s = ck.mf_esym(c5)?;
            let c6 = ck.acu_c6(e, x, e2)?;
            let xp = ck.mf_etr(c5s, c6)?;
            let l = ck.ac_invconj(xp)?;
            ck.eqv_of(l, x)
        })?;
        let (mt, f, g) = self.eq_ends(e)?;
        let (_, f2, g2) = self.eq_ends(e2)?;
        let (_, p, q) = self.arr_parts(mt, "INV56")?;
        let (_, _, m) = self.eq_ends(xx)?;
        self.coh_at(hd, vec![p, q, f, g, e, f2, g2, e2, w, m, xx])
    }
}
