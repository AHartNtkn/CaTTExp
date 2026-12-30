//! Rebuild item 2, second slice: use₁ at level 2 from the grpd₁ datum,
//! through the cell after I (`notes/checker-use1-higher-levels.md`).
//!
//! For θ : a → b with a, b : f → g in the last gap of (W⃗ ▸ C), C with the
//! datum:
//!
//! ```text
//! P := [f, f, 1_f], Q := [g, g, 1_g]                       (arrow, j = 0)
//! p′ := mv(b; κ₀(P)⁻¹, κ₀(Q)⁻¹), q′ := mv(a; κ₁(P)⁻¹, κ₁(Q)⁻¹)
//! r′ := mv2(Ks, Kt; λ ; θ ; ρ)                             θ moved
//! R := [P, Q; p′, q′, r′] : P →[n] Q                       (arrow, j = 1)
//! M := [P, Q, R] : (W⃗, I, I ▸ C)                           (arrow, j = 0)
//! N := M[–, i]                     a cell in the last gap: Inv(N) by use₁ at level 1
//! N ⊗ i := sqa(N, i)               Inv by the rule (INV-fac), from Inv(N)
//! ```
//!
//! and then back to θ, each step either the rule on an operation whose top
//! cell has Inv, or (S-conj) along a coherence of type ≡ whose ≡ entries
//! contract:
//!
//! ```text
//! mv2(reo, reo, rvs, rvt; N ⊗ i)  ≡ M[i, –][i]          S12
//! mv2(ept, ept, Kc1, Kc2; M[i, –][i]) ≡ R[i]             CYLMV (κᵢ(M))
//! mvh(evcr, evcl; R[i]) ≡ dmv(R; κ₀(R), κ₁(R))           MVI
//! dmv(R; κ₀(R), κ₁(R)) ≡ r′                              κᵢ(R)
//! mv2(back; r′) ≡ λ ; θ ; ρ                              MVB
//! λ′ ; (λ ; θ ; ρ) ; ρ′ ≡ θ                              UNIT
//! ```
//!
//! The label is read nowhere for θ. The same derivation is written in the
//! surface in vignette 74.

use crate::check::Checker;
use crate::grpd::Gen;
use crate::syntax::*;

type R<T> = Result<T, String>;

/// θ : a → b between maps (W⃗ ▸ B) as R[i] and M[i, –][i], up to moves
pub(crate) struct SphereName {
    pub(crate) ws: Vec<TmId>,
    pub(crate) b: TmId,
    pub(crate) m: TmId,
    pub(crate) rr: TmId,
    /// I, 0, 1, i
    pub(crate) i: [TmId; 4],
    /// r′ = mv2(kf, kg, ks, kt; λ ; θ ; ρ)
    pub(crate) moved: [TmId; 5],
    /// P, κ₀(M), Q, κ₁(M), R, κᵢ(M), p′, κ₀(R), q′, κ₁(R), r′, κᵢ(R)
    pub(crate) data: Vec<TmId>,
}

impl Checker {
    pub(crate) fn vc(&mut self, a: TmId, b: TmId) -> R<TmId> {
        self.comp(a, b)
    }

    /// x with identities at ws, then the given slot arguments
    pub(crate) fn plug(&mut self, x: TmId, ws: &[TmId], extra: &[TmId]) -> R<TmId> {
        let mut a = vec![x];
        for &w in ws {
            a.push(self.slot(w)?);
        }
        a.extend_from_slice(extra);
        let r = self.mcomp_canon(a)?;
        self.infer(r)?;
        Ok(r)
    }

    pub(crate) fn eqv_of(&mut self, a: TmId, b: TmId) -> R<TyId> {
        let t = self.infer(a)?;
        Ok(self.st.ty(Ty::Eqv(t, a, b)))
    }

    pub(crate) fn eq_ends(&mut self, k: TmId) -> R<(TyId, TmId, TmId)> {
        let t = self.infer(k)?;
        match self.st.tyd(t).clone() {
            Ty::Eqv(b, x, y) => Ok((b, x, y)),
            _ => Err("internal: use₁ at level 2: an ≡ cell expected".into()),
        }
    }

    pub(crate) fn cell_of(&mut self, x: TmId) -> R<(TyId, TmId, TmId)> {
        let t = self.infer(x)?;
        self.cell_parts(t, "use₁ at level 2")
    }

    /// the inputs and output of a map type
    pub(crate) fn io(&mut self, mt: TyId) -> R<(Vec<TmId>, TmId)> {
        self.op_parts(mt).ok_or_else(|| "internal: use₁ at level 2: a map type expected".to_string())
    }

    /// a map type as the generic ≡ heads (esym, etr, refl) read it: a
    /// multimap (W⃗ ▸ C) is a map out of the list object (S1′), lst(W⃗) → C,
    /// so that an ≡ over it has one spelling whether it is built here or
    /// inside a unary head instantiated at lst(W⃗) (slice 2, list apexes)
    pub(crate) fn io_eq(&mut self, mt: TyId) -> R<(Vec<TmId>, TmId)> {
        match self.st.tyd(mt).clone() {
            Ty::Arr(a, x, z) if a == self.st.star => Ok((vec![x], z)),
            _ => Err("internal: a map type expected".to_string()),
        }
    }

    fn args_of(g: &Gen, ck: &mut Checker) -> Vec<TmId> {
        g.vs.iter().map(|&v| ck.st.var(v)).collect()
    }

    // ---------------------------------------------------------------
    // generic heads, over maps (W⃗ ▸ C) with n inputs

    pub(crate) fn gmaps(&mut self, g: &mut Gen, n: usize) -> (Vec<TmId>, TmId, TyId) {
        let ws = self.objs_n(g, n, "W");
        let star = self.st.star;
        let c = g.v(self, "C", star);
        let mt = self.st.multi(ws.clone(), c);
        (ws, c, mt)
    }

    /// b ≡ a from k : a ≡ b, between maps
    fn h_esym1(&mut self, n: usize) -> R<HeadId> {
        let mut g = Gen { vs: vec![] };
        let (_, _, mt) = self.gmaps(&mut g, n);
        let a = g.v(self, "a", mt);
        let b = g.v(self, "b", mt);
        let kt = self.st.ty(Ty::Eqv(mt, a, b));
        g.v(self, "k", kt);
        let ty = self.st.ty(Ty::Eqv(mt, b, a));
        self.gen_head(&g, ty, "esym")
    }

    pub(crate) fn esym1(&mut self, k: TmId) -> R<TmId> {
        let (mt, a, b) = self.eq_ends(k)?;
        let (ins, out) = self.io_eq(mt)?;
        let h = self.h_esym1(ins.len())?;
        let mut args = ins;
        args.extend([out, a, b, k]);
        self.coh_at(h, args)
    }

    /// the unit coherences at a : f → g: 0 λ : 1 ; a → a, 1 ρ′ : a → a ; 1,
    /// 2 λ′ : a → 1 ; a, 3 ρ : a ; 1 → a
    fn h_unit2(&mut self, n: usize, kind: u8) -> R<HeadId> {
        let mut g = Gen { vs: vec![] };
        let (_, _, mt) = self.gmaps(&mut g, n);
        let f = g.v(self, "f", mt);
        let gg = g.v(self, "g", mt);
        let at = self.st.arr(mt, f, gg);
        let a = g.v(self, "a", at);
        let idf = self.id(f)?;
        let idg = self.id(gg)?;
        let la = self.vc(idf, a)?;
        let ra = self.vc(a, idg)?;
        let (s, t) = match kind {
            0 => (la, a),
            1 => (a, ra),
            2 => (a, la),
            _ => (ra, a),
        };
        let ty = self.st.arr(at, s, t);
        self.gen_head(&g, ty, ["lun2", "run2'", "lun2'", "run2''"][kind as usize])
    }

    fn unit2(&mut self, kind: u8, a: TmId) -> R<TmId> {
        let (mt, f, gg) = self.cell_of(a)?;
        let (ins, out) = self.io(mt)?;
        let h = self.h_unit2(ins.len(), kind)?;
        let mut args = ins;
        args.extend([out, f, gg, a]);
        self.coh_at(h, args)
    }

    /// mv2: m : s → t moved along kf : f ≡ f₂, kg : g ≡ g₂ and ks : mv(s; kf,
    /// kg) ≡ s₂, kt : mv(t; kf, kg) ≡ t₂
    pub(crate) fn mv2_ctx(&mut self, g: &mut Gen, n: usize) -> R<Vec<TmId>> {
        self.mv2_ctx_gap(g, n, n)
    }

    /// the same for cells in the gap q of maps with n inputs
    pub(crate) fn mv2_ctx_gap(&mut self, g: &mut Gen, n: usize, q: usize) -> R<Vec<TmId>> {
        let (_, _, mt) = self.gmaps(g, n);
        let f = g.v(self, "f", mt);
        let f2 = g.v(self, "f2", mt);
        let kft = self.st.ty(Ty::Eqv(mt, f, f2));
        let kf = g.v(self, "kf", kft);
        let gg = g.v(self, "g", mt);
        let g2 = g.v(self, "g2", mt);
        let kgt = self.st.ty(Ty::Eqv(mt, gg, g2));
        let kg = g.v(self, "kg", kgt);
        let ct = self.gap_cell(n, q, mt, f, gg);
        let ct2 = self.gap_cell(n, q, mt, f2, g2);
        let s = g.v(self, "s", ct);
        let s2 = g.v(self, "s2", ct2);
        let ms = self.mv(s, kf, kg)?;
        let kst = self.eqv_of(ms, s2)?;
        let ks = g.v(self, "ks", kst);
        let t = g.v(self, "t", ct);
        let t2 = g.v(self, "t2", ct2);
        let mtt = self.mv(t, kf, kg)?;
        let ktt = self.eqv_of(mtt, t2)?;
        let kt = g.v(self, "kt", ktt);
        let mty = self.st.arr(ct, s, t);
        let m = g.v(self, "m", mty);
        Ok(vec![kf, kg, ks, kt, m, s2, t2])
    }

    /// the type of cells a → b in the gap q of maps with n inputs
    pub(crate) fn gap_cell(&mut self, n: usize, q: usize, mt: TyId, a: TmId, b: TmId) -> TyId {
        if n == q { self.st.arr(mt, a, b) } else { self.st.ty(Ty::Gap(q as u32, mt, a, b)) }
    }

    fn h_mv2(&mut self, n: usize, q: usize) -> R<HeadId> {
        let mut g = Gen { vs: vec![] };
        let v = self.mv2_ctx_gap(&mut g, n, q)?;
        let (s2, t2) = (v[5], v[6]);
        let (ct2, _, _) = self.cell_of(s2)?;
        let _ = ct2;
        let ts2 = self.infer(s2)?;
        let ty = self.st.arr(ts2, s2, t2);
        self.gen_head(&g, ty, "mv2")
    }

    /// the arguments of mv2 at (kf, kg, ks, kt, m)
    pub(crate) fn mv2_args(&mut self, kf: TmId, kg: TmId, ks: TmId, kt: TmId, m: TmId) -> R<Vec<TmId>> {
        let (mt, f, f2) = self.eq_ends(kf)?;
        let (_, gg, g2) = self.eq_ends(kg)?;
        let (_, _, s2) = self.eq_ends(ks)?;
        let (_, _, t2) = self.eq_ends(kt)?;
        let (_, s, t) = self.cell_of(m)?;
        let (ins, out) = self.io(mt)?;
        let mut args = ins;
        args.extend([out, f, f2, kf, gg, g2, kg, s, s2, ks, t, t2, kt, m]);
        Ok(args)
    }

    pub(crate) fn mv2_at(&mut self, kf: TmId, kg: TmId, ks: TmId, kt: TmId, m: TmId) -> R<TmId> {
        let args = self.mv2_args(kf, kg, ks, kt, m)?;
        let n = args.len() - 14;
        let tm = self.infer(m)?;
        let q = self.cell_gap(tm)? as usize;
        let h = self.h_mv2(n, q)?;
        self.coh_at(h, args)
    }

    /// Ks : mv(u ; a; κ₀(P)⁻¹, κ₁(Q)⁻¹) ≡ P[i] ; mv(a; κ₁(P)⁻¹, κ₁(Q)⁻¹)
    pub(crate) fn h_ks(&mut self, n: usize) -> R<HeadId> {
        let mut g = Gen { vs: vec![] };
        let (_, _, mt) = self.gmaps(&mut g, n);
        let x0 = g.v(self, "x0", mt);
        let x1 = g.v(self, "x1", mt);
        let pet = self.st.arr(mt, x0, x1);
        let pe = g.v(self, "pe", pet);
        let f0 = g.v(self, "f0", mt);
        let t = self.st.ty(Ty::Eqv(mt, x0, f0));
        let k0p = g.v(self, "k0P", t);
        let f1 = g.v(self, "f1", mt);
        let t = self.st.ty(Ty::Eqv(mt, x1, f1));
        let k1p = g.v(self, "k1P", t);
        let ut = self.st.arr(mt, f0, f1);
        let u = g.v(self, "u", ut);
        let mpe = self.mv(pe, k0p, k1p)?;
        let t = self.eqv_of(mpe, u)?;
        g.v(self, "kiP", t);
        let y1 = g.v(self, "y1", mt);
        let g1 = g.v(self, "g1", mt);
        let t = self.st.ty(Ty::Eqv(mt, y1, g1));
        let k1q = g.v(self, "k1Q", t);
        let at = self.st.arr(mt, f1, g1);
        let a = g.v(self, "a", at);
        let ua = self.vc(u, a)?;
        let e0 = self.esym1(k0p)?;
        let e1q = self.esym1(k1q)?;
        let e1p = self.esym1(k1p)?;
        let l = self.mv(ua, e0, e1q)?;
        let ma = self.mv(a, e1p, e1q)?;
        let r = self.vc(pe, ma)?;
        let ty = self.eqv_of(l, r)?;
        self.gen_head(&g, ty, "Ks")
    }

    /// Kt : mv(b ; v; κ₀(P)⁻¹, κ₁(Q)⁻¹) ≡ mv(b; κ₀(P)⁻¹, κ₀(Q)⁻¹) ; Q[i]
    pub(crate) fn h_kt(&mut self, n: usize) -> R<HeadId> {
        let mut g = Gen { vs: vec![] };
        let (_, _, mt) = self.gmaps(&mut g, n);
        let x0 = g.v(self, "x0", mt);
        let f0 = g.v(self, "f0", mt);
        let t = self.st.ty(Ty::Eqv(mt, x0, f0));
        let k0p = g.v(self, "k0P", t);
        let y0 = g.v(self, "y0", mt);
        let g0 = g.v(self, "g0", mt);
        let t = self.st.ty(Ty::Eqv(mt, y0, g0));
        let k0q = g.v(self, "k0Q", t);
        let bt = self.st.arr(mt, f0, g0);
        let b = g.v(self, "b", bt);
        let y1 = g.v(self, "y1", mt);
        let qet = self.st.arr(mt, y0, y1);
        let qe = g.v(self, "qe", qet);
        let g1 = g.v(self, "g1", mt);
        let t = self.st.ty(Ty::Eqv(mt, y1, g1));
        let k1q = g.v(self, "k1Q", t);
        let vt = self.st.arr(mt, g0, g1);
        let v = g.v(self, "v", vt);
        let mqe = self.mv(qe, k0q, k1q)?;
        let t = self.eqv_of(mqe, v)?;
        g.v(self, "kiQ", t);
        let bv = self.vc(b, v)?;
        let e0p = self.esym1(k0p)?;
        let e1q = self.esym1(k1q)?;
        let e0q = self.esym1(k0q)?;
        let l = self.mv(bv, e0p, e1q)?;
        let mb = self.mv(b, e0p, e0q)?;
        let r = self.vc(mb, qe)?;
        let ty = self.eqv_of(l, r)?;
        self.gen_head(&g, ty, "Kt")
    }

    /// over (W⃗, J ▸ C): objects, J, C and the map type
    pub(crate) fn gmaps_j(&mut self, g: &mut Gen, n: usize) -> (Vec<TmId>, TmId, TmId, TyId, TyId) {
        let ws = self.objs_n(g, n, "W");
        let star = self.st.star;
        let j = g.v(self, "J", star);
        let c = g.v(self, "C", star);
        let mt = self.st.multi(ws.clone(), c);
        let mut wj = ws.clone();
        wj.push(j);
        let mj = self.st.multi(wj, c);
        (ws, j, c, mt, mj)
    }

    pub(crate) fn points(&mut self, g: &mut Gen, j: TmId, nm: &str) -> (TmId, TmId, TmId) {
        let pt = self.st.multi(vec![], j);
        let p0 = g.v(self, &format!("{}0", nm), pt);
        let p1 = g.v(self, &format!("{}1", nm), pt);
        let et = self.st.arr(pt, p0, p1);
        let e = g.v(self, &format!("{}e", nm), et);
        (p0, p1, e)
    }

    /// sqa : x[p₀] ; t[e] → s[e] ; x[p₁], the Gray cell x ⊗ e for x : s → t
    /// in the last gap of (W⃗, J ▸ C)
    fn h_sqa(&mut self, n: usize) -> R<HeadId> {
        let mut g = Gen { vs: vec![] };
        let (ws, j, _, _, mj) = self.gmaps_j(&mut g, n);
        let s = g.v(self, "s", mj);
        let t = g.v(self, "t", mj);
        let xt = self.st.arr(mj, s, t);
        let x = g.v(self, "x", xt);
        let (p0, p1, e) = self.points(&mut g, j, "p");
        let xp0 = self.plug(x, &ws, &[p0])?;
        let te = self.plug(t, &ws, &[e])?;
        let se = self.plug(s, &ws, &[e])?;
        let xp1 = self.plug(x, &ws, &[p1])?;
        let l = self.vc(xp0, te)?;
        let r = self.vc(se, xp1)?;
        let tl = self.infer(l)?;
        let ty = self.st.arr(tl, l, r);
        self.gen_head(&g, ty, "sqa")
    }

    /// sqa at x : s → t in the last gap of (W⃗, J ▸ C) and e : p₀ → p₁ in J
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn sqa_at(&mut self, ws: &[TmId], j: TmId, c: TmId, s: TmId, t: TmId, x: TmId, p0: TmId, p1: TmId, e: TmId) -> R<TmId> {
        let h = self.h_sqa(ws.len())?;
        let mut a = ws.to_vec();
        a.extend([j, c, s, t, x, p0, p1, e]);
        self.coh_at(h, a)
    }

    // over (W⃗, J, K ▸ C) with points of J and of K
    fn gm2(&mut self, g: &mut Gen, n: usize, cells: bool) -> (Vec<TmId>, [TmId; 3], Vec<TmId>) {
        let ws = self.objs_n(g, n, "W");
        let star = self.st.star;
        let j = g.v(self, "J", star);
        let k = g.v(self, "K", star);
        let c = g.v(self, "C", star);
        let (p0, p1, e, q0, q1, e2);
        if cells {
            let a = self.points(g, j, "p");
            let b = self.points(g, k, "q");
            p0 = a.0;
            p1 = a.1;
            e = a.2;
            q0 = b.0;
            q1 = b.1;
            e2 = b.2;
        } else {
            let pt = self.st.multi(vec![], j);
            p0 = g.v(self, "p", pt);
            let qt = self.st.multi(vec![], k);
            q0 = g.v(self, "q", qt);
            p1 = p0;
            e = p0;
            q1 = q0;
            e2 = q0;
        }
        let mut wjk = ws.clone();
        wjk.extend([j, k]);
        let mty = self.st.multi(wjk, c);
        let m = g.v(self, "M", mty);
        (ws, [j, k, c], vec![p0, p1, e, q0, q1, e2, m])
    }

    /// M[x, y] read with K first: (M[–, y])[x]
    fn ma(&mut self, ws: &[TmId], j: TmId, m: TmId, x: TmId, y: TmId) -> R<TmId> {
        let idj = self.slot(j)?;
        let my = self.plug(m, ws, &[idj, y])?;
        self.plug(my, ws, &[x])
    }

    /// M[x, y] read with J first: (M[x, –])[y]
    fn mb(&mut self, ws: &[TmId], k: TmId, m: TmId, x: TmId, y: TmId) -> R<TmId> {
        let idk = self.slot(k)?;
        let mx = self.plug(m, ws, &[x, idk])?;
        self.plug(mx, ws, &[y])
    }

    /// reo : M[p, q] read K first ≡ read J first
    fn h_reo(&mut self, n: usize) -> R<HeadId> {
        let mut g = Gen { vs: vec![] };
        let (ws, [j, k, _], v) = self.gm2(&mut g, n, false);
        let (p, q, m) = (v[0], v[3], v[6]);
        let l = self.ma(&ws, j, m, p, q)?;
        let r = self.mb(&ws, k, m, p, q)?;
        let ty = self.eqv_of(l, r)?;
        self.gen_head(&g, ty, "reo")
    }

    fn reo(&mut self, ws: &[TmId], jkc: [TmId; 3], p: TmId, q: TmId, m: TmId) -> R<TmId> {
        let h = self.h_reo(ws.len())?;
        let mut a = ws.to_vec();
        a.extend(jkc);
        a.extend([p, q, m]);
        self.coh_at(h, a)
    }

    /// rvs (which = 0) and rvt (1): the ends of N ⊗ e₂, moved, read J first
    fn rv_sides(&mut self, ws: &[TmId], jkc: [TmId; 3], v: &[TmId], which: u8) -> R<(TmId, TmId)> {
        let [j, k, _] = jkc;
        let (p0, p1, e, q0, q1, e2, m) = (v[0], v[1], v[2], v[3], v[4], v[5], v[6]);
        let (a1, a2, b1, b2) = if which == 0 {
            (self.ma(ws, j, m, p0, e2)?, self.ma(ws, j, m, e, q1)?, self.mb(ws, k, m, p0, e2)?, self.mb(ws, k, m, e, q1)?)
        } else {
            (self.ma(ws, j, m, e, q0)?, self.ma(ws, j, m, p1, e2)?, self.mb(ws, k, m, e, q0)?, self.mb(ws, k, m, p1, e2)?)
        };
        let l0 = self.vc(a1, a2)?;
        let r0 = self.reo(ws, jkc, p0, q0, m)?;
        let r1 = self.reo(ws, jkc, p1, q1, m)?;
        let l = self.mv(l0, r0, r1)?;
        let r = self.vc(b1, b2)?;
        Ok((l, r))
    }

    fn h_rv(&mut self, n: usize, which: u8) -> R<HeadId> {
        let mut g = Gen { vs: vec![] };
        let (ws, jkc, v) = self.gm2(&mut g, n, true);
        let (l, r) = self.rv_sides(&ws, jkc, &v, which)?;
        let ty = self.eqv_of(l, r)?;
        self.gen_head(&g, ty, if which == 0 { "rvs" } else { "rvt" })
    }

    pub(crate) fn gm2_args(ws: &[TmId], jkc: [TmId; 3], v: &[TmId]) -> Vec<TmId> {
        let mut a = ws.to_vec();
        a.extend(jkc);
        a.extend_from_slice(v);
        a
    }

    /// N ⊗ e moved to M's other reading: mv2(reo, reo, rvs, rvt; sqa(N, e))
    pub(crate) fn sq2m(&mut self, ws: &[TmId], jkc: [TmId; 3], v: &[TmId]) -> R<TmId> {
        let [j, _, c] = jkc;
        let n = ws.len();
        let (p0, p1, e, q0, q1, e2, m) = (v[0], v[1], v[2], v[3], v[4], v[5], v[6]);
        let idj = self.slot(j)?;
        let s = self.plug(m, ws, &[idj, q0])?;
        let t = self.plug(m, ws, &[idj, q1])?;
        let x = self.plug(m, ws, &[idj, e2])?;
        let hs = self.h_sqa(n)?;
        let mut sa = ws.to_vec();
        sa.extend([j, c, s, t, x, p0, p1, e]);
        let sq = self.coh_at(hs, sa)?;
        let r0 = self.reo(ws, jkc, p0, q0, m)?;
        let r1 = self.reo(ws, jkc, p1, q1, m)?;
        let all = Self::gm2_args(ws, jkc, v);
        let hrs = self.h_rv(n, 0)?;
        let rs = self.coh_at(hrs, all.clone())?;
        let hrt = self.h_rv(n, 1)?;
        let rt = self.coh_at(hrt, all)?;
        self.mv2_at(r0, r1, rs, rt, sq)
    }

    /// S12 : mv2(…; N ⊗ e) ≡ M[e, –][e₂]
    pub(crate) fn h_s12(&mut self, n: usize) -> R<HeadId> {
        let mut g = Gen { vs: vec![] };
        let (ws, jkc, v) = self.gm2(&mut g, n, true);
        let l = self.sq2m(&ws, jkc, &v)?;
        let idk = self.slot(jkc[1])?;
        let me = self.plug(v[6], &ws, &[v[2], idk])?;
        let r = self.gcyl(me, v[5])?;
        let ty = self.eqv_of(l, r)?;
        self.gen_head(&g, ty, "S12")
    }

    pub(crate) fn ept_at(&mut self, r: TmId, p: TmId) -> R<TmId> {
        let (mj, a, b) = self.eq_ends(r)?;
        let (ins, c) = self.io(mj)?;
        let n = ins.len() - 1;
        let h = self.h_ept(n)?;
        let mut args = ins[..n].to_vec();
        args.extend([ins[n], c, a, b, r, p]);
        self.coh_at(h, args)
    }

    /// the context of Kc1, Kc2, CYLMV: x : s →[n] t moved along ks, kt to
    /// y : s₂ →[n] t₂ (ky), and e : p₀ → p₁ at J
    fn kc_ctx(&mut self, g: &mut Gen, n: usize) -> R<(Vec<TmId>, Vec<TmId>)> {
        let (ws, j, _, _, mj) = self.gmaps_j(g, n);
        let s = g.v(self, "s", mj);
        let t = g.v(self, "t", mj);
        let xt = self.st.ty(Ty::Gap(n as u32, mj, s, t));
        let x = g.v(self, "x", xt);
        let s2 = g.v(self, "s2", mj);
        let kst = self.st.ty(Ty::Eqv(mj, s, s2));
        let ks = g.v(self, "ks", kst);
        let t2 = g.v(self, "t2", mj);
        let ktt = self.st.ty(Ty::Eqv(mj, t, t2));
        let kt = g.v(self, "kt", ktt);
        let yt = self.st.ty(Ty::Gap(n as u32, mj, s2, t2));
        let y = g.v(self, "y", yt);
        let mx = self.mv(x, ks, kt)?;
        let kyt = self.eqv_of(mx, y)?;
        g.v(self, "ky", kyt);
        let (p0, p1, e) = self.points(g, j, "p");
        Ok((ws, vec![s, t, x, s2, ks, t2, kt, y, p0, p1, e]))
    }

    fn kc_sides(&mut self, ws: &[TmId], v: &[TmId], which: u8) -> R<(TmId, TmId)> {
        let (s, t, x, s2, ks, t2, kt, y, p0, p1, e) = (v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9], v[10]);
        let e0 = self.ept_at(ks, p0)?;
        let e1 = self.ept_at(kt, p1)?;
        let (l0, r) = if which == 0 {
            let se = self.plug(s, ws, &[e])?;
            let xp = self.plug(x, ws, &[p1])?;
            let s2e = self.plug(s2, ws, &[e])?;
            let yp = self.plug(y, ws, &[p1])?;
            (self.vc(se, xp)?, self.vc(s2e, yp)?)
        } else {
            let xp = self.plug(x, ws, &[p0])?;
            let te = self.plug(t, ws, &[e])?;
            let yp = self.plug(y, ws, &[p0])?;
            let t2e = self.plug(t2, ws, &[e])?;
            (self.vc(xp, te)?, self.vc(yp, t2e)?)
        };
        let l = self.mv(l0, e0, e1)?;
        Ok((l, r))
    }

    fn h_kc(&mut self, n: usize, which: u8) -> R<HeadId> {
        let mut g = Gen { vs: vec![] };
        let (ws, v) = self.kc_ctx(&mut g, n)?;
        let (l, r) = self.kc_sides(&ws, &v, which)?;
        let ty = self.eqv_of(l, r)?;
        self.gen_head(&g, ty, if which == 0 { "Kc1" } else { "Kc2" })
    }

    /// the left side of CYLMV: x[e] moved to y's ends
    fn cylmv_l(&mut self, ws: &[TmId], all: &[TmId], v: &[TmId]) -> R<TmId> {
        let n = ws.len();
        let (x, ks, kt, p0, p1, e) = (v[2], v[4], v[6], v[8], v[9], v[10]);
        let e0 = self.ept_at(ks, p0)?;
        let e1 = self.ept_at(kt, p1)?;
        let h1 = self.h_kc(n, 0)?;
        let k1 = self.coh_at(h1, all.to_vec())?;
        let h2 = self.h_kc(n, 1)?;
        let k2 = self.coh_at(h2, all.to_vec())?;
        let xe = self.gcyl(x, e)?;
        self.mv2_at(e0, e1, k1, k2, xe)
    }

    /// CYLMV : mv2(ept, ept, Kc1, Kc2; x[e]) ≡ y[e]
    fn h_cylmv(&mut self, n: usize) -> R<HeadId> {
        let mut g = Gen { vs: vec![] };
        let (ws, v) = self.kc_ctx(&mut g, n)?;
        let all = Self::args_of(&g, self);
        let l = self.cylmv_l(&ws, &all, &v)?;
        let r = self.gcyl(v[7], v[10])?;
        let ty = self.eqv_of(l, r)?;
        self.gen_head(&g, ty, "CYLMV")
    }

    /// evcr (right): a ; b ≡ a ; b₂ from k : b ≡ b₂; evcl (left): a ; b ≡
    /// a₂ ; b from k : a ≡ a₂. Cells in the last gap of (W⃗ ▸ C).
    fn h_evc(&mut self, n: usize, right: bool) -> R<HeadId> {
        let mut g = Gen { vs: vec![] };
        let (_, _, mt) = self.gmaps(&mut g, n);
        let f = g.v(self, "f", mt);
        let gg = g.v(self, "g", mt);
        let fg = self.st.arr(mt, f, gg);
        let (l, r);
        if right {
            let a = g.v(self, "a", fg);
            let h = g.v(self, "h", mt);
            let gh = self.st.arr(mt, gg, h);
            let b = g.v(self, "b", gh);
            let b2 = g.v(self, "b2", gh);
            let kt = self.st.ty(Ty::Eqv(gh, b, b2));
            g.v(self, "k", kt);
            l = self.vc(a, b)?;
            r = self.vc(a, b2)?;
        } else {
            let a = g.v(self, "a", fg);
            let a2 = g.v(self, "a2", fg);
            let kt = self.st.ty(Ty::Eqv(fg, a, a2));
            g.v(self, "k", kt);
            let h = g.v(self, "h", mt);
            let gh = self.st.arr(mt, gg, h);
            let b = g.v(self, "b", gh);
            l = self.vc(a, b)?;
            r = self.vc(a2, b)?;
        }
        let ty = self.eqv_of(l, r)?;
        self.gen_head(&g, ty, if right { "evcr" } else { "evcl" })
    }

    pub(crate) fn evcr_at(&mut self, a: TmId, k: TmId) -> R<TmId> {
        let (mt, f, gg) = self.cell_of(a)?;
        let (_, b, b2) = self.eq_ends(k)?;
        let (_, _, h) = self.cell_of(b)?;
        let (ins, out) = self.io(mt)?;
        let hh = self.h_evc(ins.len(), true)?;
        let mut args = ins;
        args.extend([out, f, gg, a, h, b, b2, k]);
        self.coh_at(hh, args)
    }

    pub(crate) fn evcl_at(&mut self, k: TmId, b: TmId) -> R<TmId> {
        let (_, a, a2) = self.eq_ends(k)?;
        let (mt, f, gg) = self.cell_of(a)?;
        let (_, _, h) = self.cell_of(b)?;
        let (ins, out) = self.io(mt)?;
        let hh = self.h_evc(ins.len(), false)?;
        let mut args = ins;
        args.extend([out, f, gg, a, a2, k, h, b]);
        self.coh_at(hh, args)
    }

    /// mvh: m : s → t moved along ks : s ≡ s₂ and kt : t ≡ t₂ (same ends below)
    fn h_mvh(&mut self, n: usize) -> R<HeadId> {
        let mut g = Gen { vs: vec![] };
        let (_, _, mt) = self.gmaps(&mut g, n);
        let f = g.v(self, "f", mt);
        let gg = g.v(self, "g", mt);
        let ct = self.st.arr(mt, f, gg);
        let s = g.v(self, "s", ct);
        let s2 = g.v(self, "s2", ct);
        let t = self.st.ty(Ty::Eqv(ct, s, s2));
        g.v(self, "ks", t);
        let tt = g.v(self, "t", ct);
        let t2 = g.v(self, "t2", ct);
        let t = self.st.ty(Ty::Eqv(ct, tt, t2));
        g.v(self, "kt", t);
        let mty = self.st.arr(ct, s, tt);
        g.v(self, "m", mty);
        let ty = self.st.arr(ct, s2, t2);
        self.gen_head(&g, ty, "mvh")
    }

    fn mvh_at(&mut self, ks: TmId, kt: TmId, m: TmId) -> R<TmId> {
        let (ct, s, s2) = self.eq_ends(ks)?;
        let (_, t, t2) = self.eq_ends(kt)?;
        let (mt, f, gg) = self.cell_parts(ct, "mvh")?;
        let (ins, out) = self.io(mt)?;
        let h = self.h_mvh(ins.len())?;
        let mut args = ins;
        args.extend([out, f, gg, s, s2, ks, t, t2, kt, m]);
        self.coh_at(h, args)
    }

    /// MVI : mvh(evcr(P[e], κ₁), evcl(κ₀, Q[e]); R[e]) ≡ R[e] moved along κ₀, κ₁
    fn mvi_ctx(&mut self, g: &mut Gen, n: usize) -> R<(Vec<TmId>, Vec<TmId>)> {
        let (ws, j, _, mt, mj) = self.gmaps_j(g, n);
        let p = g.v(self, "P", mj);
        let q = g.v(self, "Q", mj);
        let rt = self.st.ty(Ty::Gap(n as u32, mj, p, q));
        let r = g.v(self, "R", rt);
        let (p0, p1, e) = self.points(g, j, "p");
        let pp0 = self.plug(p, &ws, &[p0])?;
        let qp0 = self.plug(q, &ws, &[p0])?;
        let pp1 = self.plug(p, &ws, &[p1])?;
        let qp1 = self.plug(q, &ws, &[p1])?;
        let ppt = self.st.arr(mt, pp0, qp0);
        let pc = g.v(self, "p", ppt);
        let rp0 = self.plug(r, &ws, &[p0])?;
        let t = self.eqv_of(rp0, pc)?;
        let k0 = g.v(self, "k0", t);
        let qqt = self.st.arr(mt, pp1, qp1);
        let qc = g.v(self, "q", qqt);
        let rp1 = self.plug(r, &ws, &[p1])?;
        let t = self.eqv_of(rp1, qc)?;
        let k1 = g.v(self, "k1", t);
        Ok((ws, vec![p, q, r, p0, p1, e, pc, k0, qc, k1]))
    }

    fn mvi_l(&mut self, ws: &[TmId], v: &[TmId]) -> R<TmId> {
        let (p, q, r, e, k0, k1) = (v[0], v[1], v[2], v[5], v[7], v[9]);
        let pe = self.plug(p, ws, &[e])?;
        let qe = self.plug(q, ws, &[e])?;
        let a = self.evcr_at(pe, k1)?;
        let b = self.evcl_at(k0, qe)?;
        let re = self.gcyl(r, e)?;
        self.mvh_at(a, b, re)
    }

    fn h_mvi(&mut self, n: usize) -> R<HeadId> {
        let mut g = Gen { vs: vec![] };
        let (ws, v) = self.mvi_ctx(&mut g, n)?;
        let l = self.mvi_l(&ws, &v)?;
        let r = self.gen_move_c(v[2], v[5], v[7], v[9])?;
        let ty = self.eqv_of(l, r)?;
        self.gen_head(&g, ty, "MVI")
    }

    /// KSB : mv(s₂; kf⁻¹, kg⁻¹) ≡ s, from ks : mv(s; kf, kg) ≡ s₂
    fn h_ksb(&mut self, n: usize) -> R<HeadId> {
        let mut g = Gen { vs: vec![] };
        let (_, _, mt) = self.gmaps(&mut g, n);
        let f = g.v(self, "f", mt);
        let f2 = g.v(self, "f2", mt);
        let t = self.st.ty(Ty::Eqv(mt, f, f2));
        let kf = g.v(self, "kf", t);
        let gg = g.v(self, "g", mt);
        let g2 = g.v(self, "g2", mt);
        let t = self.st.ty(Ty::Eqv(mt, gg, g2));
        let kg = g.v(self, "kg", t);
        let ct = self.st.arr(mt, f, gg);
        let ct2 = self.st.arr(mt, f2, g2);
        let s = g.v(self, "s", ct);
        let s2 = g.v(self, "s2", ct2);
        let ms = self.mv(s, kf, kg)?;
        let t = self.eqv_of(ms, s2)?;
        g.v(self, "ks", t);
        let ef = self.esym1(kf)?;
        let eg = self.esym1(kg)?;
        let l = self.mv(s2, ef, eg)?;
        let ty = self.eqv_of(l, s)?;
        self.gen_head(&g, ty, "KSB")
    }

    fn ksb_at(&mut self, kf: TmId, kg: TmId, ks: TmId) -> R<TmId> {
        let (mt, f, f2) = self.eq_ends(kf)?;
        let (_, gg, g2) = self.eq_ends(kg)?;
        let (_, ms, s2) = self.eq_ends(ks)?;
        let _ = ms;
        let s = match self.st.tmd(ms).clone() {
            Tm::Coh(_, a) => *a.last().ok_or("internal: KSB")?,
            _ => return Err("internal: KSB: ks is not mv(s; …) ≡ s₂".into()),
        };
        let (ins, out) = self.io(mt)?;
        let h = self.h_ksb(ins.len())?;
        let mut args = ins;
        args.extend([out, f, f2, kf, gg, g2, kg, s, s2, ks]);
        self.coh_at(h, args)
    }

    /// MVB : mv2(kf⁻¹, kg⁻¹, KSB, KSB; mv2(kf, kg, ks, kt; m)) ≡ m
    fn mvb_l(&mut self, v: &[TmId]) -> R<TmId> {
        let (kf, kg, ks, kt, m) = (v[0], v[1], v[2], v[3], v[4]);
        let inner = self.mv2_at(kf, kg, ks, kt, m)?;
        let ef = self.esym1(kf)?;
        let eg = self.esym1(kg)?;
        let bs = self.ksb_at(kf, kg, ks)?;
        let bt = self.ksb_at(kf, kg, kt)?;
        self.mv2_at(ef, eg, bs, bt, inner)
    }

    fn h_mvb(&mut self, n: usize) -> R<HeadId> {
        let mut g = Gen { vs: vec![] };
        let v = self.mv2_ctx(&mut g, n)?;
        let l = self.mvb_l(&v)?;
        let ty = self.eqv_of(l, v[4])?;
        self.gen_head(&g, ty, "MVB")
    }

    /// θ with the units added and cancelled: λ′ ; (λ ; θ ; ρ′) ; ρ
    fn unit_y(&mut self, a: TmId, b: TmId, x: TmId) -> R<TmId> {
        let la = self.unit2(2, a)?;
        let rb = self.unit2(3, b)?;
        let y = self.vc(la, x)?;
        self.vc(y, rb)
    }

    pub(crate) fn unit_x(&mut self, a: TmId, b: TmId, t: TmId) -> R<TmId> {
        let la = self.unit2(0, a)?;
        let rb = self.unit2(1, b)?;
        let x = self.vc(la, t)?;
        self.vc(x, rb)
    }

    /// UNIT : λ′ ; (λ ; θ ; ρ′) ; ρ ≡ θ
    fn h_unit(&mut self, n: usize) -> R<HeadId> {
        let mut g = Gen { vs: vec![] };
        let (_, _, mt) = self.gmaps(&mut g, n);
        let f = g.v(self, "f", mt);
        let gg = g.v(self, "g", mt);
        let fg = self.st.arr(mt, f, gg);
        let a = g.v(self, "a", fg);
        let b = g.v(self, "b", fg);
        let abt = self.st.arr(fg, a, b);
        let t = g.v(self, "t", abt);
        let x = self.unit_x(a, b, t)?;
        let y = self.unit_y(a, b, x)?;
        let ty = self.eqv_of(y, t)?;
        self.gen_head(&g, ty, "UNIT")
    }

    /// etr for ≡ between cells over maps, of any depth: k : x ≡ y, l : y ≡ z
    fn h_etr_any(&mut self, n: usize, depth: usize) -> R<HeadId> {
        let mut g = Gen { vs: vec![] };
        let (_, _, mt) = self.gmaps(&mut g, n);
        let mut ty = mt;
        for d in 0..depth {
            let a = g.v(self, &format!("a{}", d), ty);
            let b = g.v(self, &format!("b{}", d), ty);
            ty = self.st.arr(ty, a, b);
        }
        let x = g.v(self, "x", ty);
        let y = g.v(self, "y", ty);
        let t = self.st.ty(Ty::Eqv(ty, x, y));
        g.v(self, "k", t);
        let z = g.v(self, "z", ty);
        let t = self.st.ty(Ty::Eqv(ty, y, z));
        g.v(self, "l", t);
        let r = self.st.ty(Ty::Eqv(ty, x, z));
        self.gen_head(&g, r, "etr")
    }

    /// refl(x) : x ≡ x at a map or cell of any arity (the inputs of a
    /// multimap are entries, as for etr_any)
    pub(crate) fn refl_any(&mut self, x: TmId) -> R<TmId> {
        let ty = self.infer(x)?;
        let Some((base, pairs)) = self.hsphere(ty) else { return self.refl(x) };
        let Ok((ins, out)) = self.io_eq(base) else { return self.refl(x) };
        let (n, depth) = (ins.len(), pairs.len());
        let key = format!("refl_any_{}_{}", n, depth);
        let h = match self.cone_heads.get(&key) {
            Some(&h) => h,
            None => {
                let mut g = Gen { vs: vec![] };
                let (_, _, mt) = self.gmaps(&mut g, n);
                let mut t = mt;
                for d in 0..depth {
                    let a = g.v(self, &format!("a{}", d), t);
                    let b = g.v(self, &format!("b{}", d), t);
                    t = self.st.arr(t, a, b);
                }
                let xv = g.v(self, "x", t);
                let r = self.st.ty(Ty::Eqv(t, xv, xv));
                let h = self.gen_head(&g, r, "refl")?;
                self.cone_heads.insert(key, h);
                h
            }
        };
        let mut args = ins;
        args.push(out);
        for (a, b) in pairs {
            args.extend([a, b]);
        }
        args.push(x);
        self.coh_at(h, args)
    }

    pub(crate) fn etr_any(&mut self, k: TmId, l: TmId) -> R<TmId> {
        let (ty, x, y) = self.eq_ends(k)?;
        let (_, _, z) = self.eq_ends(l)?;
        let (base, pairs) = self.hsphere(ty).ok_or("internal: etr over a cell type")?;
        let (ins, out) = self.io_eq(base)?;
        let h = self.h_etr_any(ins.len(), pairs.len())?;
        let mut args = ins;
        args.push(out);
        for (a, b) in pairs {
            args.extend([a, b]);
        }
        args.extend([x, y, k, z, l]);
        self.coh_at(h, args)
    }

    /// (S-conj): Inv(x) and k : x ≡ y give Inv(y)
    pub(crate) fn sconj(&mut self, inv: (TmId, TmId), k: TmId) -> R<(TmId, TmId)> {
        let d = self.etr_any(inv.1, k)?;
        Ok((inv.0, d))
    }

    /// Inv of an operation whose top cell y has the Inv just derived: y's
    /// entry is put in the memo only for this call, so that Inv of y
    /// elsewhere does not depend on the order in which cells were met
    pub(crate) fn inv_with(&mut self, x: TmId, y: TmId, iy: (TmId, TmId)) -> R<(TmId, TmId)> {
        // every entry made while y's entry is in place may depend on it,
        // so the memo is put back as it was
        let saved = self.invcoh_memo.clone();
        self.invcoh_memo.insert(y, iy);
        let r = self.inv_coh(x);
        self.invcoh_memo = saved;
        r
    }

    /// the names R and M of a 3-cell θ (the head of this file), and r′; no
    /// datum is used
    pub(crate) fn sphere_name(&mut self, theta: TmId) -> R<SphereName> {
        let (fg, a, b) = self.cell_of(theta)?;
        let (mt, f, gg) = self.cell_parts(fg, "use₁ at level 2")?;
        let (ws, c) = self.io(mt)?;
        let n = ws.len();
        let bi = self.interval()?;
        let iu = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        let ups: Vec<TmId> = (1..=3).map(|x| self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]))).collect();
        let (x0, x1, i) = (ups[0], ups[1], ups[2]);
        let sg = |ck: &mut Checker, k: SgK, a: Vec<TmId>| -> R<TmId> {
            let t = ck.st.tm(Tm::Sg(k, bi, a));
            ck.infer(t)?;
            Ok(t)
        };
        // P := [f, f, 1_f], Q := [g, g, 1_g]
        let idf = self.id(f)?;
        let idg = self.id(gg)?;
        let fp = vec![f, f, idf];
        let fq = vec![gg, gg, idg];
        let pf = sg(self, SgK::ArrL, fp.clone())?;
        let k0p = sg(self, SgK::ArrK0, fp.clone())?;
        let k1p = sg(self, SgK::ArrK1, fp.clone())?;
        let kip = sg(self, SgK::ArrKi, fp)?;
        let pg = sg(self, SgK::ArrL, fq.clone())?;
        let k0q = sg(self, SgK::ArrK0, fq.clone())?;
        let k1q = sg(self, SgK::ArrK1, fq.clone())?;
        let kiq = sg(self, SgK::ArrKi, fq)?;
        let e0p = self.esym1(k0p)?;
        let e0q = self.esym1(k0q)?;
        let e1p = self.esym1(k1p)?;
        let e1q = self.esym1(k1q)?;
        let pp = self.mv(b, e0p, e0q)?;
        let qq = self.mv(a, e1p, e1q)?;
        let px0 = self.plug(pf, &ws, &[x0])?;
        let px1 = self.plug(pf, &ws, &[x1])?;
        let pxi = self.plug(pf, &ws, &[i])?;
        let qx0 = self.plug(pg, &ws, &[x0])?;
        let qx1 = self.plug(pg, &ws, &[x1])?;
        let qxi = self.plug(pg, &ws, &[i])?;
        // r′ := θ with its units, moved along Ks, Kt
        let hks = self.h_ks(n)?;
        let mut ka = ws.clone();
        ka.extend([c, px0, px1, pxi, f, k0p, f, k1p, idf, kip, qx1, gg, k1q, a]);
        let ks = self.coh_at(hks, ka)?;
        let hkt = self.h_kt(n)?;
        let mut kb = ws.clone();
        kb.extend([c, px0, f, k0p, qx0, gg, k0q, b, qx1, qxi, gg, k1q, idg, kiq]);
        let kt = self.coh_at(hkt, kb)?;
        let x = self.unit_x(a, b, theta)?;
        let rr = self.mv2_at(e0p, e1q, ks, kt, x)?;
        // R := [P, Q; p′, q′, r′], M := [P, Q, R]
        let fr = vec![pf, pg, pp, qq, rr];
        let r = sg(self, SgK::ArrL, fr.clone())?;
        let k0r = sg(self, SgK::ArrK0, fr.clone())?;
        let k1r = sg(self, SgK::ArrK1, fr.clone())?;
        let kir = sg(self, SgK::ArrKi, fr)?;
        let fm = vec![pf, pg, r];
        let m = sg(self, SgK::ArrL, fm.clone())?;
        let k0m = sg(self, SgK::ArrK0, fm.clone())?;
        let k1m = sg(self, SgK::ArrK1, fm.clone())?;
        let kim = sg(self, SgK::ArrKi, fm)?;
        Ok(SphereName {
            ws, b: c, m, rr, i: [iu, x0, x1, i], moved: [e0p, e1q, ks, kt, x],
            data: vec![pf, k0m, pg, k1m, r, kim, pp, k0r, qq, k1r, rr, kir],
        })
    }

    /// Inv(θ) for θ : a → b, a, b : f → g in the last gap of (W⃗ ▸ C), C a
    /// variable with the grpd₁ datum: use₁ at level 2, derived
    pub(crate) fn grpd2_inv(&mut self, theta: TmId) -> R<(TmId, TmId)> {
        let SphereName { ws, b: c, m, rr, i: [iu, x0, x1, i], moved: [e0p, e1q, ks, kt, x], data } = self.sphere_name(theta)?;
        let [pf, k0m, pg, k1m, r, kim, pp, k0r, qq, k1r, _, kir] = data[..] else { return Err("internal: use₁ at level 2".into()) };
        let (fg, a, b) = self.cell_of(theta)?;
        let (_, f, gg) = self.cell_parts(fg, "use₁ at level 2")?;
        let n = ws.len();
        // N ⊗ i, moved: Inv by the rule from Inv(N), which is use₁ at level 1
        let jkc = [iu, iu, c];
        let v = vec![x0, x1, i, x0, x1, i, m];
        let sq2m = self.sq2m(&ws, jkc, &v)?;
        let inv = self.inv_coh(sq2m)?;
        // S12: to M[i, –][i]
        let hs12 = self.h_s12(n)?;
        let s12 = self.coh_at(hs12, Self::gm2_args(&ws, jkc, &v))?;
        let inv_sq1 = self.sconj(inv, s12)?;
        // CYLMV: to R[i]
        let idi = self.slot(iu)?;
        let ms = self.plug(m, &ws, &[x0, idi])?;
        let mt_ = self.plug(m, &ws, &[x1, idi])?;
        let mx = self.plug(m, &ws, &[i, idi])?;
        let mut call = ws.clone();
        call.extend([iu, c]);
        let cv = vec![ms, mt_, mx, pf, k0m, pg, k1m, r, kim, x0, x1, i];
        call.extend(cv.iter().copied());
        let _ = inv;
        // the named entries, without κᵢ(M) (kc_ctx's order)
        let cvv = vec![ms, mt_, mx, pf, k0m, pg, k1m, r, x0, x1, i];
        let lhs = self.cylmv_l(&ws, &call, &cvv)?;
        let sq1 = self.gcyl(mx, i)?;
        let inv = self.inv_with(lhs, sq1, inv_sq1)?;
        let hcy = self.h_cylmv(n)?;
        let cy = self.coh_at(hcy, call)?;
        let inv_ri = self.sconj(inv, cy)?;
        // MVI: to R[i] moved along κ₀(R), κ₁(R)
        let mv = vec![pf, pg, r, x0, x1, i, pp, k0r, qq, k1r];
        let lhs = self.mvi_l(&ws, &mv)?;
        let ri = self.gcyl(r, i)?;
        let inv = self.inv_with(lhs, ri, inv_ri)?;
        let hmi = self.h_mvi(n)?;
        let mut ma = ws.clone();
        ma.extend([iu, c]);
        ma.extend(mv.iter().copied());
        let mi = self.coh_at(hmi, ma)?;
        let inv = self.sconj(inv, mi)?;
        // κᵢ(R): to r′
        let (_, kl, _) = self.eq_ends(kir)?;
        let (_, _, mvr) = self.eq_ends(mi)?;
        if kl != mvr {
            return Err("internal: use₁ at level 2: κᵢ(R) is not about R[i] moved".into());
        }
        let inv_rr = self.sconj(inv, kir)?;
        // MVB: back to λ ; θ ; ρ′
        let lhs = self.mvb_l(&[e0p, e1q, ks, kt, x])?;
        let inv0 = self.inv_with(lhs, rr, inv_rr)?;
        let hmb = self.h_mvb(n)?;
        let mb = self.mv2_args(e0p, e1q, ks, kt, x)?;
        let mbt = self.coh_at(hmb, mb)?;
        let inv_x = self.sconj(inv0, mbt)?;
        // UNIT: to θ
        let y = self.unit_y(a, b, x)?;
        let inv = self.inv_with(y, x, inv_x)?;
        let hu = self.h_unit(n)?;
        let mut ua = ws.clone();
        ua.extend([c, f, gg, a, b, theta]);
        let un = self.coh_at(hu, ua)?;
        self.sconj(inv, un)
    }

    /// CYLMV and MVI at (W⃗, I ▸ C) for M := [P, Q, R]: (cy, mi) with
    /// cy : mv2(…; M[i, –][i]) ≡ R[i] and mi : mvh(…; R[i]) ≡ dmv(R; κ₀(R), κ₁(R))
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn g2_cyl_mvi(&mut self, ws: &[TmId], iu: TmId, c: TmId, x0: TmId, x1: TmId, i: TmId, m: TmId, pf: TmId, k0m: TmId, pg: TmId, k1m: TmId, r: TmId, kim: TmId, pp: TmId, k0r: TmId, qq: TmId, k1r: TmId) -> R<(TmId, TmId)> {
        let n = ws.len();
        let idi = self.slot(iu)?;
        let ms = self.plug(m, ws, &[x0, idi])?;
        let mt_ = self.plug(m, ws, &[x1, idi])?;
        let mx = self.plug(m, ws, &[i, idi])?;
        let mut call = ws.to_vec();
        call.extend([iu, c]);
        call.extend([ms, mt_, mx, pf, k0m, pg, k1m, r, kim, x0, x1, i]);
        let hcy = self.h_cylmv(n)?;
        let cy = self.coh_at(hcy, call)?;
        let mut ma = ws.to_vec();
        ma.extend([iu, c]);
        ma.extend([pf, pg, r, x0, x1, i, pp, k0r, qq, k1r]);
        let hmi = self.h_mvi(n)?;
        let mi = self.coh_at(hmi, ma)?;
        Ok((cy, mi))
    }

    pub(crate) fn mvh_pub(&mut self, ks: TmId, kt: TmId, m: TmId) -> R<TmId> {
        self.mvh_at(ks, kt, m)
    }

    pub(crate) fn reo_pub(&mut self, ws: &[TmId], jkc: [TmId; 3], p: TmId, q: TmId, m: TmId) -> R<TmId> {
        self.reo(ws, jkc, p, q, m)
    }
}
