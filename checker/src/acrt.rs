//! RT: βB at the morphism uniq builds from B_f, against B_f. A chain of small
//! heads, each local (its ≡ hypotheses contract free variable ends), and
//! each undoing one step of acu_cell (notes/checker-lim-mu-retirement.md,
//! "RT, the shape it has to take").

use crate::check::{Checker, R};
use crate::syntax::*;
use std::collections::HashMap;

impl Checker {
    /// mf_head, keeping the generic context's names (for rt_inst)
    fn rt_head(&mut self, key: &str, build: &mut dyn FnMut(&mut Checker, &mut crate::grpd::Gen) -> R<TyId>) -> R<HeadId> {
        if let Some(&h) = self.cone_heads.get(key) {
            return Ok(h);
        }
        let mut g = crate::grpd::Gen { vs: vec![] };
        let ty = build(self, &mut g)?;
        let map: HashMap<VarId, TmId> = g.vs.iter().enumerate().map(|(i, &v)| (v, self.st.lvl(i as u32))).collect();
        let mut memo = HashMap::new();
        let mut es = vec![];
        for &v in &g.vs {
            let vt = self.st.vars[v as usize].ty;
            let lt = self.st.subst_ty(vt, &map, &mut memo);
            es.push(Entry { ty: lt, marks: Marks::default() });
        }
        let lty = self.st.subst_ty(ty, &map, &mut memo);
        let names: Vec<String> = g.vs.iter().map(|&v| self.st.vars[v as usize].name.clone()).collect();
        let c = self.st.ctxs.intern(es.clone());
        self.st.ctx_names.entry(c).or_insert(names);
        let h = self.mk_head(es, lty, key);
        self.check_head(h).map_err(|e| format!("head {}: {}", key, e))?;
        self.cone_heads.insert(key.to_string(), h);
        Ok(h)
    }

    /// first-order match of a head entry's type against a type
    fn rt_mty(&mut self, p: TyId, a: TyId, metas: &[VarId], sol: &mut HashMap<VarId, TmId>) -> bool {
        match (self.st.tyd(p).clone(), self.st.tyd(a).clone()) {
            (Ty::Star, Ty::Star) => true,
            (Ty::Arr(pb, ps, pt), Ty::Arr(ab, as_, at)) | (Ty::Eqv(pb, ps, pt), Ty::Eqv(ab, as_, at)) => {
                self.pmatch(ps, as_, metas, sol) && self.pmatch(pt, at, metas, sol) && self.rt_mty(pb, ab, metas, sol)
            }
            _ => false,
        }
    }

    /// the instance of head h whose entries named in `known` are those
    /// terms; the rest are read off the entries' types (the kernel checks
    /// the instance in coh_at)
    pub(crate) fn rt_inst(&mut self, h: HeadId, known: &[(&str, TmId)]) -> R<TmId> {
        let gens = self.head_gens_pub(h);
        let hd = self.st.heads.get(h).clone();
        let es = self.st.ctxs.get(hd.ctx).clone();
        let names = self.st.ctx_names.get(&hd.ctx).cloned().unwrap_or_default();
        let vids: Vec<VarId> = gens.iter().map(|&g| match self.st.tmd(g) { Tm::Var(v) => *v, _ => unreachable!() }).collect();
        let mut sol: HashMap<VarId, TmId> = HashMap::new();
        for &(nm, t) in known {
            let i = names.iter().position(|x| x == nm).ok_or(format!("rt_inst: no entry {}", nm))?;
            sol.insert(vids[i], t);
        }
        loop {
            let n0 = sol.len();
            for i in (0..es.len()).rev() {
                if let Some(&a) = sol.get(&vids[i]) {
                    let pt = self.st.inst_ty(es[i].ty, &gens);
                    let at = self.infer(a)?;
                    if !self.rt_mty(pt, at, &vids, &mut sol) {
                        return Err(format!("rt_inst: entry {} does not match", names.get(i).cloned().unwrap_or_default()));
                    }
                }
            }
            if sol.len() == n0 {
                break;
            }
        }
        let mut args = vec![];
        for i in 0..es.len() {
            args.push(*sol.get(&vids[i]).ok_or(format!("rt_inst: entry {} unsolved", names.get(i).cloned().unwrap_or_default()))?);
        }
        self.coh_at(h, args)
    }

    /// generic 2-cells of hom(P, Q): objects P, Q and the arrow type P → Q
    fn rt_hom(ck: &mut Checker, gn: &mut crate::grpd::Gen) -> TyId {
        let s = ck.st.star;
        let p = gn.v(ck, "P", s);
        let q = gn.v(ck, "Q", s);
        ck.st.arr(s, p, q)
    }

    /// e : f ≡ g, e2 : f2 ≡ g2, w : f → f2 over hom(P, Q) (h4's shape)
    fn rt_h4ctx(ck: &mut Checker, gn: &mut crate::grpd::Gen) -> R<(TyId, TmId, TmId, TmId, TmId, TmId, TmId, TmId)> {
        let mt = Self::rt_hom(ck, gn);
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
        Ok((mt, f, g, e, f2, g2, e2, w))
    }

    /// D : w ; |e2| ≡ |e| ; conj(e, w, e2), a coherence
    fn rt_d(&mut self, e: TmId, w: TmId, e2: TmId) -> R<TmId> {
        let hd = self.rt_head("rt_d", &mut |ck, gn| {
            let (_, _, _, e, _, _, e2, w) = Self::rt_h4ctx(ck, gn)?;
            Self::rt_d_ty(ck, e, w, e2)
        })?;
        self.rt_inst(hd, &[("e", e), ("e2", e2), ("w", w)])
    }
    fn rt_d_ty(ck: &mut Checker, e: TmId, w: TmId, e2: TmId) -> R<TyId> {
        let a2 = ck.coh_abs(e2)?;
        let l = ck.comp(w, a2)?;
        let a1 = ck.coh_abs(e)?;
        let cj = ck.mf_conj(e, w, e2)?;
        let r = ck.comp(a1, cj)?;
        ck.eqv_of(l, r)
    }

    /// H4F : h4(e, w, e2, m, X) ≡ D ; (|e| ◃ X), X : conj(e, w, e2) ≡ m
    fn rt_h4f(&mut self, h4: TmId) -> R<TmId> {
        let Tm::Coh(_, a) = self.st.tmd(h4).clone() else { return Err("H4F: not h4".into()) };
        let (e, e2, w, x) = (a[4], a[7], a[8], a[10]);
        let hd = self.rt_head("rt_h4f", &mut |ck, gn| {
            let (mt, f, g, e, f2, g2, e2, w) = Self::rt_h4ctx(ck, gn)?;
            let _ = (f, f2);
            let mty = ck.st.arr(mt, g, g2);
            let m = gn.v(ck, "m", mty);
            let cj = ck.mf_conj(e, w, e2)?;
            let xt = ck.st.ty(Ty::Eqv(mty, cj, m));
            let x = gn.v(ck, "X", xt);
            let l = ck.ac_h4_pub(e, w, e2, m, x)?;
            let d = ck.rt_d(e, w, e2)?;
            let ae = ck.coh_abs(e)?;
            let vx = ck.mf_vwl(ae, x)?;
            let r = ck.mf_etr(d, vx)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(hd, &[("e", e), ("e2", e2), ("w", w), ("X", x)])
    }

    /// G1 : K ; (a ◃ (((s1 ; s2) ; s3) ; s4)) ≡ (K ; (a ◃ (s1 ; s2))) ; (a ◃ (s3 ; s4))
    fn rt_g1(&mut self, k: TmId, a: TmId, s: [TmId; 4]) -> R<TmId> {
        let hd = self.rt_head("rt_g1", &mut |ck, gn| {
            let mt = Self::rt_hom(ck, gn);
            let x = gn.v(ck, "x", mt);
            let y = gn.v(ck, "y", mt);
            let at = ck.st.arr(mt, x, y);
            let a = gn.v(ck, "a", at);
            let z = gn.v(ck, "z", mt);
            let ct = ck.st.arr(mt, y, z);
            let ca = gn.v(ck, "A", ct);
            let mut prev = ca;
            let mut ss = vec![];
            for i in 0..4 {
                let c = gn.v(ck, &format!("C{}", i + 1), ct);
                let st = ck.st.ty(Ty::Eqv(ct, prev, c));
                ss.push(gn.v(ck, &format!("s{}", i + 1), st));
                prev = c;
            }
            let ut = ck.st.arr(mt, x, z);
            let u = gn.v(ck, "U", ut);
            let aa = ck.comp(a, ca)?;
            let kt = ck.st.ty(Ty::Eqv(ut, u, aa));
            let k = gn.v(ck, "K", kt);
            let s12 = ck.mf_etr(ss[0], ss[1])?;
            let s123 = ck.mf_etr(s12, ss[2])?;
            let s1234 = ck.mf_etr(s123, ss[3])?;
            let v = ck.mf_vwl(a, s1234)?;
            let l = ck.mf_etr(k, v)?;
            let v12 = ck.mf_vwl(a, s12)?;
            let s34 = ck.mf_etr(ss[2], ss[3])?;
            let v34 = ck.mf_vwl(a, s34)?;
            let r0 = ck.mf_etr(k, v12)?;
            let r = ck.mf_etr(r0, v34)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(hd, &[("a", a), ("K", k), ("s1", s[0]), ("s2", s[1]), ("s3", s[2]), ("s4", s[3])])
    }

    /// N : y ≡ |e| ; (|e⁻¹| ; y), a coherence
    fn rt_n(&mut self, e: TmId, y: TmId) -> R<TmId> {
        let hd = self.rt_head("rt_n", &mut |ck, gn| {
            let mt = Self::rt_hom(ck, gn);
            let f = gn.v(ck, "f", mt);
            let g = gn.v(ck, "g", mt);
            let et = ck.st.ty(Ty::Eqv(mt, f, g));
            let e = gn.v(ck, "e", et);
            let g2 = gn.v(ck, "g2", mt);
            let yt = ck.st.arr(mt, f, g2);
            let y = gn.v(ck, "y", yt);
            let ae = ck.coh_abs(e)?;
            let es = ck.esym1(e)?;
            let a0 = ck.coh_abs(es)?;
            let r0 = ck.comp(a0, y)?;
            let r = ck.comp(ae, r0)?;
            ck.eqv_of(y, r)
        })?;
        self.rt_inst(hd, &[("e", e), ("y", y)])
    }

    /// H5a : D ; (|e| ◃ (va(a0, w, |e2|)⁻¹ ; (a0 ◃ Z))) ≡ Z ; N(y), for
    /// Z : w ; |e2| ≡ y (Z contracts y), a0 = |e⁻¹|
    fn rt_h5a(&mut self, e: TmId, e2: TmId, w: TmId, z: TmId) -> R<TmId> {
        let hd = self.rt_head("rt_h5a", &mut |ck, gn| {
            let (mt, f, _, e, _, g2, e2, w) = Self::rt_h4ctx(ck, gn)?;
            let yt = ck.st.arr(mt, f, g2);
            let y = gn.v(ck, "y", yt);
            let ae2 = ck.coh_abs(e2)?;
            let u = ck.comp(w, ae2)?;
            let zt = ck.st.ty(Ty::Eqv(yt, u, y));
            let z = gn.v(ck, "Z", zt);
            let es = ck.esym1(e)?;
            let a0 = ck.coh_abs(es)?;
            let ae = ck.coh_abs(e)?;
            let x1 = ck.ac_va(a0, w, ae2)?;
            let x1 = ck.mf_esym(x1)?;
            let x2 = ck.mf_vwl(a0, z)?;
            let x12 = ck.mf_etr(x1, x2)?;
            let v = ck.mf_vwl(ae, x12)?;
            let d = ck.rt_d(e, w, e2)?;
            let l = ck.mf_etr(d, v)?;
            let n = ck.rt_n(e, y)?;
            let r = ck.mf_etr(z, n)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(hd, &[("e", e), ("e2", e2), ("w", w), ("Z", z)])
    }

    /// H5b : |e| ◃ (va(a0, |e|, p) ; c4(e, p)) ≡ N(|e| ; p)⁻¹, a coherence
    fn rt_h5b(&mut self, e: TmId, p: TmId) -> R<TmId> {
        let hd = self.rt_head("rt_h5b", &mut |ck, gn| {
            let mt = Self::rt_hom(ck, gn);
            let f = gn.v(ck, "f", mt);
            let g = gn.v(ck, "g", mt);
            let et = ck.st.ty(Ty::Eqv(mt, f, g));
            let e = gn.v(ck, "e", et);
            let g2 = gn.v(ck, "g2", mt);
            let pt = ck.st.arr(mt, g, g2);
            let p = gn.v(ck, "p", pt);
            let ae = ck.coh_abs(e)?;
            let es = ck.esym1(e)?;
            let a0 = ck.coh_abs(es)?;
            let x3 = ck.ac_va(a0, ae, p)?;
            let x4 = ck.acu_c4_pub(e, p)?;
            let x34 = ck.mf_etr(x3, x4)?;
            let l = ck.mf_vwl(ae, x34)?;
            let ap = ck.comp(ae, p)?;
            let n = ck.rt_n(e, ap)?;
            let r = ck.mf_esym(n)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(hd, &[("e", e), ("p", p)])
    }

    /// G2 : G ; v ≡ Z from S : G ≡ Z ; N and T : v ≡ N⁻¹
    fn rt_g2(&mut self, s: TmId, t: TmId) -> R<TmId> {
        let hd = self.rt_head("rt_g2", &mut |ck, gn| {
            let mt = Self::rt_hom(ck, gn);
            let x = gn.v(ck, "x", mt);
            let y = gn.v(ck, "y", mt);
            let ct = ck.st.arr(mt, x, y);
            let u = gn.v(ck, "U", ct);
            let v = gn.v(ck, "V", ct);
            let zt = ck.st.ty(Ty::Eqv(ct, u, v));
            let z = gn.v(ck, "Z", zt);
            let w = gn.v(ck, "W", ct);
            let nt = ck.st.ty(Ty::Eqv(ct, v, w));
            let n = gn.v(ck, "N", nt);
            let gt = ck.st.ty(Ty::Eqv(ct, u, w));
            let g = gn.v(ck, "G", gt);
            let zn = ck.mf_etr(z, n)?;
            let st = ck.st.ty(Ty::Eqv(gt, g, zn));
            gn.v(ck, "S", st);
            let vt = ck.st.ty(Ty::Eqv(ct, w, v));
            let vv = gn.v(ck, "v", vt);
            let ns = ck.mf_esym(n)?;
            let tt = ck.st.ty(Ty::Eqv(vt, vv, ns));
            gn.v(ck, "T", tt);
            let l = ck.mf_etr(g, vv)?;
            ck.eqv_of(l, z)
        })?;
        self.rt_inst(hd, &[("S", s), ("T", t)])
    }

    /// RT piece 2: h4(e, w, e2, p, xx(Z)) ≡ Z, xx(Z) = acu_cell's
    /// ((va⁻¹ ; (a0 ◃ Z)) ; va) ; c4, by H4F, G1, H5a, H5b, G2
    pub(crate) fn ac_rt2(&mut self, h4: TmId) -> R<TmId> {
        let Tm::Coh(_, a) = self.st.tmd(h4).clone() else { return Err("RT2: not h4".into()) };
        let (e, e2, w, p, xx) = (a[4], a[7], a[8], a[9], a[10]);
        let (x123, x4) = self.etr_parts(xx)?;
        let (x12, x3) = self.etr_parts(x123)?;
        let (x1, x2) = self.etr_parts(x12)?;
        let Tm::Coh(_, va) = self.st.tmd(x2).clone() else { return Err("RT2: x2".into()) };
        let z = *va.last().unwrap();
        let s1 = self.rt_h4f(h4).map_err(|x| format!("[H4F] {}", x))?;
        let d = self.rt_d(e, w, e2)?;
        let ae = self.coh_abs(e)?;
        let s2 = self.rt_g1(d, ae, [x1, x2, x3, x4]).map_err(|x| format!("[G1] {}", x))?;
        let h5a = self.rt_h5a(e, e2, w, z).map_err(|x| format!("[H5a] {}", x))?;
        let h5b = self.rt_h5b(e, p).map_err(|x| format!("[H5b] {}", x))?;
        let s3 = self.rt_g2(h5a, h5b).map_err(|x| format!("[G2] {}", x))?;
        self.mf_chain(vec![s1, s2, s3])
    }
}
