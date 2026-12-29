//! RT: βB at the morphism uniq builds from B_f, against B_f. A chain of small
//! heads, each local (its ≡ hypotheses contract free variable ends), and
//! each undoing one step of acu_cell (notes/checker-lim-mu-retirement.md,
//! "RT, the shape it has to take").

use crate::check::{Checker, R};
use crate::syntax::*;
use std::collections::HashMap;

pub(crate) enum RestCtx {
    A(crate::acbca::IkaCtx),
    G(crate::acbca::IkgCtx),
}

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
        self.st.ctx_names.entry(c).or_insert(names.clone());
        let h = self.mk_head(es, lty, key);
        self.check_head(h).map_err(|e| format!("head {}: {}", key, e))?;
        self.head_entry_names.entry(h).or_default().push(names);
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
            (Ty::Multi(pw, pc), Ty::Multi(aw, ac)) => {
                pw.len() == aw.len() && pw.iter().zip(aw.iter()).all(|(x, y)| self.pmatch(*x, *y, metas, sol)) && self.pmatch(pc, ac, metas, sol)
            }
            (Ty::Multi(pw, pc), Ty::Arr(ab, as_, at)) if pw.len() == 1 && matches!(self.st.tyd(ab), Ty::Star) => {
                self.pmatch(pw[0], as_, metas, sol) && self.pmatch(pc, at, metas, sol)
            }
            (Ty::Arr(pb, ps, pt), Ty::Multi(aw, ac)) if aw.len() == 1 && matches!(self.st.tyd(pb), Ty::Star) => {
                self.pmatch(ps, aw[0], metas, sol) && self.pmatch(pt, ac, metas, sol)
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
        // the same head may be built under several names (identical heads
        // are shared): take a list that has every given name
        let lists = self.head_entry_names.get(&h).cloned().unwrap_or_default();
        let names = lists.iter().find(|ns| known.iter().all(|(k, _)| ns.iter().any(|x| x == k))).cloned()
            .or_else(|| self.st.ctx_names.get(&hd.ctx).cloned()).unwrap_or_default();
        let vids: Vec<VarId> = gens.iter().map(|&g| match self.st.tmd(g) { Tm::Var(v) => *v, _ => unreachable!() }).collect();
        let mut sol: HashMap<VarId, TmId> = HashMap::new();
        for &(nm, t) in known {
            let i = names.iter().position(|x| x == nm).ok_or(format!("rt_inst: no entry {} (head {:?}, names {:?})", nm, self.st.head_names.get(&h), names))?;
            sol.insert(vids[i], t);
        }
        loop {
            let n0 = sol.len();
            for i in (0..es.len()).rev() {
                if let Some(&a) = sol.get(&vids[i]) {
                    let pt = self.st.inst_ty(es[i].ty, &gens);
                    let at = self.infer(a)?;
                    if !self.rt_mty(pt, at, &vids, &mut sol) {
                        if std::env::var("KINST_DBG").is_ok() {
                            if let (Ty::Eqv(pb, ps, pt2), Ty::Eqv(ab, as_, at2)) = (self.st.tyd(pt).clone(), self.st.tyd(at).clone()) {
                                let mut s2 = sol.clone();
                                let a1 = self.pmatch(ps, as_, &vids, &mut s2);
                                let a2 = self.pmatch(pt2, at2, &vids, &mut s2);
                                let a3 = self.rt_mty(pb, ab, &vids, &mut s2);
                                eprintln!("rt_inst parts: lhs {} rhs {} base {}; base pattern {} actual {}", a1, a2, a3, self.pp_ty(pb), self.pp_ty(ab).chars().take(300).collect::<String>());
                                if let (Tm::Coh(ph, pa), Tm::Coh(ah, aa)) = (self.st.tmd(ps).clone(), self.st.tmd(as_).clone()) {
                                    eprintln!("   heads same {} arity {} {}", ph == ah, pa.len(), aa.len());
                                    let mut s3 = sol.clone();
                                    for (k, (x, y)) in pa.iter().zip(aa.iter()).enumerate() { let ok = self.pmatch(*x, *y, &vids, &mut s3); if !ok { eprintln!("   arg {} fails: {} vs {}", k, self.pp(*x), self.pp(*y).chars().take(200).collect::<String>()); break; } }
                                }
                            }
                        }
                        if std::env::var("KINST_DBG").is_ok() { eprintln!("rt_inst mismatch:\n  pattern {}\n  actual  {}", self.pp_ty(pt).chars().take(1500).collect::<String>(), self.pp_ty(at).chars().take(1500).collect::<String>()); }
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

    /// rt_inst with the head's first entries given by `pre` (an instance of a
    /// head whose context is a prefix of h's), and more entries by name
    fn rt_inst_prefix(&mut self, h: HeadId, pre: &[TmId], more: &[(&str, TmId)]) -> R<TmId> {
        let hd = self.st.heads.get(h).clone();
        let lists = self.head_entry_names.get(&h).cloned().unwrap_or_default();
        let names = lists.iter().find(|ns| more.iter().all(|(k, _)| ns.iter().any(|x| x == k))).cloned()
            .or_else(|| self.st.ctx_names.get(&hd.ctx).cloned()).unwrap_or_default();
        let mut known: Vec<(String, TmId)> = names.iter().take(pre.len()).cloned().zip(pre.iter().copied()).collect();
        for &(n, t) in more { known.push((n.to_string(), t)); }
        let k2: Vec<(&str, TmId)> = known.iter().map(|(n, t)| (n.as_str(), *t)).collect();
        self.rt_inst(h, &k2)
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

    /// h4(.., X) ≡ h4(.., X2) from S : X ≡ X2
    fn rt_h4cong(&mut self, h4: TmId, sx: TmId) -> R<TmId> {
        let Tm::Coh(_, a) = self.st.tmd(h4).clone() else { return Err("h4cong: not h4".into()) };
        let (e, e2, w) = (a[4], a[7], a[8]);
        let hd = self.rt_head("rt_h4cong", &mut |ck, gn| {
            let (mt, _, g, e, _, g2, e2, w) = Self::rt_h4ctx(ck, gn)?;
            let mty = ck.st.arr(mt, g, g2);
            let m = gn.v(ck, "m", mty);
            let cj = ck.mf_conj(e, w, e2)?;
            let xt = ck.st.ty(Ty::Eqv(mty, cj, m));
            let x = gn.v(ck, "X", xt);
            let x2 = gn.v(ck, "X2", xt);
            let st = ck.st.ty(Ty::Eqv(xt, x, x2));
            gn.v(ck, "S", st);
            let l = ck.ac_h4_pub(e, w, e2, m, x)?;
            let r = ck.ac_h4_pub(e, w, e2, m, x2)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(hd, &[("e", e), ("e2", e2), ("w", w), ("S", sx)])
    }

    /// f ; a ≡ g ; a congruence: vwr(z, a) ≡ vwr(z2, a) from S : z ≡ z2
    fn rt_vwrcong(&mut self, sz: TmId, a: TmId) -> R<TmId> {
        let hd = self.rt_head("rt_vwrcong", &mut |ck, gn| {
            let mt = Self::rt_hom(ck, gn);
            let x = gn.v(ck, "x", mt);
            let y = gn.v(ck, "y", mt);
            let ft = ck.st.arr(mt, x, y);
            let f = gn.v(ck, "f", ft);
            let g = gn.v(ck, "g", ft);
            let et = ck.st.ty(Ty::Eqv(ft, f, g));
            let z1 = gn.v(ck, "z1", et);
            let z2 = gn.v(ck, "z2", et);
            let st = ck.st.ty(Ty::Eqv(et, z1, z2));
            gn.v(ck, "S", st);
            let yy = gn.v(ck, "yy", mt);
            let at = ck.st.arr(mt, y, yy);
            let a = gn.v(ck, "a", at);
            let l = ck.ac_vwr(z1, a)?;
            let r = ck.ac_vwr(z2, a)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(hd, &[("S", sz), ("a", a)])
    }

    /// G5 : vwr((s ; t) ; r, a) ≡ vwr(s ; t, a) ; vwr(r, a)
    fn rt_g5(&mut self, s: TmId, t: TmId, r: TmId, a: TmId) -> R<TmId> {
        let hd = self.rt_head("rt_g5", &mut |ck, gn| {
            let mt = Self::rt_hom(ck, gn);
            let x = gn.v(ck, "x", mt);
            let y = gn.v(ck, "y", mt);
            let ft = ck.st.arr(mt, x, y);
            let c0 = gn.v(ck, "C0", ft);
            let c1 = gn.v(ck, "C1", ft);
            let t1 = ck.st.ty(Ty::Eqv(ft, c0, c1));
            let s = gn.v(ck, "s", t1);
            let c2 = gn.v(ck, "C2", ft);
            let t2 = ck.st.ty(Ty::Eqv(ft, c1, c2));
            let t = gn.v(ck, "t", t2);
            let c3 = gn.v(ck, "C3", ft);
            let t3 = ck.st.ty(Ty::Eqv(ft, c2, c3));
            let r = gn.v(ck, "r", t3);
            let yy = gn.v(ck, "yy", mt);
            let at = ck.st.arr(mt, y, yy);
            let a = gn.v(ck, "a", at);
            let st = ck.mf_etr(s, t)?;
            let str = ck.mf_etr(st, r)?;
            let l = ck.ac_vwr(str, a)?;
            let v1 = ck.ac_vwr(st, a)?;
            let v2 = ck.ac_vwr(r, a)?;
            let rr = ck.mf_etr(v1, v2)?;
            ck.eqv_of(l, rr)
        })?;
        self.rt_inst(hd, &[("s", s), ("t", t), ("r", r), ("a", a)])
    }

    /// M : Y ≡ (Y ; |l⁻¹|) ; |l|, a coherence
    fn rt_m(&mut self, l: TmId, y: TmId) -> R<TmId> {
        let hd = self.rt_head("rt_m", &mut |ck, gn| {
            let mt = Self::rt_hom(ck, gn);
            let x = gn.v(ck, "x", mt);
            let y1 = gn.v(ck, "y1", mt);
            let z1 = gn.v(ck, "z1", mt);
            let lt = ck.st.ty(Ty::Eqv(mt, y1, z1));
            let l = gn.v(ck, "l", lt);
            let yt = ck.st.arr(mt, x, z1);
            let y = gn.v(ck, "Y", yt);
            let ls = ck.esym1(l)?;
            let als = ck.coh_abs(ls)?;
            let al = ck.coh_abs(l)?;
            let r0 = ck.comp(y, als)?;
            let r = ck.comp(r0, al)?;
            ck.eqv_of(y, r)
        })?;
        self.rt_inst(hd, &[("l", l), ("Y", y)])
    }

    /// Hc : vwr(c1(A0, l) ; vwr(V, |l⁻¹|), |l|) ≡ V ; M(Y), V : A0 ; |l| ≡ Y
    fn rt_hc(&mut self, l: TmId, a0: TmId, v: TmId) -> R<TmId> {
        let hd = self.rt_head("rt_hc", &mut |ck, gn| {
            let mt = Self::rt_hom(ck, gn);
            let x = gn.v(ck, "x", mt);
            let y1 = gn.v(ck, "y1", mt);
            let at = ck.st.arr(mt, x, y1);
            let a0 = gn.v(ck, "A0", at);
            let z1 = gn.v(ck, "z1", mt);
            let lt = ck.st.ty(Ty::Eqv(mt, y1, z1));
            let l = gn.v(ck, "l", lt);
            let yt = ck.st.arr(mt, x, z1);
            let y = gn.v(ck, "Y", yt);
            let al = ck.coh_abs(l)?;
            let a0l = ck.comp(a0, al)?;
            let vt = ck.st.ty(Ty::Eqv(yt, a0l, y));
            let v = gn.v(ck, "V", vt);
            let c1 = ck.acu_c1_pub(a0, l)?;
            let ls = ck.esym1(l)?;
            let als = ck.coh_abs(ls)?;
            let vr = ck.ac_vwr(v, als)?;
            let c1v = ck.mf_etr(c1, vr)?;
            let lhs = ck.ac_vwr(c1v, al)?;
            let m = ck.rt_m(l, y)?;
            let rhs = ck.mf_etr(v, m)?;
            ck.eqv_of(lhs, rhs)
        })?;
        self.rt_inst(hd, &[("l", l), ("A0", a0), ("V", v)])
    }

    /// Hd : vwr(c1(B0, l)⁻¹, |l|) ≡ M(B0 ; |l|)⁻¹, a coherence
    fn rt_hd(&mut self, l: TmId, b0: TmId) -> R<TmId> {
        let hd = self.rt_head("rt_hd", &mut |ck, gn| {
            let mt = Self::rt_hom(ck, gn);
            let x = gn.v(ck, "x", mt);
            let y1 = gn.v(ck, "y1", mt);
            let bt = ck.st.arr(mt, x, y1);
            let b0 = gn.v(ck, "B0", bt);
            let z1 = gn.v(ck, "z1", mt);
            let lt = ck.st.ty(Ty::Eqv(mt, y1, z1));
            let l = gn.v(ck, "l", lt);
            let c1 = ck.acu_c1_pub(b0, l)?;
            let c1s = ck.mf_esym(c1)?;
            let al = ck.coh_abs(l)?;
            let lhs = ck.ac_vwr(c1s, al)?;
            let b0l = ck.comp(b0, al)?;
            let m = ck.rt_m(l, b0l)?;
            let rhs = ck.mf_esym(m)?;
            ck.eqv_of(lhs, rhs)
        })?;
        self.rt_inst(hd, &[("l", l), ("B0", b0)])
    }

    /// G3 : (((t1 ; t2) ; t3) ; t4) ; t5 ≡ ((((t1 ; t2) ; t3) ; q⁻¹) ; b) ; (r⁻¹ ; t5)
    /// from S4 : t4 ≡ (q⁻¹ ; b) ; r⁻¹
    fn rt_g3(&mut self, t: [TmId; 5], q: TmId, b: TmId, r: TmId, s4: TmId) -> R<TmId> {
        let hd = self.rt_head("rt_g3", &mut |ck, gn| {
            let mt = Self::rt_hom(ck, gn);
            let x = gn.v(ck, "x", mt);
            let y = gn.v(ck, "y", mt);
            let ft = ck.st.arr(mt, x, y);
            let mut xs = vec![gn.v(ck, "X0", ft)];
            let mut ts = vec![];
            for i in 0..5 {
                let xi = gn.v(ck, &format!("X{}", i + 1), ft);
                let tt = ck.st.ty(Ty::Eqv(ft, xs[i], xi));
                ts.push(gn.v(ck, &format!("t{}", i + 1), tt));
                xs.push(xi);
            }
            let y0 = gn.v(ck, "Y0", ft);
            let qt = ck.st.ty(Ty::Eqv(ft, y0, xs[3]));
            let q = gn.v(ck, "q", qt);
            let y1 = gn.v(ck, "Y1", ft);
            let bt = ck.st.ty(Ty::Eqv(ft, y0, y1));
            let b = gn.v(ck, "b", bt);
            let rt = ck.st.ty(Ty::Eqv(ft, xs[4], y1));
            let r = gn.v(ck, "r", rt);
            let qs = ck.mf_esym(q)?;
            let rs = ck.mf_esym(r)?;
            let qb = ck.mf_etr(qs, b)?;
            let v = ck.mf_etr(qb, rs)?;
            let t4t = ck.st.ty(Ty::Eqv(ft, xs[3], xs[4]));
            let st = ck.st.ty(Ty::Eqv(t4t, ts[3], v));
            gn.v(ck, "S4", st);
            let t12 = ck.mf_etr(ts[0], ts[1])?;
            let t123 = ck.mf_etr(t12, ts[2])?;
            let t1234 = ck.mf_etr(t123, ts[3])?;
            let l = ck.mf_etr(t1234, ts[4])?;
            let tl = ck.mf_etr(t123, qs)?;
            let tlb = ck.mf_etr(tl, b)?;
            let tr = ck.mf_etr(rs, ts[4])?;
            let rr = ck.mf_etr(tlb, tr)?;
            ck.eqv_of(l, rr)
        })?;
        self.rt_inst(hd, &[("t1", t[0]), ("t2", t[1]), ("t3", t[2]), ("t4", t[3]), ("t5", t[4]), ("q", q), ("b", b), ("r", r), ("S4", s4)])
    }

    /// RT : βB ≡ T_left ; bf ; T_right⁻¹ with T_left = s₁₂₃′ ; s₁₂₃⁻¹ and
    /// T_right⁻¹ = s₅⁻¹ ; s₅′ (primes: βB's, at e′_v; unprimed: acu_cell's,
    /// at e_v). `bb` is βB, `h4b` βB's Z (h4 at βB's X2), `rt1` : X2 ≡ X,
    /// `za` acu_cell's Z, `v` acu_cell's v = (s₁₂₃⁻¹ ; bf) ; s₅⁻¹.
    pub(crate) fn ac_rt(&mut self, bb: TmId, rt1: TmId, h4a: TmId) -> R<TmId> {
        let (_, t4) = { let (b1234, _) = self.etr_parts(bb)?; self.etr_parts(b1234)? };
        let Tm::Coh(_, t4a) = self.st.tmd(t4).clone() else { return Err("RT: s4".into()) };
        let h4b = t4a[6];
        let Tm::Coh(_, ha) = self.st.tmd(h4a).clone() else { return Err("RT: h4a".into()) };
        let xx = ha[10];
        let (x123, _) = self.etr_parts(xx)?;
        let (x12, _) = self.etr_parts(x123)?;
        let (_, x2) = self.etr_parts(x12)?;
        let Tm::Coh(_, x2a) = self.st.tmd(x2).clone() else { return Err("RT: x2".into()) };
        let za = *x2a.last().unwrap();
        let (c1vr0, _) = self.etr_parts(za)?;
        let (_, vr0) = self.etr_parts(c1vr0)?;
        let Tm::Coh(_, vra) = self.st.tmd(vr0).clone() else { return Err("RT: vr".into()) };
        let v = vra[6];
        // Z_β ≡ Z_a
        let c = self.rt_h4cong(h4b, rt1).map_err(|x| format!("[H4CONG] {}", x))?;
        let r2 = self.ac_rt2(h4a)?;
        let zz = self.mf_etr(c, r2)?;
        // βB's factors
        let (b1234, t5) = self.etr_parts(bb)?;
        let (b123, t4) = self.etr_parts(b1234)?;
        let (b12, t3) = self.etr_parts(b123)?;
        let (t1, t2) = self.etr_parts(b12)?;
        let Tm::Coh(_, t4a) = self.st.tmd(t4).clone() else { return Err("RT: s4".into()) };
        let alam = *t4a.last().unwrap();
        // vwr(Z_β, |λ|) ≡ v
        let s4a = self.rt_vwrcong(zz, alam).map_err(|x| format!("[VWRCONG] {}", x))?;
        let (c1vr, c1bs) = self.etr_parts(za)?;
        let (c1, vr) = self.etr_parts(c1vr)?;
        let g5 = self.rt_g5(c1, vr, c1bs, alam).map_err(|x| format!("[G5] {}", x))?;
        let Tm::Coh(_, c1a) = self.st.tmd(c1).clone() else { return Err("RT: c1".into()) };
        let (a0, l) = (c1a[4], c1a[6]);
        let c1b = self.esym_arg_pub(c1bs)?;
        let Tm::Coh(_, c1ba) = self.st.tmd(c1b).clone() else { return Err("RT: c1b".into()) };
        let b0 = c1ba[4];
        let hc = self.rt_hc(l, a0, v).map_err(|x| format!("[Hc] {}", x))?;
        let hdd = self.rt_hd(l, b0).map_err(|x| format!("[Hd] {}", x))?;
        let g2 = self.rt_g2(hc, hdd).map_err(|x| format!("[G2'] {}", x))?;
        let s4 = self.mf_chain(vec![s4a, g5, g2])?;
        let (qb, rs) = self.etr_parts(v)?;
        let (qs, b) = self.etr_parts(qb)?;
        let q = self.esym_arg_pub(qs)?;
        let r = self.esym_arg_pub(rs)?;
        self.rt_g3([t1, t2, t3, t4, t5], q, b, r, s4).map_err(|x| format!("[G3] {}", x))
    }

    /// SP : (ka ; kb) ▹ p ≡ (ka ▹ p) ; (kb ▹ p), ka : f ≡ f2, kb : f2 ≡ f3 over n inputs
    pub(crate) fn rt_aplsplit(&mut self, ka: TmId, kb: TmId, p: TmId) -> R<TmId> {
        let (mt, _, _) = self.eq_ends(ka)?;
        let (ins, _) = self.io(mt)?;
        let n = ins.len();
        let hd = self.rt_head(&format!("rt_aplsplit{}", n), &mut |ck, gn| {
            let st = ck.st.star;
            let ws = ck.objs_n(gn, n, "W");
            let ll = gn.v(ck, "L", st);
            let mt = ck.st.multi(ws, ll);
            let f = gn.v(ck, "f", mt);
            let f2 = gn.v(ck, "f2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f, f2));
            let ka = gn.v(ck, "ka", t);
            let f3 = gn.v(ck, "f3", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f2, f3));
            let kb = gn.v(ck, "kb", t);
            let b = gn.v(ck, "B", st);
            let pt = ck.st.arr(st, ll, b);
            let p = gn.v(ck, "p", pt);
            let kab = ck.mf_etr(ka, kb)?;
            let l = ck.cone_apl_pub(kab, p)?;
            let a1 = ck.cone_apl_pub(ka, p)?;
            let a2 = ck.cone_apl_pub(kb, p)?;
            let r = ck.mf_etr(a1, a2)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(hd, &[("ka", ka), ("kb", kb), ("p", p)])
    }

    /// L1AC : L1A(ka ; kb) ≡ MVK(f ◃ π; SP_p, SP_q) ; KCOMP(L1A(ka), L1A(kb))
    pub(crate) fn rt_l1ac(&mut self, ka: TmId, kb: TmId, pi: TmId) -> R<TmId> {
        let (mt, _, _) = self.eq_ends(ka)?;
        let (ins, _) = self.io(mt)?;
        let n = ins.len();
        let hd = self.rt_head(&format!("rt_l1ac{}", n), &mut |ck, gn| {
            let st = ck.st.star;
            let ws = ck.objs_n(gn, n, "W");
            let ll = gn.v(ck, "L", st);
            let mt = ck.st.multi(ws, ll);
            let f = gn.v(ck, "f", mt);
            let f2 = gn.v(ck, "f2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f, f2));
            let ka = gn.v(ck, "ka", t);
            let f3 = gn.v(ck, "f3", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f2, f3));
            let kb = gn.v(ck, "kb", t);
            let b = gn.v(ck, "B", st);
            let pt = ck.st.arr(st, ll, b);
            let p = gn.v(ck, "p", pt);
            let q = gn.v(ck, "q", pt);
            let pit = ck.st.arr(pt, p, q);
            let pi = gn.v(ck, "pi", pit);
            let kab = ck.mf_etr(ka, kb)?;
            let l = ck.abc_l1a(kab, pi)?;
            let sp = ck.rt_aplsplit(ka, kb, p)?;
            let sq = ck.rt_aplsplit(ka, kb, q)?;
            let fp = ck.whisk_l(f, pi)?;
            let mk = ck.abc_mvk(fp, sp, sq)?;
            let la = ck.abc_l1a(ka, pi)?;
            let lb = ck.abc_l1a(kb, pi)?;
            let kc = ck.abc_kcomp(la, lb)?;
            let r = ck.mf_etr(mk, kc)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(hd, &[("ka", ka), ("kb", kb), ("pi", pi)])
    }

    /// PW : ka ; K ≡ (ka ; Kb) ; Kc from P : K ≡ Kb ; Kc (moves over n inputs)
    fn rt_pw(&mut self, ka: TmId, p: TmId) -> R<TmId> {
        let (mt, _, _) = self.eq_ends(ka)?;
        let (ins, _) = self.io(mt)?;
        let n = ins.len();
        let hd = self.rt_head(&format!("rt_pw{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let f = gn.v(ck, "f", mt);
            let (f2, ka) = ck.abc_kv(gn, mt, f, "f");
            let (f3, kb) = ck.abc_kv(gn, mt, f2, "b");
            let (_, kc) = ck.abc_kv(gn, mt, f3, "c");
            let kbc = ck.mf_etr(kb, kc)?;
            let kt = ck.infer(kbc)?;
            let k = gn.v(ck, "K", kt);
            let pt = ck.st.ty(Ty::Eqv(kt, k, kbc));
            let pp = gn.v(ck, "P", pt);
            let _ = pp;
            let l = ck.mf_etr(ka, k)?;
            let kab = ck.mf_etr(ka, kb)?;
            let r = ck.mf_etr(kab, kc)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(hd, &[("kf", ka), ("P", p)])
    }

    /// LV : KCOMP(a, X) ≡ MVK(s; PW(kf, P), PW(kg, Q)) ; KCOMP(KCOMP(a, Y), c)
    /// from S : X ≡ MVK(s2; P, Q) ; KCOMP(Y, c)
    pub(crate) fn rt_lv(&mut self, a: TmId, sx: TmId) -> R<TmId> {
        let (_, l, _) = self.eq_ends(a)?;
        let Tm::Coh(_, la) = self.st.tmd(l).clone() else { return Err("LV: not a move".into()) };
        let kf = la[la.len() - 5];
        let (mt, _, _) = self.eq_ends(kf)?;
        let (ins, _) = self.io(mt)?;
        let n = ins.len();
        let hd = self.rt_head(&format!("rt_lv{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let f = gn.v(ck, "f", mt);
            let (f2, kf) = ck.abc_kv(gn, mt, f, "f");
            let g = gn.v(ck, "g", mt);
            let (g2, kg) = ck.abc_kv(gn, mt, g, "g");
            let ct = ck.st.arr(mt, f, g);
            let s = gn.v(ck, "s", ct);
            let ct2 = ck.st.arr(mt, f2, g2);
            let (s2, ka) = ck.abc_mvv(gn, s, kf, kg, ct2, "a")?;
            let (f3, kfb) = ck.abc_kv(gn, mt, f2, "fb");
            let (g3, kgb) = ck.abc_kv(gn, mt, g2, "gb");
            let ct3 = ck.st.arr(mt, f3, g3);
            let (s3, ky) = ck.abc_mvv(gn, s2, kfb, kgb, ct3, "y")?;
            let (f4, kfc) = ck.abc_kv(gn, mt, f3, "fc");
            let (g4, kgc) = ck.abc_kv(gn, mt, g3, "gc");
            let ct4 = ck.st.arr(mt, f4, g4);
            let (s4, kc) = ck.abc_mvv(gn, s3, kfc, kgc, ct4, "c")?;
            let kfbc = ck.mf_etr(kfb, kfc)?;
            let kft = ck.infer(kfbc)?;
            let kk = gn.v(ck, "K", kft);
            let pt = ck.st.ty(Ty::Eqv(kft, kk, kfbc));
            let pp = gn.v(ck, "P", pt);
            let kgbc = ck.mf_etr(kgb, kgc)?;
            let kgt = ck.infer(kgbc)?;
            let gg = gn.v(ck, "G", kgt);
            let qt = ck.st.ty(Ty::Eqv(kgt, gg, kgbc));
            let qq = gn.v(ck, "Q", qt);
            let mvx = ck.mv(s2, kk, gg)?;
            let xt = ck.eqv_of(mvx, s4)?;
            let x = gn.v(ck, "X", xt);
            let mk = ck.abc_mvk(s2, pp, qq)?;
            let kyc = ck.abc_kcomp(ky, kc)?;
            let rhs0 = ck.mf_etr(mk, kyc)?;
            let st = ck.st.ty(Ty::Eqv(xt, x, rhs0));
            gn.v(ck, "S", st);
            let l = ck.abc_kcomp(ka, x)?;
            let p2 = ck.rt_pw(kf, pp)?;
            let q2 = ck.rt_pw(kg, qq)?;
            let mk2 = ck.abc_mvk(s, p2, q2)?;
            let kay = ck.abc_kcomp(ka, ky)?;
            let kk2 = ck.abc_kcomp(kay, kc)?;
            let r = ck.mf_etr(mk2, kk2)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(hd, &[("Ka", a), ("S", sx)])
    }

    /// A ≡ MVK(P)⁻¹-form ; KCOMP(hp, c): from the leaves of A and of hp (equal but
    /// the last), and LAST : A's last leaf ≡ MVK ; KCOMP(hp's last leaf, c)
    pub(crate) fn rt_kα1(&mut self, la: &[TmId], last: TmId) -> R<TmId> {
        let mut cur = last;
        for i in (0..la.len() - 1).rev() {
            cur = self.rt_lv(la[i], cur).map_err(|x| format!("[LV {}] {}", i, x))?;
        }
        Ok(cur)
    }

    fn rt_n_of_move(&mut self, k: TmId) -> R<usize> {
        let (mt, _, _) = self.eq_ends(k)?;
        let (ins, _) = self.io(mt)?;
        Ok(ins.len())
    }

    /// MVE′ : mv(s; kf, kg) ≡ comp3(|kf⁻¹|, s, |kg|)
    fn rt_mve(&mut self, s: TmId, kf: TmId, kg: TmId) -> R<TmId> {
        let n = self.rt_n_of_move(kf)?;
        let hd = self.rt_head(&format!("rt_mve{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let f = gn.v(ck, "f", mt);
            let (f2, kf) = ck.abc_kv(gn, mt, f, "f");
            let g = gn.v(ck, "g", mt);
            let (g2, kg) = ck.abc_kv(gn, mt, g, "g");
            let _ = (f2, g2);
            let st = ck.st.arr(mt, f, g);
            let s = gn.v(ck, "s", st);
            let l = ck.mv(s, kf, kg)?;
            let kfs = ck.esym1(kf)?;
            let a = ck.coh_abs(kfs)?;
            let b = ck.coh_abs(kg)?;
            let r = ck.comp3(a, s, b)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(hd, &[("kf", kf), ("kg", kg), ("s", s)])
    }

    /// p ; X ≡ p ; Y from X ≡ Y (congruence in the right factor of an ≡ chain)
    pub(crate) fn rt_cwl(&mut self, p: TmId, l: TmId) -> R<TmId> {
        let (_, ls, _) = self.eq_ends(l)?;
        let t = self.mf_etr(p, ls)?;
        let Tm::Coh(_, ta) = self.st.tmd(t).clone() else { return Err("cwl".into()) };
        self.rt_hcong(t, ta.len() - 1, l)
    }

    /// X ; q ≡ Y ; q from X ≡ Y
    pub(crate) fn rt_cwr(&mut self, l: TmId, q: TmId) -> R<TmId> {
        let (_, ls, _) = self.eq_ends(l)?;
        let t = self.mf_etr(ls, q)?;
        let Tm::Coh(_, ta) = self.st.tmd(t).clone() else { return Err("cwr".into()) };
        self.rt_hcong(t, ta.len() - 3, l)
    }

    /// t ≡ t[a := b] for e : a ≡ b, by congruence down every path from t to
    /// an occurrence of a (through coherence instances' explicit arguments)
    pub(crate) fn rt_rewrite(&mut self, t: TmId, e: TmId) -> R<TmId> {
        let (_, a, _) = self.eq_ends(e)?;
        let mut memo: HashMap<TmId, bool> = HashMap::new();
        self.rt_rewrite_in(t, a, e, &mut memo)
    }

    pub(crate) fn rt_contains_pub(&self, t: TmId, a: TmId, memo: &mut HashMap<TmId, bool>) -> bool { self.rt_contains(t, a, memo) }
    fn rt_contains(&self, t: TmId, a: TmId, memo: &mut HashMap<TmId, bool>) -> bool {
        if t == a { return true; }
        if let Some(b) = memo.get(&t) { return *b; }
        let r = match self.st.tmd(t) {
            Tm::Coh(_, xs) | Tm::Sg(_, _, xs) | Tm::MM(_, xs) => { let xs = xs.clone(); xs.iter().any(|x| self.rt_contains(*x, a, memo)) }
            _ => false,
        };
        memo.insert(t, r);
        r
    }

    fn rt_rewrite_in(&mut self, t: TmId, a: TmId, e: TmId, memo: &mut HashMap<TmId, bool>) -> R<TmId> {
        if t == a { return Ok(e); }
        let Tm::Coh(_, xs) = self.st.tmd(t).clone() else { return Err(format!("rewrite: occurrence under a non-coherence: {}", self.pp(t).chars().take(200).collect::<String>())) };
        let mut steps = vec![];
        let mut cur = t;
        for i in 0..xs.len() {
            if !self.rt_contains(xs[i], a, memo) { continue; }
            let inner = self.rt_rewrite_in(xs[i], a, e, memo)?;
            let st = self.rt_hcong(cur, i, inner).map_err(|x| format!("rewrite at {} of {}: {}", i, self.abc_hname(cur).unwrap_or_default(), x))?;
            cur = self.eq_rhs_of(st)?;
            steps.push(st);
        }
        if steps.is_empty() { return Err("rewrite: no occurrence".into()); }
        if steps.len() == 1 { Ok(steps[0]) } else { self.mf_chain(steps) }
    }

    /// the vertical-composite tree of a cell (vcomp / vcomp3 nodes) and its leaves
    pub(crate) fn rt_vtree(&mut self, t: TmId, out: &mut Vec<TmId>) -> VT {
        let h = self.abc_hname(t).unwrap_or_default();
        if h == "vcomp" || h == "vcomp3" {
            if let Tm::Coh(_, xs) = self.st.tmd(t).clone() {
                let n = if h == "vcomp" { 2 } else { 3 };
                let d = { let ty = self.infer(t).unwrap(); self.st.ty_dim(ty) };
                let cells: Vec<TmId> = xs.iter().copied().filter(|x| self.infer(*x).map(|ty| self.st.ty_dim(ty) == d).unwrap_or(false)).collect();
                let cells: Vec<TmId> = cells[cells.len() - n..].to_vec();
                let mut ps: Vec<VT> = cells.iter().map(|c| self.rt_vtree(*c, out)).collect();
                return if n == 2 { let b = ps.pop().unwrap(); let a = ps.pop().unwrap(); VT::C2(Box::new(a), Box::new(b)) }
                       else { let c = ps.pop().unwrap(); let b = ps.pop().unwrap(); let a = ps.pop().unwrap(); VT::C3(Box::new(a), Box::new(b), Box::new(c)) };
            }
        }
        out.push(t);
        VT::L(out.len() - 1)
    }

    pub(crate) fn rt_vt_build(&mut self, cells: &[TmId], t: &VT) -> R<TmId> {
        match t {
            VT::L(i) => Ok(cells[*i]),
            VT::C2(a, b) => { let x = self.rt_vt_build(cells, a)?; let y = self.rt_vt_build(cells, b)?; self.comp(x, y) }
            VT::C3(a, b, c) => { let x = self.rt_vt_build(cells, a)?; let y = self.rt_vt_build(cells, b)?; let z = self.rt_vt_build(cells, c)?; self.comp3(x, y, z) }
        }
    }

    /// REBR : t₁(a⃗) ≡ t₂(a⃗) for 2-cells a⃗ composable in one hom (a generic head
    /// over the chain, keyed by the two trees)
    pub(crate) fn rt_rebr(&mut self, leaves: &[TmId], t1: &VT, t2: &VT) -> R<TmId> {
        let n = leaves.len();
        let key = format!("rt_rebr_{}_{}_{}", n, t1.key(), t2.key());
        let (t1c, t2c) = (t1.clone(), t2.clone());
        let hd = self.mf_head(&key, &mut |ck, gn| {
            let s = ck.st.star;
            let p = gn.v(ck, "P", s);
            let q = gn.v(ck, "Q", s);
            let mt = ck.st.arr(s, p, q);
            let mut cur = gn.v(ck, "f0", mt);
            let mut cells = vec![];
            for i in 0..n {
                let nx = gn.v(ck, &format!("f{}", i + 1), mt);
                let t = ck.st.arr(mt, cur, nx);
                cells.push(gn.v(ck, &format!("a{}", i), t));
                cur = nx;
            }
            let l = ck.rt_vt_build(&cells, &t1c)?;
            let r = ck.rt_vt_build(&cells, &t2c)?;
            ck.eqv_of(l, r)
        })?;
        let (mt, f0, _) = self.cell_of(leaves[0])?;
        let (_, p, q) = self.arr_parts(mt, "REBR")?;
        let mut args = vec![p, q, f0];
        for &x in leaves {
            let (_, _, y) = self.cell_of(x)?;
            args.push(y);
            args.push(x);
        }
        self.coh_at(hd, args)
    }

    /// the vertical-composite tree of a 2-cell: its leaves (left to right)
    /// and the tree; vcomp and vcomp3 nodes only
    pub(crate) fn rt_vleaves(&mut self, t: TmId, out: &mut Vec<TmId>) -> String {
        let h = self.abc_hname(t).unwrap_or_default();
        if h == "vcomp" || h == "vcomp3" {
            if let Tm::Coh(_, xs) = self.st.tmd(t).clone() {
                let n = if h == "vcomp" { 2 } else { 3 };
                // the cells are the arguments of the top dimension
                let d = { let ty = self.infer(t).unwrap(); self.st.ty_dim(ty) };
                let cells: Vec<TmId> = xs.iter().copied().filter(|x| self.infer(*x).map(|ty| self.st.ty_dim(ty) == d).unwrap_or(false)).collect();
                let cells: Vec<TmId> = cells[cells.len() - n..].to_vec();
                let parts: Vec<String> = cells.iter().map(|c| self.rt_vleaves(*c, out)).collect();
                return format!("({})", parts.join(" ; "));
            }
        }
        let i = match out.iter().position(|x| *x == t) { Some(i) => i, None => { out.push(t); out.len() - 1 } };
        format!("L{}", i)
    }

    /// debug: a term's shape, cells of dimension ≥ mind only, named atoms by name
    pub(crate) fn rt_shape(&mut self, t: TmId, mind: u32, names: &HashMap<TmId, String>, depth: usize) -> String {
        if let Some(n) = names.get(&t) { return n.clone(); }
        if depth == 0 { return "…".into(); }
        match self.st.tmd(t).clone() {
            Tm::Var(_) => self.pp(t),
            Tm::Coh(_, xs) => {
                let h = self.abc_hname(t).unwrap_or_else(|| "?".into());
                let mut parts = vec![];
                for x in xs {
                    let d = match self.infer(x) { Ok(ty) => self.st.ty_dim(ty), Err(_) => 0 };
                    if d >= mind { parts.push(self.rt_shape(x, mind, names, depth - 1)); }
                }
                if parts.is_empty() { h } else { format!("{}({})", h, parts.join(", ")) }
            }
            _ => self.pp(t).chars().take(30).collect(),
        }
    }

    /// congruence of the coherence instance t in its (last) argument x along e
    pub(crate) fn rt_cong_at(&mut self, t: TmId, x: TmId, e: TmId) -> R<TmId> {
        let Tm::Coh(_, ta) = self.st.tmd(t).clone() else { return Err("cong: not a coherence".into()) };
        let i = ta.iter().rposition(|a| *a == x).ok_or("cong: no such argument")?;
        self.rt_hcong(t, i, e)
    }

    /// XC(ks) : s₂ ; |kg⁻¹| ≡ |kf⁻¹| ; s, for ks : mv(s; kf, kg) ≡ s₂
    pub(crate) fn rt_xc(&mut self, ks: TmId) -> R<TmId> {
        let (_, ml, _) = self.eq_ends(ks)?;
        let Tm::Coh(_, ma) = self.st.tmd(ml).clone() else { return Err("XC: not a move".into()) };
        let (s, kf, kg) = (ma[ma.len() - 1], ma[ma.len() - 5], ma[ma.len() - 2]);
        let kgs = self.esym1(kg)?;
        let akgs = self.coh_abs(kgs)?;
        let kss = self.mf_esym(ks)?;
        let x1 = self.evcl_at(kss, akgs)?;
        let mve = self.rt_mve(s, kf, kg)?;
        let x2 = self.evcl_at(mve, akgs)?;
        let kfs = self.esym1(kf)?;
        let a = self.coh_abs(kfs)?;
        let x3 = self.abc_gc(a, s, kg)?;
        self.mf_chain(vec![x1, x2, x3])
    }

    /// AC : |G⁻¹| ≡ |G′⁻¹| from Q : G ≡ G′ (moves)
    pub(crate) fn rt_ac(&mut self, q: TmId) -> R<TmId> {
        let (_, g, _) = self.eq_ends(q)?;
        let n = self.rt_n_of_move(g)?;
        let hd = self.rt_head(&format!("rt_ac{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let f = gn.v(ck, "f", mt);
            let (f2, gg) = ck.abc_kv(gn, mt, f, "G");
            let t = ck.st.ty(Ty::Eqv(mt, f, f2));
            let g2 = gn.v(ck, "G2", t);
            let qt = ck.st.ty(Ty::Eqv(t, gg, g2));
            gn.v(ck, "Q", qt);
            let a = ck.esym1(gg)?;
            let l = ck.coh_abs(a)?;
            let b = ck.esym1(g2)?;
            let r = ck.coh_abs(b)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(hd, &[("Q", q)])
    }

    /// X1 : XC(MVK(s; P, Q) ; ks) ≡ ((s₂ ◃ AC(Q)) ; XC(ks)) ; (AC(P) ▹ s)⁻¹
    pub(crate) fn rt_x1(&mut self, p: TmId, q: TmId, ks: TmId) -> R<TmId> {
        let p0 = self.eq_ends(p)?.1;
        let n = self.rt_n_of_move(p0)?;
        let hd = self.rt_head(&format!("rt_x1{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let f = gn.v(ck, "f", mt);
            let (f2, kk) = ck.abc_kv(gn, mt, f, "K");
            let t = ck.st.ty(Ty::Eqv(mt, f, f2));
            let k2 = gn.v(ck, "K2", t);
            let pt = ck.st.ty(Ty::Eqv(t, kk, k2));
            let pp = gn.v(ck, "P", pt);
            let g = gn.v(ck, "g", mt);
            let (g2, gg) = ck.abc_kv(gn, mt, g, "G");
            let t = ck.st.ty(Ty::Eqv(mt, g, g2));
            let gg2 = gn.v(ck, "G2", t);
            let qt = ck.st.ty(Ty::Eqv(t, gg, gg2));
            let qq = gn.v(ck, "Q", qt);
            let st = ck.st.arr(mt, f, g);
            let s = gn.v(ck, "s", st);
            let st2 = ck.st.arr(mt, f2, g2);
            let (_, ks) = ck.abc_mvv(gn, s, k2, gg2, st2, "s")?;
            let mk = ck.abc_mvk(s, pp, qq)?;
            let k0 = ck.mf_etr(mk, ks)?;
            let l = ck.rt_xc(k0)?;
            let (_, _, s2) = ck.eq_ends(ks)?;
            let acq = ck.rt_ac(qq)?;
            let v1 = ck.evcr_at(s2, acq)?;
            let xc = ck.rt_xc(ks)?;
            let acp = ck.rt_ac(pp)?;
            let v2 = ck.evcl_at(acp, s)?;
            let v2s = ck.mf_esym(v2)?;
            let r0 = ck.mf_etr(v1, xc)?;
            let r = ck.mf_etr(r0, v2s)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(hd, &[("P", p), ("Q", q), ("Ks", ks)])
    }

    /// XCC : XC(ks) ≡ XC(ks2) from S : ks ≡ ks2
    pub(crate) fn rt_xcc(&mut self, sx: TmId) -> R<TmId> {
        let (_, ks, _) = self.eq_ends(sx)?;
        let (_, ml, _) = self.eq_ends(ks)?;
        let Tm::Coh(_, ma) = self.st.tmd(ml).clone() else { return Err("XCC".into()) };
        let n = self.rt_n_of_move(ma[ma.len() - 5])?;
        let hd = self.rt_head(&format!("rt_xcc{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let f = gn.v(ck, "f", mt);
            let (f2, kf) = ck.abc_kv(gn, mt, f, "f");
            let g = gn.v(ck, "g", mt);
            let (g2, kg) = ck.abc_kv(gn, mt, g, "g");
            let st = ck.st.arr(mt, f, g);
            let s = gn.v(ck, "s", st);
            let st2 = ck.st.arr(mt, f2, g2);
            let (_, ks) = ck.abc_mvv(gn, s, kf, kg, st2, "s")?;
            let kt = ck.infer(ks)?;
            let ks2 = gn.v(ck, "ks2", kt);
            let t = ck.st.ty(Ty::Eqv(kt, ks, ks2));
            gn.v(ck, "S", t);
            let l = ck.rt_xc(ks)?;
            let r = ck.rt_xc(ks2)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(hd, &[("S", sx)])
    }

    /// generic move pair kf1 : f ≡ f2, kf2 : f2 ≡ f3 (and g's), over n inputs
    fn rt_moves2(ck: &mut Checker, gn: &mut crate::grpd::Gen, n: usize) -> (TyId, [TmId; 6], [TmId; 4]) {
        let (_, _, mt) = ck.gmaps(gn, n);
        let f = gn.v(ck, "f", mt);
        let (f2, kf1) = ck.abc_kv(gn, mt, f, "f");
        let (f3, kf2) = ck.abc_kv(gn, mt, f2, "f3");
        let g = gn.v(ck, "g", mt);
        let (g2, kg1) = ck.abc_kv(gn, mt, g, "g");
        let (g3, kg2) = ck.abc_kv(gn, mt, g2, "g3");
        (mt, [f, f2, f3, g, g2, g3], [kf1, kf2, kg1, kg2])
    }

    /// X3 : XC(KCOMP(k1, k2)) ≡ D1 ; (XC(k2) ▹ |kg1⁻¹|) ; D2 ; (|kf2⁻¹| ◃ XC(k1)) ; D3
    /// (D's: coherences)
    pub(crate) fn rt_x3(&mut self, k1: TmId, k2: TmId) -> R<TmId> {
        let (_, ml, _) = self.eq_ends(k1)?;
        let Tm::Coh(_, ma) = self.st.tmd(ml).clone() else { return Err("X3".into()) };
        let n = self.rt_n_of_move(ma[ma.len() - 5])?;
        let hd = self.rt_head(&format!("rt_x3{}", n), &mut |ck, gn| {
            let (mt, v, k) = Self::rt_moves2(ck, gn, n);
            let st = ck.st.arr(mt, v[0], v[3]);
            let s = gn.v(ck, "s", st);
            let st2 = ck.st.arr(mt, v[1], v[4]);
            let (s2, ka) = ck.abc_mvv(gn, s, k[0], k[2], st2, "a")?;
            let st3 = ck.st.arr(mt, v[2], v[5]);
            let (s3, kb) = ck.abc_mvv(gn, s2, k[1], k[3], st3, "b")?;
            let kc = ck.abc_kcomp(ka, kb)?;
            let l = ck.rt_xc(kc)?;
            let ab = |ck: &mut Checker, x: TmId| -> R<TmId> { let e = ck.esym1(x)?; ck.coh_abs(e) };
            let kg12 = ck.mf_etr(k[2], k[3])?;
            let kf12 = ck.mf_etr(k[0], k[1])?;
            let (ag12, ag1, ag2) = (ab(ck, kg12)?, ab(ck, k[2])?, ab(ck, k[3])?);
            let (af12, af1, af2) = (ab(ck, kf12)?, ab(ck, k[0])?, ab(ck, k[1])?);
            let xb = ck.rt_xc(kb)?;
            let xa = ck.rt_xc(ka)?;
            let w1 = ck.evcl_at(xb, ag1)?;
            let w2 = ck.evcr_at(af2, xa)?;
            // D1 : s3 ; |(kg1 ; kg2)⁻¹| ≡ (s3 ; |kg2⁻¹|) ; |kg1⁻¹|
            let d1l = ck.comp(s3, ag12)?;
            let d1r = { let x = ck.comp(s3, ag2)?; ck.comp(x, ag1)? };
            let d1 = ck.rt_cohq("rt_x3d1", n, d1l, d1r)?;
            // D2 : (|kf2⁻¹| ; s2) ; |kg1⁻¹| ≡ |kf2⁻¹| ; (s2 ; |kg1⁻¹|)
            let d2l = { let x = ck.comp(af2, s2)?; ck.comp(x, ag1)? };
            let d2r = { let x = ck.comp(s2, ag1)?; ck.comp(af2, x)? };
            let d2 = ck.rt_cohq("rt_x3d2", n, d2l, d2r)?;
            // D3 : |kf2⁻¹| ; (|kf1⁻¹| ; s) ≡ |(kf1 ; kf2)⁻¹| ; s
            let d3l = { let x = ck.comp(af1, s)?; ck.comp(af2, x)? };
            let d3r = ck.comp(af12, s)?;
            let d3 = ck.rt_cohq("rt_x3d3", n, d3l, d3r)?;
            let r = ck.mf_chain(vec![d1, w1, d2, w2, d3])?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(hd, &[("Ka", k1), ("Kb", k2)])
    }

    /// a coherence l ≡ r over the variables it mentions, as its own head
    /// (keyed: the same key must always give the same shape)
    fn rt_cohq(&mut self, key: &str, n: usize, l: TmId, r: TmId) -> R<TmId> {
        self.rt_cohq_x(key, n, l, r, &[])
    }

    /// rt_cohq whose context also has the given variables (≡ hypotheses that
    /// contract variables of the type, so that the context contracts)
    fn rt_cohq_x(&mut self, key: &str, n: usize, l: TmId, r: TmId, extra: &[TmId]) -> R<TmId> {
        let key = format!("{}_{}", key, n);
        // the head is over all free variables of l and r, in creation order
        let mut vs = vec![];
        let t = self.infer(l)?;
        let ty = self.st.ty(Ty::Eqv(t, l, r));
        self.st.vars_in_ty(ty, &mut vs);
        for &x in extra {
            if let Tm::Var(v) = self.st.tmd(x).clone() { vs.push(v); }
        }
        let mut all: Vec<VarId> = vec![];
        let mut stack = vs.clone();
        while let Some(v) = stack.pop() {
            if all.contains(&v) { continue; }
            all.push(v);
            let vt = self.st.vars[v as usize].ty;
            let mut ws = vec![];
            self.st.vars_in_ty(vt, &mut ws);
            stack.extend(ws);
        }
        all.sort();
        let hd = if let Some(&h) = self.cone_heads.get(&key) { h } else {
            let map: HashMap<VarId, TmId> = all.iter().enumerate().map(|(i, &v)| (v, self.st.lvl(i as u32))).collect();
            let mut memo = HashMap::new();
            let mut es = vec![];
            for &v in &all {
                let vt = self.st.vars[v as usize].ty;
                let lt = self.st.subst_ty(vt, &map, &mut memo);
                es.push(Entry { ty: lt, marks: Marks::default() });
            }
            let lty = self.st.subst_ty(ty, &map, &mut memo);
            let h = self.mk_head(es, lty, &key);
            self.check_head(h).map_err(|e| format!("head {}: {}", key, e))?;
            self.cone_heads.insert(key.clone(), h);
            h
        };
        let args: Vec<TmId> = all.iter().map(|&v| self.st.var(v)).collect();
        self.coh_at(hd, args)
    }

    /// XSXC : XS(e, kb, ks) ≡ XC(ks) ; (ESS ▹ s), ESS : |e⁻¹⁻¹| ≡ |e|, for
    /// ks : mv(s; e⁻¹, kb) ≡ s₂
    pub(crate) fn rt_xsxc(&mut self, e: TmId, kb: TmId, ks: TmId) -> R<TmId> {
        let n = self.rt_n_of_move(e)?;
        let hd = self.rt_head(&format!("rt_xsxc{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let f2 = gn.v(ck, "f2", mt);
            let f = gn.v(ck, "f", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f2, f));
            let e = gn.v(ck, "e", t);
            let g = gn.v(ck, "g", mt);
            let (g2, kb) = ck.abc_kv(gn, mt, g, "g");
            let st = ck.st.arr(mt, f, g);
            let s = gn.v(ck, "s", st);
            let es = ck.esym1(e)?;
            let st2 = ck.st.arr(mt, f2, g2);
            let (_, ks) = ck.abc_mvv(gn, s, es, kb, st2, "s")?;
            let l = ck.abc_xs(e, kb, ks)?;
            let xc = ck.rt_xc(ks)?;
            let ess = { let a = ck.esym1(es)?; ck.coh_abs(a)? };
            let ae = ck.coh_abs(e)?;
            let d = ck.rt_cohq("rt_ess", n, ess, ae)?;
            let w = ck.evcl_at(d, s)?;
            let r = ck.mf_etr(xc, w)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(hd, &[("e", e), ("kg", kb), ("Ks", ks)])
    }

    /// X1I : XC(MVK(s; P, Q)⁻¹ ; ks) ≡ ((s₂ ◃ AC(Q)⁻¹) ; XC(ks)) ; (AC(P) ▹ s)
    pub(crate) fn rt_x1i(&mut self, p: TmId, q: TmId, ks: TmId) -> R<TmId> {
        let p0 = self.eq_ends(p)?.1;
        let n = self.rt_n_of_move(p0)?;
        let hd = self.rt_head(&format!("rt_x1i{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let f = gn.v(ck, "f", mt);
            let (f2, kk) = ck.abc_kv(gn, mt, f, "K");
            let t = ck.st.ty(Ty::Eqv(mt, f, f2));
            let k2 = gn.v(ck, "Kb", t);
            let pt = ck.st.ty(Ty::Eqv(t, kk, k2));
            let pp = gn.v(ck, "P", pt);
            let g = gn.v(ck, "g", mt);
            let (g2, gg) = ck.abc_kv(gn, mt, g, "G");
            let t = ck.st.ty(Ty::Eqv(mt, g, g2));
            let gg2 = gn.v(ck, "Gb", t);
            let qt = ck.st.ty(Ty::Eqv(t, gg, gg2));
            let qq = gn.v(ck, "Q", qt);
            let st = ck.st.arr(mt, f, g);
            let s = gn.v(ck, "s", st);
            let st2 = ck.st.arr(mt, f2, g2);
            let (_, ks) = ck.abc_mvv(gn, s, kk, gg, st2, "s")?;
            let mk = ck.abc_mvk(s, pp, qq)?;
            let mks = ck.mf_esym(mk)?;
            let k0 = ck.mf_etr(mks, ks)?;
            let l = ck.rt_xc(k0)?;
            let (_, _, s2) = ck.eq_ends(ks)?;
            let acq = ck.rt_ac(qq)?;
            let acqs = ck.mf_esym(acq)?;
            let v1 = ck.evcr_at(s2, acqs)?;
            let xc = ck.rt_xc(ks)?;
            let acp = ck.rt_ac(pp)?;
            let v2 = ck.evcl_at(acp, s)?;
            let r0 = ck.mf_etr(v1, xc)?;
            let r = ck.mf_etr(r0, v2)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(hd, &[("P", p), ("Q", q), ("Ks", ks)])
    }

    /// X2 : XC(VCMV(a, b)) ≡ D1 ; (s1′ ◃ XC(b)) ; D2 ; (XC(a) ▹ s2) ; D3
    pub(crate) fn rt_x2(&mut self, a: TmId, b: TmId) -> R<TmId> {
        let (_, ml, _) = self.eq_ends(a)?;
        let Tm::Coh(_, ma) = self.st.tmd(ml).clone() else { return Err("X2".into()) };
        let n = self.rt_n_of_move(ma[ma.len() - 5])?;
        let hd = self.rt_head(&format!("rt_x2{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let f = gn.v(ck, "f", mt);
            let (f2, kf) = ck.abc_kv(gn, mt, f, "f");
            let h = gn.v(ck, "h", mt);
            let (h2, km) = ck.abc_kv(gn, mt, h, "h");
            let t1 = ck.st.arr(mt, f, h);
            let s1 = gn.v(ck, "s1", t1);
            let t1p = ck.st.arr(mt, f2, h2);
            let (s1p, ka) = ck.abc_mvv(gn, s1, kf, km, t1p, "a")?;
            let g = gn.v(ck, "g", mt);
            let (g2, kg) = ck.abc_kv(gn, mt, g, "g");
            let t2 = ck.st.arr(mt, h, g);
            let s2 = gn.v(ck, "s2", t2);
            let t2p = ck.st.arr(mt, h2, g2);
            let (s2p, kb) = ck.abc_mvv(gn, s2, km, kg, t2p, "b")?;
            let v = ck.abc_vcmv(ka, kb)?;
            let l = ck.rt_xc(v)?;
            let ab = |ck: &mut Checker, x: TmId| -> R<TmId> { let e = ck.esym1(x)?; ck.coh_abs(e) };
            let (af, am, ag) = (ab(ck, kf)?, ab(ck, km)?, ab(ck, kg)?);
            let xb = ck.rt_xc(kb)?;
            let xa = ck.rt_xc(ka)?;
            let w1 = ck.evcr_at(s1p, xb)?;
            let w2 = ck.evcl_at(xa, s2)?;
            let d1l = { let x = ck.vc(s1p, s2p)?; ck.comp(x, ag)? };
            let d1r = { let x = ck.comp(s2p, ag)?; ck.comp(s1p, x)? };
            let d1 = ck.rt_cohq("rt_x2d1", n, d1l, d1r)?;
            let d2l = { let x = ck.comp(am, s2)?; ck.comp(s1p, x)? };
            let d2r = { let x = ck.comp(s1p, am)?; ck.comp(x, s2)? };
            let d2 = ck.rt_cohq("rt_x2d2", n, d2l, d2r)?;
            let d3l = { let x = ck.comp(af, s1)?; ck.comp(x, s2)? };
            let d3r = { let x = ck.vc(s1, s2)?; ck.comp(af, x)? };
            let d3 = ck.rt_cohq("rt_x2d3", n, d3l, d3r)?;
            let r = ck.mf_chain(vec![d1, w1, d2, w2, d3])?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(hd, &[("Ka", a), ("Kb", b)])
    }

    fn rt_n_of_eq(&mut self, k: TmId) -> R<usize> {
        let (mt, _, _) = self.eq_ends(k)?;
        let (ins, _) = self.io(mt)?;
        Ok(ins.len())
    }

    /// X ; Y ≡ X ; Y2 from S : Y ≡ Y2 (≡'s between maps over n inputs)
    pub(crate) fn rt_etrcr(&mut self, x: TmId, sy: TmId) -> R<TmId> {
        let n = self.rt_n_of_eq(x)?;
        let hd = self.rt_head(&format!("rt_etrcr{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let a = gn.v(ck, "a", mt);
            let (b, x) = ck.abc_kv(gn, mt, a, "x");
            let c = gn.v(ck, "c", mt);
            let t = ck.st.ty(Ty::Eqv(mt, b, c));
            let y = gn.v(ck, "Y", t);
            let y2 = gn.v(ck, "Y2", t);
            let st = ck.st.ty(Ty::Eqv(t, y, y2));
            gn.v(ck, "S", st);
            let l = ck.mf_etr(x, y)?;
            let r = ck.mf_etr(x, y2)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(hd, &[("kx", x), ("S", sy)])
    }

    /// X ; Y ≡ X2 ; Y from S : X ≡ X2
    pub(crate) fn rt_etrcl(&mut self, sx: TmId, y: TmId) -> R<TmId> {
        let n = self.rt_n_of_eq(y)?;
        let hd = self.rt_head(&format!("rt_etrcl{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let a = gn.v(ck, "a", mt);
            let b = gn.v(ck, "b", mt);
            let t = ck.st.ty(Ty::Eqv(mt, a, b));
            let x = gn.v(ck, "X", t);
            let x2 = gn.v(ck, "X2", t);
            let st = ck.st.ty(Ty::Eqv(t, x, x2));
            gn.v(ck, "S", st);
            let (_, y) = ck.abc_kv(gn, mt, b, "y");
            let l = ck.mf_etr(x, y)?;
            let r = ck.mf_etr(x2, y)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(hd, &[("S", sx), ("ky", y)])
    }

    /// WRS : (za ; v) ▹ h ≡ (za ▹ h) ; (v ▹ h)   (mf_wr)
    pub(crate) fn rt_wrs(&mut self, za: TmId, v: TmId, h: TmId) -> R<TmId> {
        let hd = self.rt_head("rt_wrs", &mut |ck, gn| {
            let s = ck.st.star;
            let x = gn.v(ck, "x", s);
            let y = gn.v(ck, "y", s);
            let ut = ck.st.arr(s, x, y);
            let u = gn.v(ck, "u", ut);
            let u2 = gn.v(ck, "u2", ut);
            let t = ck.st.ty(Ty::Eqv(ut, u, u2));
            let a = gn.v(ck, "A", t);
            let u3 = gn.v(ck, "u3", ut);
            let t = ck.st.ty(Ty::Eqv(ut, u2, u3));
            let b = gn.v(ck, "B", t);
            let z = gn.v(ck, "z", s);
            let ht = ck.st.arr(s, y, z);
            let h = gn.v(ck, "h", ht);
            let ab = ck.mf_etr(a, b)?;
            let l = ck.mf_wr(ab, h)?;
            let wa = ck.mf_wr(a, h)?;
            let wb = ck.mf_wr(b, h)?;
            let r = ck.mf_etr(wa, wb)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(hd, &[("A", za), ("B", v), ("h", h)])
    }

    fn rt_ika_l(&mut self, v: &crate::acbca::IkaCtx, rest: TmId) -> R<TmId> {
        Ok(self.abc_ika_sides(&v.ws, v.jj, v.kk, v.c, v.m, v.p, v.q, v.k0m, v.kp, v.ky, v.k, rest)?.0)
    }

    /// LC : L(REST) ≡ L(REST2) from S : REST ≡ REST2 (IKA's left end)
    fn rt_lc(&mut self, v: &crate::acbca::IkaCtx, s: TmId) -> R<TmId> {
        let kys = self.esym1(v.ky)?;
        let kf4 = self.ept_at(kys, v.p)?;
        let reo = self.reo_pub(&v.ws, [v.jj, v.kk, v.c], v.p, v.q, v.m)?;
        let kf5 = self.esym1(reo)?;
        let e6 = self.ept_at(v.k0m, v.q)?;
        let kf6 = self.esym1(e6)?;
        let (_, ppq, _) = self.eq_ends(v.kp)?;
        let rf = self.refl_any(ppq)?;
        let kfr = self.esym1(v.kp)?;
        let mut c = self.rt_etrcr(kf4, s)?;
        for x in [kf5, kf6, rf, kfr] {
            c = self.rt_etrcr(x, c)?;
        }
        Ok(c)
    }

    /// the IKA-like head (IKA or IKG) at its generic context: (instance at REST, REST, F)
    fn rt_restk(&mut self, kind: u8, gn: &mut crate::grpd::Gen, n: usize) -> R<(RestCtx, TmId, TmId)> {
        if kind == 0 {
            let v = self.abc_ika_ctx(gn, n)?;
            let (r, f) = (v.rest, v.ff);
            Ok((RestCtx::A(v), r, f))
        } else {
            let v = self.abc_ikg_ctx(gn, n)?;
            let (r, f) = (v.rest, v.ff);
            Ok((RestCtx::G(v), r, f))
        }
    }
    fn rt_rest_inst(&mut self, v: &RestCtx, rest: TmId) -> R<TmId> {
        match v { RestCtx::A(x) => self.abc_ika_inst(x, rest), RestCtx::G(x) => self.abc_ikg_inst(x, rest) }
    }

    /// IKAC : H(REST) ≡ LC(S) ; H(REST2) ; (X⁻¹ ◃ S)⁻¹, for H = IKA or IKG, whose
    /// left end is p₁ ; (… ; (p₅ ; REST)) and right end X⁻¹ ; REST
    pub(crate) fn rt_ikac(&mut self, ika: TmId, s: TmId) -> R<TmId> {
        let kind: u8 = if self.abc_hname(ika).map(|x| x.starts_with("abc_ikg")).unwrap_or(false) { 1 } else { 0 };
        let Tm::Coh(_, a) = self.st.tmd(ika).clone() else { return Err("IKAC: not IKA".into()) };
        let nws = a.len() - if kind == 0 { 16 } else { 20 };
        let hd = self.rt_head(&format!("rt_ikac{}_{}", kind, nws), &mut |ck, gn| {
            let (v, rest, _) = ck.rt_restk(kind, gn, nws)?;
            let rt = ck.infer(rest)?;
            let r2 = gn.v(ck, "REST2", rt);
            let st = ck.st.ty(Ty::Eqv(rt, rest, r2));
            let sv = gn.v(ck, "S", st);
            let i1 = ck.rt_rest_inst(&v, rest)?;
            let i2 = ck.rt_rest_inst(&v, r2)?;
            let (_, l1, rr) = ck.eq_ends(i1)?;
            let mut pre = vec![];
            let mut t = l1;
            for _ in 0..5 { let (x, y) = ck.etr_parts(t)?; pre.push(x); t = y; }
            let mut lc = sv;
            for &x in pre.iter().rev() { lc = ck.rt_etrcr(x, lc)?; }
            let (xs, _) = ck.etr_parts(rr)?;
            let kc = ck.rt_etrcr(xs, sv)?;
            let kcs = ck.mf_esym(kc)?;
            let r = ck.mf_chain(vec![lc, i2, kcs])?;
            ck.eqv_of(i1, r)
        })?;
        self.rt_inst_prefix(hd, &a, &[("S", s)])
    }

    /// IKAN : H(REST ; Y) ≡ A1 ; (H(REST) ; Y) ; A2 (A's: regroupings)
    pub(crate) fn rt_ikan(&mut self, ika: TmId, y: TmId) -> R<TmId> {
        let kind: u8 = if self.abc_hname(ika).map(|x| x.starts_with("abc_ikg")).unwrap_or(false) { 1 } else { 0 };
        let Tm::Coh(_, a) = self.st.tmd(ika).clone() else { return Err("IKAN: not IKA".into()) };
        let nws = a.len() - if kind == 0 { 16 } else { 20 };
        let hd = self.rt_head(&format!("rt_ikan{}_{}", kind, nws), &mut |ck, gn| {
            let (v, rest, ff) = ck.rt_restk(kind, gn, nws)?;
            let mt = { let (_, _, f) = ck.eq_ends(rest)?; ck.infer(f)? };
            let (_, yy) = ck.abc_kv(gn, mt, ff, "Y");
            let ry = ck.mf_etr(rest, yy)?;
            let l = ck.rt_rest_inst(&v, ry)?;
            let i1 = ck.rt_rest_inst(&v, rest)?;
            let c = ck.rt_etrcl(i1, yy)?;
            let (_, l1, _) = ck.eq_ends(l)?;
            let (_, il, ir) = ck.eq_ends(i1)?;
            let ilr = ck.mf_etr(il, yy)?;
            let a1 = ck.rt_cohq(&format!("rt_ikan_a1_{}", kind), nws, l1, ilr)?;
            let irr = ck.mf_etr(ir, yy)?;
            let (_, _, lr) = ck.eq_ends(l)?;
            let a2 = ck.rt_cohq(&format!("rt_ikan_a2_{}", kind), nws, irr, lr)?;
            let r = ck.mf_chain(vec![a1, c, a2])?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst_prefix(hd, &a, &[("kY", y)])
    }

    /// REG : a ; (b ; (x ; y)) ≡ (a ; (b ; x)) ; y, a regrouping coherence
    pub(crate) fn rt_reg4(&mut self, a: TmId, b: TmId, x: TmId, y: TmId) -> R<TmId> {
        let n = self.rt_n_of_eq(a)?;
        let hd = self.rt_head(&format!("rt_reg4_{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let f0 = gn.v(ck, "f0", mt);
            let (f1, a) = ck.abc_kv(gn, mt, f0, "a");
            let (f2, b) = ck.abc_kv(gn, mt, f1, "b");
            let (f3, x) = ck.abc_kv(gn, mt, f2, "x");
            let (_, y) = ck.abc_kv(gn, mt, f3, "y");
            let xy = ck.mf_etr(x, y)?;
            let bxy = ck.mf_etr(b, xy)?;
            let l = ck.mf_etr(a, bxy)?;
            let bx = ck.mf_etr(b, x)?;
            let abx = ck.mf_etr(a, bx)?;
            let r = ck.mf_etr(abx, y)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(hd, &[("ka", a), ("kb", b), ("kx", x), ("ky", y)])
    }

    /// IKA(REST_A) ≡ … ; (IKA(REST_hp) ; w) ; …, for REST_A = a ; (b ; ((za ; v) ▹ h))
    /// and REST_hp = a ; (b ; (za ▹ h)), w = v ▹ h
    pub(crate) fn rt_ika_y(&mut self, ika_a: TmId, ika_hp: TmId) -> R<TmId> {
        let Tm::Coh(_, aa) = self.st.tmd(ika_a).clone() else { return Err("IKAY".into()) };
        let ra = *aa.last().unwrap();
        let (a, r1) = self.etr_parts(ra)?;
        let (b, x) = self.etr_parts(r1)?;
        let Tm::Coh(_, xa) = self.st.tmd(x).clone() else { return Err("IKAY: wr".into()) };
        let (zv, h) = (xa[4], xa[6]);
        let (za, v) = self.etr_parts(zv)?;
        let wrs = self.rt_wrs(za, v, h).map_err(|e| format!("[WRS] {}", e))?;
        let c1 = self.rt_etrcr(b, wrs).map_err(|e| format!("[ETRCR] {}", e))?;
        let c2 = self.rt_etrcr(a, c1)?;
        let wz = self.mf_wr(za, h)?;
        let w = self.mf_wr(v, h)?;
        let rg = self.rt_reg4(a, b, wz, w).map_err(|e| format!("[REG] {}", e))?;
        let sa = self.mf_etr(c2, rg)?;
        let s1 = self.rt_ikac(ika_a, sa).map_err(|e| format!("[IKAC] {}", e))?;
        let s2 = self.rt_ikan(ika_hp, w).map_err(|e| format!("[IKAN] {}", e))?;
        let _ = s2;
        Ok(s1)
    }

    /// X⁻¹ ≡ X2⁻¹ from S : X ≡ X2 (≡'s between maps over n inputs)
    pub(crate) fn rt_esymc(&mut self, sx: TmId) -> R<TmId> {
        let (_, x, _) = self.eq_ends(sx)?;
        let n = self.rt_n_of_eq(x)?;
        let hd = self.rt_head(&format!("rt_esymc{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let a = gn.v(ck, "a", mt);
            let b = gn.v(ck, "b", mt);
            let t = ck.st.ty(Ty::Eqv(mt, a, b));
            let x = gn.v(ck, "X", t);
            let x2 = gn.v(ck, "X2", t);
            let st = ck.st.ty(Ty::Eqv(t, x, x2));
            gn.v(ck, "S", st);
            let l = ck.esym1(x)?;
            let r = ck.esym1(x2)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(hd, &[("S", sx)])
    }

    /// KFBR : KFB(LK) ≡ (k⁻¹ ◃ (kf3 ◃ (kf2 ◃ WRS))) ; R5 ; (KFB₀ ; w) ; D⁻¹ ; |LK|⁻¹-ish,
    /// w = U⁻¹ ▹ p: KFB is KFB₀ followed by the transport along U, closed by LK
    pub(crate) fn rt_kfbr(&mut self, kfb: TmId) -> R<TmId> {
        let Tm::Coh(_, a) = self.st.tmd(kfb).clone() else { return Err("KFBR: not KFB".into()) };
        let n = a.len() - 22;
        let hd = self.rt_head(&format!("rt_kfbr{}", n), &mut |ck, gn| {
            let v = ck.abc_kfb_ctx(gn, n)?;
            let l = ck.abc_kfb(v.um, v.l, v.p, &v.ws, v.z, v.v, v.beta, v.kap, v.uu, v.ej, v.lk)?;
            let k0 = ck.abc_kfb0(v.um, v.l, v.p, &v.ws, v.z, v.v, v.beta, v.kap)?;
            // the lhs's parts: kap⁻¹ ; (kf3 ; (kf2 ; ((za ; U⁻¹) ▹ p)))
            let (_, lhs, _) = ck.eq_ends(l)?;
            let (ks, r1) = ck.etr_parts(lhs)?;
            let (kf3, r2) = ck.etr_parts(r1)?;
            let (kf2, kf1) = ck.etr_parts(r2)?;
            let Tm::Coh(_, wa) = ck.st.tmd(kf1).clone() else { return Err("KFBR: kf1".into()) };
            let (zu, p) = (wa[4], wa[6]);
            let (za, us) = ck.etr_parts(zu)?;
            let wrs = ck.rt_wrs(za, us, p)?;
            let c = ck.rt_etrcr(kf2, wrs)?;
            let c = ck.rt_etrcr(kf3, c)?;
            let c = ck.rt_etrcr(ks, c)?;
            let wz = ck.mf_wr(za, p)?;
            let w = ck.mf_wr(us, p)?;
            let r5l = { let x = ck.mf_etr(wz, w)?; let x = ck.mf_etr(kf2, x)?; let x = ck.mf_etr(kf3, x)?; ck.mf_etr(ks, x)? };
            let r5r = { let x = ck.mf_etr(kf2, wz)?; let x = ck.mf_etr(kf3, x)?; let x = ck.mf_etr(ks, x)?; ck.mf_etr(x, w)? };
            let r5 = ck.rt_cohq("rt_kfbr_r5", n, r5l, r5r)?;
            let k0w = ck.rt_etrcl(k0, w)?;
            // D : ((U ▹ p) ; ek)⁻¹ ≡ ek⁻¹ ; w
            let up = ck.cone_apl_pub(v.uu, v.p)?;
            let upek = ck.mf_etr(up, v.ek)?;
            let dl = ck.esym1(upek)?;
            let eks = ck.esym1(v.ek)?;
            let dr = ck.mf_etr(eks, w)?;
            let d = ck.rt_cohq("rt_kfbr_d", n, dl, dr)?;
            let ds = ck.mf_esym(d)?;
            let el = ck.rt_esymc(v.lk)?;
            let els = ck.mf_esym(el)?;
            let r = ck.mf_chain(vec![c, r5, k0w, ds, els])?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(hd, &[("v1", a[n + 9]), ("v2", a[n + 11]), ("v3", a[n + 13]), ("beta", a[n + 15]), ("kap", a[n + 17]), ("U", a[n + 19]), ("LK", a[n + 21])])
    }

    /// (e ▹ h) ≡ (e2 ▹ h) from S : e ≡ e2 (mf_wr)
    pub(crate) fn rt_wrc(&mut self, sx: TmId, h: TmId) -> R<TmId> {
        let hd = self.rt_head("rt_wrc", &mut |ck, gn| {
            let s = ck.st.star;
            let x = gn.v(ck, "x", s);
            let y = gn.v(ck, "y", s);
            let ut = ck.st.arr(s, x, y);
            let u = gn.v(ck, "u", ut);
            let v = gn.v(ck, "v", ut);
            let t = ck.st.ty(Ty::Eqv(ut, u, v));
            let e = gn.v(ck, "E", t);
            let e2 = gn.v(ck, "E2", t);
            let st = ck.st.ty(Ty::Eqv(t, e, e2));
            gn.v(ck, "S", st);
            let z = gn.v(ck, "z", s);
            let ht = ck.st.arr(s, y, z);
            let h = gn.v(ck, "h", ht);
            let l = ck.mf_wr(e, h)?;
            let r = ck.mf_wr(e2, h)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(hd, &[("S", sx), ("h", h)])
    }

    /// KGBR : KGB(LK) ≡ (t1⁻¹ ◃ (kf3 ◃ (kf2 ◃ WRS))) ; R5 ; (KGB₀ ; w) ; D′, w = U⁻¹ ▹ (p ; θ)
    pub(crate) fn rt_kgbr(&mut self, kgb: TmId) -> R<TmId> {
        let Tm::Coh(_, a) = self.st.tmd(kgb).clone() else { return Err("KGBR: not KGB".into()) };
        let n = a.len() - 26;
        let hd = self.rt_head(&format!("rt_kgbr{}", n), &mut |ck, gn| {
            let v = ck.abc_kgb_ctx(gn, n)?;
            let l = ck.abc_kgb(v.um, v.l, v.p, v.th, &v.ws, v.z, v.el, v.beta, v.kap, v.uu, v.ej, v.lk, v.unit, v.betap, v.tk, v.ev, v.he)?;
            let k0 = ck.abc_kgb0(v.um, v.l, v.p, v.th, &v.ws, v.z, v.el, v.beta, v.kap, v.unit, v.betap, v.tk, v.ev, v.he)?;
            let (_, lhs, rhs) = ck.eq_ends(l)?;
            let (ts, r1) = ck.etr_parts(lhs)?;
            let (kf3, r2) = ck.etr_parts(r1)?;
            let (kf2, kf1) = ck.etr_parts(r2)?;
            let Tm::Coh(_, wa) = ck.st.tmd(kf1).clone() else { return Err("KGBR: kf1".into()) };
            let (zu, pth) = (wa[4], wa[6]);
            let (za, us) = ck.etr_parts(zu)?;
            let wrs = ck.rt_wrs(za, us, pth)?;
            let c = ck.rt_etrcr(kf2, wrs)?;
            let c = ck.rt_etrcr(kf3, c)?;
            let c = ck.rt_etrcr(ts, c)?;
            let wz = ck.mf_wr(za, pth)?;
            let w = ck.mf_wr(us, pth)?;
            let r5l = { let x = ck.mf_etr(wz, w)?; let x = ck.mf_etr(kf2, x)?; let x = ck.mf_etr(kf3, x)?; ck.mf_etr(ts, x)? };
            let r5r = { let x = ck.mf_etr(kf2, wz)?; let x = ck.mf_etr(kf3, x)?; let x = ck.mf_etr(ts, x)?; ck.mf_etr(x, w)? };
            let r5 = ck.rt_cohq_x("rt_kgbr_r5", n, r5l, r5r, &[v.tk, v.he])?;
            let k0w = ck.rt_etrcl(k0, w)?;
            // D′ : (KGB₀'s rhs) ; w ≡ ((((U ▹ p) ; ek) ▹ θ)⁻¹ ; as(S, p, θ)), then LK
            let (_, _, k0r) = ck.eq_ends(k0)?;
            let dl = ck.mf_etr(k0r, w)?;
            let up = ck.cone_apl_pub(v.uu, v.p)?;
            let upek = ck.mf_etr(up, v.ek)?;
            let (wjs, asp) = ck.etr_parts(rhs)?;
            let wj2 = ck.mf_wr(upek, v.th)?;
            let wj2s = ck.esym1(wj2)?;
            let dr = ck.mf_etr(wj2s, asp)?;
            let d = ck.rt_cohq_x("rt_kgbr_d", n, dl, dr, &[v.tk, v.he])?;
            let _ = wjs;
            let wc = ck.rt_wrc(v.lk, v.th)?;
            let wcs = ck.rt_esymc(wc)?;
            let e = ck.rt_etrcl(wcs, asp)?;
            let es = ck.mf_esym(e)?;
            let r = ck.mf_chain(vec![c, r5, k0w, d, es])?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst_prefix(hd, &a, &[])
    }

    /// GEN: l ≡ r by one coherence over the given atoms. Each atom (in
    /// dependency order) becomes a fresh variable whose type is the atom's
    /// type with the earlier atoms abstracted; l and r are abstracted the same
    /// way, and the head is over every free variable left, the atom variables
    /// included (an atom that is an ≡ is a hypothesis that may contract a
    /// variable end). The kernel checks the head; the result is its instance
    /// at the atoms, checked to have type l ≡ r. Heads are cached by shape.
    pub(crate) fn rt_gen(&mut self, l: TmId, r: TmId, atoms: &[(&str, TmId)]) -> R<TmId> {
        self.rt_gen_k(None, l, r, atoms)
    }

    /// GEN with a key: the head is built at the first instance and later
    /// instances are matched against it by the atoms' names, so an instance
    /// whose atoms coincide (two objects equal) still uses the general head
    pub(crate) fn rt_gen_k(&mut self, key: Option<&str>, l: TmId, r: TmId, atoms: &[(&str, TmId)]) -> R<TmId> {
        // atoms ordered by their raw types first; if that head is refused,
        // by their types as abstracted (an atom inside another doesn't count)
        match self.rt_gen_k_in(key, l, r, atoms, false) {
            Ok(x) => Ok(x),
            Err(e) => self.rt_gen_k_in(key, l, r, atoms, true).map_err(|e2| if std::env::var("KGEN_DEBUG").is_ok() { format!("{} / abstracted order: {}", e, e2) } else { e }),
        }
    }

    fn rt_gen_k_in(&mut self, key: Option<&str>, l: TmId, r: TmId, atoms: &[(&str, TmId)], abs_order: bool) -> R<TmId> {
        if let Some(k) = key {
            if let Some(&h) = self.cone_heads.get(&format!("rt_genk_{}", k)) {
                // reuse the general head when it matches; otherwise build afresh
                match self.rt_inst(h, atoms) {
                    Ok(res) => {
                        let (_, l2, r2) = self.eq_ends(res)?;
                        if l2 == l && r2 == r { return Ok(res); }
                        if std::env::var("KGEN_DEBUG").is_ok() { eprintln!("GEN reuse {}: ends differ {} {}", k, l2 == l, r2 == r); }
                    }
                    Err(e) => if std::env::var("KGEN_DEBUG").is_ok() { eprintln!("GEN reuse {}: {}", k, e.chars().take(600).collect::<String>()); }
                }
                return self.rt_gen_k_in(None, l, r, atoms, abs_order);
            }
        }
        // order the atoms so that each comes after the atoms in its type
        // (stable: ties keep the given order)
        // '+' atoms (≡'s) bring their two ends as forced atoms first
        let mut ext: Vec<(String, TmId)> = vec![];
        let nfree0 = ext.len();
        // '+' : an ≡ with its ends forced (ends that are comp(…) are recomputed
        // by whiskerings, so they stay); '*' : a move cell ks : mv(s; kf, kg) ≡ s₂
        // with s, s₂ and '+' kf, kg forced
        let mut plus = |ck: &mut Checker, ext: &mut Vec<(String, TmId)>, rest: &str, a: TmId| -> R<()> {
            let (_, x, y) = ck.eq_ends(a)?;
            for (k, e) in [("s", x), ("t", y)] {
                if matches!(ck.st.tmd(e), Tm::Coh(..)) && !ck.abc_hname(e).map(|h| h == "comp").unwrap_or(false) { ext.push((format!("!{}_{}", rest, k), e)); }
            }
            ext.push((format!("!{}", rest), a));
            Ok(())
        };
        for &(nm, a) in atoms {
            if let Some(rest) = nm.strip_prefix('+') {
                plus(self, &mut ext, rest, a)?;
            } else if let Some(rest) = nm.strip_prefix('*') {
                let (_, mvl, s2) = self.eq_ends(a)?;
                let Tm::Coh(_, ma) = self.st.tmd(mvl).clone() else { return Err("GEN: '*' wants a move cell".into()) };
                let n = ma.len();
                plus(self, &mut ext, &format!("{}_kf", rest), ma[n - 5])?;
                plus(self, &mut ext, &format!("{}_kg", rest), ma[n - 2])?;
                if matches!(self.st.tmd(ma[n - 1]), Tm::Coh(..)) { ext.push((format!("!{}_s", rest), ma[n - 1])); }
                if matches!(self.st.tmd(s2), Tm::Coh(..)) { ext.push((format!("!{}_s2", rest), s2)); }
                ext.push((format!("!{}", rest), a));
            } else {
                ext.push((nm.to_string(), a));
            }
        }
        // a Var atom given by the caller takes the caller's place
        let given: Vec<TmId> = atoms.iter().map(|x| x.1).collect();
        let ext: Vec<(String, TmId)> = {
            let mut out: Vec<(String, TmId)> = vec![];
            let nfree = nfree0;
            for (i, x) in ext.iter().enumerate() {
                if i < nfree && given.contains(&x.1) { continue; }
                out.push(x.clone());
            }
            out
        };
        let mut uniq: Vec<(&str, TmId)> = vec![];
        for (nm, a) in ext.iter().map(|(n, a)| (n.as_str(), *a)) {
            if uniq.iter().any(|x| x.1 == a) { continue; }
            // a coherence instance (comp, whiskering, etr, a local head) is
            // recomputed by inference from its parts, so it is abstracted only
            // when forced (name starting with '!'): then its parts must not be
            // recomposed elsewhere
            if matches!(self.st.tmd(a), Tm::Coh(..)) && !nm.starts_with('!') { continue; }
            uniq.push((nm, a));
        }
        let n = uniq.len();
        let tys: Vec<TyId> = uniq.iter().map(|x| self.infer(x.1)).collect::<R<Vec<_>>>()?;
        let dummy = { let st = self.st.star; let v = self.st.fresh_var("_occ", st, Marks::default()); self.st.var(v) };
        let mut dep = vec![vec![false; n]; n];
        // j occurs in i's type outside the other atoms (as it will after
        // abstraction)
        let dummy2 = { let st = self.st.star; let v = self.st.fresh_var("_occ2", st, Marks::default()); self.st.var(v) };
        for j in 0..n {
            let mut seed1: HashMap<(TmId, u32), TmId> = HashMap::new();
            if abs_order { for k in 0..n { if k != j { seed1.insert((uniq[k].1, 0), dummy2); } } }
            let mut seed2 = seed1.clone();
            seed2.insert((uniq[j].1, 0), dummy);
            for i in 0..n {
                if i == j { continue; }
                let mut memo = seed1.clone();
                let t1 = self.st.map_ty(tys[i], 0, &mut |_, _, _| None, &mut memo);
                let mut memo = seed2.clone();
                let t2 = self.st.map_ty(tys[i], 0, &mut |_, _, _| None, &mut memo);
                if t2 != t1 { dep[i][j] = true; }
            }
        }
        let mut done = vec![false; n];
        let mut order: Vec<(&str, TmId)> = vec![];
        while order.len() < n {
            let i = (0..n).find(|&i| !done[i] && (0..n).all(|j| done[j] || !dep[i][j])).ok_or("GEN: atoms depend on each other in a cycle")?;
            done[i] = true;
            order.push(uniq[i]);
        }
        let atoms = &order[..];
        let mut seed: HashMap<(TmId, u32), TmId> = HashMap::new();
        let mut avs: Vec<VarId> = vec![];
        let mut sub: HashMap<VarId, TmId> = HashMap::new();
        let mut vname: HashMap<VarId, String> = HashMap::new();
        for &(nm, a) in atoms {
            // an atom equal to an earlier one is the same variable
            if seed.contains_key(&(a, 0)) { continue; }
            // an original variable keeps its name (it may occur inside a
            // signature, where nothing is renamed); it only takes its place
            // ('%': rename it anyway; the caller vouches that it occurs only
            // inside other atoms and in the statement)
            if let Tm::Var(v) = self.st.tmd(a).clone() { if !nm.starts_with('%') { avs.push(v); vname.insert(v, nm.to_string()); continue; } }
            let at = self.infer(a).map_err(|e| format!("GEN: atom {}: {}", nm, e))?;
            let mut memo = seed.clone();
            let atab = self.st.map_ty(at, 0, &mut |_, _, _| None, &mut memo);
            if std::env::var("KGEN_DEBUG").is_ok() {
                let bad = match self.st.tyd(atab).clone() {
                    Ty::Eqv(t, x, y) | Ty::Arr(t, x, y) => {
                        let tx = self.infer(x); let ty_ = self.infer(y);
                        match (tx, ty_) { (Ok(a1), Ok(a2)) => if a1 != t || a2 != t { Some(format!("ends' types differ from {}", self.pp_ty(t).chars().take(200).collect::<String>())) } else { None }, (Err(e), _) | (_, Err(e)) => Some(e) }
                    }
                    _ => None,
                };
                if let Some(e) = bad { eprintln!("GEN atom {} has an ill-formed abstracted type: {}", nm, e.chars().take(400).collect::<String>()); }
            }
            let v = self.st.fresh_var(nm, atab, Marks::default());
            let vt = self.st.var(v);
            seed.insert((a, 0), vt); if std::env::var("KGEN_DEEP").is_ok() { for k in 1..8u32 { seed.insert((a, k), vt); } }
            avs.push(v);
            sub.insert(v, a);
        }
        if std::env::var("KGEN_DEEP").is_ok() {
            // atoms are closed: replace them under binders too (inside signatures)
            let s0: Vec<((TmId, u32), TmId)> = seed.iter().map(|(k, v)| (*k, *v)).collect();
            for ((a, d), v) in s0 { if d == 0 { for k in 1..8u32 { seed.entry((a, k)).or_insert(v); } } }
        }
        let mut memo = seed.clone();
        let la = self.st.map_tm(l, 0, &mut |_, _, _| None, &mut memo);
        let ra = self.st.map_tm(r, 0, &mut |_, _, _| None, &mut memo);
        let t = match self.infer(la) {
            Ok(t) => t,
            Err(e) => {
                if std::env::var("KGEN_ABS").is_ok() {
                    for &v in &avs { let ty = self.st.vars[v as usize].ty; eprintln!("GENABS {} : {}", vname.get(&v).cloned().unwrap_or_else(|| self.st.vars[v as usize].name.clone()), self.pp_ty(ty).chars().take(300).collect::<String>()); }
                    eprintln!("GENABS lhs = {}", self.pp(la).chars().take(1500).collect::<String>());
                }
                return Err(format!("GEN: abstracted lhs: {}", e));
            }
        };
        let ty = self.st.ty(Ty::Eqv(t, la, ra));
        let mut vs = vec![];
        self.st.vars_in_ty(ty, &mut vs);
        // an object atom that neither end mentions, nor the type of another
        // atom that is kept, is left out (its entry would be unused)
        let star = self.st.star;
        let avs: Vec<VarId> = {
            let mut used: Vec<VarId> = vec![];
            let mut stack: Vec<VarId> = vs.clone();
            stack.extend(avs.iter().copied().filter(|v| self.st.vars[*v as usize].ty != star));
            while let Some(v) = stack.pop() {
                if used.contains(&v) { continue; }
                used.push(v);
                let mut ws = vec![]; let vt = self.st.vars[v as usize].ty; self.st.vars_in_ty(vt, &mut ws); stack.extend(ws);
            }
            avs.iter().copied().filter(|v| self.st.vars[*v as usize].ty != star || used.contains(v)).collect()
        };
        vs.extend(avs.iter().copied());
        let mut all: Vec<VarId> = vec![];
        let mut stack = vs.clone();
        while let Some(v) = stack.pop() {
            if all.contains(&v) { continue; }
            all.push(v);
            let vt = self.st.vars[v as usize].ty;
            let mut ws = vec![];
            self.st.vars_in_ty(vt, &mut ws);
            stack.extend(ws);
        }
        // the other free variables first (by creation), then the atoms in the
        // given order (callers list them in pasting order)
        let mut rest: Vec<VarId> = all.iter().copied().filter(|v| !avs.contains(v)).collect();
        rest.sort();
        rest.extend(avs.iter().copied());
        // stable topological order: a variable after the variables of its type
        let all = {
            let mut out: Vec<VarId> = vec![];
            let mut left = rest.clone();
            while !left.is_empty() {
                let k = (0..left.len()).find(|&k| {
                    let mut ws = vec![];
                    let vt = self.st.vars[left[k] as usize].ty;
                    self.st.vars_in_ty(vt, &mut ws);
                    ws.iter().all(|w| out.contains(w) || !left.contains(w))
                }).ok_or("GEN: variables depend on each other in a cycle")?;
                out.push(left.remove(k));
            }
            out
        };
        // objects placed lazily, just before the first entry that needs them,
        // so that what is left after contraction can be in pasting order
        // (a chain W → L → B with B declared before L); tried when the
        // given order is not a pasting context
        let lazy = |ck: &mut Checker, all: &[VarId]| -> Vec<VarId> {
            let star = ck.st.star;
            let mut out: Vec<VarId> = vec![];
            fn place(ck: &mut Checker, v: VarId, all: &[VarId], out: &mut Vec<VarId>) {
                if out.contains(&v) { return; }
                let t = ck.st.vars[v as usize].ty;
                let mut ws = vec![]; ck.st.vars_in_ty(t, &mut ws);
                for w in ws { if all.contains(&w) { place(ck, w, all, out); } }
                if !out.contains(&v) { out.push(v); }
            }
            for &v in all { if ck.st.vars[v as usize].ty != star { place(ck, v, all, &mut out); } }
            for &v in all { if !out.contains(&v) { out.push(v); } }
            out
        };
        let first = match self.genk_head(&all, ty, &vname) {
            Err(e) if e.contains("pasting context") => {
                let all3 = lazy(self, &all);
                if all3 != all { match self.genk_head(&all3, ty, &vname) { Ok(h) => Ok((h, all3)), Err(e3) => Err(format!("{} / objects placed lazily: {}", e, e3)) } } else { Err(e) }
            }
            Ok(h) => Ok((h, all.clone())),
            Err(e) => Err(e),
        };
        let (hd, all, orig) = match first {
            Ok((h, a)) => (h, a.clone(), a.iter().map(|&v| (v, v)).collect::<HashMap<VarId, VarId>>()),
            Err(e) => match self.gen_linearize(&all, ty, &vname) {
                Some((all2, ty2, orig, names2)) => {
                    let h = self.genk_head(&all2, ty2, &names2).map_err(|e2| format!("{} / named apart: {}", e, e2))?;
                    (h, all2, orig)
                }
                None => return Err(e),
            },
        };
        if let Some(k) = key { self.cone_heads.insert(format!("rt_genk_{}", k), hd); }
        let args: Vec<TmId> = all.iter().map(|&v| { let o = orig[&v]; sub.get(&o).copied().unwrap_or_else(|| self.st.var(o)) }).collect();
        let res = self.coh_at(hd, args)?;
        let (_, l2, r2) = self.eq_ends(res)?;
        if l2 != l || r2 != r { return Err("GEN: instance has the wrong ends".into()); }
        Ok(res)
    }

    /// GEN's linearization ("copies named apart", `one-pasting-rule.md` §1,
    /// in the elaborator): when an object X stands at two inputs of one
    /// multimap entry, X and the entries over X alone (its points and the
    /// cells between them) get one copy per occurrence, entry types are
    /// re-inferred with the copies unified wherever typing forces it, and
    /// each class becomes its own variable. Returns the new variables (in
    /// context order), the statement, each new variable's original, and
    /// names; None when nothing is to be named apart or the copies collapse.
    /// The kernel checks the head over the new context as any other; the
    /// instance sets every copy to its original.
    fn gen_linearize(&mut self, all: &[VarId], ty: TyId, vname: &HashMap<VarId, String>) -> Option<(Vec<VarId>, TyId, HashMap<VarId, VarId>, HashMap<VarId, String>)> {
        let dbg = std::env::var("KGEN_DEBUG").is_ok();
        let star = self.st.star;
        let nm = |ck: &Checker, v: VarId| vname.get(&v).cloned().unwrap_or_else(|| ck.st.vars[v as usize].name.clone());
        // objects at two inputs of one multimap entry
        let mut dset: Vec<VarId> = vec![];
        for &v in all {
            let mut t = self.st.vars[v as usize].ty;
            loop {
                if t == star { break; }
                if let Some((ins, _)) = self.op_parts(t) {
                    for (k, &x) in ins.iter().enumerate() {
                        if let Tm::Var(xv) = self.st.tmd(x).clone() {
                            if ins[..k].contains(&x) && all.contains(&xv) && self.st.vars[xv as usize].ty == star && !dset.contains(&xv) { dset.push(xv); }
                        }
                    }
                    break;
                }
                match self.st.tyd(t).clone() {
                    Ty::Arr(b, _, _) | Ty::Gap(_, b, _, _) | Ty::Eqv(b, _, _) => t = b,
                    _ => break,
                }
            }
        }
        if dset.is_empty() { return None; }
        // the entries over the copied objects alone
        for &v in all {
            if dset.contains(&v) { continue; }
            let t = self.st.vars[v as usize].ty;
            if t == star { continue; }
            let mut ws = vec![];
            self.st.vars_in_ty(t, &mut ws);
            if !ws.is_empty() && ws.iter().all(|w| dset.contains(w)) { dset.push(v); }
        }
        let dorder: Vec<VarId> = all.iter().copied().filter(|v| dset.contains(v)).collect();
        if dbg { eprintln!("GEN linearize: copying {:?}", dorder.iter().map(|&v| nm(self, v)).collect::<Vec<_>>()); }
        self.lin = Some(crate::check::LinUf::default());
        self.lin_memo.clear();
        let r = self.gen_lin_inner(all, ty, &dorder, &nm);
        self.lin = None;
        self.lin_memo.clear();
        match r {
            Ok(x) => x,
            Err(e) => { if dbg { eprintln!("GEN linearize: {}", e.chars().take(600).collect::<String>()); } None }
        }
    }

    fn gen_lin_inner(&mut self, all: &[VarId], ty: TyId, dorder: &[VarId], nm: &dyn Fn(&Checker, VarId) -> String) -> R<Option<(Vec<VarId>, TyId, HashMap<VarId, VarId>, HashMap<VarId, String>)>> {
        let star = self.st.star;
        // (has a copied variable, has an entry that fixes the copies)
        fn scan(ck: &Checker, t: TmId, d: &[VarId], memo: &mut HashMap<TmId, (bool, bool)>) -> (bool, bool) {
            if let Some(&r) = memo.get(&t) { return r; }
            let r = match ck.st.tmd(t).clone() {
                Tm::Var(v) => (d.contains(&v), !d.contains(&v) && ck.st.vars[v as usize].ty != ck.st.star),
                Tm::Coh(_, a) | Tm::MM(_, a) => a.iter().fold((false, false), |acc, &x| { let (p, q) = scan(ck, x, d, memo); (acc.0 || p, acc.1 || q) }),
                _ => (false, true),
            };
            memo.insert(t, r);
            r
        }
        struct Tg { newv: HashMap<VarId, TmId>, anch: HashMap<TmId, TmId>, sc: HashMap<TmId, (bool, bool)> }
        fn tag_tm(ck: &mut Checker, t: TmId, d: &[VarId], g: &mut Tg) -> R<TmId> {
            let (hd, an) = scan(ck, t, d, &mut g.sc);
            match ck.st.tmd(t).clone() {
                Tm::Var(v) => {
                    if d.contains(&v) {
                        let vt = ck.st.vars[v as usize].ty;
                        let tt = tag_ty(ck, vt, d, g)?;
                        let name = ck.st.vars[v as usize].name.clone();
                        let c = ck.st.fresh_var(&name, tt, Marks::default());
                        ck.lin.as_mut().unwrap().base.insert(c, v);
                        Ok(ck.st.var(c))
                    } else {
                        Ok(g.newv.get(&v).copied().unwrap_or(t))
                    }
                }
                Tm::Coh(h, a) => {
                    if !hd && !an { return Ok(t); }
                    if an { if let Some(&r) = g.anch.get(&t) { return Ok(r); } }
                    let a2 = a.iter().map(|&x| tag_tm(ck, x, d, g)).collect::<R<Vec<_>>>()?;
                    let r = ck.st.tm(Tm::Coh(h, a2));
                    if an { g.anch.insert(t, r); }
                    Ok(r)
                }
                Tm::MM(k, a) => {
                    if !hd && !an { return Ok(t); }
                    if an { if let Some(&r) = g.anch.get(&t) { return Ok(r); } }
                    let a2 = a.iter().map(|&x| tag_tm(ck, x, d, g)).collect::<R<Vec<_>>>()?;
                    let r = ck.st.tm(Tm::MM(k, a2));
                    if an { g.anch.insert(t, r); }
                    Ok(r)
                }
                _ => Err("GEN linearize: a term former it does not read".into()),
            }
        }
        fn tag_ty(ck: &mut Checker, t: TyId, d: &[VarId], g: &mut Tg) -> R<TyId> {
            Ok(match ck.st.tyd(t).clone() {
                Ty::Star => t,
                Ty::Arr(a, s, u) => { let a2 = tag_ty(ck, a, d, g)?; let s2 = tag_tm(ck, s, d, g)?; let u2 = tag_tm(ck, u, d, g)?; ck.st.arr(a2, s2, u2) }
                Ty::Eqv(a, s, u) => { let a2 = tag_ty(ck, a, d, g)?; let s2 = tag_tm(ck, s, d, g)?; let u2 = tag_tm(ck, u, d, g)?; ck.st.ty(Ty::Eqv(a2, s2, u2)) }
                Ty::Gap(k, a, s, u) => { let a2 = tag_ty(ck, a, d, g)?; let s2 = tag_tm(ck, s, d, g)?; let u2 = tag_tm(ck, u, d, g)?; ck.st.ty(Ty::Gap(k, a2, s2, u2)) }
                Ty::Multi(ins, o) => { let i2 = ins.iter().map(|&x| tag_tm(ck, x, d, g)).collect::<R<Vec<_>>>()?; let o2 = tag_tm(ck, o, d, g)?; ck.st.multi(i2, o2) }
            })
        }
        fn check_lin(ck: &mut Checker, t: TyId) -> R<()> {
            match ck.st.tyd(t).clone() {
                Ty::Star | Ty::Multi(..) => Ok(()),
                Ty::Arr(a, s, u) | Ty::Eqv(a, s, u) | Ty::Gap(_, a, s, u) => {
                    check_lin(ck, a)?;
                    for x in [s, u] {
                        let tx = ck.infer(x)?;
                        let ok = ck.lin_unify_ty(tx, a);
                        let m = format!("{} : {} vs {}", ck.pp(x), ck.pp_ty(tx), ck.pp_ty(a));
                        ck.lin_watch("an entry type", m);
                        if !ok { return Err(format!("{} has type {}, expected {}", ck.pp(x), ck.pp_ty(tx), ck.pp_ty(a))); }
                    }
                    Ok(())
                }
            }
        }
        let mut g = Tg { newv: HashMap::new(), anch: HashMap::new(), sc: HashMap::new() };
        let mut mids: Vec<(VarId, VarId, TyId)> = vec![];
        for &v in all {
            if dorder.contains(&v) { continue; }
            let t = self.st.vars[v as usize].ty;
            if t == star { continue; }
            let tt = tag_ty(self, t, dorder, &mut g)?;
            let name = self.st.vars[v as usize].name.clone();
            let nv = self.st.fresh_var(&name, tt, Marks::default());
            g.newv.insert(v, self.st.var(nv));
            mids.push((v, nv, tt));
        }
        let ty2 = tag_ty(self, ty, dorder, &mut g)?;
        for &(_, _, tt) in &mids {
            let mut t = tt;
            loop {
                if t == star { break; }
                if let Some((ins, _)) = self.op_parts(t) {
                    let vs: Vec<VarId> = ins.iter().filter_map(|&x| if let Tm::Var(v) = self.st.tmd(x).clone() { Some(v) } else { None }).filter(|v| self.lin.as_ref().unwrap().base.contains_key(v)).collect();
                    for i in 0..vs.len() { for j in i + 1..vs.len() { let l = self.lin.as_ref().unwrap(); if l.base[&vs[i]] == l.base[&vs[j]] { self.lin.as_mut().unwrap().watch.push((vs[i], vs[j])); } } }
                    break;
                }
                match self.st.tyd(t).clone() { Ty::Arr(b, _, _) | Ty::Gap(_, b, _, _) | Ty::Eqv(b, _, _) => t = b, _ => break }
            }
        }
        for &(_, _, tt) in &mids { check_lin(self, tt)?; }
        check_lin(self, ty2)?;
        // the classes, base by base: a class's variable has its
        // representative's type with the earlier classes put in
        let lin = self.lin.clone().unwrap();
        let mut tags: Vec<VarId> = lin.base.keys().copied().collect();
        tags.sort();
        let mut fin: HashMap<VarId, TmId> = HashMap::new();
        let mut finals: HashMap<VarId, Vec<(VarId, TyId)>> = HashMap::new();
        let mut orig: HashMap<VarId, VarId> = HashMap::new();
        let mut names: HashMap<VarId, String> = HashMap::new();
        let fmap = |ck: &mut Checker, fin: &HashMap<VarId, TmId>, t: TyId| -> TyId {
            let lin = &lin;
            let mut memo = HashMap::new();
            ck.st.map_ty(t, 0, &mut |_, n, _| if let Tm::Var(v) = n { if lin.base.contains_key(v) { fin.get(&lin.find(*v)).copied() } else { fin.get(v).copied() } } else { None }, &mut memo)
        };
        for &d in dorder {
            for &c in tags.iter().filter(|c| lin.base[c] == d) {
                let r = lin.find(c);
                if fin.contains_key(&r) { continue; }
                let rt = self.st.vars[r as usize].ty;
                let ft = fmap(self, &fin, rt);
                let fs = finals.entry(d).or_default();
                let fv = if let Some(&(fv, _)) = fs.iter().find(|x| x.1 == ft && ft != star) { fv } else {
                    let k = fs.len();
                    let name = format!("{}{}", nm(self, d), "′".repeat(k));
                    let fv = self.st.fresh_var(&name, ft, Marks::default());
                    finals.get_mut(&d).unwrap().push((fv, ft));
                    orig.insert(fv, d);
                    names.insert(fv, name);
                    fv
                };
                let ft = self.st.var(fv);
                fin.insert(r, ft);
            }
        }
        if dorder.iter().all(|d| finals.get(d).map(|f| f.len() <= 1).unwrap_or(true)) { return Ok(None); }
        let mut mfin: HashMap<VarId, VarId> = HashMap::new();
        for &(v, nv, tt) in &mids {
            let ft = fmap(self, &fin, tt);
            let fv = self.st.fresh_var(&self.st.vars[v as usize].name.clone(), ft, Marks::default());
            let fvt = self.st.var(fv);
            fin.insert(nv, fvt);
            mfin.insert(v, fv);
            orig.insert(fv, v);
            names.insert(fv, nm(self, v));
        }
        let ty3 = fmap(self, &fin, ty2);
        let mut all2 = vec![];
        for &v in all {
            if dorder.contains(&v) { for &(fv, _) in finals.get(&v).map(|x| x.as_slice()).unwrap_or(&[]) { all2.push(fv); } }
            else if let Some(&fv) = mfin.get(&v) { all2.push(fv); }
            else { all2.push(v); orig.insert(v, v); names.insert(v, nm(self, v)); }
        }
        if std::env::var("KGEN_DEBUG").is_ok() { eprintln!("GEN linearize: named apart into {:?}", all2.iter().map(|v| names[v].clone()).collect::<Vec<_>>()); }
        Ok(Some((all2, ty3, orig, names)))
    }

    /// GEN's head over the variables `all` (in context order) with the
    /// statement `ty`, built once per context and type, and checked
    fn genk_head(&mut self, all: &[VarId], ty: TyId, vname: &HashMap<VarId, String>) -> R<HeadId> {
        let map: HashMap<VarId, TmId> = all.iter().enumerate().map(|(i, &v)| (v, self.st.lvl(i as u32))).collect();
        let mut memo = HashMap::new();
        let mut es = vec![];
        for &v in all {
            let vt = self.st.vars[v as usize].ty;
            let lt = self.st.subst_ty(vt, &map, &mut memo);
            es.push(Entry { ty: lt, marks: Marks::default() });
        }
        let lty = self.st.subst_ty(ty, &map, &mut memo);
        let c = self.st.ctxs.intern(es.clone());
        let skey = format!("rt_gen_{}_{}", c, lty);
        let hd = if let Some(&h) = self.cone_heads.get(&skey) { h } else {
            let h = self.mk_head(es, lty, &skey);
            let names: Vec<String> = all.iter().map(|&v| vname.get(&v).cloned().unwrap_or_else(|| self.st.vars[v as usize].name.clone())).collect();
            if let Err(e) = self.check_head(h) {
                if std::env::var("KGEN_CTX").is_ok() {
                    for (k, &v) in all.iter().enumerate() { let t = self.st.vars[v as usize].ty; eprintln!("  GENCTX {} {} : {}", k, names[k], self.pp_ty(t).chars().take(std::env::var("KGEN_W").ok().and_then(|x| x.parse().ok()).unwrap_or(400)).collect::<String>()); }
                    eprintln!("  GENCTX ⊢ {}", self.pp_ty(ty).chars().take(1500).collect::<String>());
                }
                return Err(format!("GEN head over {:?}: {}", names, e));
            }
            self.head_entry_names.entry(h).or_default().push(names);
            self.cone_heads.insert(skey.clone(), h);
            h
        };
        Ok(hd)
    }

    /// R_Y : kf_A ≡ kf₀ ; (U⁻¹ ▹ p) from KF : kf_A ≡ ej⁻¹, CYM : kf₀ ≡ ek⁻¹ and
    /// LK : ej ≡ (U ▹ p) ; ek (one GEN head, keyed, the same at the instance and
    /// inside heads); `w` is the move U⁻¹ ▹ p as PA has it
    pub(crate) fn rt_ry(&mut self, kf: TmId, cym: TmId, lk: TmId, w: TmId) -> R<TmId> {
        let (_, kfa, _) = self.eq_ends(kf)?;
        let (_, kf0, _) = self.eq_ends(cym)?;
        let (_, ej, lkr) = self.eq_ends(lk)?;
        let (up, ek) = self.etr_parts(lkr)?;
        let uu = self.cone_apl_arg(up)?;
        let Tm::Coh(_, ua) = self.st.tmd(up).clone() else { return Err("RY: apl".into()) };
        let p = *ua.last().unwrap();
        let (lt, ss, k0) = self.eq_ends(uu)?;
        let (_, _, ll) = { let (ins, o) = self.io(lt)?; let _ = ins; (0, 0, o) };
        let (_, _, c) = self.eq_ends(ej)?;
        let rhs = self.mf_etr(kf0, w)?;
        // inside a head U and LK are variables, whose types are not renamed, so
        // k₀ and ek are left as they are there
        let gen = matches!(self.st.tmd(uu), Tm::Var(_));
        let mut atoms: Vec<(&str, TmId)> = vec![("L", ll), ("S", ss)];
        if !gen { atoms.push(("!k0", k0)); }
        atoms.extend([("U", uu), ("p", p), ("c", c)]);
        if !gen { atoms.push(("!ek", ek)); }
        atoms.extend([("!ej", ej), ("!LK", lk), ("!kfA", kfa), ("!KF", kf), ("!kf0", kf0), ("!CYM", cym)]);
        self.rt_gen_k(if gen { None } else { Some("rt_ry") }, kfa, rhs, &atoms)
    }

    /// YR : PA ≡ R_Y, one head over IKA's context and KFB's glued (KFB's K, z,
    /// pp, c, kap are IKA's J, p, py, cy, k), where PA is the PW nest over
    /// kf_A's eight factors with SP at the last, and R_Y is `rt_ry`
    pub(crate) fn rt_yr(&mut self, ika: TmId, kfb: TmId) -> R<TmId> {
        let Tm::Coh(_, ia) = self.st.tmd(ika).clone() else { return Err("YR: IKA".into()) };
        let Tm::Coh(_, fa) = self.st.tmd(kfb).clone() else { return Err("YR: KFB".into()) };
        let n = ia.len() - 16;
        let nf = fa.len() - 22;
        if n != nf { return Err("YR: IKA and KFB over different inputs".into()); }
        let hd = self.rt_head(&format!("rt_yr{}", n), &mut |ck, gn| {
            let iv = ck.abc_ika_ctx(gn, n)?;
            let st = ck.st.star;
            let ws = iv.ws.clone();
            let t = gn.v(ck, "T", st);
            let ut = ck.st.multi([ws.clone(), vec![iv.jj]].concat(), t);
            let um = gn.v(ck, "um", ut);
            let ll = gn.v(ck, "L", st);
            let lt = ck.st.arr(st, t, ll);
            let l = gn.v(ck, "l", lt);
            let a = iv.c;
            let pt = ck.st.arr(st, ll, a);
            let pk = gn.v(ck, "pk", pt);
            let z = iv.p;
            let at = ck.st.arr(st, t, a);
            let lp = ck.comp(l, pk)?;
            let n1 = gn.v(ck, "N1", at);
            let tt = ck.st.ty(Ty::Eqv(at, n1, lp));
            let v1 = gn.v(ck, "v1", tt);
            let n2 = gn.v(ck, "N2", at);
            let tt = ck.st.ty(Ty::Eqv(at, n1, n2));
            let v2 = gn.v(ck, "v2", tt);
            let ah = gn.v(ck, "ah", at);
            let tt = ck.st.ty(Ty::Eqv(at, n2, ah));
            let v3 = gn.v(ck, "v3", tt);
            let v1s = ck.esym1(v1)?;
            let x = ck.etr_any(v2, v3)?;
            let el = ck.etr_any(v1s, x)?;
            let pp = iv.ff; let _ = pp;
            let py = { let (_, l, _) = ck.eq_ends(iv.ky)?; l };
            let ua = ck.comp(um, ah)?;
            let mta = ck.infer(py)?;
            let tt = ck.st.ty(Ty::Eqv(mta, ua, py));
            let beta = gn.v(ck, "beta", tt);
            let c = { let (_, _, r) = ck.eq_ends(iv.kp)?; r };
            let kap = iv.k;
            let mtl = ck.st.multi(ws.clone(), ll);
            let s = gn.v(ck, "S", mtl);
            let u = ck.plug(um, &ws, &[z])?;
            let ul = ck.comp(u, l)?;
            let tt = ck.st.ty(Ty::Eqv(mtl, s, ul));
            let uu = gn.v(ck, "U", tt);
            let sp = ck.comp(s, pk)?;
            let mt = ck.infer(c)?;
            let tt = ck.st.ty(Ty::Eqv(mt, sp, c));
            let ej = gn.v(ck, "ej", tt);
            let s1 = ck.mf_as(u, l, pk)?;
            let s2 = ck.mf_wl(u, el)?;
            let g = ck.adf_g(um, ah, beta, &ws, z, kap)?;
            let ek = ck.mf_chain(vec![s1, s2, g])?;
            let up = ck.cone_apl_pub(uu, pk)?;
            let r = ck.etr_any(up, ek)?;
            let tt = ck.eqv_of(ej, r)?;
            let lk = gn.v(ck, "LK", tt);
            // KFB, KFB₀, then IKA at their REST's
            let kfb = ck.abc_kfb(um, l, pk, &ws, z, [v1, v2, v3], beta, kap, uu, ej, lk)?;
            let kfb0 = ck.abc_kfb0(um, l, pk, &ws, z, [v1, v2, v3], beta, kap)?;
            let (_, kl, _) = ck.eq_ends(kfb)?;
            let (_, rest_a) = ck.etr_parts(kl)?;
            let (_, kl0, _) = ck.eq_ends(kfb0)?;
            let (_, rest_0) = ck.etr_parts(kl0)?;
            let ika_a = ck.abc_ika(&ws, iv.jj, iv.kk, iv.c, iv.m, iv.p, iv.q, iv.k0m, iv.kp, iv.ky, iv.k, iv.ak, rest_a)?;
            let ika_0 = ck.abc_ika(&ws, iv.jj, iv.kk, iv.c, iv.m, iv.p, iv.q, iv.k0m, iv.kp, iv.ky, iv.k, iv.ak, rest_0)?;
            let kf = ck.mf_etr(ika_a, kfb)?;
            let cym = ck.mf_etr(ika_0, kfb0)?;
            let (_, kfa, _) = ck.eq_ends(ika_a)?;
            // PA: PW over kf_A's factors, SP at the last
            let mut fs = vec![];
            ck.abc_etr_factors(kfa, &mut fs);
            if fs.len() < 2 { return Err("YR: kf_A's factors".into()); }
            let f3 = *fs.last().unwrap();
            let k3 = ck.cone_apl_arg(f3)?;
            let Tm::Coh(_, f3a) = ck.st.tmd(f3).clone() else { return Err("YR: apl".into()) };
            let ph = *f3a.last().unwrap();
            let (za, us) = ck.etr_parts(k3)?;
            let mut pa = ck.rt_aplsplit(za, us, ph)?;
            for i in (0..fs.len() - 1).rev() { pa = ck.rt_pw(fs[i], pa)?; }
            let (_, _, par) = ck.eq_ends(pa)?;
            let (_, w) = ck.etr_parts(par)?;
            let ry = ck.rt_ry(kf, cym, lk, w)?;
            ck.eqv_of(pa, ry)
        })?;
        let mut more: Vec<(&str, TmId)> = vec![];
        let inames = ["J", "K", "C", "M", "p", "q", "P", "k0M", "cy", "kP", "py", "ky", "k", "AK", "F", "REST"];
        for (i, nm) in inames.iter().enumerate() { more.push((nm, ia[n + i])); }
        let fnames = [("T", 1), ("um", 2), ("L", 3), ("l", 4), ("pk", 6), ("N1", 8), ("v1", 9), ("N2", 10), ("v2", 11), ("ah", 12), ("v3", 13), ("beta", 15), ("S", 18), ("U", 19), ("ej", 20), ("LK", 21)];
        for (nm, i) in fnames { more.push((nm, fa[n + i])); }
        self.rt_inst_prefix(hd, &ia[..n], &more)
    }

    /// KF′ : kf_A ≡ ej⁻¹ from PA : kf_A ≡ kf₀ ; w, CYM : kf₀ ≡ ek⁻¹ and
    /// LK : ej ≡ (U ▹ p) ; ek (one keyed GEN; PA contracts kf_A)
    pub(crate) fn rt_kfp_atoms(&mut self, pa: TmId, cym: TmId, lk: TmId) -> R<Vec<(String, TmId)>> {
        let (_, kfa, _) = self.eq_ends(pa)?;
        let (_, kf0, _) = self.eq_ends(cym)?;
        let (_, ej, lkr) = self.eq_ends(lk)?;
        let (up, ek) = self.etr_parts(lkr)?;
        let uu = self.cone_apl_arg(up)?;
        let Tm::Coh(_, ua) = self.st.tmd(up).clone() else { return Err("KF′: apl".into()) };
        let p = *ua.last().unwrap();
        let (lt, ss, k0) = self.eq_ends(uu)?;
        let (wins, ll) = self.io(lt)?;
        let pt = self.infer(p)?;
        let (_, _, pb) = self.arr_parts(pt, "KF′")?;
        let (_, _, c) = self.eq_ends(ej)?;
        let rhs = self.esym1(ej)?;
        let gen = matches!(self.st.tmd(uu), Tm::Var(_));
        let wn: Vec<String> = (0..wins.len()).map(|i| format!("W{}", i)).collect();
        let mut atoms: Vec<(&str, TmId)> = wins.iter().enumerate().map(|(i, w)| (wn[i].as_str(), *w)).collect();
        atoms.extend([("L", ll), ("S", ss)]);
        if !gen { atoms.push(("!k0", k0)); }
        atoms.extend([("U", uu), ("B", pb), ("p", p), ("c", c)]);
        if !gen { atoms.push(("!ek", ek)); }
        atoms.extend([("!ej", ej), ("!LK", lk), ("!kfA", kfa), ("!kf0", kf0), ("!PA", pa), ("!CYM", cym)]);
        Ok(atoms.iter().map(|(n, t)| (n.to_string(), *t)).collect())
    }

    /// KF′'s atoms, named as in `rt_kfp`
    pub(crate) fn rt_kfp(&mut self, pa: TmId, cym: TmId, lk: TmId) -> R<TmId> {
        let (_, kfa, _) = self.eq_ends(pa)?;
        let (_, kf0, _) = self.eq_ends(cym)?;
        let (_, ej, lkr) = self.eq_ends(lk)?;
        let (up, ek) = self.etr_parts(lkr)?;
        let uu = self.cone_apl_arg(up)?;
        let Tm::Coh(_, ua) = self.st.tmd(up).clone() else { return Err("KF′: apl".into()) };
        let p = *ua.last().unwrap();
        let (lt, ss, k0) = self.eq_ends(uu)?;
        let (wins, ll) = self.io(lt)?;
        let pt = self.infer(p)?;
        let (_, _, pb) = self.arr_parts(pt, "KF′")?;
        let (_, _, c) = self.eq_ends(ej)?;
        let rhs = self.esym1(ej)?;
        let gen = matches!(self.st.tmd(uu), Tm::Var(_));
        let wn: Vec<String> = (0..wins.len()).map(|i| format!("W{}", i)).collect();
        let mut atoms: Vec<(&str, TmId)> = wins.iter().enumerate().map(|(i, w)| (wn[i].as_str(), *w)).collect();
        atoms.extend([("L", ll), ("S", ss)]);
        if !gen { atoms.push(("!k0", k0)); }
        atoms.extend([("U", uu), ("B", pb), ("p", p), ("c", c)]);
        if !gen { atoms.push(("!ek", ek)); }
        atoms.extend([("!ej", ej), ("!LK", lk), ("!kfA", kfa), ("!kf0", kf0), ("!PA", pa), ("!CYM", cym)]);
        self.rt_gen_k(if gen { None } else { Some("rt_kfp") }, kfa, rhs, &atoms)
    }

    /// KM′ : km_A ≡ (ej ▹ θ)⁻¹ ; as(S, p, θ) from QA : km_A ≡ km₀ ; w,
    /// CXM : km₀ ≡ (ek ▹ θ)⁻¹ ; as(k₀, p, θ) and LK : ej ≡ (U ▹ p) ; ek
    pub(crate) fn rt_kmp(&mut self, qa: TmId, cxm: TmId, lk: TmId, th: TmId) -> R<TmId> {
        let (_, kma, _) = self.eq_ends(qa)?;
        let (_, km0, _) = self.eq_ends(cxm)?;
        let (_, ej, lkr) = self.eq_ends(lk)?;
        let (up, ek) = self.etr_parts(lkr)?;
        let uu = self.cone_apl_arg(up)?;
        let Tm::Coh(_, ua) = self.st.tmd(up).clone() else { return Err("KM′: apl".into()) };
        let p = *ua.last().unwrap();
        let (lt, ss, k0) = self.eq_ends(uu)?;
        let (wins, ll) = self.io(lt)?;
        let pt = self.infer(p)?;
        let (_, _, pa_) = self.arr_parts(pt, "KM′")?;
        let tht = self.infer(th)?;
        let (_, _, tb) = self.arr_parts(tht, "KM′")?;
        let (_, _, c) = self.eq_ends(ej)?;
        let w = self.mf_wr(ej, th)?;
        let ws_ = self.esym1(w)?;
        let asx = self.mf_as(ss, p, th)?;
        let rhs = self.mf_etr(ws_, asx)?;
        let gen = matches!(self.st.tmd(uu), Tm::Var(_));
        let wn: Vec<String> = (0..wins.len()).map(|i| format!("W{}", i)).collect();
        let mut atoms: Vec<(&str, TmId)> = wins.iter().enumerate().map(|(i, w)| (wn[i].as_str(), *w)).collect();
        atoms.extend([("L", ll), ("S", ss)]);
        if !gen { atoms.push(("!k0", k0)); }
        atoms.extend([("U", uu), ("A", pa_), ("p", p), ("c", c)]);
        if !gen { atoms.push(("!ek", ek)); }
        atoms.extend([("!ej", ej), ("!LK", lk), ("B", tb), ("th", th), ("!kmA", kma), ("!km0", km0), ("!QA", qa), ("!CXM", cxm)]);
        self.rt_gen_k(if gen { None } else { Some("rt_kmp") }, kma, rhs, &atoms)
    }

    /// XREL : K₀ ≡ KL ; (U ▹ (p ; θ)), K₀ = (ek ▹ θ)⁻¹ ; as(k₀, p, θ) and
    /// KL = (ej ▹ θ)⁻¹ ; as(S, p, θ), from LK : ej ≡ (U ▹ p) ; ek (keyed GEN)
    pub(crate) fn rt_xrel(&mut self, lk: TmId, th: TmId) -> R<(TmId, TmId, TmId)> {
        let (_, ej, lkr) = self.eq_ends(lk)?;
        let (up, ek) = self.etr_parts(lkr)?;
        let uu = self.cone_apl_arg(up)?;
        let Tm::Coh(_, ua) = self.st.tmd(up).clone() else { return Err("XREL: apl".into()) };
        let p = *ua.last().unwrap();
        let (lt, ss, k0) = self.eq_ends(uu)?;
        let (wins, ll) = self.io(lt)?;
        let pt = self.infer(p)?;
        let (_, _, pa_) = self.arr_parts(pt, "XREL")?;
        let tht = self.infer(th)?;
        let (_, _, tb) = self.arr_parts(tht, "XREL")?;
        let (_, _, c) = self.eq_ends(ej)?;
        let kl = { let w = self.mf_wr(ej, th)?; let w = self.esym1(w)?; let a = self.mf_as(ss, p, th)?; self.mf_etr(w, a)? };
        let k0t = { let w = self.mf_wr(ek, th)?; let w = self.esym1(w)?; let a = self.mf_as(k0, p, th)?; self.mf_etr(w, a)? };
        let g = self.comp(p, th)?;
        let ug = self.mf_wr(uu, g)?;
        let rhs = self.mf_etr(kl, ug)?;
        let wn: Vec<String> = (0..wins.len()).map(|i| format!("W{}", i)).collect();
        let mut atoms: Vec<(&str, TmId)> = wins.iter().enumerate().map(|(i, w)| (wn[i].as_str(), *w)).collect();
        atoms.extend([("L", ll), ("S", ss), ("!k0", k0), ("U", uu), ("A", pa_), ("p", p), ("c", c), ("!ek", ek), ("!ej", ej), ("!LK", lk), ("B", tb), ("th", th)]);
        let x = self.rt_gen_k(Some("rt_xrel"), k0t, rhs, &atoms)?;
        Ok((x, kl, k0t))
    }

    /// KM″ : km_A ≡ KL from QA : km_A ≡ km₀ ; (U⁻¹ ▹ G), CXM : km₀ ≡ K₀ and
    /// XREL : K₀ ≡ KL ; (U ▹ G), G = p ; θ: θ occurs only inside K₀, KL, XREL
    pub(crate) fn rt_kmx(&mut self, qa: TmId, cxm: TmId, lk: TmId, th: TmId) -> R<TmId> {
        let (xrel, kl, k0t) = self.rt_xrel(lk, th)?;
        let (_, kma, _) = self.eq_ends(qa)?;
        let (_, km0, k0c) = self.eq_ends(cxm)?;
        if k0c != k0t { return Err("KM″: cx's right end is not K₀".into()); }
        let (_, ej, lkr) = self.eq_ends(lk)?;
        let (up, _) = self.etr_parts(lkr)?;
        let uu = self.cone_apl_arg(up)?;
        let (lt, ss, k0) = self.eq_ends(uu)?;
        let (wins, ll) = self.io(lt)?;
        let Tm::Coh(_, ua) = self.st.tmd(up).clone() else { return Err("KM″: apl".into()) };
        let p = *ua.last().unwrap();
        let g = self.comp(p, th)?;
        let (_, cx_, _) = self.eq_ends(kl)?;
        let tht = self.infer(th)?;
        let (_, _, tb) = self.arr_parts(tht, "KM″")?;
        let _ = ej;
        let wn: Vec<String> = (0..wins.len()).map(|i| format!("W{}", i)).collect();
        let mut atoms: Vec<(&str, TmId)> = wins.iter().enumerate().map(|(i, w)| (wn[i].as_str(), *w)).collect();
        atoms.extend([("L", ll), ("S", ss), ("!k0", k0), ("U", uu), ("B", tb), ("!G", g), ("!CX", cx_), ("!KL", kl), ("!K0", k0t), ("!XREL", xrel), ("!kmA", kma), ("!km0", km0), ("!QA", qa), ("!CXM", cxm)]);
        self.rt_gen_k(Some("rt_kmx"), kma, kl, &atoms)
    }

    /// KM″'s atoms, named as in `rt_kmx`
    pub(crate) fn rt_kmx_atoms(&mut self, qa: TmId, cxm: TmId, lk: TmId, th: TmId) -> R<Vec<(String, TmId)>> {
        let (xrel, kl, k0t) = self.rt_xrel(lk, th)?;
        let (_, kma, _) = self.eq_ends(qa)?;
        let (_, km0, _) = self.eq_ends(cxm)?;
        let (_, _, lkr) = self.eq_ends(lk)?;
        let (up, _) = self.etr_parts(lkr)?;
        let uu = self.cone_apl_arg(up)?;
        let (lt, ss, k0) = self.eq_ends(uu)?;
        let (wins, ll) = self.io(lt)?;
        let Tm::Coh(_, ua) = self.st.tmd(up).clone() else { return Err("KM″: apl".into()) };
        let p = *ua.last().unwrap();
        let g = self.comp(p, th)?;
        let (_, cx_, _) = self.eq_ends(kl)?;
        let tht = self.infer(th)?;
        let (_, _, tb) = self.arr_parts(tht, "KM″")?;
        let mut atoms: Vec<(String, TmId)> = wins.iter().enumerate().map(|(i, w)| (format!("W{}", i), *w)).collect();
        for (n, t) in [("L", ll), ("S", ss), ("!k0", k0), ("U", uu), ("B", tb), ("!G", g), ("!CX", cx_), ("!KL", kl), ("!K0", k0t), ("!XREL", xrel), ("!kmA", kma), ("!km0", km0), ("!QA", qa), ("!CXM", cxm)] { atoms.push((n.to_string(), t)); }
        Ok(atoms)
    }

    /// Kα's right side R_α : W ; |km_A⁻¹| ≡ |kf_A⁻¹| ; c_g, βB at the lifts moved
    /// by KF′ (kf_A ≡ e_y⁻¹) and KM″ (km_A ≡ KL): (W ◃ AC(KM″)) ; (W ◃ ABSK) ;
    /// RA ; βB ; ((AC(KF′) ; ESS)⁻¹ ▹ c_g), RA : W ; (as ; X) ≡ comp3(W, as, X)
    pub(crate) fn rt_ka_target(&mut self, kfp: TmId, kmx: TmId, bb: TmId, th: TmId) -> R<TmId> {
        let (_, bl, br) = self.eq_ends(bb)?;
        let Tm::Coh(_, la) = self.st.tmd(bl).clone() else { return Err("Kα: βB lhs".into()) };
        let (wl, asl, xl) = (la[la.len() - 5], la[la.len() - 3], la[la.len() - 1]);
        let Tm::Coh(_, ra) = self.st.tmd(br).clone() else { return Err("Kα: βB rhs".into()) };
        let cg = ra[ra.len() - 1];
        let (_, _, kl) = self.eq_ends(kmx)?;
        let (_, kla, _) = { let k = kl; let (t, a, b2) = self.eq_ends(k)?; let _ = t; (0, a, b2) };
        let _ = kla;
        // ABSK needs e_x: KL = (e_x ▹ θ)⁻¹ ; as
        let (wxs, _) = self.etr_parts(kl)?;
        let wx = self.esym_arg_pub(wxs)?;
        let Tm::Coh(_, wxa) = self.st.tmd(wx).clone() else { return Err("Kα: e_x ▹ θ".into()) };
        let ex = wxa[wxa.len() - 3];
        let absk = self.abc_absk(ex, th)?;
        let s1 = { let q = self.rt_ac(kmx)?; self.evcr_at(wl, q)? };
        let s2 = self.evcr_at(wl, absk)?;
        let (_, _, s2r) = self.eq_ends(s2)?;
        let s3 = self.rt_gen_hom(s2r, bl, &[wl, asl, xl]).map_err(|e| format!("[RA] {}", e))?;
        let s5 = {
            let q = self.rt_ac(kfp)?;
            let (_, _, e2) = self.eq_ends(q)?;
            let Tm::Coh(_, ea) = self.st.tmd(e2).clone() else { return Err("Kα: ESS".into()) };
            let eyls = *ea.last().unwrap();
            let eyl = self.esym_arg_pub(eyls)?;
            let eyl = self.esym_arg_pub(eyl)?;
            let ae = self.coh_abs(eyl)?;
            let ess = self.rt_gen_hom(e2, ae, &[eyl]).map_err(|e| format!("[ESS] {}", e))?;
            let c = self.mf_etr(q, ess)?;
            let cs = self.mf_esym(c)?;
            self.evcl_at(cs, cg)?
        };
        self.mf_chain(vec![s1, s2, s3, bb, s5])
    }

    /// a coherence l ≡ r in one hom, over the given 2-cells (or ≡'s of 1-cells),
    /// with their 1-cell ends and the hom's objects abstracted too
    pub(crate) fn rt_gen_hom(&mut self, l: TmId, r: TmId, cells: &[TmId]) -> R<TmId> {
        let mut objs: Vec<TmId> = vec![];
        let mut rest: Vec<(String, TmId)> = vec![];
        let mut seen: Vec<TmId> = vec![];
        for (i, &c) in cells.iter().enumerate() {
            let t = self.infer(c)?;
            let (mt, f, g) = match self.st.tyd(t).clone() {
                Ty::Eqv(mt, f, g) => (mt, f, g),
                _ => self.cell_of(c)?,
            };
            let (_, x, y) = self.arr_parts(mt, "GENH")?;
            for o in [x, y] { if !objs.contains(&o) { objs.push(o); } }
            for o in [f, g] { if !seen.contains(&o) { seen.push(o); rest.push((format!("!f{}", seen.len()), o)); } }
            rest.push((format!("!c{}", i), c));
        }
        let mut atoms: Vec<(String, TmId)> = objs.iter().enumerate().map(|(i, o)| (format!("O{}", i), *o)).collect();
        atoms.extend(rest);
        let atoms: Vec<(&str, TmId)> = atoms.iter().map(|(n, t)| (n.as_str(), *t)).collect();
        self.rt_gen(l, r, &atoms)
    }

    /// TX's shape: AP ; (ThP ; (Th0⁻¹ ; A0⁻¹))
    pub(crate) fn rt_tx_chain(&mut self, ap: TmId, thp: TmId, th0: TmId, a0: TmId) -> R<TmId> {
        let x = self.mf_esym(th0)?;
        let y = self.mf_esym(a0)?;
        let xy = self.mf_etr(x, y)?;
        let t = self.mf_etr(thp, xy)?;
        self.mf_etr(ap, t)
    }

    /// RT′ : (W ◃ AP) ; (v3P⁻¹ ; βB) ≡ (W ◃ ACX) ; ((W ◃ A0) ; (v30⁻¹ ; (BF ; (r⁻¹ ; t5))))
    /// from RT : βB ≡ ((((v3P ; (W ◃ ThP)) ; va) ; q⁻¹) ; BF) ; (r⁻¹ ; t5), q = (v30 ; (W ◃ Th0)) ; va,
    /// and TX : ACX ≡ AP ; (ThP ; (Th0⁻¹ ; A0⁻¹)) (the groupoid glue; every cell opaque)
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn rt_rtk(&mut self, thp: TmId, th0: TmId, ap: TmId, a0: TmId, v3p: TmId, v30: TmId, va: TmId, bf: TmId, r: TmId, t5: TmId, rt: TmId, tx: TmId) -> R<TmId> {
        let (_, w, _) = { let (_, l, _) = self.eq_ends(va)?; let Tm::Coh(_, a) = self.st.tmd(l).clone() else { return Err("RTK: va".into()) }; (0, a[a.len() - 3], 0) };
        let (mt, _, _) = self.cell_of(w)?;
        let n = self.io(mt)?.0.len();
        let hd = self.rt_head(&format!("rt_rtk{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let a = gn.v(ck, "a", mt);
            let b = gn.v(ck, "b", mt);
            let ab = ck.st.arr(mt, a, b);
            let w = gn.v(ck, "W", ab);
            let c = gn.v(ck, "c", mt);
            let bc = ck.st.arr(mt, b, c);
            let ac = ck.st.arr(mt, a, c);
            let ip = gn.v(ck, "IP", bc);
            let mid = gn.v(ck, "Mid", bc);
            let t = ck.st.ty(Ty::Eqv(bc, ip, mid));
            let thp = gn.v(ck, "ThP", t);
            let i0 = gn.v(ck, "I0", bc);
            let t = ck.st.ty(Ty::Eqv(bc, i0, mid));
            let th0 = gn.v(ck, "Th0", t);
            let pp = gn.v(ck, "PP", bc);
            let t = ck.st.ty(Ty::Eqv(bc, pp, ip));
            let ap = gn.v(ck, "AP", t);
            let p0 = gn.v(ck, "P0", bc);
            let t = ck.st.ty(Ty::Eqv(bc, p0, i0));
            let a0 = gn.v(ck, "A0", t);
            let vp = gn.v(ck, "VP", ac);
            let wip = ck.comp(w, ip)?;
            let t = ck.st.ty(Ty::Eqv(ac, vp, wip));
            let v3p = gn.v(ck, "v3P", t);
            let v0 = gn.v(ck, "V0", ac);
            let wi0 = ck.comp(w, i0)?;
            let t = ck.st.ty(Ty::Eqv(ac, v0, wi0));
            let v30 = gn.v(ck, "v30", t);
            let vaa = gn.v(ck, "VA", ac);
            let wm = ck.comp(w, mid)?;
            let t = ck.st.ty(Ty::Eqv(ac, wm, vaa));
            let va = gn.v(ck, "va", t);
            let z0 = gn.v(ck, "Z0", ac);
            let t = ck.st.ty(Ty::Eqv(ac, v0, z0));
            let bf = gn.v(ck, "BF", t);
            let y = gn.v(ck, "Y", ac);
            let t = ck.st.ty(Ty::Eqv(ac, y, z0));
            let r = gn.v(ck, "r", t);
            let zp = gn.v(ck, "ZP", ac);
            let t = ck.st.ty(Ty::Eqv(ac, y, zp));
            let t5 = gn.v(ck, "t5", t);
            let t = ck.st.ty(Ty::Eqv(ac, vp, zp));
            let bb = gn.v(ck, "BB", t);
            let rs = ck.mf_esym(r)?;
            let tr = ck.mf_etr(rs, t5)?;
            let e_p = ck.evcr_at(w, thp)?;
            let e_0 = ck.evcr_at(w, th0)?;
            let q = { let x = ck.mf_etr(v30, e_0)?; ck.mf_etr(x, va)? };
            let qs = ck.mf_esym(q)?;
            let rhs = { let x = ck.mf_etr(v3p, e_p)?; let x = ck.mf_etr(x, va)?; let x = ck.mf_etr(x, qs)?; let x = ck.mf_etr(x, bf)?; ck.mf_etr(x, tr)? };
            let bt = ck.infer(bb)?;
            let t = ck.st.ty(Ty::Eqv(bt, bb, rhs));
            gn.v(ck, "RT", t);
            let t = ck.st.ty(Ty::Eqv(bc, pp, p0));
            let acx = gn.v(ck, "ACX", t);
            let txr = ck.rt_tx_chain(ap, thp, th0, a0)?;
            let at = ck.infer(acx)?;
            let t = ck.st.ty(Ty::Eqv(at, acx, txr));
            gn.v(ck, "TX", t);
            let wap = ck.evcr_at(w, ap)?;
            let v3ps = ck.mf_esym(v3p)?;
            let l = { let x = ck.mf_etr(v3ps, bb)?; ck.mf_etr(wap, x)? };
            let wacx = ck.evcr_at(w, acx)?;
            let wa0 = ck.evcr_at(w, a0)?;
            let v30s = ck.mf_esym(v30)?;
            let rr = { let x = ck.mf_etr(bf, tr)?; let x = ck.mf_etr(v30s, x)?; let x = ck.mf_etr(wa0, x)?; ck.mf_etr(wacx, x)? };
            ck.eqv_of(l, rr)
        })?;
        self.rt_inst(hd, &[("ThP", thp), ("Th0", th0), ("AP", ap), ("A0", a0), ("v3P", v3p), ("v30", v30), ("va", va), ("BF", bf), ("r", r), ("t5", t5), ("RT", rt), ("TX", tx)])
    }

    /// K(e) := (e ▹ θ)⁻¹ ; as(k, p, θ) for e : k ; p ≡ c (as ABSK builds it)
    pub(crate) fn rt_kform(&mut self, e: TmId, th: TmId) -> R<TmId> {
        let (_, kux, _) = self.eq_ends(e)?;
        let Tm::Coh(_, ka) = self.st.tmd(kux).clone() else { return Err("K-form".into()) };
        let (k, ux) = (ka[ka.len() - 3], ka[ka.len() - 1]);
        let w = self.mf_wr(e, th)?;
        let w = self.esym1(w)?;
        let a = self.mf_as(k, ux, th)?;
        self.etr_any(w, a)
    }

    /// XRELJ : K(ek) ≡ K(ej) ; (U ▹ (p ; θ)) from J : (U ▹ p)⁻¹ ; ej ≡ ek (θ-only GEN)
    pub(crate) fn rt_xrelj(&mut self, j: TmId, th: TmId) -> R<TmId> {
        let (_, jl, ek) = self.eq_ends(j)?;
        let (ups, ej) = self.etr_parts(jl)?;
        let up = self.esym_arg_pub(ups)?;
        let uu = self.cone_apl_arg(up)?;
        let Tm::Coh(_, ua) = self.st.tmd(up).clone() else { return Err("XRELJ: apl".into()) };
        let p = *ua.last().unwrap();
        let (lt, ss, k0) = self.eq_ends(uu)?;
        let (wins, ll) = self.io(lt)?;
        let pt = self.infer(p)?;
        let (_, _, pa_) = self.arr_parts(pt, "XRELJ")?;
        let tht = self.infer(th)?;
        let (_, _, tb) = self.arr_parts(tht, "XRELJ")?;
        let (_, _, c) = self.eq_ends(ej)?;
        let kj = self.rt_kform(ej, th)?;
        let kk = self.rt_kform(ek, th)?;
        let g = self.comp(p, th)?;
        let ug = self.mf_wr(uu, g)?;
        let rhs = self.mf_etr(kj, ug)?;
        let wn: Vec<String> = (0..wins.len()).map(|i| format!("W{}", i)).collect();
        let mut atoms: Vec<(&str, TmId)> = wins.iter().enumerate().map(|(i, w)| (wn[i].as_str(), *w)).collect();
        atoms.extend([("L", ll), ("S", ss), ("%k0", k0), ("U", uu), ("A", pa_), ("p", p), ("c", c), ("!ej", ej), ("!ek", ek), ("!J", j), ("B", tb), ("th", th)]);
        self.rt_gen_k(Some("xrelj"), kk, rhs, &atoms)
    }

    /// the SOLVE context: x, z, g, h, γ : g ⇒ h, f, e : f ≡ g, A : f ⇒ h
    fn rt_solve_ctx(ck: &mut Checker, gn: &mut crate::grpd::Gen) -> (TyId, [TmId; 7]) {
        let s = ck.st.star;
        let x = gn.v(ck, "x", s);
        let z = gn.v(ck, "z", s);
        let at = ck.st.arr(s, x, z);
        let g = gn.v(ck, "g", at);
        let hh = gn.v(ck, "h", at);
        let gt = ck.st.arr(at, g, hh);
        let gm = gn.v(ck, "gm", gt);
        let f = gn.v(ck, "f", at);
        let et = ck.st.ty(Ty::Eqv(at, f, g));
        let e = gn.v(ck, "e", et);
        let ft = ck.st.arr(at, f, hh);
        let a = gn.v(ck, "A", ft);
        (at, [g, hh, gm, f, e, a, x])
    }

    /// UNSOLVE : A ≡ |e| ; γ from S : γ ≡ |e⁻¹| ; A
    pub(crate) fn rt_unsolve(&mut self, sy: TmId) -> R<TmId> {
        let hd = self.rt_head("rt_unsolve", &mut |ck, gn| {
            let (_, v) = Self::rt_solve_ctx(ck, gn);
            let (gm, e, a) = (v[2], v[4], v[5]);
            let es = ck.esym1(e)?;
            let aes = ck.coh_abs(es)?;
            let r = ck.comp(aes, a)?;
            let gt = ck.infer(gm)?;
            let t = ck.st.ty(Ty::Eqv(gt, gm, r));
            gn.v(ck, "S", t);
            let ae = ck.coh_abs(e)?;
            let r2 = ck.comp(ae, gm)?;
            let ft = ck.infer(a)?;
            Ok(ck.st.ty(Ty::Eqv(ft, a, r2)))
        })?;
        self.rt_inst(hd, &[("S", sy)])
    }

    /// RTS : Y ≡ UNSOLVE(SOLVE(Y)) for Y : A ≡ |e| ; γ
    pub(crate) fn rt_rts(&mut self, y: TmId) -> R<TmId> {
        let hd = self.rt_head("rt_rts", &mut |ck, gn| {
            let (_, v) = Self::rt_solve_ctx(ck, gn);
            let (gm, e, a) = (v[2], v[4], v[5]);
            let ae = ck.coh_abs(e)?;
            let r = ck.comp(ae, gm)?;
            let ft = ck.infer(a)?;
            let t = ck.st.ty(Ty::Eqv(ft, a, r));
            let y = gn.v(ck, "Y", t);
            let s = ck.abc_solve(y)?;
            let u = ck.rt_unsolve(s)?;
            ck.eqv_of(y, u)
        })?;
        self.rt_inst(hd, &[("Y", y)])
    }

    /// LKF‴ : x ≡ z from L : x ; y ≡ z and B : y ≡ refl (≡'s between 2-cells)
    pub(crate) fn rt_lkf3(&mut self, l: TmId, bq: TmId) -> R<TmId> {
        let (_, xy, _) = self.eq_ends(l)?;
        let (x, _) = self.etr_parts(xy)?;
        let (ct, _, _) = self.eq_ends(x)?;
        let (mt, _, _) = self.arr_parts(ct, "LKF‴")?;
        let n = self.io(mt)?.0.len();
        let hd = self.rt_head(&format!("rt_lkf3_{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let a = gn.v(ck, "a", mt);
            let b = gn.v(ck, "b", mt);
            let ct = ck.st.arr(mt, a, b);
            let c = gn.v(ck, "c", ct);
            let q = gn.v(ck, "Q", ct);
            let t = ck.st.ty(Ty::Eqv(ct, c, q));
            let x = gn.v(ck, "x", t);
            let t = ck.st.ty(Ty::Eqv(ct, q, q));
            let y = gn.v(ck, "y", t);
            let rq = ck.refl_any(q)?;
            let yt = ck.infer(y)?;
            let t = ck.st.ty(Ty::Eqv(yt, y, rq));
            gn.v(ck, "B", t);
            let t = ck.st.ty(Ty::Eqv(ct, c, q));
            let z = gn.v(ck, "z", t);
            let xy = ck.mf_etr(x, y)?;
            let xt = ck.infer(xy)?;
            let t = ck.st.ty(Ty::Eqv(xt, xy, z));
            gn.v(ck, "L", t);
            ck.eqv_of(x, z)
        })?;
        self.rt_inst(hd, &[("L", l), ("B", bq)])
    }

    /// R_α from βB′(lifts): (W ◃ AC(KM″)) ; (βB′ ; ((AC(KF′) ; ESS)⁻¹ ▹ c_g))
    pub(crate) fn rt_ka_target2(&mut self, kfp: TmId, kmx: TmId, bbk: TmId) -> R<TmId> {
        let (_, bl, br) = self.eq_ends(bbk)?;
        let Tm::Coh(_, la) = self.st.tmd(bl).clone() else { return Err("Kα: βB′ lhs".into()) };
        let wl = la[la.len() - 3];
        let Tm::Coh(_, ra) = self.st.tmd(br).clone() else { return Err("Kα: βB′ rhs".into()) };
        let cg = ra[ra.len() - 1];
        let s1 = { let q = self.rt_ac(kmx)?; self.evcr_at(wl, q)? };
        let s5 = {
            let q = self.rt_ac(kfp)?;
            let (_, _, e2) = self.eq_ends(q)?;
            let Tm::Coh(_, ea) = self.st.tmd(e2).clone() else { return Err("Kα: ESS".into()) };
            let eyls = *ea.last().unwrap();
            let eyl = self.esym_arg_pub(eyls)?;
            let eyl = self.esym_arg_pub(eyl)?;
            let ae = self.coh_abs(eyl)?;
            let ess = self.rt_gen_hom(e2, ae, &[eyl]).map_err(|e| format!("[ESS] {}", e))?;
            let c = self.mf_etr(q, ess)?;
            let cs = self.mf_esym(c)?;
            self.evcl_at(cs, cg)?
        };
        let x = self.mf_etr(bbk, s5)?;
        self.mf_etr(s1, x)
    }

    /// Kθ's middle: (Φ ▹ (π ; θ)) ; |K′⁻¹| ≡ |K⁻¹| ; (m ▹ θ), from betaC at x
    /// (chx : (Φ ▹ π) ; |e′| ≡ |e| ; m) by one GEN, with S := solve(chx)
    /// contracting m and chx ≡ unsolve(S) contracting chx; K, K′ are the
    /// K-forms (e ▹ θ)⁻¹ ; as given by the ends of `km` and `kg`
    pub(crate) fn rt_kt_mid(&mut self, chx: TmId, km: TmId, kg: TmId, phi: TmId, pix: TmId, th: TmId) -> R<TmId> {
        let (_, _, kk) = self.eq_ends(km)?;
        let (_, _, kp) = self.eq_ends(kg)?;
        let q = self.comp(pix, th)?;
        let wq = self.whisk_r(phi, q)?;
        let a = { let x = self.esym1(kp)?; self.coh_abs(x)? };
        let l = self.comp(wq, a)?;
        let (_, cl, cr) = self.eq_ends(chx)?;
        let Tm::Coh(_, cra) = self.st.tmd(cr).clone() else { return Err("Kθ: chx rhs".into()) };
        let mx = *cra.last().unwrap();
        let Tm::Coh(_, cla) = self.st.tmd(cl).clone() else { return Err("Kθ: chx lhs".into()) };
        let abe2 = *cla.last().unwrap();
        let abe = cra[cra.len() - 3];
        let mt = self.whisk_r(mx, th)?;
        let b = { let x = self.esym1(kk)?; self.coh_abs(x)? };
        let r = self.comp(b, mt)?;
        let (abe, abe2) = (self.st.strip_ev(abe), self.st.strip_ev(abe2));
        if std::env::var("KGEN_DEBUG").is_ok() { eprintln!("KT mid: abe = {:?} {}\n abe2 = {:?} {}", std::mem::discriminant(self.st.tmd(abe)), self.pp(abe).chars().take(200).collect::<String>(), std::mem::discriminant(self.st.tmd(abe2)), self.pp(abe2).chars().take(200).collect::<String>()); }
        let ex = self.abs_arg(abe)?;
        let ex2 = self.abs_arg(abe2)?;
        let (_, lw, cx) = self.eq_ends(ex)?;
        let (_, lw2, cx2) = self.eq_ends(ex2)?;
        let (_, l1, l2) = { let t = self.infer(phi)?; match self.st.tyd(t).clone() { Ty::Arr(b, x, y) => (b, x, y), _ => return Err("Kθ: Φ".into()) } };
        if std::env::var("KGEN_DEBUG").is_ok() {
            for (nm, k, e) in [("K", kk, ex), ("K'", kp, ex2)] {
                let (a, _) = self.etr_parts(k)?;
                let a = self.esym_arg_pub(a)?;
                let Tm::Coh(_, aa) = self.st.tmd(a).clone() else { continue };
                let ek = aa[aa.len() - 3];
                let (_, x1, y1) = self.eq_ends(ek)?;
                let (_, x2, y2) = self.eq_ends(e)?;
                eprintln!("KT mid: {}'s e is chx's: {} (ends {} {})", nm, ek == e, x1 == x2, y1 == y2);
            }
        }
        let (ww, tt) = { let t = self.infer(l1)?; let (i, c) = self.io(t)?; (i[0], c) };
        let aa = { let t = self.infer(pix)?; let (_, c) = self.io(t)?; c };
        let bb = { let t = self.infer(th)?; let (_, c) = self.io(t)?; c };
        let s = self.abc_solve(chx)?;
        let rts = self.rt_rts(chx)?;
        let _ = (lw, lw2);
        self.rt_gen_k(Some("kt_mid"), l, r, &[("W", ww), ("T", tt), ("l1", l1), ("l2", l2), ("!Phi", phi), ("A", aa), ("pix", pix), ("cx", cx), ("!ex", ex), ("cx2", cx2), ("!ex2", ex2), ("mx", mx), ("B", bb), ("th", th), ("!chx", chx), ("!S", s), ("!RTS", rts)])
    }

    /// MID at an end without θ: Φ ▹ q ; |KR⁻¹| ≡ |KL⁻¹| ; m from the leg ch
    /// (the betaC leg at that entry), kl : kl₀ ≡ KL, kr : kr₀ ≡ KR
    pub(crate) fn rt_kt_mid_y(&mut self, ch: TmId, kl: TmId, kr: TmId, phi: TmId, q: TmId) -> R<TmId> {
        let (_, _, kk) = self.eq_ends(kl)?;
        let (_, _, kp) = self.eq_ends(kr)?;
        let wq = self.whisk_r(phi, q)?;
        let a = { let x = self.esym1(kp)?; self.coh_abs(x)? };
        let l = self.comp(wq, a)?;
        let (_, cl, cr) = self.eq_ends(ch)?;
        let Tm::Coh(_, cra) = self.st.tmd(cr).clone() else { return Err("MIDy: ch rhs".into()) };
        let mx = *cra.last().unwrap();
        let Tm::Coh(_, cla) = self.st.tmd(cl).clone() else { return Err("MIDy: ch lhs".into()) };
        let abe2 = *cla.last().unwrap();
        let abe = cra[cra.len() - 3];
        let b = { let x = self.esym1(kk)?; self.coh_abs(x)? };
        let r = self.comp(b, mx)?;
        let (abe, abe2) = (self.st.strip_ev(abe), self.st.strip_ev(abe2));
        let ex = self.abs_arg(abe)?;
        let ex2 = self.abs_arg(abe2)?;
        let (_, _, cx) = self.eq_ends(ex)?;
        let (_, _, cx2) = self.eq_ends(ex2)?;
        let (_, l1, l2) = { let t = self.infer(phi)?; match self.st.tyd(t).clone() { Ty::Arr(b, x, y) => (b, x, y), _ => return Err("MIDy: Φ".into()) } };
        let (ww, tt) = { let t = self.infer(l1)?; let (i, c) = self.io(t)?; (i[0], c) };
        let aa = { let t = self.infer(q)?; let (_, c) = self.io(t)?; c };
        let s = self.abc_solve(ch)?;
        let rts = self.rt_rts(ch)?;
        if std::env::var("KMIDY_DEBUG").is_ok() {
            let (_, ll, lr) = self.eq_ends(ch)?;
            eprintln!("MIDy: l {} r {} / ch {} {}", self.pp(l).chars().take(600).collect::<String>(), self.pp(r).chars().take(600).collect::<String>(), self.pp(ll).chars().take(600).collect::<String>(), self.pp(lr).chars().take(600).collect::<String>());
        }
        self.rt_gen_k(Some("kt_mid_y"), l, r, &[("W", ww), ("T", tt), ("l1", l1), ("l2", l2), ("!Phi", phi), ("A", aa), ("q", q), ("cx", cx), ("!ex", ex), ("cx2", cx2), ("!ex2", ex2), ("mx", mx), ("!ch", ch), ("!S", s), ("!RTS", rts)])
    }

    /// R_θ : s₂′ ; |kg⁻¹| ≡ |km⁻¹| ; s₂ (XC(B)'s type), from MID and the
    /// move identities km ≡ K, kg ≡ K′
    pub(crate) fn rt_kt_target(&mut self, kmid: TmId, kgid: TmId, mid: TmId, s2p: TmId, s2: TmId) -> R<TmId> {
        let a1 = { let q = self.rt_ac(kgid)?; self.evcr_at(s2p, q)? };
        let a3 = { let q = self.rt_ac(kmid)?; let qs = self.mf_esym(q)?; self.evcl_at(qs, s2)? };
        let x = self.mf_etr(mid, a3)?;
        self.mf_etr(a1, x)
    }

    /// GEN with its atoms found automatically: every maximal subterm of l, r
    /// (and of the atoms' types) that is not a coherence instance, a variable
    /// or an object, and has free variables; `extra` atoms (forced) first
    pub(crate) fn rt_gen_auto(&mut self, l: TmId, r: TmId, extra: &[(&str, TmId)]) -> R<TmId> {
        let mut found: Vec<TmId> = vec![];
        let mut seen: std::collections::HashSet<TmId> = std::collections::HashSet::new();
        let mut ex: Vec<TmId> = extra.iter().map(|x| x.1).collect();
        // a '+' atom's ends are atoms too (as `rt_gen_k_in` forces them)
        for &(nm, a) in extra {
            if nm.starts_with('+') {
                if let Ok((_, x, y)) = self.eq_ends(a) {
                    for e in [x, y] { if matches!(self.st.tmd(e), Tm::Coh(..)) && !self.abc_hname(e).map(|h| h == "comp").unwrap_or(false) && !ex.contains(&e) { ex.push(e); } }
                }
            }
        }
        let ex = ex;
        let mut stack: Vec<TmId> = vec![l, r];
        stack.extend(ex.iter().copied());
        while let Some(t) = stack.pop() {
            if !seen.insert(t) { continue; }
            let t = self.st.strip_ev(t);
            // '=' : kept as a term over the atoms inside it (not abstracted)
            if extra.iter().any(|x| x.1 == t && x.0.starts_with('=')) {
                if let Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) = self.st.tmd(t).clone() { stack.extend(a); }
                continue;
            }
            if ex.contains(&t) {
                let ty = self.infer(t)?; let mut ws = vec![]; self.tms_in_ty_c(ty, &mut ws); stack.extend(ws);
                // a coherence atom that is not forced is still looked into
                let free = extra.iter().any(|x| x.1 == t && !x.0.starts_with('!') && !x.0.starts_with('+'));
                if free { if let Tm::Coh(_, a) = self.st.tmd(t).clone() { stack.extend(a); } }
                continue;
            }
            let ty = self.infer(t)?;
            let is_obj = matches!(self.st.tyd(ty), Ty::Star);
            match self.st.tmd(t).clone() {
                Tm::Var(_) | Tm::Lvl(_) | Tm::BVar(..) => {}
                Tm::Coh(_, args) | Tm::MM(_, args) => stack.extend(args),
                Tm::Sg(_, _, a) if is_obj => stack.extend(a),
                _ if is_obj => {}
                Tm::Sg(k0, b0, a) if std::env::var("KGEN_NOAUTO_ON").is_ok() && !std::env::var("KGEN_AUTO_IDS").unwrap_or_default().split(',').any(|x| x.parse::<TmId>().ok() == Some(t)) && matches!(k0, SgK::Lift(_) | SgK::Nat(_) | SgK::NatB(_) | SgK::Unit(_) | SgK::UnitB(_) | SgK::Up(_) | SgK::Car(_)) && !ex.iter().any(|e| matches!(self.st.tmd(*e), Tm::Sg(k2, b2, a2) if *b2 == b0 && *a2 == a && *k2 != k0)) => stack.extend(a),
                _ => {
                    let mut vs = vec![];
                    self.st.vars_in(t, &mut vs);
                    if vs.is_empty() {
                        // a closed term whose type mentions a given atom is an atom too
                        let mut ws = vec![];
                        self.tms_in_ty_c(ty, &mut ws);
                        let mut hit = false;
                        let mut st2 = ws.clone(); let mut sn2 = std::collections::HashSet::new();
                        while let Some(w) = st2.pop() {
                            if !sn2.insert(w) { continue; }
                            if ex.contains(&w) { hit = true; break; }
                            if let Tm::Coh(_, a) | Tm::MM(_, a) | Tm::Sg(_, _, a) = self.st.tmd(w).clone() { st2.extend(a); }
                        }
                        if !hit { continue; }
                    }
                    if !found.contains(&t) { found.push(t); }
                    let mut ws = vec![];
                    self.tms_in_ty_c(ty, &mut ws);
                    stack.extend(ws);
                }
            }
        }
        if std::env::var("KGEN_FOUND2").is_ok() {
            let mut nm: Vec<(String, String)> = found.iter().enumerate().map(|(i, &t)| (self.pp(t), format!("a{}", i))).collect();
            for (n, t) in extra.iter() { nm.push((self.pp(*t), n.to_string())); }
            nm.sort_by_key(|x| std::cmp::Reverse(x.0.len()));
            for (i, &t) in found.iter().enumerate() {
                let ty = self.infer(t)?;
                let mut s = self.pp_ty(ty);
                for (p_, n) in nm.iter() { if p_.len() > 3 { s = s.replace(p_.as_str(), n.as_str()); } }
                eprintln!("GEN2 a{} : {}", i, s.chars().take(700).collect::<String>());
                if std::env::var("KGEN_FOUND2T").is_ok() { let mut s2 = self.pp(t); for (p_, n) in nm.iter() { if p_.len() > 3 && *p_ != s2 { s2 = s2.replace(p_.as_str(), n.as_str()); } } eprintln!("GEN2T a{} = {}", i, s2.chars().take(300).collect::<String>()); }
            }
            for (n, t) in extra.iter() {
                let ty = self.infer(*t)?;
                let mut s = self.pp_ty(ty);
                for (p_, nn) in nm.iter() { if p_.len() > 3 { s = s.replace(p_.as_str(), nn.as_str()); } }
                eprintln!("GEN2 {} : {}", n, s.chars().take(500).collect::<String>());
            }
        }
        if std::env::var("KGEN_FOUND").is_ok() { for (i, &t) in found.iter().enumerate() { let ty = self.infer(t)?; eprintln!("GEN found a{} = {} : {}", i, self.pp(t).chars().take(250).collect::<String>(), self.pp_ty(ty).chars().take(200).collect::<String>()); } }
        let plusnat = false;
        let mut names: Vec<String> = (0..found.len()).map(|i| format!("a{}", i)).collect();
        if plusnat {
            for (i, &t) in found.iter().enumerate() {
                let ty = self.infer(t)?;
                if matches!(self.st.tyd(ty), Ty::Eqv(..)) && self.ppr(t).starts_with("nat(") { names[i] = format!("+a{}", i); }
            }
        }
        let mut atoms: Vec<(&str, TmId)> = extra.iter().filter(|x| !x.0.starts_with('=')).copied().collect();
        for (i, &t) in found.iter().enumerate() { atoms.push((names[i].as_str(), t)); }
        if std::env::var("KGEN_DEBUG").is_ok() {
            eprintln!("GEN auto: {} atoms", atoms.len());
            for (n, a) in &atoms { let s = self.pp(*a); eprintln!("   {} = {}", n, s.chars().take(200).collect::<String>()); }
        }
        self.rt_gen_k(None, l, r, &atoms)
    }

    /// LKR : L ≡ D ; (R⁻¹ ; A⁻¹) from X : A⁻¹ ; (L⁻¹ ; D) ≡ R (≡'s between
    /// maps W⃗ ▸ C): an Lk with the lift's own equation L at one end
    pub(crate) fn rt_lkr(&mut self, x: TmId) -> R<TmId> {
        let (_, l, r) = self.eq_ends(x)?;
        let (as_, b) = self.etr_parts(l)?;
        let a = self.esym_arg_pub(as_)?;
        let (ls, d) = self.etr_parts(b)?;
        let ll = self.esym_arg_pub(ls)?;
        let (mt, nn, pp) = self.eq_ends(ll)?;
        let (_, _, uu) = self.eq_ends(d)?;
        let (_, _, hh) = self.eq_ends(a)?;
        let (ws, c) = self.io(mt)?;
        let n = ws.len();
        let hd = self.mf_head(&format!("rt_lkr{}", n), &mut |ck, gn| {
            let st = ck.st.star;
            let ws = ck.objs_n(gn, n, "W");
            let c = gn.v(ck, "C", st);
            let mt = ck.st.multi(ws.clone(), c);
            let nn = gn.v(ck, "N", mt);
            let pp = gn.v(ck, "P", mt);
            let uu = gn.v(ck, "U", mt);
            let hh = gn.v(ck, "H", mt);
            let t = ck.st.ty(Ty::Eqv(mt, nn, pp)); let ll = gn.v(ck, "L", t);
            let t = ck.st.ty(Ty::Eqv(mt, nn, uu)); let d = gn.v(ck, "D", t);
            let t = ck.st.ty(Ty::Eqv(mt, pp, hh)); let a = gn.v(ck, "A", t);
            let t = ck.st.ty(Ty::Eqv(mt, hh, uu)); let r = gn.v(ck, "R", t);
            let as_ = ck.esym1(a)?; let ls = ck.esym1(ll)?;
            let b = ck.etr_any(ls, d)?; let l = ck.etr_any(as_, b)?;
            let t = ck.eqv_of(l, r)?; gn.v(ck, "X", t);
            let rs = ck.esym1(r)?; let y = ck.etr_any(rs, as_)?; let z = ck.etr_any(d, y)?;
            ck.eqv_of(ll, z)
        })?;
        let mut args = ws;
        args.extend([c, nn, pp, uu, hh, ll, d, a, r, x]);
        self.coh_at(hd, args)
    }

    /// The solve round trip of an Ak-shaped cell X : w⁻¹ ; k ≡ c (w : a ≡ b,
    /// k : a ≡ z, c : b ≡ z between maps): S : k ≡ w ; c and ST : X ≡ U(S),
    /// three coherences, so that a GEN can take S (contracting k) and ST
    /// (contracting X) as atoms
    pub(crate) fn rt_aks(&mut self, x: TmId) -> R<(TmId, TmId)> {
        let (_, l, _) = self.eq_ends(x)?;
        let (ws_, _) = self.etr_parts(l)?;
        let (kt, _, _) = self.eq_ends(ws_)?;
        let ismap = match self.st.tyd(kt) { Ty::Multi(..) => true, Ty::Arr(b, _, _) => *b == self.st.star, _ => false };
        if self.esym_arg_pub(ws_).is_err() || !ismap { return self.rt_aks_v(x); }
        let (_, l, c) = self.eq_ends(x)?;
        let (ws_, k) = self.etr_parts(l)?;
        let w = self.esym_arg_pub(ws_)?;
        let (mt, a, b) = self.eq_ends(w)?;
        let (_, _, z) = self.eq_ends(k)?;
        let (ws, cc) = self.io(mt)?;
        let n = ws.len();
        // the context: W⃗, C, a, b, z, w, k, c (all but the last three as args)
        let ctx = |ck: &mut Checker, gn: &mut crate::grpd::Gen| -> R<Vec<TmId>> {
            let st = ck.st.star;
            let mut v = ck.objs_n(gn, n, "W");
            let c0 = gn.v(ck, "C", st);
            let mt = ck.st.multi(v.clone(), c0);
            let a = gn.v(ck, "a", mt);
            let b = gn.v(ck, "b", mt);
            let z = gn.v(ck, "z", mt);
            let t = ck.st.ty(Ty::Eqv(mt, a, b)); let w = gn.v(ck, "w", t);
            let t = ck.st.ty(Ty::Eqv(mt, a, z)); let k = gn.v(ck, "k", t);
            let t = ck.st.ty(Ty::Eqv(mt, b, z)); let c = gn.v(ck, "c", t);
            v.extend([c0, a, b, z, w, k, c]);
            Ok(v)
        };
        let sh = self.mf_head(&format!("rt_aks{}", n), &mut |ck, gn| {
            let v = ctx(ck, gn)?;
            let (w, k, c) = (v[n + 4], v[n + 5], v[n + 6]);
            let ws_ = ck.esym1(w)?; let l = ck.etr_any(ws_, k)?;
            let t = ck.eqv_of(l, c)?; gn.v(ck, "X", t);
            let r = ck.etr_any(w, c)?;
            ck.eqv_of(k, r)
        })?;
        let uh = self.mf_head(&format!("rt_aku{}", n), &mut |ck, gn| {
            let v = ctx(ck, gn)?;
            let (w, k, c) = (v[n + 4], v[n + 5], v[n + 6]);
            let r = ck.etr_any(w, c)?;
            let t = ck.eqv_of(k, r)?; gn.v(ck, "S", t);
            let ws_ = ck.esym1(w)?; let l = ck.etr_any(ws_, k)?;
            ck.eqv_of(l, c)
        })?;
        let rth = self.mf_head(&format!("rt_akst{}", n), &mut |ck, gn| {
            let v = ctx(ck, gn)?;
            let (w, k, c) = (v[n + 4], v[n + 5], v[n + 6]);
            let ws_ = ck.esym1(w)?; let l = ck.etr_any(ws_, k)?;
            let t = ck.eqv_of(l, c)?; let xv = gn.v(ck, "X", t);
            let sx = ck.coh_at(sh, [v.clone(), vec![xv]].concat())?;
            let u = ck.coh_at(uh, [v.clone(), vec![sx]].concat())?;
            ck.eqv_of(xv, u)
        })?;
        let mut base = ws;
        base.extend([cc, a, b, z, w, k, c]);
        let sx = self.coh_at(sh, [base.clone(), vec![x]].concat())?;
        let st = self.coh_at(rth, [base, vec![x]].concat())?;
        Ok((sx, st))
    }

    /// `rt_aks` for X : v ; k ≡ c with v any ≡ (v : b ≡ a, k : a ≡ z,
    /// c : b ≡ z): S : k ≡ v⁻¹ ; c and ST : X ≡ U(S)
    pub(crate) fn rt_aks_v(&mut self, x: TmId) -> R<(TmId, TmId)> {
        let (_, l, c) = self.eq_ends(x)?;
        let (v, k) = self.etr_parts(l)?;
        let (tt, b, a) = self.eq_ends(v)?;
        let (_, _, z) = self.eq_ends(k)?;
        // tt is a map type, or a cell type over one (one level)
        let cellk: Option<(TyId, TmId, TmId, u32)> = match self.st.tyd(tt).clone() {
            Ty::Arr(mt, s0, t0) if mt != self.st.star => { let g = self.cell_gap(tt)?; Some((mt, s0, t0, g)) }
            Ty::Gap(g, mt, s0, t0) => Some((mt, s0, t0, g)),
            _ => None,
        };
        let mt = cellk.map(|x| x.0).unwrap_or(tt);
        let (ws, cc) = self.io(mt)?;
        let n = ws.len();
        let gl = cellk.map(|x| x.3 as usize == n).unwrap_or(true);
        let g = cellk.map(|x| x.3).unwrap_or(0);
        let iscell = cellk.is_some();
        let ctx = |ck: &mut Checker, gn: &mut crate::grpd::Gen| -> R<Vec<TmId>> {
            let st = ck.st.star;
            let mut vv = ck.objs_n(gn, n, "W");
            let c0 = gn.v(ck, "C", st);
            let mt = ck.st.multi(vv.clone(), c0);
            vv.push(c0);
            let t = if iscell {
                let s0 = gn.v(ck, "s", mt);
                let t0 = gn.v(ck, "t", mt);
                vv.extend([s0, t0]);
                if gl { ck.st.arr(mt, s0, t0) } else { ck.st.ty(Ty::Gap(g, mt, s0, t0)) }
            } else { mt };
            let a = gn.v(ck, "a", t);
            let b = gn.v(ck, "b", t);
            let z = gn.v(ck, "z", t);
            let ty = ck.st.ty(Ty::Eqv(t, b, a)); let v = gn.v(ck, "v", ty);
            let ty = ck.st.ty(Ty::Eqv(t, a, z)); let k = gn.v(ck, "k", ty);
            let ty = ck.st.ty(Ty::Eqv(t, b, z)); let c = gn.v(ck, "c", ty);
            vv.extend([a, b, z, v, k, c]);
            Ok(vv)
        };
        let o = if iscell { n + 3 } else { n + 1 };
        let tag = if iscell { format!("{}c{}", n, g) } else { format!("{}", n) };
        let sh = self.mf_head(&format!("rt_aksv{}", tag), &mut |ck, gn| {
            let w = ctx(ck, gn)?;
            let (v, k, c) = (w[o + 3], w[o + 4], w[o + 5]);
            let l = ck.etr_any(v, k)?;
            let t = ck.eqv_of(l, c)?; gn.v(ck, "X", t);
            let vs = ck.mf_esym(v)?; let r = ck.etr_any(vs, c)?;
            ck.eqv_of(k, r)
        })?;
        let uh = self.mf_head(&format!("rt_akuv{}", tag), &mut |ck, gn| {
            let w = ctx(ck, gn)?;
            let (v, k, c) = (w[o + 3], w[o + 4], w[o + 5]);
            let vs = ck.mf_esym(v)?; let r = ck.etr_any(vs, c)?;
            let t = ck.eqv_of(k, r)?; gn.v(ck, "S", t);
            let l = ck.etr_any(v, k)?;
            ck.eqv_of(l, c)
        })?;
        let rth = self.mf_head(&format!("rt_akstv{}", tag), &mut |ck, gn| {
            let w = ctx(ck, gn)?;
            let (v, k, c) = (w[o + 3], w[o + 4], w[o + 5]);
            let l = ck.etr_any(v, k)?;
            let t = ck.eqv_of(l, c)?; let xv = gn.v(ck, "X", t);
            let sx = ck.coh_at(sh, [w.clone(), vec![xv]].concat())?;
            let u = ck.coh_at(uh, [w.clone(), vec![sx]].concat())?;
            ck.eqv_of(xv, u)
        })?;
        let mut base = ws;
        base.push(cc);
        if let Some((_, s0, t0, _)) = cellk { base.extend([s0, t0]); }
        base.extend([a, b, z, v, k, c]);
        let sx = self.coh_at(sh, [base.clone(), vec![x]].concat())?;
        let st = self.coh_at(rth, [base, vec![x]].concat())?;
        Ok((sx, st))
    }

    /// r ≡ r₀ ; e⁻¹ from E : r ; e ≡ r₀ (≡'s between maps)
    pub(crate) fn rt_solve_tail(&mut self, ee: TmId) -> R<TmId> {
        let (_, l, r0) = self.eq_ends(ee)?;
        let (r, e) = self.etr_parts(l)?;
        let (mt, x, y) = self.eq_ends(r)?;
        let (_, _, z) = self.eq_ends(e)?;
        let (ins, out) = self.io(mt)?;
        let n = ins.len();
        let hd = self.mf_head(&format!("rt_solve_tail{}", n), &mut |ck, gn| {
            let st = ck.st.star;
            let ws = ck.objs_n(gn, n, "W");
            let c = gn.v(ck, "C", st);
            let mt = ck.st.multi(ws, c);
            let x = gn.v(ck, "x", mt); let y = gn.v(ck, "y", mt); let z = gn.v(ck, "z", mt);
            let t = ck.st.ty(Ty::Eqv(mt, x, y)); let r = gn.v(ck, "r", t);
            let t = ck.st.ty(Ty::Eqv(mt, y, z)); let e = gn.v(ck, "e", t);
            let t = ck.st.ty(Ty::Eqv(mt, x, z)); let r0 = gn.v(ck, "r0", t);
            let re = ck.mf_etr(r, e)?;
            let t = ck.eqv_of(re, r0)?; gn.v(ck, "E", t);
            let es = ck.esym1(e)?;
            let rhs = ck.mf_etr(r0, es)?;
            ck.eqv_of(r, rhs)
        })?;
        let mut a = ins; a.extend([out, x, y, z, r, e, r0, ee]);
        self.coh_at(hd, a)
    }

    /// congruence of a right nest in its last factor: rnest(k⃗, t) ≡
    /// rnest(k⃗, t′) from e : t ≡ t′, for a chain c = rnest(k⃗, t)
    pub(crate) fn rt_cong_last(&mut self, c: TmId, nk: usize, e: TmId) -> R<TmId> {
        if nk == 0 { return Ok(e); }
        let Tm::Coh(_, ca) = self.st.tmd(c).clone() else { return Err("cong last: not an etr".into()) };
        let (_, rest) = self.etr_parts(c)?;
        let inner = self.rt_cong_last(rest, nk - 1, e)?;
        self.rt_hcong(c, ca.len() - 1, inner)
    }

    /// Naturality of a coherence X = h(a⃗, ff, rest) : rnest(k⃗, rest) ≡
    /// rnest(t⃗, rest) in its last two arguments: from E19 : ff ≡ ff₀ and
    /// E20 : rest ; E19 ≡ rest₀, X ≡ T(h(a⃗, ff₀, rest₀)), T moving along
    /// E20′ : rest ≡ rest₀ ; E19⁻¹ (congruence, regrouping, whiskering by
    /// E19⁻¹); one head over h's context with ff₀, E19, rest₀, E20
    pub(crate) fn rt_nat_tail(&mut self, x: TmId, e19: TmId, e20: TmId) -> R<TmId> {
        let Tm::Coh(h, args) = self.st.tmd(x).clone() else { return Err("nat tail: not a coherence instance".into()) };
        let hd = self.st.heads.get(h).clone();
        let es = self.st.ctxs.get(hd.ctx).clone();
        let n = es.len();
        let hh = self.mf_head(&format!("rt_nat_tail_{}", h), &mut |ck, gn| {
            let mut g: Vec<TmId> = vec![];
            for (i, en) in es.iter().enumerate() {
                let ty = ck.st.inst_ty(en.ty, &g);
                g.push(gn.v(ck, &format!("x{}", i), ty));
            }
            let (ff, rest) = (g[n - 2], g[n - 1]);
            let fft = ck.infer(ff)?;
            let ff0 = gn.v(ck, "ff0", fft);
            let t = ck.st.ty(Ty::Eqv(fft, ff, ff0)); let e19 = gn.v(ck, "E19", t);
            let (rmt, rx, _) = ck.eq_ends(rest)?;
            let t = ck.st.ty(Ty::Eqv(rmt, rx, ff0)); let rest0 = gn.v(ck, "rest0", t);
            let re = ck.mf_etr(rest, e19)?;
            let t = ck.eqv_of(re, rest0)?; let e20 = gn.v(ck, "E20", t);
            let xg = ck.coh_at(h, g.clone())?;
            let mut g0 = g.clone(); g0[n - 2] = ff0; g0[n - 1] = rest0;
            let x0 = ck.coh_at(h, g0)?;
            let (_, ll, rr) = ck.eq_ends(xg)?;
            let mut kf = vec![]; ck.abc_etr_factors(ll, &mut kf);
            let mut tf = vec![]; ck.abc_etr_factors(rr, &mut tf);
            if kf.last() != Some(&rest) || tf.last() != Some(&rest) { return Err("nat tail: sides do not end in the tail".into()); }
            let (nk, nt) = (kf.len() - 1, tf.len() - 1);
            let e19s = ck.esym1(e19)?;
            let e20p = ck.rt_solve_tail(e20)?;
            let c1 = ck.rt_cong_last(ll, nk, e20p)?;
            let mut f2 = kf[..nk].to_vec(); f2.push(rest0); f2.push(e19s);
            let c2 = ck.rt_regroup(&f2, nk + 1)?;
            let (_, _, c2r) = ck.eq_ends(c2)?;
            let Tm::Coh(_, c2a) = ck.st.tmd(c2r).clone() else { return Err("nat tail: etr".into()) };
            let c3 = ck.rt_hcong(c2r, c2a.len() - 3, x0)?;
            let mut f4 = tf[..nt].to_vec(); f4.push(rest0); f4.push(e19s);
            let c4 = ck.rt_regroup(&f4, nt + 1)?;
            let c4s = ck.mf_esym(c4)?;
            let (_, c4l, _) = ck.eq_ends(c4)?;
            let e20ps = ck.mf_esym(e20p)?;
            let c5 = ck.rt_cong_last(c4l, nt, e20ps)?;
            let tt = ck.mf_chain(vec![c1, c2, c3, c4s, c5])?;
            ck.eqv_of(xg, tt)
        })?;
        let (_, _, ff0) = self.eq_ends(e19)?;
        let (_, _, rest0) = self.eq_ends(e20)?;
        let mut a = args;
        a.extend([ff0, e19, rest0, e20]);
        self.coh_at(hh, a)
    }

    /// The right nest k₁ ; (k₂ ; (… ; kₘ)) of a chain of ≡'s
    pub(crate) fn rt_rnest(&mut self, ks: &[TmId]) -> R<TmId> {
        let mut r = *ks.last().ok_or("rnest: empty")?;
        for &k in ks[..ks.len() - 1].iter().rev() { r = self.mf_etr(k, r)?; }
        Ok(r)
    }

    /// Regrouping of a chain of ≡'s between maps: rnest(k⃗) ≡
    /// rnest(k₁..k_j) ; rnest(k_{j+1}..kₘ), one generic head per (n, m, j)
    pub(crate) fn rt_regroup(&mut self, ks: &[TmId], j: usize) -> R<TmId> {
        let m = ks.len();
        if j == 0 || j >= m { return Err("regroup: split out of range".into()); }
        let (mt, x0, _) = self.eq_ends(ks[0])?;
        let (ins, out) = self.io(mt)?;
        let n = ins.len();
        let hd = self.mf_head(&format!("rt_regroup{}_{}_{}", n, m, j), &mut |ck, gn| {
            let st = ck.st.star;
            let ws = ck.objs_n(gn, n, "W");
            let c = gn.v(ck, "C", st);
            let mt = ck.st.multi(ws, c);
            let mut x = gn.v(ck, "x0", mt);
            let mut kv = vec![];
            for i in 0..m {
                let y = gn.v(ck, &format!("x{}", i + 1), mt);
                let t = ck.st.ty(Ty::Eqv(mt, x, y));
                kv.push(gn.v(ck, &format!("k{}", i + 1), t));
                x = y;
            }
            let l = ck.rt_rnest(&kv)?;
            let a = ck.rt_rnest(&kv[..j])?;
            let b = ck.rt_rnest(&kv[j..])?;
            let r = ck.mf_etr(a, b)?;
            ck.eqv_of(l, r)
        })?;
        let mut args = ins;
        args.push(out);
        args.push(x0);
        for &k in ks {
            let (_, _, y) = self.eq_ends(k)?;
            args.push(y);
            args.push(k);
        }
        self.coh_at(hd, args)
    }

    /// For a regrouping coherence K : rnest(f₁..f_N) ≡ rnest(f₁..f_j) ;
    /// rnest(f_{j+1}..f_N) (an instance of a head h), K ≡ rt_regroup(f₁..f_j,
    /// rnest(f_{j+1}..f_N)) at j: the same regrouping with the tail as one
    /// factor; one head over h's context
    pub(crate) fn rt_regroup_tail(&mut self, kreg: TmId, j: usize) -> R<TmId> {
        let Tm::Coh(h, args) = self.st.tmd(kreg).clone() else { return Err("regroup tail: not a coherence instance".into()) };
        let hd = self.st.heads.get(h).clone();
        let es = self.st.ctxs.get(hd.ctx).clone();
        let hh = self.mf_head(&format!("rt_regtail_{}_{}", h, j), &mut |ck, gn| {
            let mut g: Vec<TmId> = vec![];
            for (i, en) in es.iter().enumerate() {
                let ty = ck.st.inst_ty(en.ty, &g);
                g.push(gn.v(ck, &format!("x{}", i), ty));
            }
            let l = ck.coh_at(h, g.clone())?;
            let (_, flat, _) = ck.eq_ends(l)?;
            let mut f = vec![]; ck.abc_etr_factors(flat, &mut f);
            if j >= f.len() { return Err("regroup tail: split out of range".into()); }
            let tail = ck.rt_rnest(&f[j..])?;
            let mut f2 = f[..j].to_vec(); f2.push(tail);
            let r = ck.rt_regroup(&f2, j)?;
            ck.eqv_of(l, r)
        })?;
        self.coh_at(hh, args)
    }

    /// Congruence of a coherence instance t = h(a⃗) in its argument i, along
    /// e : a_i ≡ y: h(a⃗) ≡ h(a⃗ with a_i := y), one head over h's context
    /// with y and e (e contracts y); no later entry of h may depend on a_i
    pub(crate) fn rt_hcong(&mut self, t: TmId, i: usize, e: TmId) -> R<TmId> {
        let Tm::Coh(h, args) = self.st.tmd(t).clone() else { return Err("hcong: not a coherence instance".into()) };
        let hd = self.st.heads.get(h).clone();
        let es = self.st.ctxs.get(hd.ctx).clone();
        let n = es.len();
        if i >= n { return Err("hcong: no such argument".into()); }
        let hh = self.mf_head(&format!("rt_hcong_{}_{}", h, i), &mut |ck, gn| {
            let mut g: Vec<TmId> = vec![];
            for (j, en) in es.iter().enumerate() {
                let ty = ck.st.inst_ty(en.ty, &g);
                if j > i {
                    let mut ws = vec![]; ck.st.vars_in_ty(ty, &mut ws);
                    if let Tm::Var(vi) = ck.st.tmd(g[i]).clone() { if ws.contains(&vi) { return Err(format!("hcong: entry {} depends on entry {}", j, i)); } }
                }
                let v = gn.v(ck, &format!("x{}", j), ty);
                g.push(v);
            }
            let ti = ck.infer(g[i])?;
            let y = gn.v(ck, "y", ti);
            let et = ck.st.ty(Ty::Eqv(ti, g[i], y));
            gn.v(ck, "e", et);
            let l = ck.coh_at(h, g.clone())?;
            let mut g2 = g.clone(); g2[i] = y;
            let r = ck.coh_at(h, g2)?;
            ck.eqv_of(l, r)
        })?;
        let y = self.eq_rhs_of(e)?;
        let mut a = args;
        a.extend([y, e]);
        self.coh_at(hh, a)
    }

    /// The solve round trip of X : L ≡ mv2(kf, kg, ks, kt; m) (a 2-cell
    /// moved along ≡'s of its 0- and 1-boundary): S : m ≡ mv2(kf⁻¹, kg⁻¹,
    /// ks′, kt′; L), with ks′ : mv(s₂; kf⁻¹, kg⁻¹) ≡ s a coherence, and
    /// ST : X ≡ U(S); all coherences (X contracts L, then the k's their
    /// right ends)
    pub(crate) fn rt_mv2s(&mut self, x: TmId) -> R<(TmId, TmId)> {
        let (_, _, r) = self.eq_ends(x)?;
        let Tm::Coh(_, ra) = self.st.tmd(r).clone() else { return Err("MV2S: not a move".into()) };
        if ra.len() < 14 { return Err("MV2S: not a move".into()); }
        let k = ra.len();
        let n = k - 14;
        let tail: Vec<TmId> = ra[k - 13..].to_vec();
        let ctx = |ck: &mut Checker, gn: &mut crate::grpd::Gen| -> R<(Vec<TmId>, Vec<TmId>)> {
            let v = ck.mv2_ctx(gn, n)?;
            let all: Vec<TmId> = gn.vs.iter().map(|&w| ck.st.var(w)).collect();
            Ok((v, all))
        };
        // ks′ : mv(s₂; kf⁻¹, kg⁻¹) ≡ s
        let ksh = self.mf_head(&format!("rt_mv2ks{}", n), &mut |ck, gn| {
            let st = ck.st.star;
            let mut ws = ck.objs_n(gn, n, "W");
            let c0 = gn.v(ck, "C", st);
            let mt = ck.st.multi(ws.clone(), c0);
            let f = gn.v(ck, "f", mt); let f2 = gn.v(ck, "f2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f, f2)); let kf = gn.v(ck, "kf", t);
            let g = gn.v(ck, "g", mt); let g2 = gn.v(ck, "g2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, g, g2)); let kg = gn.v(ck, "kg", t);
            let ct = ck.st.arr(mt, f, g); let ct2 = ck.st.arr(mt, f2, g2);
            let s0 = gn.v(ck, "s", ct); let s2 = gn.v(ck, "s2", ct2);
            let ms = ck.mv(s0, kf, kg)?;
            let t = ck.eqv_of(ms, s2)?; gn.v(ck, "ks", t);
            let kfs = ck.esym1(kf)?; let kgs = ck.esym1(kg)?;
            let l = ck.mv(s2, kfs, kgs)?;
            ws.clear();
            ck.eqv_of(l, s0)
        })?;
        let ksp = |ck: &mut Checker, all: &[TmId], kf: TmId, kg: TmId, ks: TmId| -> R<TmId> {
            let (mt, f, f2) = ck.eq_ends(kf)?;
            let (_, g, g2) = ck.eq_ends(kg)?;
            let (_, ms, s2) = ck.eq_ends(ks)?;
            let Tm::Coh(_, ma) = ck.st.tmd(ms).clone() else { return Err("MV2S: ks".into()) };
            let s0 = *ma.last().unwrap();
            let (ins, out) = ck.io(mt)?;
            let _ = all;
            let mut a = ins; a.extend([out, f, f2, kf, g, g2, kg, s0, s2, ks]);
            ck.coh_at(ksh, a).map_err(|e| format!("MV2S ks': {}", e))
        };
        let target = |ck: &mut Checker, all: &[TmId], v: &[TmId], l: TmId| -> R<TmId> {
            let (kf, kg, ks, kt) = (v[0], v[1], v[2], v[3]);
            let kfs = ck.esym1(kf)?; let kgs = ck.esym1(kg)?;
            let ks2 = ksp(ck, all, kf, kg, ks)?;
            let kt2 = ksp(ck, all, kf, kg, kt)?;
            ck.mv2_at(kfs, kgs, ks2, kt2, l)
        };
        let sh = self.mf_head(&format!("rt_mv2s{}", n), &mut |ck, gn| {
            let (v, all) = ctx(ck, gn)?;
            let (kf, kg, ks, kt, m, s2, t2) = (v[0], v[1], v[2], v[3], v[4], v[5], v[6]);
            let ts2 = ck.infer(s2)?; let lt = ck.st.arr(ts2, s2, t2);
            let l = gn.v(ck, "L", lt);
            let mm = ck.mv2_at(kf, kg, ks, kt, m)?;
            let t = ck.eqv_of(l, mm)?; gn.v(ck, "X", t);
            let r = target(ck, &all, &v, l)?;
            ck.eqv_of(m, r)
        })?;
        let uh = self.mf_head(&format!("rt_mv2u{}", n), &mut |ck, gn| {
            let (v, all) = ctx(ck, gn)?;
            let (kf, kg, ks, kt, m, s2, t2) = (v[0], v[1], v[2], v[3], v[4], v[5], v[6]);
            let ts2 = ck.infer(s2)?; let lt = ck.st.arr(ts2, s2, t2);
            let l = gn.v(ck, "L", lt);
            let r = target(ck, &all, &v, l)?;
            let t = ck.eqv_of(m, r)?; gn.v(ck, "S", t);
            let mm = ck.mv2_at(kf, kg, ks, kt, m)?;
            ck.eqv_of(l, mm)
        })?;
        let rth = self.mf_head(&format!("rt_mv2st{}", n), &mut |ck, gn| {
            let (v, all) = ctx(ck, gn)?;
            let (kf, kg, ks, kt, m, s2, t2) = (v[0], v[1], v[2], v[3], v[4], v[5], v[6]);
            let ts2 = ck.infer(s2)?; let lt = ck.st.arr(ts2, s2, t2);
            let l = gn.v(ck, "L", lt);
            let mm = ck.mv2_at(kf, kg, ks, kt, m)?;
            let t = ck.eqv_of(l, mm)?; let xv = gn.v(ck, "X", t);
            let mut a1 = all.clone(); a1.extend([l, xv]);
            let sx = ck.coh_at(sh, a1).map_err(|e| format!("MV2S rt S: {}", e))?;
            let mut a2 = all.clone(); a2.extend([l, sx]);
            let u = ck.coh_at(uh, a2).map_err(|e| format!("MV2S rt U: {}", e))?;
            ck.eqv_of(xv, u)
        })?;
        let (_, l, _) = self.eq_ends(x)?;
        let mut base: Vec<TmId> = ra[..n + 1].to_vec();
        base.extend(tail);
        base.push(l);
        let sx = self.coh_at(sh, [base.clone(), vec![x]].concat()).map_err(|e| format!("MV2S S: {}", e))?;
        let st = self.coh_at(rth, [base, vec![x]].concat()).map_err(|e| format!("MV2S ST: {}", e))?;
        Ok((sx, st))
    }

    /// The solve round trip of a cell X : L ≡ mv(m; k_a, k_b) (a cell moved
    /// along two ≡'s): S : m ≡ mv(L; k_a⁻¹, k_b⁻¹) and ST : X ≡ U(S), three
    /// coherences, so that a GEN can take S (contracting m) and ST
    /// (contracting X) as atoms
    pub(crate) fn rt_mvs(&mut self, x: TmId) -> R<(TmId, TmId)> {
        let (_, l, r) = self.eq_ends(x)?;
        let Tm::Coh(_, ra) = self.st.tmd(r).clone() else { return Err("MVS: not a move".into()) };
        if ra.len() < 8 { return Err("MVS: not a move".into()); }
        let k = ra.len();
        let (a, a2, ka, b, b2, kb, m) = (ra[k - 7], ra[k - 6], ra[k - 5], ra[k - 4], ra[k - 3], ra[k - 2], ra[k - 1]);
        let tm = self.infer(m)?;
        let g = self.cell_gap(tm)?;
        let (base, _, _) = self.cell_parts(tm, "MVS")?;
        let (ins, out) = self.io(base)?;
        let n = ins.len();
        let gl = g as usize == n;
        let ctx = |ck: &mut Checker, gn: &mut crate::grpd::Gen| -> R<Vec<TmId>> {
            let st = ck.st.star;
            let mut v = ck.objs_n(gn, n, "W");
            let c0 = gn.v(ck, "C", st);
            let mt = ck.st.multi(v.clone(), c0);
            let a = gn.v(ck, "a", mt);
            let a2 = gn.v(ck, "a2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, a, a2)); let ka = gn.v(ck, "ka", t);
            let b = gn.v(ck, "b", mt);
            let b2 = gn.v(ck, "b2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, b, b2)); let kb = gn.v(ck, "kb", t);
            let cell = |ck: &mut Checker, s: TmId, u: TmId| if gl { ck.st.arr(mt, s, u) } else { ck.st.ty(Ty::Gap(g, mt, s, u)) };
            let t = cell(ck, a, b); let m = gn.v(ck, "m", t);
            let t = cell(ck, a2, b2); let l = gn.v(ck, "L", t);
            v.extend([c0, a, a2, ka, b, b2, kb, m, l]);
            Ok(v)
        };
        let sh = self.mf_head(&format!("rt_mvs{}_{}", n, g), &mut |ck, gn| {
            let v = ctx(ck, gn)?;
            let (ka, kb, m, l) = (v[n + 3], v[n + 6], v[n + 7], v[n + 8]);
            let mv = ck.mv(m, ka, kb)?;
            let t = ck.eqv_of(l, mv)?; gn.v(ck, "X", t);
            let kas = ck.esym1(ka)?; let kbs = ck.esym1(kb)?;
            let r = ck.mv(l, kas, kbs)?;
            ck.eqv_of(m, r)
        })?;
        let uh = self.mf_head(&format!("rt_mvu{}_{}", n, g), &mut |ck, gn| {
            let v = ctx(ck, gn)?;
            let (ka, kb, m, l) = (v[n + 3], v[n + 6], v[n + 7], v[n + 8]);
            let kas = ck.esym1(ka)?; let kbs = ck.esym1(kb)?;
            let r = ck.mv(l, kas, kbs)?;
            let t = ck.eqv_of(m, r)?; gn.v(ck, "S", t);
            let mv = ck.mv(m, ka, kb)?;
            ck.eqv_of(l, mv)
        })?;
        let rth = self.mf_head(&format!("rt_mvst{}_{}", n, g), &mut |ck, gn| {
            let v = ctx(ck, gn)?;
            let (ka, kb, m, l) = (v[n + 3], v[n + 6], v[n + 7], v[n + 8]);
            let mv = ck.mv(m, ka, kb)?;
            let t = ck.eqv_of(l, mv)?; let xv = gn.v(ck, "X", t);
            let sx = ck.coh_at(sh, [v.clone(), vec![xv]].concat())?;
            let u = ck.coh_at(uh, [v.clone(), vec![sx]].concat())?;
            ck.eqv_of(xv, u)
        })?;
        let mut base_ = ins;
        base_.extend([out, a, a2, ka, b, b2, kb, m, l]);
        let sx = self.coh_at(sh, [base_.clone(), vec![x]].concat())?;
        let st = self.coh_at(rth, [base_, vec![x]].concat())?;
        Ok((sx, st))
    }

    /// LKRT : X ≡ UNLKR(LKR(X)), the round trip of `rt_lkr` (a coherence
    /// over LKR's context), so that a GEN can take Λ := LKR(X) as an atom
    /// that contracts the lift's equation and LKRT as one that contracts X
    pub(crate) fn rt_lkrt(&mut self, x: TmId) -> R<TmId> {
        let lam = self.rt_lkr(x)?;
        let (_, l, r) = self.eq_ends(x)?;
        let (as_, b) = self.etr_parts(l)?;
        let a = self.esym_arg_pub(as_)?;
        let (ls, d) = self.etr_parts(b)?;
        let ll = self.esym_arg_pub(ls)?;
        let (mt, nn, pp) = self.eq_ends(ll)?;
        let (_, _, uu) = self.eq_ends(d)?;
        let (_, _, hh) = self.eq_ends(a)?;
        let (ws, c) = self.io(mt)?;
        let n = ws.len();
        // UNLKR : A⁻¹ ; (L⁻¹ ; D) ≡ R from Λ : L ≡ D ; (R⁻¹ ; A⁻¹)
        let un = self.mf_head(&format!("rt_unlkr{}", n), &mut |ck, gn| {
            let st = ck.st.star;
            let ws = ck.objs_n(gn, n, "W");
            let c = gn.v(ck, "C", st);
            let mt = ck.st.multi(ws.clone(), c);
            let nn = gn.v(ck, "N", mt);
            let pp = gn.v(ck, "P", mt);
            let uu = gn.v(ck, "U", mt);
            let hh = gn.v(ck, "H", mt);
            let t = ck.st.ty(Ty::Eqv(mt, nn, pp)); let ll = gn.v(ck, "L", t);
            let t = ck.st.ty(Ty::Eqv(mt, nn, uu)); let d = gn.v(ck, "D", t);
            let t = ck.st.ty(Ty::Eqv(mt, pp, hh)); let a = gn.v(ck, "A", t);
            let t = ck.st.ty(Ty::Eqv(mt, hh, uu)); let r = gn.v(ck, "R", t);
            let as_ = ck.esym1(a)?; let rs = ck.esym1(r)?;
            let y = ck.etr_any(rs, as_)?; let z = ck.etr_any(d, y)?;
            let t = ck.eqv_of(ll, z)?; gn.v(ck, "Lam", t);
            let ls = ck.esym1(ll)?;
            let b = ck.etr_any(ls, d)?; let l = ck.etr_any(as_, b)?;
            ck.eqv_of(l, r)
        })?;
        let mut args = ws.clone();
        args.extend([c, nn, pp, uu, hh, ll, d, a, r, lam]);
        let unl = self.coh_at(un, args)?;
        let hd = self.mf_head(&format!("rt_lkrt{}", n), &mut |ck, gn| {
            let st = ck.st.star;
            let ws = ck.objs_n(gn, n, "W");
            let c = gn.v(ck, "C", st);
            let mt = ck.st.multi(ws.clone(), c);
            let nn = gn.v(ck, "N", mt);
            let pp = gn.v(ck, "P", mt);
            let uu = gn.v(ck, "U", mt);
            let hh = gn.v(ck, "H", mt);
            let t = ck.st.ty(Ty::Eqv(mt, nn, pp)); let ll = gn.v(ck, "L", t);
            let t = ck.st.ty(Ty::Eqv(mt, nn, uu)); let d = gn.v(ck, "D", t);
            let t = ck.st.ty(Ty::Eqv(mt, pp, hh)); let a = gn.v(ck, "A", t);
            let t = ck.st.ty(Ty::Eqv(mt, hh, uu)); let r = gn.v(ck, "R", t);
            let as_ = ck.esym1(a)?; let ls = ck.esym1(ll)?;
            let b = ck.etr_any(ls, d)?; let l = ck.etr_any(as_, b)?;
            let t = ck.eqv_of(l, r)?; let x = gn.v(ck, "X", t);
            let lam = ck.rt_lkr(x)?;
            let mut args = ws.clone();
            args.extend([c, nn, pp, uu, hh, ll, d, a, r, lam]);
            let unl = ck.coh_at(un, args)?;
            ck.eqv_of(x, unl)
        })?;
        let _ = unl;
        let mut args = ws;
        args.extend([c, nn, pp, uu, hh, ll, d, a, r, x]);
        self.coh_at(hd, args)
    }

    /// BRT : L ≡ D ; (L⁻¹ ; D)⁻¹ for L : N ≡ P, D : N ≡ U (≡'s between maps):
    /// with β := L⁻¹ ; D as an atom (contracting U), BRT contracts L
    pub(crate) fn rt_brt(&mut self, ll: TmId, d: TmId) -> R<TmId> {
        let (mt, nn, pp) = self.eq_ends(ll)?;
        let (_, _, uu) = self.eq_ends(d)?;
        let (ws, c) = self.io(mt)?;
        let n = ws.len();
        let hd = self.mf_head(&format!("rt_brt{}", n), &mut |ck, gn| {
            let st = ck.st.star;
            let ws = ck.objs_n(gn, n, "W");
            let c = gn.v(ck, "C", st);
            let mt = ck.st.multi(ws.clone(), c);
            let nn = gn.v(ck, "N", mt);
            let pp = gn.v(ck, "P", mt);
            let uu = gn.v(ck, "U", mt);
            let t = ck.st.ty(Ty::Eqv(mt, nn, pp)); let ll = gn.v(ck, "L", t);
            let t = ck.st.ty(Ty::Eqv(mt, nn, uu)); let d = gn.v(ck, "D", t);
            let ls = ck.esym1(ll)?; let b = ck.etr_any(ls, d)?; let bs = ck.esym1(b)?;
            let r = ck.etr_any(d, bs)?;
            ck.eqv_of(ll, r)
        })?;
        let mut args = ws;
        args.extend([c, nn, pp, uu, ll, d]);
        self.coh_at(hd, args)
    }

    /// SRT : d ≡ (S⁻¹ ; E⁻¹) for d : N ≡ Q, E : Q ≡ P, S := E⁻¹ ; d⁻¹ : P ≡ N
    /// (the solve round trip for a (con) cell whose end is P behind E)
    pub(crate) fn rt_srt(&mut self, d: TmId, e: TmId) -> R<(TmId, TmId)> {
        let (mt, nn, qq) = self.eq_ends(d)?;
        let (_, _, pp) = self.eq_ends(e)?;
        let (ws, c) = self.io(mt)?;
        let n = ws.len();
        let hd = self.mf_head(&format!("rt_srt{}", n), &mut |ck, gn| {
            let st = ck.st.star;
            let ws = ck.objs_n(gn, n, "W");
            let c = gn.v(ck, "C", st);
            let mt = ck.st.multi(ws.clone(), c);
            let nn = gn.v(ck, "N", mt);
            let qq = gn.v(ck, "Q", mt);
            let pp = gn.v(ck, "P", mt);
            let t = ck.st.ty(Ty::Eqv(mt, nn, qq)); let d = gn.v(ck, "d", t);
            let t = ck.st.ty(Ty::Eqv(mt, qq, pp)); let e = gn.v(ck, "E", t);
            let es = ck.esym1(e)?; let ds = ck.esym1(d)?;
            let s = ck.etr_any(es, ds)?;
            let ss = ck.esym1(s)?; let r = ck.etr_any(ss, es)?;
            ck.eqv_of(d, r)
        })?;
        let es = self.esym1(e)?; let ds = self.esym1(d)?;
        let s = self.etr_any(es, ds)?;
        let mut args = ws;
        args.extend([c, nn, qq, pp, d, e]);
        Ok((s, self.coh_at(hd, args)?))
    }

    pub(crate) fn tms_in_ty_pub(&self, t: TyId, out: &mut Vec<TmId>) { self.tms_in_ty_c(t, out) }

    pub(crate) fn tms_in_ty_c(&self, t: TyId, out: &mut Vec<TmId>) {
        match self.st.tyd(t).clone() {
            Ty::Star => {}
            Ty::Arr(b, x, y) | Ty::Eqv(b, x, y) | Ty::Gap(_, b, x, y) => { out.push(x); out.push(y); self.tms_in_ty_c(b, out); }
            Ty::Multi(ws, z) => { out.extend(ws); out.push(z); }
        }
    }

    /// MVW : mv(u[i]; U ▹ x₀, U ▹ x₁) ≡ v[i] for U : u ≡ v over (W⃗, K ▸ C)
    /// and i : x₀ → x₁ a cell between points of K
    pub(crate) fn rt_mvw(&mut self, uu: TmId, ws: &[TmId], z0: TmId, z1: TmId, zi: TmId) -> R<TmId> {
        let n = ws.len();
        let hd = self.mf_head(&format!("rt_mvw{}", n), &mut |ck, g| {
            let s = ck.st.star;
            let ws = ck.objs_n(g, n, "W");
            let kk = g.v(ck, "K", s);
            let c = g.v(ck, "C", s);
            let mtk = ck.st.multi([ws.clone(), vec![kk]].concat(), c);
            let u = g.v(ck, "u", mtk);
            let v = g.v(ck, "v", mtk);
            let t = ck.st.ty(Ty::Eqv(mtk, u, v));
            let uu = g.v(ck, "U", t);
            let pk = ck.st.multi(vec![], kk);
            let z0 = g.v(ck, "z0", pk);
            let z1 = g.v(ck, "z1", pk);
            let it = ck.st.arr(pk, z0, z1);
            let zi = g.v(ck, "zi", it);
            let ui = ck.plug(u, &ws, &[zi])?;
            let vi = ck.plug(v, &ws, &[zi])?;
            let w0 = ck.acs_wz(uu, &ws, z0)?;
            let w1 = ck.acs_wz(uu, &ws, z1)?;
            let l = ck.mv(ui, w0, w1)?;
            ck.eqv_of(l, vi)
        })?;
        let (mtk, u, v) = self.eq_ends(uu)?;
        let (ins, c) = self.io(mtk)?;
        let mut args = ws.to_vec();
        args.extend([ins[n], c, u, v, uu, z0, z1, zi]);
        self.coh_at(hd, args)
    }

    /// G : e ; d ≡ k from A : e⁻¹ ; k ≡ d (≡'s of maps)
    pub(crate) fn rt_ak2g(&mut self, a: TmId) -> R<TmId> {
        let (_, l, d) = self.eq_ends(a)?;
        let (es, k) = self.etr_parts(l)?;
        let e = self.esym_arg_pub(es)?;
        let (mt, x, y) = self.eq_ends(e)?;
        let (_, _, z) = self.eq_ends(k)?;
        let n = self.rt_n_of_move(e)?;
        let hd = self.rt_head(&format!("rt_ak2g{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let x = gn.v(ck, "x", mt);
            let y = gn.v(ck, "y", mt);
            let t = ck.st.ty(Ty::Eqv(mt, x, y));
            let e = gn.v(ck, "e", t);
            let z = gn.v(ck, "z", mt);
            let t = ck.st.ty(Ty::Eqv(mt, x, z));
            let k = gn.v(ck, "k", t);
            let t = ck.st.ty(Ty::Eqv(mt, y, z));
            let d = gn.v(ck, "d", t);
            let es = ck.esym1(e)?;
            let l = ck.etr_any(es, k)?;
            let at = ck.eqv_of(l, d)?;
            gn.v(ck, "A", at);
            let ed = ck.etr_any(e, d)?;
            ck.eqv_of(ed, k)
        })?;
        let _ = (mt, x, y, z);
        self.rt_inst(hd, &[("e", e), ("k", k), ("d", d), ("A", a)])
    }

    /// L(d, d₀, d₁, dᵢ) : mv(d[i]; d₀, d₁) ≡ r, κᵢ of the lift moved along
    /// U(d…) : lift ≡ d and the ends' Ak: MVW⁻¹, then MVMV, then the moves
    /// G_ε : (U ▹ x_ε) ; d_ε ≡ κ_ε(lift) from Ak_ε, then κᵢ(lift)
    fn rt_ai_l(&mut self, f: &[TmId], ins: &[TmId], d: TmId, d0: TmId, d1: TmId, di: TmId, ud: TmId, ak0: TmId, ak1: TmId) -> R<TmId> {
        let bi = self.interval()?;
        let ups: Vec<TmId> = (1..=3).map(|x| self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]))).collect();
        let _ = (d, di);
        let lift = self.acs_sg_pub(SgK::ArrL, f.to_vec())?;
        let kli = self.acs_sg_pub(SgK::ArrKi, f.to_vec())?;
        let w0 = self.acs_wz(ud, ins, ups[0])?;
        let w1 = self.acs_wz(ud, ins, ups[1])?;
        let mvw = self.rt_mvw(ud, ins, ups[0], ups[1], ups[2])?;
        let c1 = { let x = self.acs_mvcong_pub(mvw, d0, d1)?; self.mf_esym(x)? };
        let li = self.plug(lift, ins, &[ups[2]])?;
        let c2 = self.acc_mvmv(li, w0, w1, d0, d1)?;
        let g0 = self.rt_ak2g(ak0)?;
        let g1 = self.rt_ak2g(ak1)?;
        let c3 = self.abc_mvk(li, g0, g1)?;
        self.mf_chain(vec![c1, c2, c3, kli])
    }

    /// Ai : L(c, k₀, k₁, kᵢ) ≡ kᵢ, the interior-point companion of `arr_ak_at`:
    /// (unit) at the family C″ := L(d…) ≡ dᵢ, with its base at the lift from
    /// (unit-β) of U and of both Ak's (one GEN)
    pub(crate) fn rt_ai_at(&mut self, p: TmId, q: TmId, r: TmId, c: TmId, k0: TmId, k1: TmId, ki: TmId) -> R<TmId> {
        let bi = self.interval()?;
        let (ins, out, g, tp, tr) = self.arrow_parts(p, q, r)?;
        if g as usize != ins.len() { return Err("Ai: at the last slot only".into()); }
        let u = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        let mut ins2 = ins.clone();
        ins2.push(u);
        let cty = self.st.multi(ins2, out);
        let f = vec![p, q, r];
        let lift = self.acs_sg_pub(SgK::ArrL, f.clone())?;
        let kl0 = self.acs_sg_pub(SgK::ArrK0, f.clone())?;
        let kl1 = self.acs_sg_pub(SgK::ArrK1, f.clone())?;
        let kli = self.acs_sg_pub(SgK::ArrKi, f.clone())?;
        let m0 = Marks::default();
        let mk = |ck: &mut Checker| -> R<(Vec<VarId>, Vec<TmId>)> {
            let dv = ck.st.fresh_var("d", cty, m0);
            let d = ck.st.var(dv);
            let c0 = ck.arrow_end(bi, d, g, 1)?;
            let c1 = ck.arrow_end(bi, d, g, 2)?;
            let t0 = ck.st.ty(Ty::Eqv(tp, c0, p));
            let t1 = ck.st.ty(Ty::Eqv(tp, c1, q));
            let d0v = ck.st.fresh_var("d0", t0, m0);
            let d1v = ck.st.fresh_var("d1", t1, m0);
            let (d0, d1) = (ck.st.var(d0v), ck.st.var(d1v));
            let (_, _, ti) = ck.arrow_cells_ty(bi, d, g, p, q, r, tp, tr, d0, d1)?;
            let div = ck.st.fresh_var("di", ti, m0);
            let di = ck.st.var(div);
            Ok((vec![dv, d0v, d1v, div], vec![d, d0, d1, di]))
        };
        let (v0, t0v) = mk(self)?;
        let body0 = self.st.ty(Ty::Eqv(cty, lift, t0v[0]));
        let cc = self.st.close_ty(body0, &v0);
        let pc = self.refl_any(lift)?;
        // the family C″
        let (v1, t1v) = mk(self)?;
        let ud = self.acs_sg_pub(SgK::ArrU(cc), [f.clone(), t1v.clone(), vec![pc]].concat())?;
        let ak0 = self.arr_ak_at(p, q, r, t1v[0], t1v[1], t1v[2], t1v[3], 0)?;
        let ak1 = self.arr_ak_at(p, q, r, t1v[0], t1v[1], t1v[2], t1v[3], 1)?;
        let l = self.rt_ai_l(&f, &ins, t1v[0], t1v[1], t1v[2], t1v[3], ud, ak0, ak1)?;
        let lt = self.infer(l)?;
        let body1 = self.st.ty(Ty::Eqv(lt, l, t1v[3]));
        let c1 = self.st.close_ty(body1, &v1);
        // the base at the lift
        let ul = self.acs_sg_pub(SgK::ArrU(cc), [f.clone(), vec![lift, kl0, kl1, kli, pc]].concat())?;
        let ub = self.acs_sg_pub(SgK::ArrUB(cc), [f.clone(), vec![pc]].concat())?;
        let akl0 = self.arr_ak_at(p, q, r, lift, kl0, kl1, kli, 0)?;
        let akl1 = self.arr_ak_at(p, q, r, lift, kl0, kl1, kli, 1)?;
        let akb0 = self.rt_akb(akl0)?;
        let akb1 = self.rt_akb(akl1)?;
        let ll = self.rt_ai_l(&f, &ins, lift, kl0, kl1, kli, ul, akl0, akl1)?;
        let mut atoms: Vec<(String, TmId)> = vec![];
        for (i, &w) in ins.iter().enumerate() { atoms.push((format!("W{}", i), w)); }
        let ups: Vec<TmId> = (1..=3).map(|x| self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]))).collect();
        atoms.extend([("K".into(), u), ("z0".into(), ups[0]), ("z1".into(), ups[1]), ("zi".into(), ups[2]), ("C".into(), out), ("!p".into(), p), ("!q".into(), q), ("!r".into(), r), ("s".into(), lift), ("k0".into(), kl0), ("k1".into(), kl1), ("ki".into(), kli), ("X".into(), ul), ("!UB".into(), ub), ("A0".into(), akl0), ("!AB0".into(), akb0), ("A1".into(), akl1), ("!AB1".into(), akb1)]);
        let atr: Vec<(&str, TmId)> = atoms.iter().map(|(n, t)| (n.as_str(), *t)).collect();
        let base = self.rt_gen_k(Some(&format!("ai_base{}", ins.len())), ll, kli, &atr).map_err(|e| format!("[Ai base] {}", e))?;
        self.acs_sg_pub(SgK::ArrU(c1), [f, vec![c, k0, k1, ki, base]].concat())
    }

    /// (unit) J over an arrunit U : ℓ ≡ d out of ℓ = [p, q, r] (`a2` =
    /// p, q, r, d, d₀, d₁, dᵢ): an ≡ L ≡ R whose sides mention d only through
    /// U's data. The family C(d…) := L(d…) ≡ R(d…) is read off L and R with
    /// d's data named apart; its base at the lift (d := ℓ, where every arrunit
    /// at ℓ meets its (unit-β)) is one GEN.
    pub(crate) fn rt_jarr(&mut self, l: TmId, r: TmId, a2: &[TmId], extra: &[(&str, TmId)]) -> R<TmId> {
        let bi = self.interval()?;
        let (p, q, rr) = (a2[0], a2[1], a2[2]);
        let orig = [a2[3], a2[4], a2[5], a2[6]];
        let (ins, out, g, tp, tr) = self.arrow_parts(p, q, rr)?;
        if g as usize != ins.len() { return Err("J: at the last slot only".into()); }
        let u = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        let mut ins2 = ins.clone();
        ins2.push(u);
        let cty = self.st.multi(ins2, out);
        let f = vec![p, q, rr];
        let lift = self.acs_sg_pub(SgK::ArrL, f.clone())?;
        let kl0 = self.acs_sg_pub(SgK::ArrK0, f.clone())?;
        let kl1 = self.acs_sg_pub(SgK::ArrK1, f.clone())?;
        let kli = self.acs_sg_pub(SgK::ArrKi, f.clone())?;
        let m0 = Marks::default();
        let dv = self.st.fresh_var("d", cty, m0);
        let d = self.st.var(dv);
        let c0 = self.arrow_end(bi, d, g, 1)?;
        let c1 = self.arrow_end(bi, d, g, 2)?;
        let t0 = self.st.ty(Ty::Eqv(tp, c0, p));
        let t1 = self.st.ty(Ty::Eqv(tp, c1, q));
        let d0v = self.st.fresh_var("d0", t0, m0);
        let d1v = self.st.fresh_var("d1", t1, m0);
        let (d0, d1) = (self.st.var(d0v), self.st.var(d1v));
        let (_, _, ti) = self.arrow_cells_ty(bi, d, g, p, q, rr, tp, tr, d0, d1)?;
        let div = self.st.fresh_var("di", ti, m0);
        let di = self.st.var(div);
        let frozen: Vec<TmId> = std::env::var("KJ_FREEZE_IDS").unwrap_or_default().split(',').filter_map(|x| x.parse::<TmId>().ok()).collect();
        if std::env::var("KJ_FREEZE_DBG").is_ok() {
            for &x in frozen.iter() {
                let mut st = vec![x]; let mut sn = std::collections::HashSet::new(); let mut hit = vec![];
                while let Some(z) = st.pop() { if !sn.insert(z) { continue; } if z != x && matches!(self.st.tmd(z), Tm::Sg(SgK::Lift(_), ..)) && frozen.contains(&z) { continue; } if let Some(i) = orig.iter().position(|o| *o == z) { hit.push(i); } if let Ok(t) = self.infer(z) { let mut ws = vec![]; self.tms_in_ty_c(t, &mut ws); st.extend(ws); } match self.st.tmd(z).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} } }
                eprintln!("JFZ: {} orig-hits {:?}: {}", x, hit, self.pp(x).chars().take(150).collect::<String>());
                if let Tm::Sg(_, _, aa) = self.st.tmd(x).clone() { if !hit.is_empty() { for (j, &y) in aa.iter().enumerate() {
                    let mut st = vec![y]; let mut sn = std::collections::HashSet::new(); let mut h2 = false;
                    while let Some(z) = st.pop() { if !sn.insert(z) { continue; } if matches!(self.st.tmd(z), Tm::Sg(SgK::Lift(_), ..)) && frozen.contains(&z) { continue; } if orig.contains(&z) { h2 = true; break; } if let Ok(t) = self.infer(z) { let mut ws = vec![]; self.tms_in_ty_c(t, &mut ws); st.extend(ws); } match self.st.tmd(z).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} } }
                    if h2 { eprintln!("JFZ   arg {} hits: {}", j, self.pp(y).chars().take(300).collect::<String>()); }
                } } }
            }
        }
        let sub = |ck: &mut Checker, t: TmId, to: &[TmId]| -> TmId {
            let mut memo: HashMap<(TmId, u32), TmId> = HashMap::new();
            for &x in frozen.iter() { for k in 0..8 { memo.insert((x, k), x); } }
            for (a, b) in orig.iter().zip(to.iter()) { for k in 0..8 { memo.insert((*a, k), *b); } }
            ck.st.map_tm(t, 0, &mut |_, _, _| None, &mut memo)
        };
        let gv = [d, d0, d1, di];
        let auto = std::env::var("KJ_AUTOFREEZE").is_ok();
        let mut kept_v: Vec<TmId> = vec![];
        let mut kept_b: Vec<TmId> = vec![];
        let mut has: HashMap<TmId, bool> = HashMap::new();
        let (lv, rv) = if auto {
            let mut mm: HashMap<(TmId, u32), TmId> = HashMap::new();
            let mut me: HashMap<TmId, TmId> = HashMap::new();
            let lv = self.jarr_auto(l, &orig, &gv, &mut mm, &mut me, &mut has, &mut kept_v);
            let rv = self.jarr_auto(r, &orig, &gv, &mut mm, &mut me, &mut has, &mut kept_v);
            (lv, rv)
        } else { (sub(self, l, &gv), sub(self, r, &gv)) };
        if auto && std::env::var("KJ_FREEZE_DBG").is_ok() { for x in &kept_v { eprintln!("JAF: kept {}", self.pp(*x).chars().take(160).collect::<String>()); } }
        let lt = self.infer(lv).map_err(|e| format!("J: L over d: {}", e))?;
        let rt = self.infer(rv).map_err(|e| format!("J: R over d: {}", e))?;
        if lt != rt { return Err(format!("J: L and R over d differ: {} vs {}", self.pp_ty(lt).chars().take(400).collect::<String>(), self.pp_ty(rt).chars().take(400).collect::<String>())); }
        let body = self.st.ty(Ty::Eqv(lt, lv, rv));
        let fam = self.st.close_ty(body, &[dv, d0v, d1v, div]);
        // the base at the lift
        let (lb, rb) = if auto {
            let bv = [lift, kl0, kl1, kli];
            let mut mm: HashMap<(TmId, u32), TmId> = HashMap::new();
            let mut me: HashMap<TmId, TmId> = HashMap::new();
            let lb = self.jarr_auto(l, &orig, &bv, &mut mm, &mut me, &mut has, &mut kept_b);
            let rb = self.jarr_auto(r, &orig, &bv, &mut mm, &mut me, &mut has, &mut kept_b);
            (lb, rb)
        } else { (sub(self, l, &[lift, kl0, kl1, kli]), sub(self, r, &[lift, kl0, kl1, kli])) };
        let mut frozen = frozen;
        if auto { frozen = kept_b.clone(); }
        if std::env::var("KJ_FREEZE_ATOMS").map(|x| x == "lift2").unwrap_or(false) {
            // the frozen lifts' other components and their arrow argument are opaque too
            let mut more = vec![];
            for &x in frozen.iter() { if let Tm::Sg(SgK::Lift(_), b, a) = self.st.tmd(x).clone() {
                for k in 0..4u32 { let t = self.st.tm(Tm::Sg(SgK::Lift(k), b, a.clone())); if self.infer(t).is_ok() && !more.contains(&t) { more.push(t); } }
                if let Some(&ar) = a.last() { more.push(ar); }
            } }
            if std::env::var("KJ_FREEZE_KEEPC").is_ok() { for &x in frozen.iter() { if !matches!(self.st.tmd(x), Tm::Sg(..)) && !more.contains(&x) { more.push(x); } } }
            frozen = more;
        }
        let fnames: Vec<String> = (0..frozen.len()).map(|i| format!("!FZ{}", i)).collect();
        let mut ex2: Vec<(&str, TmId)> = extra.to_vec();
        if std::env::var("KJ_FREEZE_ATOMS").is_ok() { for (i, &x) in frozen.iter().enumerate() { if std::env::var("KJ_FREEZE_ATOMS").unwrap() == "sg" && !matches!(self.st.tmd(x), Tm::Sg(..)) { continue; } if std::env::var("KJ_FREEZE_ATOMS").unwrap() == "lift" && !matches!(self.st.tmd(x), Tm::Sg(SgK::Lift(_), ..)) { continue; } ex2.push((fnames[i].as_str(), x)); } }
        let base = self.rt_jarr_base(lb, rb, p, q, rr, &ex2)?;
        self.acs_sg_pub(SgK::ArrU(fam), [f, orig.to_vec(), vec![base]].concat())
    }

    fn jarr_has(&mut self, t: TmId, orig: &[TmId], has: &mut HashMap<TmId, bool>) -> bool {
        if let Some(&h) = has.get(&t) { return h; }
        has.insert(t, false);
        let mut h = orig.contains(&t);
        if !h { if let Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) = self.st.tmd(t).clone() { for x in a { if self.jarr_has(x, orig, has) { h = true; break; } } } }
        if !h { if let Ok(ty) = self.infer(t) { let mut ws = vec![]; self.tms_in_ty_c(ty, &mut ws); for x in ws { if x != t && self.jarr_has(x, orig, has) { h = true; break; } } } }
        has.insert(t, h);
        h
    }

    /// J's substitution of d's data, top-down: a subterm whose substituted form
    /// does not type-check but whose own type does not mention d is kept as it is
    #[allow(clippy::too_many_arguments)]
    fn jarr_auto(&mut self, t: TmId, orig: &[TmId], to: &[TmId], mm: &mut HashMap<(TmId, u32), TmId>, me: &mut HashMap<TmId, TmId>, has: &mut HashMap<TmId, bool>, kept: &mut Vec<TmId>) -> TmId {
        if let Some(&x) = me.get(&t) { return x; }
        if let Some(i) = orig.iter().position(|o| *o == t) { return to[i]; }
        if !self.jarr_has(t, orig, has) { return t; }
        for (a, b) in orig.iter().zip(to.iter()) { for k in 0..8 { mm.insert((*a, k), *b); } }
        let s = self.st.map_tm(t, 0, &mut |_, _, _| None, mm);
        let res = if self.infer(s).is_ok() { s } else {
            let ty_has = match self.infer(t) { Ok(ty) => { let mut ws = vec![]; self.tms_in_ty_c(ty, &mut ws); ws.into_iter().any(|x| x != t && self.jarr_has(x, orig, has)) } Err(_) => true };
            if !ty_has { if !kept.contains(&t) { kept.push(t); } t } else {
                match self.st.tmd(t).clone() {
                    Tm::Sg(k, b, a) => {
                        let a2: Vec<TmId> = a.iter().map(|&x| self.jarr_auto(x, orig, to, mm, me, has, kept)).collect();
                        // the kind's displayed type, substituted
                        let e = self.st.tm(Tm::Sg(k.clone(), b, vec![]));
                        let e2 = self.st.map_tm(e, 0, &mut |_, _, _| None, mm);
                        let k2 = match self.st.tmd(e2).clone() { Tm::Sg(k2, _, _) => k2, _ => k };
                        self.st.tm(Tm::Sg(k2, b, a2))
                    }
                    Tm::Coh(h, a) => { let a2: Vec<TmId> = a.iter().map(|&x| self.jarr_auto(x, orig, to, mm, me, has, kept)).collect(); self.st.tm(Tm::Coh(h, a2)) }
                    Tm::MM(m, a) => { let a2: Vec<TmId> = a.iter().map(|&x| self.jarr_auto(x, orig, to, mm, me, has, kept)).collect(); self.st.tm(Tm::MM(m, a2)) }
                    _ => s,
                }
            }
        };
        if res != t && std::env::var("KJ_AUTO_DBG").is_ok() {
            if let Err(e) = self.infer(res) {
                let hn = self.abc_hname(t).unwrap_or_default();
                let ty = self.infer(t).map(|y| self.pp_ty(y)).unwrap_or_default();
                eprintln!("JAD: rebuilt {} fails: {} | type {} | err {}", hn, self.pp(t).chars().take(100).collect::<String>(), ty.chars().take(300).collect::<String>(), e.chars().take(200).collect::<String>());
            }
        }
        me.insert(t, res);
        res
    }

    /// J's base: L ≡ R at the lift ℓ = [p, q, r] (every arrunit at ℓ meets its
    /// (unit-β), the other arrunits' Ak's at ℓ's κ's solved), one GEN
    pub(crate) fn rt_jarr_base(&mut self, lb: TmId, rb: TmId, p: TmId, q: TmId, rr: TmId, extra: &[(&str, TmId)]) -> R<TmId> {
        let bi = self.interval()?;
        let u = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        let f = vec![p, q, rr];
        let lift = self.acs_sg_pub(SgK::ArrL, f.clone())?;
        let kl0 = self.acs_sg_pub(SgK::ArrK0, f.clone())?;
        let kl1 = self.acs_sg_pub(SgK::ArrK1, f.clone())?;
        let kli = self.acs_sg_pub(SgK::ArrKi, f.clone())?;
        let mut found: Vec<TmId> = vec![];
        let mut st = vec![lb, rb];
        let mut seen = std::collections::HashSet::new();
        while let Some(t) = st.pop() {
            if !seen.insert(t) { continue; }
            match self.st.tmd(t).clone() {
                Tm::Sg(SgK::ArrU(_), _, a) => { if a.len() > 3 && a[3] == lift && !found.contains(&t) { found.push(t); } st.extend(a); }
                Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a),
                _ => {}
            }
        }
        let names: Vec<String> = (0..found.len()).map(|i| format!("UB{}", i)).collect();
        let mut atoms: Vec<(&str, TmId)> = extra.to_vec();
        {
            // only the given atoms that occur at the base
            let mut occ = std::collections::HashSet::new();
            let mut st = vec![lb, rb];
            while let Some(t) = st.pop() {
                if !occ.insert(t) { continue; }
                if let Ok(ty) = self.infer(t) { let mut ws = vec![]; self.tms_in_ty_c(ty, &mut ws); st.extend(ws); }
                match self.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
            }
            atoms.retain(|x| occ.contains(&x.1) || x.0.starts_with("=") || x.0.starts_with("!T") || x.0.starts_with("TUB") || x.0.starts_with("!UT") || x.0.starts_with("!UAS") || x.0.starts_with("!UAT"));
        }
        {
            let ups: Vec<TmId> = (1..=3).map(|x| self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]))).collect();
            if std::env::var("KGEN_NOAUTO_ON").is_err() { atoms.extend([("K", u), ("z0", ups[0]), ("z1", ups[1]), ("zi", ups[2])]); }
        }
        for (i, &t) in found.iter().enumerate() { let b = self.rt_akb(t)?; atoms.push((names[i].as_str(), b)); }
        // the other arrunits' Ak at the lift's κ's, in solved form
        let mut snames: Vec<String> = vec![];
        let mut satoms: Vec<TmId> = vec![];
        {
            let mut st = vec![lb, rb];
            let mut seen = std::collections::HashSet::new();
            let mut aks: Vec<TmId> = vec![];
            while let Some(t) = st.pop() {
                if !seen.insert(t) { continue; }
                if let Tm::Sg(SgK::ArrU(_), _, a) = self.st.tmd(t).clone() {
                    if a.len() > 3 && a[3] != lift {
                        if let Ok((_, l, _)) = self.eq_ends(t) {
                            if let Ok((ws_, k)) = self.etr_parts(l) {
                                let ok = ((k == kl0 || k == kl1) && self.esym_arg_pub(ws_).is_ok()) || (k == kli);
                                if ok && !aks.contains(&t) { aks.push(t); }
                            }
                        }
                    }
                }
                match self.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
            }
            for (i, t) in aks.iter().enumerate() {
                let (sx, stt) = self.rt_aks(*t).map_err(|e| format!("[J solve] {}", e))?;
                snames.push(format!("!AKS{}", i)); satoms.push(sx);
                snames.push(format!("!AKT{}", i)); satoms.push(stt);
            }
            if std::env::var("KJ_DBG").is_ok() { eprintln!("J: {} Ak's solved", aks.len()); }
            {
                let mut st = vec![lb, rb];
                let mut seen = std::collections::HashSet::new();
                let mut mvs: Vec<TmId> = vec![];
                let mut mv2s: Vec<TmId> = vec![];
                while let Some(t) = st.pop() {
                    if !seen.insert(t) { continue; }
                    if matches!(self.st.tmd(t), Tm::Sg(..)) {
                        if let Ok((_, l, r)) = self.eq_ends(t) {
                            let hn = |ck: &Checker, t: TmId| match ck.st.tmd(t) { Tm::Coh(h, _) => ck.st.head_names.get(h).cloned(), _ => None };
                            let rn = hn(self, r);
                            let ln = hn(self, l);
                            let mlast = match self.st.tmd(r) { Tm::Coh(_, a) => a.last().copied(), _ => None };
                            let forced = false && mlast == Some(rr);
                            if rn.as_deref() == Some("mv") && ln.as_deref() != Some("mv") && !forced && !mvs.contains(&t) { mvs.push(t); }
                            if rn.as_deref() == Some("mv2") && ln.as_deref() != Some("mv2") && !mv2s.contains(&t) { mv2s.push(t); }
                        }
                    }
                    match self.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
                }
                for (i, t) in mvs.iter().enumerate() {
                    let (sx, stt) = self.rt_mvs(*t).map_err(|e| format!("[J mv solve] {}", e))?;
                    snames.push(format!("!MVS{}", i)); satoms.push(sx);
                    snames.push(format!("!MVT{}", i)); satoms.push(stt);
                }
                for (i, t) in mv2s.iter().enumerate() {
                    {
                        // the moved 2-cell itself is abstracted (forced):
                        // the ≡ into it then contracts it
                        let (_, _, r) = self.eq_ends(*t)?;
                        snames.push(format!("!MV2{}", i)); satoms.push(r);
                    }
                }
                if std::env::var("KJ_DBG").is_ok() { eprintln!("J: {} moves, {} mv2's solved", mvs.len(), mv2s.len()); }
            }
        }
        for (i, t) in satoms.iter().enumerate() { atoms.push((snames[i].as_str(), *t)); }
        let mut vnames: Vec<String> = vec![];
        let mut vatoms: Vec<TmId> = vec![];
        {
            if std::env::var("KJB_FREEPQ").is_ok() && matches!(self.st.tmd(p), Tm::Var(_)) && matches!(self.st.tmd(q), Tm::Var(_)) {
                atoms.extend([("p", p), ("q", q), ("!r", rr)]);
            } else { atoms.extend([("!p", p), ("!q", q), ("!r", rr)]); }
            // the original variables whose types mention p, q or r are
            // renamed, so that their types are abstracted too
            let mut st = vec![lb, rb];
            let mut seen = std::collections::HashSet::new();
            while let Some(t) = st.pop() {
                if !seen.insert(t) { continue; }
                if let Tm::Var(v) = self.st.tmd(t).clone() {
                    let ty = self.st.vars[v as usize].ty;
                    let mut ws = vec![]; self.tms_in_ty_c(ty, &mut ws);
                    let mut sub = vec![]; let mut st2 = ws.clone(); let mut sn2 = std::collections::HashSet::new();
                    while let Some(x) = st2.pop() { if !sn2.insert(x) { continue; } sub.push(x); match self.st.tmd(x).clone() { Tm::Coh(_, a) | Tm::Sg(_, _, a) | Tm::MM(_, a) => st2.extend(a), _ => {} } }
                    let skip = Ok::<String, std::env::VarError>(String::from("mf")).map(|x| x.split(',').any(|y| y == self.st.vars[v as usize].name)).unwrap_or(false);
                    if !skip && sub.iter().any(|x| *x == p || *x == q || *x == rr) && !vatoms.contains(&t) {
                        vnames.push(format!("%{}", self.st.vars[v as usize].name)); vatoms.push(t);
                    }
                    st.extend(ws);
                    continue;
                }
                if let Ok(ty) = self.infer(t) { let mut ws = vec![]; self.tms_in_ty_c(ty, &mut ws); st.extend(ws); }
                match self.st.tmd(t).clone() { Tm::Sg(_, _, a) | Tm::Coh(_, a) | Tm::MM(_, a) => st.extend(a), _ => {} }
            }
            if std::env::var("KJ_DBG").is_ok() { eprintln!("J: renamed {:?}", vnames); }
        }
        for (i, t) in vatoms.iter().enumerate() { atoms.push((vnames[i].as_str(), *t)); }
        self.rt_gen_auto(lb, rb, &atoms).map_err(|e| format!("[J base] {}", e))
    }

    /// Ak at the lift ≡ its base, by (unit-β) of Ak's family
    pub(crate) fn rt_akb(&mut self, ak: TmId) -> R<TmId> {
        let Tm::Sg(SgK::ArrU(c1), _, a) = self.st.tmd(ak).clone() else { return Err("Ak: not an arrunit".into()) };
        let base = *a.last().unwrap();
        let mut b = a[..3].to_vec();
        b.push(base);
        self.acs_sg_pub(SgK::ArrUB(c1), b)
    }
}

impl Checker {
    /// F_kx (Kθ (b2)): for two arrunits U₁ : ℓ ≡ c and U₂ : ℓ ≡ d out of the
    /// same lift ℓ = [p, q, r] and kx = U₁⁻¹ ; U₂, the MVW-shaped cell `l5` :
    /// mv(c[i]; kx ▹ x₀, kx ▹ x₁) ≡ d[i] against
    /// E := mvk(H₀, H₁) ; MVMV⁻¹ ; mvcong(c_i) ; mvinv(d_i), where
    /// H_ε : kx ▹ x_ε ≡ c_ε ; d_ε⁻¹. Each piece is one keyed GEN over ℓ's data,
    /// U₁ and U₂ (contracting c and d), their Ak's and Ai's; nothing of how c
    /// or d is built is visible. Returns (H₀, H₁, F_kx).
    /// a ▹ h ≡ b ▹ h from e : a ≡ b, for cells a, b : f → g between maps
    /// x → y and h : y → z (an ≡ whiskered by a map)
    pub(crate) fn rt_ewr(&mut self, e: TmId, h: TmId) -> R<TmId> {
        let hd = self.mf_head("rt_ewr", &mut |ck, gn| {
            let s = ck.st.star;
            let x = gn.v(ck, "x", s);
            let y = gn.v(ck, "y", s);
            let ft = ck.st.arr(s, x, y);
            let f = gn.v(ck, "f", ft);
            let g = gn.v(ck, "g", ft);
            let ct = ck.st.arr(ft, f, g);
            let a = gn.v(ck, "a", ct);
            let b = gn.v(ck, "b", ct);
            let et = ck.st.ty(Ty::Eqv(ct, a, b));
            gn.v(ck, "e", et);
            let z = gn.v(ck, "z", s);
            let ht = ck.st.arr(s, y, z);
            let h = gn.v(ck, "h", ht);
            let l = ck.whisk_r(a, h)?;
            let r = ck.whisk_r(b, h)?;
            ck.eqv_of(l, r)
        })?;
        let (ct, a, b) = self.eq_ends(e)?;
        let (ft, f, g) = self.arr_parts(ct, "rt_ewr")?;
        let (_, x, y) = self.arr_parts(ft, "rt_ewr")?;
        let (_, z) = self.ends3(h)?;
        self.coh_at(hd, vec![x, y, f, g, a, b, e, z, h])
    }

    /// (b3) THI : tᵢ ≡ tᵢ° ; (κᵢ ▹ θ), for tᵢ = acs_thi(θ, p, z, κ₀, κ₁, κᵢ)
    /// with κᵢ : mv(p[i]; κ₀, κ₁) ≡ m, and tᵢ° the same head at m :=
    /// mv(p[i]; κ₀, κ₁), κᵢ := refl (one GEN; κᵢ contracts m)
    pub(crate) fn rt_thi(&mut self, ti: TmId) -> R<TmId> {
        let Tm::Coh(h, a) = self.st.tmd(ti).clone() else { return Err("THI: tᵢ".into()) };
        let n = a.len();
        let (th, p, z0, z1, ze, k0, k1, m, ki) = (a[n - 11], a[n - 10], a[n - 9], a[n - 8], a[n - 7], a[n - 5], a[n - 3], a[n - 2], a[n - 1]);
        let (_, mvp, _) = self.eq_ends(ki)?;
        let rf = self.refl_any(mvp)?;
        let mut b = a.clone();
        b[n - 2] = mvp;
        b[n - 1] = rf;
        let t0 = self.coh_at(h, b)?;
        let w = self.rt_ewr(ki, th)?;
        let rhs = self.etr_any(t0, w)?;
        let kk = a[n - 14];
        let _ = m;
        let atoms: Vec<(&str, TmId)> = vec![("K", kk), ("z0", z0), ("z1", z1), ("zi", ze), ("th", th), ("p", p), ("k0", k0), ("k1", k1), ("ki", ki)];
        self.rt_gen_k(None, ti, rhs, &atoms)
    }

    /// KREG : KCOMP(k₁, …, kₙ) ≡ MVK(s; P_f, P_g) ; KCOMP(KCOMP(k₁, …, k_j), KCOMP(k_{j+1}, …, kₙ))
    /// (right-nested KCOMPs, regrouped at j; P_f, P_g the associators of the
    /// composite moves; one generic head over n moves)
    pub(crate) fn rt_kreg(&mut self, ks: &[TmId], j: usize) -> R<TmId> {
        let nk = ks.len();
        if j == 0 || j >= nk { return Err("KREG: split out of range".into()); }
        let (_, ml, _) = self.eq_ends(ks[0])?;
        let Tm::Coh(_, ma) = self.st.tmd(ml).clone() else { return Err("KREG: not a move".into()) };
        let n = self.rt_n_of_move(ma[ma.len() - 5])?;
        let names: Vec<String> = (0..nk).map(|i| format!("K{}", i)).collect();
        let hd = self.rt_head(&format!("rt_kreg{}_{}_{}", n, nk, j), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let f0 = gn.v(ck, "f", mt);
            let g0 = gn.v(ck, "g", mt);
            let (mut fs, mut gs, mut kfs, mut kgs) = (vec![f0], vec![g0], vec![], vec![]);
            for i in 0..nk {
                let (f2, kf) = ck.abc_kv(gn, mt, fs[i], &format!("f{}", i));
                fs.push(f2); kfs.push(kf);
                let (g2, kg) = ck.abc_kv(gn, mt, gs[i], &format!("g{}", i));
                gs.push(g2); kgs.push(kg);
            }
            let st = ck.st.arr(mt, f0, g0);
            let s = gn.v(ck, "s", st);
            let mut cur = s;
            let mut kv = vec![];
            for i in 0..nk {
                let t = ck.st.arr(mt, fs[i + 1], gs[i + 1]);
                let (s2, k) = ck.abc_mvv(gn, cur, kfs[i], kgs[i], t, &format!("{}", i))?;
                kv.push(k);
                cur = s2;
            }
            let l = ck.abc_kcomp_n(&kv)?;
            let ka = ck.abc_kcomp_n(&kv[..j])?;
            let kb = ck.abc_kcomp_n(&kv[j..])?;
            let rr = ck.abc_kcomp(ka, kb)?;
            let (_, ll, _) = ck.eq_ends(l)?;
            let (_, rl, _) = ck.eq_ends(rr)?;
            let Tm::Coh(_, la) = ck.st.tmd(ll).clone() else { return Err("KREG: lhs".into()) };
            let Tm::Coh(_, ra) = ck.st.tmd(rl).clone() else { return Err("KREG: rhs".into()) };
            let pf = ck.rt_cohq(&format!("rt_kreg_pf{}_{}", nk, j), n, la[la.len() - 5], ra[ra.len() - 5])?;
            let pg = ck.rt_cohq(&format!("rt_kreg_pg{}_{}", nk, j), n, la[la.len() - 2], ra[ra.len() - 2])?;
            let mk = ck.abc_mvk(s, pf, pg)?;
            let r = ck.mf_etr(mk, rr)?;
            ck.eqv_of(l, r)
        })?;
        let known: Vec<(&str, TmId)> = names.iter().zip(ks.iter()).map(|(a, &b)| (a.as_str(), b)).collect();
        self.rt_inst(hd, &known)
    }

    /// ETRC : a ; e₁ ≡ a ; e₂ from E : e₁ ≡ e₂, for ≡'s between cells over
    /// maps (W⃗ ▸ C) (a : x ≡ y, e₁, e₂ : y ≡ z)
    pub(crate) fn rt_etrc(&mut self, a: TmId, ee: TmId) -> R<TmId> {
        let (ct, _, _) = self.eq_ends(a)?;
        let (mt, _, _) = self.arr_parts(ct, "ETRC")?;
        let (ins, _) = self.io(mt)?;
        let n = ins.len();
        let hd = self.rt_head(&format!("rt_etrc{}", n), &mut |ck, gn| {
            let (_, _, mt) = ck.gmaps(gn, n);
            let f = gn.v(ck, "f", mt);
            let g = gn.v(ck, "g", mt);
            let ct = ck.st.arr(mt, f, g);
            let x = gn.v(ck, "x", ct);
            let y = gn.v(ck, "y", ct);
            let t = ck.st.ty(Ty::Eqv(ct, x, y));
            let a = gn.v(ck, "a", t);
            let z = gn.v(ck, "z", ct);
            let t = ck.st.ty(Ty::Eqv(ct, y, z));
            let e1 = gn.v(ck, "e1", t);
            let e2 = gn.v(ck, "e2", t);
            let tt = ck.st.ty(Ty::Eqv(t, e1, e2));
            gn.v(ck, "E", tt);
            let l = ck.mf_etr(a, e1)?;
            let r = ck.mf_etr(a, e2)?;
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(hd, &[("a", a), ("E", ee)])
    }

    /// B ≡ B″ := MVK(s; P_f, P_g) ; KCOMP(k₁₄′, KCOMP(E′, k₆₈)): KREG at 4,
    /// then L14 at k₁₄ and F_kx with THI (inside E, by MVINVC) at leaf 5
    pub(crate) fn rt_bsub(&mut self, lv: &[TmId], l14: TmId, fkx: TmId, thi: TmId) -> R<TmId> {
        let kreg = self.rt_kreg(lv, 4)?;
        let (_, _, kr) = self.eq_ends(kreg)?;
        let (mk, rr) = self.etr_parts(kr)?;
        let (_, e, _) = { let (t, a, b) = self.eq_ends(fkx)?; (t, b, a) };
        // E = ((x1 ; x2) ; x3) ; x4 with x4 = MVINV(tᵢ)
        let (x123, _x4) = self.etr_parts(e)?;
        let thc = self.abc_mvinvc(thi)?;
        let ec = self.rt_etrc(x123, thc)?;
        let l5c = self.mf_etr(fkx, ec)?;
        let k68 = self.abc_kcomp_n(&lv[5..])?;
        let r68 = self.refl_any(k68)?;
        let k58c = self.abc_kcompc(l5c, r68)?;
        let rc = self.abc_kcompc(l14, k58c)?;
        let (_, rr2, _) = self.eq_ends(rc)?;
        if rr2 != rr { return Err("BSUB: KREG's right part is not KCOMP(k₁₄, k₅₈)".into()); }
        let c = self.rt_etrc(mk, rc)?;
        self.mf_etr(kreg, c)
    }

    /// F_kx's atoms: ℓ's data, U₁, U_θ, their Ak's and Ai's (and kx, W⃗, the
    /// interval's points)
    #[allow(clippy::type_complexity)]
    pub(crate) fn rt_fkx_atoms(&mut self, a1: &[TmId], a2: &[TmId]) -> R<(Vec<(String, TmId)>, TmId, Vec<TmId>, Vec<TmId>)> {
        let bi = self.interval()?;
        let (p, q, r) = (a1[0], a1[1], a1[2]);
        let (c, c0, c1, ci) = (a1[3], a1[4], a1[5], a1[6]);
        let (d, d0, d1, di) = (a2[3], a2[4], a2[5], a2[6]);
        let u1 = self.arr_uniq0(p, q, r, c, c0, c1, ci)?;
        let u2 = self.arr_uniq0(p, q, r, d, d0, d1, di)?;
        let e1 = self.esym1(u1)?;
        let kx = self.etr_any(e1, u2)?;
        let ct = self.infer(c)?;
        let (ins, out) = self.io(ct)?;
        let ws = ins[..ins.len() - 1].to_vec();
        let kk = ins[ins.len() - 1];
        let ups: Vec<TmId> = (1..=3).map(|x| self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]))).collect();
        let f = vec![p, q, r];
        let lift = self.acs_sg_pub(SgK::ArrL, f.clone())?;
        let kl0 = self.acs_sg_pub(SgK::ArrK0, f.clone())?;
        let kl1 = self.acs_sg_pub(SgK::ArrK1, f.clone())?;
        let kli = self.acs_sg_pub(SgK::ArrKi, f.clone())?;
        let a10 = self.arr_ak_at(p, q, r, c, c0, c1, ci, 0)?;
        let a11 = self.arr_ak_at(p, q, r, c, c0, c1, ci, 1)?;
        let a20 = self.arr_ak_at(p, q, r, d, d0, d1, di, 0)?;
        let a21 = self.arr_ak_at(p, q, r, d, d0, d1, di, 1)?;
        let ai1 = self.rt_ai_at(p, q, r, c, c0, c1, ci)?;
        let ai2 = self.rt_ai_at(p, q, r, d, d0, d1, di)?;
        let mut atoms: Vec<(String, TmId)> = vec![];
        for (i, &w) in ws.iter().enumerate() { atoms.push((format!("W{}", i), w)); }
        atoms.extend([("K".into(), kk), ("z0".into(), ups[0]), ("z1".into(), ups[1]), ("zi".into(), ups[2]), ("C".into(), out), ("!p".into(), p), ("!q".into(), q), ("!r".into(), r), ("s".into(), lift), ("k0".into(), kl0), ("k1".into(), kl1), ("ki".into(), kli), ("!c".into(), c), ("U1".into(), u1), ("!d".into(), d), ("U2".into(), u2), ("!c0".into(), c0), ("A10".into(), a10), ("!c1".into(), c1), ("A11".into(), a11), ("!ci".into(), ci), ("Ai1".into(), ai1), ("!d0".into(), d0), ("A20".into(), a20), ("!d1".into(), d1), ("A21".into(), a21), ("!di".into(), di), ("Ai2".into(), ai2)]);
        Ok((atoms, kx, ws, ups))
    }

    /// F_ky's atoms: F_kx's with one arrunit (ky := uniq(c)⁻¹), repeats dropped
    #[allow(clippy::type_complexity)]
    pub(crate) fn rt_fky_atoms(&mut self, a1: &[TmId]) -> R<(Vec<(String, TmId)>, TmId, Vec<TmId>, Vec<TmId>)> {
        let (atoms, _, ws, ups) = self.rt_fkx_atoms(a1, a1)?;
        let mut out: Vec<(String, TmId)> = vec![];
        for (n, t) in atoms { if !out.iter().any(|x| x.1 == t) { out.push((n, t)); } }
        let (p, q, r) = (a1[0], a1[1], a1[2]);
        let (c, c0, c1, ci) = (a1[3], a1[4], a1[5], a1[6]);
        let u1 = self.arr_uniq0(p, q, r, c, c0, c1, ci)?;
        let ky = self.esym1(u1)?;
        Ok((out, ky, ws, ups))
    }

    /// H_ε : ky ▹ x_ε ≡ c_ε ; k_ε⁻¹ (ε = 0, 1, k_ε the lift's own), F_ky's
    /// move identities
    pub(crate) fn rt_fky_h(&mut self, a1: &[TmId]) -> R<(TmId, TmId)> {
        let (atoms, ky, ws, ups) = self.rt_fky_atoms(a1)?;
        let atr: Vec<(&str, TmId)> = atoms.iter().map(|(n, t)| (n.as_str(), *t)).collect();
        let (c0, c1) = (a1[4], a1[5]);
        let f = vec![a1[0], a1[1], a1[2]];
        let kl0 = self.acs_sg_pub(SgK::ArrK0, f.clone())?;
        let kl1 = self.acs_sg_pub(SgK::ArrK1, f.clone())?;
        let n = ws.len();
        let mut hs = vec![];
        for (e, (z, ce, de)) in [(ups[0], c0, kl0), (ups[1], c1, kl1)].into_iter().enumerate() {
            let w = self.acs_wz(ky, &ws, z)?;
            let ds = self.esym1(de)?;
            let r = self.etr_any(ce, ds)?;
            hs.push(self.rt_gen_k(Some(&format!("fky_h{}_{}", e, n)), w, r, &atr).map_err(|x| format!("[Hy{}] {}", e, x))?);
        }
        Ok((hs[0], hs[1]))
    }

    /// F_ky in move form: leaf 5 ≡ MVK(c[i]; H₀, H₁) ; MVMV⁻¹ ; mvcong(cᵢ) ;
    /// mvinv(kᵢ), the lift's own k₀, k₁, kᵢ in place of U_θ's
    pub(crate) fn rt_fky2(&mut self, a1: &[TmId], l5: TmId, h0: TmId, h1: TmId) -> R<TmId> {
        let (atoms, _, ws, _) = self.rt_fky_atoms(a1)?;
        let atr: Vec<(&str, TmId)> = atoms.iter().map(|(n, t)| (n.as_str(), *t)).collect();
        let (c0, c1, ci) = (a1[4], a1[5], a1[6]);
        let f = vec![a1[0], a1[1], a1[2]];
        let d0 = self.acs_sg_pub(SgK::ArrK0, f.clone())?;
        let d1 = self.acs_sg_pub(SgK::ArrK1, f.clone())?;
        let di = self.acs_sg_pub(SgK::ArrKi, f.clone())?;
        let (_, ll, _) = self.eq_ends(l5)?;
        let Tm::Coh(_, la) = self.st.tmd(ll).clone() else { return Err("F_ky″: leaf 5's lhs is mv(c[i]; …)".into()) };
        let s = *la.last().unwrap();
        let d0s = self.esym1(d0)?;
        let d1s = self.esym1(d1)?;
        let x1 = self.abc_mvk(s, h0, h1)?;
        let x2 = { let m = self.acc_mvmv(s, c0, c1, d0s, d1s)?; self.mf_esym(m)? };
        let x3 = self.acs_mvcong_pub(ci, d0s, d1s)?;
        let x4 = self.abc_mvinv(di)?;
        let ee = self.mf_chain(vec![x1, x2, x3, x4])?;
        self.rt_gen_k(Some(&format!("fky2_{}", ws.len())), l5, ee, &atr).map_err(|x| format!("[F_ky″] {}", x))
    }

    /// H_ε : kx ▹ x_ε ≡ c_ε ; d_ε⁻¹ (ε = 0, 1), F_kx's move identities, each
    /// one GEN over F_kx's atoms
    pub(crate) fn rt_fkx_h(&mut self, a1: &[TmId], a2: &[TmId]) -> R<(TmId, TmId)> {
        let (atoms, kx, ws, ups) = self.rt_fkx_atoms(a1, a2)?;
        let atr: Vec<(&str, TmId)> = atoms.iter().map(|(n, t)| (n.as_str(), *t)).collect();
        let (c0, c1, d0, d1) = (a1[4], a1[5], a2[4], a2[5]);
        let n = ws.len();
        let mut hs = vec![];
        for (e, (z, ce, de)) in [(ups[0], c0, d0), (ups[1], c1, d1)].into_iter().enumerate() {
            let w = self.acs_wz(kx, &ws, z)?;
            let ds = self.esym1(de)?;
            let r = self.etr_any(ce, ds)?;
            hs.push(self.rt_gen_k(Some(&format!("fkx_h{}_{}", e, n)), w, r, &atr).map_err(|x| format!("[H{}] {}", e, x))?);
        }
        Ok((hs[0], hs[1]))
    }

    /// F_kx in move form: leaf 5 ≡ MVK(c[i]; H₀, H₁) ; MVMV⁻¹ ; mvcong(cᵢ) ;
    /// mvinv(dᵢ) (one GEN over F_kx's atoms)
    pub(crate) fn rt_fkx2(&mut self, a1: &[TmId], a2: &[TmId], l5: TmId, h0: TmId, h1: TmId) -> R<TmId> {
        let (atoms, _, ws, _) = self.rt_fkx_atoms(a1, a2)?;
        let atr: Vec<(&str, TmId)> = atoms.iter().map(|(n, t)| (n.as_str(), *t)).collect();
        let (c0, c1, ci, d0, d1, di) = (a1[4], a1[5], a1[6], a2[4], a2[5], a2[6]);
        let (_, ll, _) = self.eq_ends(l5)?;
        let Tm::Coh(_, la) = self.st.tmd(ll).clone() else { return Err("F_kx″: leaf 5's lhs is mv(c[i]; …)".into()) };
        let s = *la.last().unwrap();
        let d0s = self.esym1(d0)?;
        let d1s = self.esym1(d1)?;
        let x1 = self.abc_mvk(s, h0, h1)?;
        let x2 = { let m = self.acc_mvmv(s, c0, c1, d0s, d1s)?; self.mf_esym(m)? };
        let x3 = self.acs_mvcong_pub(ci, d0s, d1s)?;
        let x4 = self.abc_mvinv(di)?;
        let ee = self.mf_chain(vec![x1, x2, x3, x4])?;
        self.rt_gen_k(Some(&format!("fkx2_{}", ws.len())), l5, ee, &atr).map_err(|x| format!("[F_kx″] {}", x))
    }

    /// Ω : KCOMP(MVK(s; P₀, P₁) ; mvinv(cᵢ), MVK(c[i]; H₀, H₁) ; MVMV⁻¹ ; mvcong(cᵢ) ; Y)
    ///   ≡ MVK(s; Q₀, Q₁) ; Y
    /// for cᵢ : mv(c[i]; c₀, c₁) ≡ s, P_ε : k_ε ≡ c_ε⁻¹, H_ε : e_ε ≡ c_ε ; d_ε⁻¹
    /// and Y : mv(s; d₀⁻¹, d₁⁻¹) ≡ s₂, with Q_ε : k_ε ; e_ε ≡ d_ε⁻¹ (P_ε, H_ε
    /// and the cancellation); one generic head: leaves 1–5 collapse to one
    /// move change through c[i]
    pub(crate) fn rt_omega(&mut self, p0: TmId, p1: TmId, ci: TmId, h0: TmId, h1: TmId, y: TmId) -> R<TmId> {
        let (_, mvc, _) = self.eq_ends(ci)?;
        let Tm::Coh(_, ma) = self.st.tmd(mvc).clone() else { return Err("Ω: cᵢ".into()) };
        let n = self.rt_n_of_move(ma[ma.len() - 5])?;
        let hd = self.rt_head(&format!("rt_omega{}", n), &mut |ck, g| {
            let s_ = ck.st.star;
            let ws = ck.objs_n(g, n, "W");
            let kk = g.v(ck, "K", s_);
            let cc = g.v(ck, "C", s_);
            let mtk = ck.st.multi([ws.clone(), vec![kk]].concat(), cc);
            let c = g.v(ck, "c", mtk);
            let (z0, z1, zi) = ck.points(g, kk, "z");
            let mt = ck.st.multi(ws.clone(), cc);
            let cz0 = ck.plug(c, &ws, &[z0])?;
            let cz1 = ck.plug(c, &ws, &[z1])?;
            let czi = ck.plug(c, &ws, &[zi])?;
            let f0 = g.v(ck, "f0", mt);
            let t = ck.st.ty(Ty::Eqv(mt, cz0, f0));
            let c0 = g.v(ck, "c0", t);
            let f1 = g.v(ck, "f1", mt);
            let t = ck.st.ty(Ty::Eqv(mt, cz1, f1));
            let c1 = g.v(ck, "c1", t);
            let st = ck.st.arr(mt, f0, f1);
            let s = g.v(ck, "s", st);
            let mvc = ck.mv(czi, c0, c1)?;
            let t = ck.eqv_of(mvc, s)?;
            let ci = g.v(ck, "ci", t);
            let hh0 = g.v(ck, "h0", mt);
            let t = ck.st.ty(Ty::Eqv(mt, hh0, f0));
            let d0 = g.v(ck, "d0", t);
            let hh1 = g.v(ck, "h1", mt);
            let t = ck.st.ty(Ty::Eqv(mt, hh1, f1));
            let d1 = g.v(ck, "d1", t);
            let c0s = ck.esym1(c0)?;
            let c1s = ck.esym1(c1)?;
            let d0s = ck.esym1(d0)?;
            let d1s = ck.esym1(d1)?;
            let t = ck.st.ty(Ty::Eqv(mt, f0, cz0));
            let kf = g.v(ck, "kf", t);
            let tt = ck.eqv_of(kf, c0s)?;
            let pp0 = g.v(ck, "P0", tt);
            let t = ck.st.ty(Ty::Eqv(mt, f1, cz1));
            let kg = g.v(ck, "kg", t);
            let tt = ck.eqv_of(kg, c1s)?;
            let pp1 = g.v(ck, "P1", tt);
            let t = ck.st.ty(Ty::Eqv(mt, cz0, hh0));
            let ke0 = g.v(ck, "ke0", t);
            let r0 = ck.etr_any(c0, d0s)?;
            let tt = ck.eqv_of(ke0, r0)?;
            let hv0 = g.v(ck, "H0", tt);
            let t = ck.st.ty(Ty::Eqv(mt, cz1, hh1));
            let ke1 = g.v(ck, "ke1", t);
            let r1 = ck.etr_any(c1, d1s)?;
            let tt = ck.eqv_of(ke1, r1)?;
            let hv1 = g.v(ck, "H1", tt);
            let st2 = ck.st.arr(mt, hh0, hh1);
            let s2 = g.v(ck, "s2", st2);
            let mvs = ck.mv(s, d0s, d1s)?;
            let t = ck.eqv_of(mvs, s2)?;
            let yv = g.v(ck, "Y", t);
            let a = { let m = ck.abc_mvk(s, pp0, pp1)?; let i = ck.abc_mvinv(ci)?; ck.mf_etr(m, i)? };
            let b = {
                let m = ck.abc_mvk(czi, hv0, hv1)?;
                let x = ck.acc_mvmv(czi, c0, c1, d0s, d1s)?;
                let x = ck.mf_esym(x)?;
                let cg = ck.acs_mvcong_pub(ci, d0s, d1s)?;
                ck.mf_chain(vec![m, x, cg, yv])?
            };
            let l = ck.abc_kcomp(a, b)?;
            let q0 = { let k = ck.etr_any(kf, ke0)?; ck.rt_cohq_x("rt_omega_q0", n, k, d0s, &[pp0, hv0])? };
            let q1 = { let k = ck.etr_any(kg, ke1)?; ck.rt_cohq_x("rt_omega_q1", n, k, d1s, &[pp1, hv1])? };
            let r = { let m = ck.abc_mvk(s, q0, q1)?; ck.mf_etr(m, yv)? };
            ck.eqv_of(l, r)
        })?;
        self.rt_inst(hd, &[("P0", p0), ("P1", p1), ("ci", ci), ("H0", h0), ("H1", h1), ("Y", y)])
    }

    /// MVKK : MVK(s; A, B) ; (MVK(s; C, D) ; y) ≡ MVK(s; A ; C, B ; D) ; y
    pub(crate) fn rt_mvkk(&mut self, a: TmId, b: TmId, c: TmId, d: TmId, y: TmId) -> R<TmId> {
        let (_, ka, _) = self.eq_ends(a)?;
        let n = self.rt_n_of_move(ka)?;
        let hd = self.rt_head(&format!("rt_mvkk{}", n), &mut |ck, g| {
            let (_, _, mt) = ck.gmaps(g, n);
            let f = g.v(ck, "f", mt);
            let f2 = g.v(ck, "f2", mt);
            let gg = g.v(ck, "g", mt);
            let g2 = g.v(ck, "g2", mt);
            let tf = ck.st.ty(Ty::Eqv(mt, f, f2));
            let tg = ck.st.ty(Ty::Eqv(mt, gg, g2));
            let ka = g.v(ck, "ka", tf);
            let ka2 = g.v(ck, "ka2", tf);
            let t = ck.eqv_of(ka, ka2)?;
            let av = g.v(ck, "A", t);
            let ka3 = g.v(ck, "ka3", tf);
            let t = ck.eqv_of(ka2, ka3)?;
            let cv = g.v(ck, "C", t);
            let kb = g.v(ck, "kb", tg);
            let kb2 = g.v(ck, "kb2", tg);
            let t = ck.eqv_of(kb, kb2)?;
            let bv = g.v(ck, "B", t);
            let kb3 = g.v(ck, "kb3", tg);
            let t = ck.eqv_of(kb2, kb3)?;
            let dv = g.v(ck, "D", t);
            let st = ck.st.arr(mt, f, gg);
            let s = g.v(ck, "s", st);
            let st3 = ck.st.arr(mt, f2, g2);
            let s3 = g.v(ck, "s3", st3);
            let m = ck.mv(s, ka3, kb3)?;
            let t = ck.eqv_of(m, s3)?;
            let yv = g.v(ck, "Y", t);
            let l = { let m1 = ck.abc_mvk(s, av, bv)?; let m2 = ck.abc_mvk(s, cv, dv)?; let x = ck.mf_etr(m2, yv)?; ck.mf_etr(m1, x)? };
            let r = { let ac = ck.mf_etr(av, cv)?; let bd = ck.mf_etr(bv, dv)?; let m = ck.abc_mvk(s, ac, bd)?; ck.mf_etr(m, yv)? };
            ck.eqv_of(l, r)
        })?;
        let (tf, ka, ka2) = self.eq_ends(a)?;
        let (mt, f, f2) = match self.st.tyd(tf).clone() { Ty::Eqv(m, x, y) => (m, x, y), _ => return Err("MVKK: A".into()) };
        let (ins, cc) = self.io(mt)?;
        let (_, _, ka3) = self.eq_ends(c)?;
        let (tg, kb, kb2) = self.eq_ends(b)?;
        let (gg, g2) = match self.st.tyd(tg).clone() { Ty::Eqv(_, x, y) => (x, y), _ => return Err("MVKK: B".into()) };
        let (_, _, kb3) = self.eq_ends(d)?;
        let (_, ym, s3) = self.eq_ends(y)?;
        let Tm::Coh(_, yma) = self.st.tmd(ym).clone() else { return Err("MVKK: Y".into()) };
        let s = *yma.last().unwrap();
        let mut args = ins;
        args.extend([cc, f, f2, gg, g2, ka, ka2, a, ka3, c, kb, kb2, b, kb3, d, s, s3, y]);
        self.coh_at(hd, args)
    }

    /// KCMVK : KCOMP(MVK(s; A, B) ; y, z) ≡ MVK(s; A ; k_c, B ; k_d) ; KCOMP(y, z)
    /// (A ; k_c : k_a ; k_c ≡ k_a′ ; k_c, a coherence over A)
    pub(crate) fn rt_kcmvk(&mut self, a: TmId, b: TmId, y: TmId, z: TmId) -> R<TmId> {
        let (_, ka, _) = self.eq_ends(a)?;
        let n = self.rt_n_of_move(ka)?;
        let hd = self.rt_head(&format!("rt_kcmvk{}", n), &mut |ck, g| {
            let (_, _, mt) = ck.gmaps(g, n);
            let f = g.v(ck, "f", mt);
            let f2 = g.v(ck, "f2", mt);
            let gg = g.v(ck, "g", mt);
            let g2 = g.v(ck, "g2", mt);
            let tf = ck.st.ty(Ty::Eqv(mt, f, f2));
            let tg = ck.st.ty(Ty::Eqv(mt, gg, g2));
            let ka = g.v(ck, "ka", tf);
            let ka2 = g.v(ck, "ka2", tf);
            let t = ck.eqv_of(ka, ka2)?;
            let av = g.v(ck, "A", t);
            let kb = g.v(ck, "kb", tg);
            let kb2 = g.v(ck, "kb2", tg);
            let t = ck.eqv_of(kb, kb2)?;
            let bv = g.v(ck, "B", t);
            let st = ck.st.arr(mt, f, gg);
            let s = g.v(ck, "s", st);
            let st2 = ck.st.arr(mt, f2, g2);
            let s2 = g.v(ck, "s2", st2);
            let m = ck.mv(s, ka2, kb2)?;
            let t = ck.eqv_of(m, s2)?;
            let yv = g.v(ck, "Y", t);
            let f3 = g.v(ck, "f3", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f2, f3));
            let kc = g.v(ck, "kc", t);
            let g3 = g.v(ck, "g3", mt);
            let t = ck.st.ty(Ty::Eqv(mt, g2, g3));
            let kd = g.v(ck, "kd", t);
            let st3 = ck.st.arr(mt, f3, g3);
            let s3 = g.v(ck, "s3", st3);
            let m = ck.mv(s2, kc, kd)?;
            let t = ck.eqv_of(m, s3)?;
            let zv = g.v(ck, "Z", t);
            let l = { let m1 = ck.abc_mvk(s, av, bv)?; let x = ck.mf_etr(m1, yv)?; ck.abc_kcomp(x, zv)? };
            let aw = { let x = ck.etr_any(ka, kc)?; let y2 = ck.etr_any(ka2, kc)?; ck.rt_cohq_x("rt_kcmvk_a", n, x, y2, &[av])? };
            let bw = { let x = ck.etr_any(kb, kd)?; let y2 = ck.etr_any(kb2, kd)?; ck.rt_cohq_x("rt_kcmvk_b", n, x, y2, &[bv])? };
            let r = { let m = ck.abc_mvk(s, aw, bw)?; let k = ck.abc_kcomp(yv, zv)?; ck.mf_etr(m, k)? };
            ck.eqv_of(l, r)
        })?;
        let (tf, ka, ka2) = self.eq_ends(a)?;
        let (mt, f, f2) = match self.st.tyd(tf).clone() { Ty::Eqv(m, x, y) => (m, x, y), _ => return Err("KCMVK: A".into()) };
        let (ins, cc) = self.io(mt)?;
        let (tg, kb, kb2) = self.eq_ends(b)?;
        let (gg, g2) = match self.st.tyd(tg).clone() { Ty::Eqv(_, x, y) => (x, y), _ => return Err("KCMVK: B".into()) };
        let (_, ym, s2) = self.eq_ends(y)?;
        let Tm::Coh(_, yma) = self.st.tmd(ym).clone() else { return Err("KCMVK: Y".into()) };
        let s = *yma.last().unwrap();
        let (_, zm, s3) = self.eq_ends(z)?;
        let Tm::Coh(_, zma) = self.st.tmd(zm).clone() else { return Err("KCMVK: Z".into()) };
        let (kc, kd) = (zma[zma.len() - 5], zma[zma.len() - 2]);
        let (_, _, f3) = self.eq_ends(kc)?;
        let (_, _, g3) = self.eq_ends(kd)?;
        let mut args = ins;
        args.extend([cc, f, f2, gg, g2, ka, ka2, a, kb, kb2, b, s, s2, y, f3, kc, g3, kd, s3, z]);
        self.coh_at(hd, args)
    }

    /// MVK's two moves' cells, A and B, from MVK(s; A, B)
    pub(crate) fn rt_mvk_parts(&mut self, mk: TmId) -> R<(TmId, TmId)> {
        let Tm::Coh(_, a) = self.st.tmd(mk).clone() else { return Err("not an MVK".into()) };
        Ok((a[a.len() - 7], a[a.len() - 2]))
    }

    /// BSUB2 : B ≡ MVK(s; R_f, R_g) ; KCOMP(Y′, k₆₈), with Y′ = mvinv(tᵢ° ;
    /// (κᵢ ▹ θ)): KREG at 5 and at 4, L14 and F_kx in move form, Ω, THI, and
    /// the MVK bookkeeping (MVKK, KCMVK)
    pub(crate) fn rt_bsub2(&mut self, lv: &[TmId], l14b: TmId, fkx2: TmId, om: TmId, thi: TmId) -> R<TmId> {
        let kreg5 = self.rt_kreg(lv, 5)?;
        let kreg4 = self.rt_kreg(&lv[..5], 4)?;
        let kc = self.abc_kcompc(l14b, fkx2)?;
        let thy = self.abc_mvinvc(thi)?;
        let (_, _, omr) = self.eq_ends(om)?;
        let (mq, _) = self.etr_parts(omr)?;
        let (q0, q1) = self.rt_mvk_parts(mq)?;
        let e_q = self.rt_etrc(mq, thy)?;
        let (_, _, k4r) = self.eq_ends(kreg4)?;
        let (mp2, _) = self.etr_parts(k4r)?;
        let (p2f, p2g) = self.rt_mvk_parts(mp2)?;
        let inner = { let x = self.mf_etr(om, e_q)?; self.mf_etr(kc, x)? };
        let e1 = self.rt_etrc(mp2, inner)?;
        let k15c = self.mf_etr(kreg4, e1)?;
        let (_, _, thr) = self.eq_ends(thy)?;
        let mm = self.rt_mvkk(p2f, p2g, q0, q1, thr).map_err(|e| format!("[MVKK 1] {}", e))?;
        let k15d = self.mf_etr(k15c, mm)?;
        let k68 = self.abc_kcomp_n(&lv[5..])?;
        let r68 = self.refl_any(k68)?;
        let kk = self.abc_kcompc(k15d, r68)?;
        let (_, _, k15r) = self.eq_ends(k15d)?;
        let (mr1, _) = self.etr_parts(k15r)?;
        let (r1f, r1g) = self.rt_mvk_parts(mr1)?;
        let kcm = self.rt_kcmvk(r1f, r1g, thr, k68).map_err(|e| format!("[KCMVK] {}", e))?;
        let (_, _, k5r) = self.eq_ends(kreg5)?;
        let (mp, _) = self.etr_parts(k5r)?;
        let (pf, pg) = self.rt_mvk_parts(mp)?;
        let x = self.mf_etr(kk, kcm)?;
        let e2 = self.rt_etrc(mp, x)?;
        let b1 = self.mf_etr(kreg5, e2)?;
        let (_, _, kcmr) = self.eq_ends(kcm)?;
        let (mw, rest) = self.etr_parts(kcmr)?;
        let (wf, wg) = self.rt_mvk_parts(mw)?;
        let mm2 = self.rt_mvkk(pf, pg, wf, wg, rest).map_err(|e| format!("[MVKK 2] {}", e))?;
        self.mf_etr(b1, mm2)
    }

    pub(crate) fn rt_fkx(&mut self, a1: &[TmId], a2: &[TmId], l5: TmId) -> R<(TmId, TmId, TmId)> {
        let bi = self.interval()?;
        let (p, q, r) = (a1[0], a1[1], a1[2]);
        if (a2[0], a2[1], a2[2]) != (p, q, r) { return Err("F_kx: the arrunits are out of different lifts".into()); }
        let (c, c0, c1, ci) = (a1[3], a1[4], a1[5], a1[6]);
        let (d, d0, d1, di) = (a2[3], a2[4], a2[5], a2[6]);
        let u1 = self.arr_uniq0(p, q, r, c, c0, c1, ci)?;
        let u2 = self.arr_uniq0(p, q, r, d, d0, d1, di)?;
        let e1 = self.esym1(u1)?;
        let kx = self.etr_any(e1, u2)?;
        let ct = self.infer(c)?;
        let (ins, out) = self.io(ct)?;
        let ws = ins[..ins.len() - 1].to_vec();
        let kk = ins[ins.len() - 1];
        let ups: Vec<TmId> = (1..=3).map(|x| self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]))).collect();
        let f = vec![p, q, r];
        let lift = self.acs_sg_pub(SgK::ArrL, f.clone())?;
        let kl0 = self.acs_sg_pub(SgK::ArrK0, f.clone())?;
        let kl1 = self.acs_sg_pub(SgK::ArrK1, f.clone())?;
        let kli = self.acs_sg_pub(SgK::ArrKi, f.clone())?;
        let a10 = self.arr_ak_at(p, q, r, c, c0, c1, ci, 0)?;
        let a11 = self.arr_ak_at(p, q, r, c, c0, c1, ci, 1)?;
        let a20 = self.arr_ak_at(p, q, r, d, d0, d1, di, 0)?;
        let a21 = self.arr_ak_at(p, q, r, d, d0, d1, di, 1)?;
        let ai1 = self.rt_ai_at(p, q, r, c, c0, c1, ci)?;
        let ai2 = self.rt_ai_at(p, q, r, d, d0, d1, di)?;
        let mut atoms: Vec<(String, TmId)> = vec![];
        for (i, &w) in ws.iter().enumerate() { atoms.push((format!("W{}", i), w)); }
        atoms.extend([("K".into(), kk), ("z0".into(), ups[0]), ("z1".into(), ups[1]), ("zi".into(), ups[2]), ("C".into(), out), ("!p".into(), p), ("!q".into(), q), ("!r".into(), r), ("s".into(), lift), ("k0".into(), kl0), ("k1".into(), kl1), ("ki".into(), kli), ("!c".into(), c), ("U1".into(), u1), ("!d".into(), d), ("U2".into(), u2), ("!c0".into(), c0), ("A10".into(), a10), ("!c1".into(), c1), ("A11".into(), a11), ("!ci".into(), ci), ("Ai1".into(), ai1), ("!d0".into(), d0), ("A20".into(), a20), ("!d1".into(), d1), ("A21".into(), a21), ("!di".into(), di), ("Ai2".into(), ai2)]);
        let atr: Vec<(&str, TmId)> = atoms.iter().map(|(n, t)| (n.as_str(), *t)).collect();
        let n = ws.len();
        let (_, ll, _) = self.eq_ends(l5)?;
        let Tm::Coh(_, la) = self.st.tmd(ll).clone() else { return Err("F_kx: leaf 5's lhs is mv(c[i]; …)".into()) };
        let s = *la.last().unwrap();
        let mut rs = vec![];
        let mut wz = vec![];
        for (z, ce, de) in [(ups[0], c0, d0), (ups[1], c1, d1)] {
            wz.push(self.acs_wz(kx, &ws, z)?);
            let ds = self.esym1(de)?;
            rs.push(self.etr_any(ce, ds)?);
        }
        {}
        let gl = self.mv(s, wz[0], wz[1])?;
        let gr = self.mv(s, rs[0], rs[1])?;
        let x1 = self.rt_gen_k(Some(&format!("fkx_g{}", n)), gl, gr, &atr).map_err(|x| format!("[F_kx G] {}", x))?;
        let d0s = self.esym1(d0)?;
        let d1s = self.esym1(d1)?;
        let x2 = { let m = self.acc_mvmv(s, c0, c1, d0s, d1s)?; self.mf_esym(m)? };
        let x3 = self.acs_mvcong_pub(ci, d0s, d1s)?;
        let x4 = self.abc_mvinv(di)?;
        let ee = self.mf_chain(vec![x1, x2, x3, x4])?;
        let fk = self.rt_gen_k(Some(&format!("fkx_{}", n)), l5, ee, &atr).map_err(|x| format!("[F_kx] {}", x))?;
        Ok((x1, ee, fk))
    }
}

impl Checker {
    /// the solve trick for moves: for k : s₂ ≡ mv(s; kf, kg), Z := mvinv(k⁻¹) :
    /// mv(s₂; kf⁻¹, kg⁻¹) ≡ s contracts s, and MVRTS : k ≡ F(Z) contracts a
    /// forced k, with F(Z) := (mvk(kf ≡ kf⁻¹⁻¹, kg ≡ kg⁻¹⁻¹) ; mvinv(Z))⁻¹.
    /// Returns (Z, MVRTS).
    pub(crate) fn rt_mvsolve(&mut self, k: TmId) -> R<(TmId, TmId)> {
        let (ct, _, _) = self.eq_ends(k)?;
        let (mt, _, _) = self.arr_parts(ct, "MVSOLVE")?;
        let n = self.io(mt)?.0.len();
        let hd = self.rt_head(&format!("rt_mvrts{}", n), &mut |ck, gn| {
            let (ws, c, mt) = ck.gmaps(gn, n);
            let f = gn.v(ck, "f", mt);
            let f2 = gn.v(ck, "f2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, f, f2));
            let kf = gn.v(ck, "kf", t);
            let g = gn.v(ck, "g", mt);
            let g2 = gn.v(ck, "g2", mt);
            let t = ck.st.ty(Ty::Eqv(mt, g, g2));
            let kg = gn.v(ck, "kg", t);
            let st = ck.st.arr(mt, f, g);
            let s = gn.v(ck, "s", st);
            let st2 = ck.st.arr(mt, f2, g2);
            let s2 = gn.v(ck, "s2", st2);
            let ms = ck.mv(s, kf, kg).map_err(|e| format!("ms {}", e))?;
            let kt = ck.eqv_of(s2, ms)?;
            let k = gn.v(ck, "k", kt);
            let ek = ck.mf_esym(k).map_err(|e| format!("ek {}", e))?;
            let z = ck.abc_mvinv(ek).map_err(|e| format!("z {}", e))?;
            let z2 = ck.abc_mvinv(z).map_err(|e| format!("z2 {}", e))?;
            let mut at: Vec<(String, TmId)> = ws.iter().enumerate().map(|(i, w)| (format!("W{}", i), *w)).collect();
            at.extend([("C".to_string(), c), ("f".into(), f), ("f2".into(), f2), ("kf".into(), kf), ("g".into(), g), ("g2".into(), g2), ("kg".into(), kg)]);
            let atr: Vec<(&str, TmId)> = at.iter().map(|(a, b)| (a.as_str(), *b)).collect();
            let kff = { let a = ck.esym1(kf).map_err(|e| format!("kff {}", e))?; ck.esym1(a)? };
            let kgg = { let a = ck.esym1(kg)?; ck.esym1(a)? };
            let df = ck.rt_gen_k(Some(&format!("rt_dinv{}", n)), kf, kff, &atr[..ws.len() + 4])?;
            let mut atg: Vec<(&str, TmId)> = atr[..ws.len() + 1].to_vec(); atg.extend([("f", g), ("f2", g2), ("kf", kg)]);
            let dg = ck.rt_gen_k(Some(&format!("rt_dinv{}", n)), kg, kgg, &atg)?;
            let mk = ck.abc_mvk(s, df, dg).map_err(|e| format!("mk {}", e))?;
            let ch = ck.mf_etr(mk, z2).map_err(|e| format!("ch {}", e))?;
            let fz = ck.mf_esym(ch).map_err(|e| format!("fz {}", e))?;
            ck.eqv_of(k, fz)
        })?;
        let rts = self.rt_inst(hd, &[("k", k)])?;
        let ek = self.mf_esym(k)?;
        let z = self.abc_mvinv(ek)?;
        Ok((z, rts))
    }
}

/// a vertical-composite tree over leaves 0 … n−1 (vcomp and vcomp3 nodes)
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum VT {
    L(usize),
    C2(Box<VT>, Box<VT>),
    C3(Box<VT>, Box<VT>, Box<VT>),
}

impl VT {
    pub(crate) fn key(&self) -> String {
        match self { VT::L(i) => format!("{}", i), VT::C2(a, b) => format!("({}.{})", a.key(), b.key()), VT::C3(a, b, c) => format!("({}.{}.{})", a.key(), b.key(), c.key()) }
    }
    pub(crate) fn c2(a: VT, b: VT) -> VT { VT::C2(Box::new(a), Box::new(b)) }
    pub(crate) fn leaves(&self, out: &mut Vec<usize>) {
        match self { VT::L(i) => out.push(*i), VT::C2(a, b) => { a.leaves(out); b.leaves(out); } VT::C3(a, b, c) => { a.leaves(out); b.leaves(out); c.leaves(out); } }
    }
    pub(crate) fn shift(&self, d: usize) -> VT {
        match self { VT::L(i) => VT::L(i - d), VT::C2(a, b) => VT::c2(a.shift(d), b.shift(d)), VT::C3(a, b, c) => VT::C3(Box::new(a.shift(d)), Box::new(b.shift(d)), Box::new(c.shift(d))) }
    }
    /// the tree with its leftmost leaf (leaf 0) taken out, the others renumbered
    pub(crate) fn strip0(&self) -> Option<VT> {
        match self {
            VT::L(_) => None,
            VT::C2(a, b) => match a.strip0() { None => Some(b.shift(1)), Some(a2) => Some(VT::c2(a2, b.shift(1))) },
            VT::C3(a, b, c) => match a.strip0() { None => Some(VT::c2(b.shift(1), c.shift(1))), Some(a2) => Some(VT::C3(Box::new(a2), Box::new(b.shift(1)), Box::new(c.shift(1)))) },
        }
    }
}
