//! S101: the toolkit of the ≡ layer as kernel terms (notes/eqv-checker.md
//! §2 item 2). Every builder returns a term that the kernel checks; nothing
//! here is trusted.

use crate::check::Checker;
use crate::syntax::*;

type R<T> = Result<T, String>;

impl Checker {
    /// The motive b : B, c : a ≡_B b ⊢ A(b, c), built at fresh variables and
    /// closed.
    pub fn eq_mot(&mut self, bty: TyId, a: TmId, f: &mut dyn FnMut(&mut Checker, TmId, TmId) -> R<TyId>) -> R<EqMot> {
        let bv = self.st.fresh_var("b", bty, Marks::default());
        let bt = self.st.var(bv);
        let ct = self.st.ty(Ty::Eqv(bty, a, bt));
        let cv = self.st.fresh_var("c", ct, Marks::default());
        let cvt = self.st.var(cv);
        let aty = f(self, bt, cvt)?;
        let ty = self.st.close_ty(aty, &[bv, cv]);
        Ok(EqMot { a, bty, ty })
    }

    fn eqv_parts(&mut self, c: TmId, what: &str) -> R<(TyId, TmId, TmId)> {
        let tc = self.infer(c)?;
        match self.st.tyd(tc).clone() {
            Ty::Eqv(b, x, y) => Ok((b, x, y)),
            _ => Err(format!("{}: {} is not a ≡-cell", what, self.pp(c))),
        }
    }

    fn checked(&mut self, t: TmId) -> R<TmId> {
        self.infer(t)?;
        Ok(t)
    }

    /// c⁻¹ : y ≡ x for c : x ≡ y
    pub fn eq_sym(&mut self, c: TmId) -> R<TmId> {
        let (b, x, y) = self.eqv_parts(c, "sym")?;
        let m = self.eq_mot(b, x, &mut |ck, bt, _| Ok(ck.st.ty(Ty::Eqv(b, bt, x))))?;
        let r = self.st.tm(Tm::Refl(x));
        let t = self.st.eq_ind(m, false, r, y, c);
        self.checked(t)
    }

    /// c ; e : x ≡ z for c : x ≡ y, e : y ≡ z (ind on e)
    pub fn eq_trans(&mut self, c: TmId, e: TmId) -> R<TmId> {
        let (b, x, y) = self.eqv_parts(c, "trans")?;
        let (b2, y2, z) = self.eqv_parts(e, "trans")?;
        if b != b2 || y != y2 {
            return Err(format!("trans: {} and {} do not meet", self.pp(c), self.pp(e)));
        }
        let m = self.eq_mot(b, y, &mut |ck, bt, _| Ok(ck.st.ty(Ty::Eqv(b, x, bt))))?;
        let t = self.st.eq_ind(m, false, c, z, e);
        self.checked(t)
    }

    /// trans(c, refl) ≡ c, the computation of trans
    pub fn eq_trans_refl(&mut self, c: TmId) -> R<TmId> {
        let (b, x, y) = self.eqv_parts(c, "trans")?;
        let m = self.eq_mot(b, y, &mut |ck, bt, _| Ok(ck.st.ty(Ty::Eqv(b, x, bt))))?;
        let r = self.st.tm(Tm::Refl(y));
        let t = self.st.eq_ind(m, true, c, y, r);
        self.checked(t)
    }

    /// ap_F(c) : F(x) ≡ F(y) for c : x ≡ y and an operation F on terms of B
    pub fn eq_ap(&mut self, c: TmId, f: &mut dyn FnMut(&mut Checker, TmId) -> R<TmId>) -> R<TmId> {
        let (b, x, y) = self.eqv_parts(c, "ap")?;
        let fx = f(self, x)?;
        let tfx = self.infer(fx)?;
        let m = self.eq_mot(b, x, &mut |ck, bt, _| {
            let fb = f(ck, bt)?;
            Ok(ck.st.ty(Ty::Eqv(tfx, fx, fb)))
        })?;
        let r = self.st.tm(Tm::Refl(fx));
        let t = self.st.eq_ind(m, false, r, y, c);
        self.checked(t)
    }

    /// |refl_x| ≡ 1_x, the computation of |·|
    pub fn abs_refl(&mut self, x: TmId) -> R<TmId> {
        let r = self.st.tm(Tm::Refl(x));
        let ar = self.eqv_abs(r)?;
        match self.st.tmd(ar).clone() {
            Tm::EqInd(m, false, d, _, _) => {
                let t = self.st.eq_ind(m, true, d, x, r);
                self.checked(t)
            }
            _ => Err("internal: |refl| is not an ind".into()),
        }
    }

    /// path(κ; coh) : u ≡ v for the coherence κ : u → v that the filler
    /// finds; refused unless κ is in the coherence case.
    pub fn eq_coh(&mut self, u: TmId, v: TmId) -> R<TmId> {
        let tu = self.infer(u)?;
        let want = self.st.arr(tu, u, v);
        let k = match self.fill(want) {
            Ok(k) => k,
            Err(e) => self.fill_generalized(u, v).map_err(|e2| format!("{} (generalized: {})", e, e2))?,
        };
        let t = self.st.tm(Tm::Path(k, Wit::Coh, false));
        self.checked(t)
    }

    /// Fill u → v with every (ind) node of u, v (and of their boundaries)
    /// replaced by a variable of its type, then put the nodes back. The
    /// filler does not read ind nodes; a coherence does not care what its
    /// arguments are.
    fn fill_generalized(&mut self, u: TmId, v: TmId) -> R<TmId> {
        let mut atoms: Vec<TmId> = vec![];
        let mut seen = std::collections::HashSet::new();
        let mut stack = vec![u, v];
        while let Some(t) = stack.pop() {
            if !seen.insert(t) {
                continue;
            }
            if matches!(self.st.tmd(t), Tm::EqInd(..)) {
                atoms.push(t);
                let ty = self.infer(t)?;
                let (mut ks, mut tys) = (vec![], vec![ty]);
                while let Some(y) = tys.pop() {
                    crate::stats::ty_children(&self.st, y, &mut ks, &mut tys);
                }
                stack.extend(ks);
                continue;
            }
            let (mut ks, mut tys) = (vec![], vec![]);
            crate::stats::children(&self.st, t, &mut ks, &mut tys);
            stack.extend(ks);
        }
        if atoms.is_empty() {
            return Err("nothing to generalize".into());
        }
        let mut dims = vec![];
        for &a in &atoms {
            let ty = self.infer(a)?;
            dims.push((self.st.ty_dim(ty), a));
        }
        dims.sort();
        let mut memo = std::collections::HashMap::new();
        let mut back = std::collections::HashMap::new();
        for (_, a) in dims {
            let ty = self.infer(a)?;
            let gty = self.st.map_ty(ty, 0, &mut |_, _, _| None, &mut memo);
            let v = self.st.fresh_var("g", gty, Marks::default());
            let vt = self.st.var(v);
            memo.insert((a, 0), vt);
            back.insert(v, a);
        }
        let u2 = self.st.map_tm(u, 0, &mut |_, _, _| None, &mut memo);
        let v2 = self.st.map_tm(v, 0, &mut |_, _, _| None, &mut memo);
        let tu = self.infer(u2)?;
        let want = self.st.arr(tu, u2, v2);
        let k = self.fill(want)?;
        let mut m2 = std::collections::HashMap::new();
        Ok(self.st.subst_tm(k, &back, &mut m2))
    }

    /// f ≡ f ; 1_y for any cell f : x → y, by the coherence ru′ on the disk
    pub fn eq_runit(&mut self, f: TmId) -> R<TmId> {
        let tf = self.infer(f)?;
        let (tb, x, y) = self.arr_parts(tf, "runit")?;
        let k = self.st.ty_dim(tb);
        let name: &'static str = Box::leak(format!("ru'{}", k).into_boxed_str());
        let h = match self.canon.get(name) {
            Some(&h) => h,
            None => {
                let mut es = self.sphere(k);
                let tk = self.kcell_ty(k);
                let (a, b) = (self.st.lvl(2 * k), self.st.lvl(2 * k + 1));
                let fa = self.st.arr(tk, a, b);
                es.push(Entry { ty: tk, marks: Marks::default() });
                es.push(Entry { ty: tk, marks: Marks::default() });
                es.push(Entry { ty: fa, marks: Marks::default() });
                let fv = self.st.lvl(2 * k + 2);
                let hc = self.canon[["comp0", "comp1", "comp2", "comp3"].get(k as usize).ok_or("dimension too high")?];
                let hi = self.canon[["id0", "id1", "id2", "id3"].get(k as usize).ok_or("dimension too high")?];
                let mut si: Vec<TmId> = (0..2 * k).map(|j| self.st.lvl(j)).collect();
                si.push(b);
                let ib = self.st.tm(Tm::Coh(hi, si));
                let mut sc: Vec<TmId> = (0..2 * k).map(|j| self.st.lvl(j)).collect();
                sc.extend([a, b, fv, b, ib]);
                let fi = self.st.tm(Tm::Coh(hc, sc));
                let fty = self.st.arr(fa, fv, fi);
                let h = self.mk_head(es, fty, "ru'");
                self.check_head(h)?;
                self.canon.insert(name, h);
                h
            }
        };
        let mut sig = self.sphere_args(tb);
        sig.extend([x, y, f]);
        let kt = self.st.tm(Tm::Coh(h, sig));
        let t = self.st.tm(Tm::Path(kt, Wit::Coh, false));
        self.checked(t)
    }

    /// |c ; e| ≡ |c| ; |e| for c : x ≡ y, e : y ≡ z, by ind on e. At refl:
    /// |c ; refl| ≡ |c| ≡ |c| ; 1_y ≡ |c| ; |refl_y|.
    pub fn abs_trans(&mut self, c: TmId, e: TmId) -> R<TmId> {
        let (b, _, y) = self.eqv_parts(c, "abs_trans")?;
        let ac = self.eqv_abs(c)?;
        let m = self.eq_mot(b, y, &mut |ck, bt, kt| {
            let _ = bt;
            let tr = ck.eq_trans(c, kt)?;
            let l = ck.eqv_abs(tr)?;
            let ak = ck.eqv_abs(kt)?;
            let r = ck.comp(ac, ak)?;
            let tl = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(tl, l, r)))
        })?;
        // the base, at k = refl_y
        let s1 = self.eq_trans_refl(c)?;
        let s1 = self.eq_ap(s1, &mut |ck, t| ck.eqv_abs(t))?;
        let s2 = self.eq_runit(ac)?;
        let ar = self.abs_refl(y)?;
        let ar = self.eq_sym(ar)?;
        let s3 = self.eq_ap(ar, &mut |ck, t| ck.comp(ac, t))?;
        let d = self.eq_trans(s1, s2)?;
        let d = self.eq_trans(d, s3)?;
        let (_, _, z) = self.eqv_parts(e, "abs_trans")?;
        let t = self.st.eq_ind(m, false, d, z, e);
        self.checked(t)
    }
}

/// An element of Inv(t) := (c : a ≡ b, d : |c| ≡ t).
pub type InvEl = (TmId, TmId);

impl Checker {
    /// ap_F(refl_x) ≡ refl_{F x}, the computation of ap
    pub fn eq_ap_refl(&mut self, x: TmId, bty: TyId, f: &mut dyn FnMut(&mut Checker, TmId) -> R<TmId>) -> R<TmId> {
        let fx = f(self, x)?;
        let tfx = self.infer(fx)?;
        let m = self.eq_mot(bty, x, &mut |ck, bt, _| {
            let fb = f(ck, bt)?;
            Ok(ck.st.ty(Ty::Eqv(tfx, fx, fb)))
        })?;
        let r = self.st.tm(Tm::Refl(fx));
        let rx = self.st.tm(Tm::Refl(x));
        let t = self.st.eq_ind(m, true, r, x, rx);
        self.checked(t)
    }

    fn inv_check(&mut self, t: TmId, el: InvEl) -> R<InvEl> {
        let tt = self.infer(t)?;
        let (b, x, y) = match self.st.tyd(tt).clone() {
            Ty::Arr(b, x, y) => (b, x, y),
            _ => return Err("Inv: not an arrow".into()),
        };
        let wc = self.st.ty(Ty::Eqv(b, x, y));
        let tc = self.infer(el.0)?;
        let ac = self.eqv_abs(el.0)?;
        let wd = self.st.ty(Ty::Eqv(tt, ac, t));
        let td = self.infer(el.1)?;
        if tc != wc || td != wd {
            return Err(format!("internal: the element of Inv({}) has the wrong type", self.pp(t)));
        }
        Ok(el)
    }

    /// Inv(t ; u) from Inv(t), Inv(u): c ; e, and |c ; e| ≡ |c| ; |e| ≡ t ; |e| ≡ t ; u
    pub fn inv_comp(&mut self, t: TmId, it: InvEl, u: TmId, iu: InvEl) -> R<InvEl> {
        let (c, d) = it;
        let (e, d2) = iu;
        let ce = self.eq_trans(c, e)?;
        let s1 = self.abs_trans(c, e)?;
        let ae = self.eqv_abs(e)?;
        let s2 = self.eq_ap(d, &mut |ck, x| ck.comp(x, ae))?;
        let s3 = self.eq_ap(d2, &mut |ck, x| ck.comp(t, x))?;
        let dd = self.eq_trans(s1, s2)?;
        let dd = self.eq_trans(dd, s3)?;
        let tu = self.comp(t, u)?;
        self.inv_check(tu, (ce, dd))
    }

    /// Inv(Φ₁(t)) from Inv(t), for an operation Φ₁ on cells t : g → g′ with
    /// Φ₁(t) : Φ₀(g) → Φ₀(g′) and a coherence 1_{Φ₀ g} ≡ Φ₁(1_g) (a whisker).
    /// c′ := ap_Φ₀(c), and |ap_Φ₀(k)| ≡ Φ₁(|k|) by ind on k.
    pub fn inv_functor(
        &mut self,
        t: TmId,
        it: InvEl,
        f0: &mut dyn FnMut(&mut Checker, TmId) -> R<TmId>,
        f1: &mut dyn FnMut(&mut Checker, TmId) -> R<TmId>,
    ) -> R<InvEl> {
        let (c, d) = it;
        let (b, g, g2) = self.eqv_parts(c, "Inv")?;
        let c2 = self.eq_ap(c, f0)?;
        // the motive: |ap_Φ₀(k)| ≡ Φ₁(|k|)
        let m = self.eq_mot(b, g, &mut |ck, _, k| {
            let ap = ck.eq_ap(k, f0)?;
            let l = ck.eqv_abs(ap)?;
            let ak = ck.eqv_abs(k)?;
            let r = f1(ck, ak)?;
            let tl = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(tl, l, r)))
        })?;
        // the base: |ap(refl)| ≡ |refl| ≡ 1 ≡ Φ₁(1) ≡ Φ₁(|refl|)
        let s0 = self.eq_ap_refl(g, b, f0)?;
        let s1 = self.eq_ap(s0, &mut |ck, x| ck.eqv_abs(x))?;
        let fg = f0(self, g)?;
        let s2 = self.abs_refl(fg)?;
        let ifg = self.id(fg)?;
        let ig = self.id(g)?;
        let f1i = f1(self, ig)?;
        let s3 = self.eq_coh(ifg, f1i)?;
        let ar = self.abs_refl(g)?;
        let ar = self.eq_sym(ar)?;
        let s4 = self.eq_ap(ar, f1)?;
        let base = self.eq_trans(s1, s2)?;
        let base = self.eq_trans(base, s3)?;
        let base = self.eq_trans(base, s4)?;
        let l = self.st.eq_ind(m, false, base, g2, c);
        let l = self.checked(l)?;
        let s5 = self.eq_ap(d, f1)?;
        let dd = self.eq_trans(l, s5)?;
        let ft = f1(self, t)?;
        self.inv_check(ft, (c2, dd))
    }

    /// The element of Inv(t) behind an inv mark, for the cases built so far
    /// (notes/eqv-checker.md §2 item 3). Err names the case that is missing.
    pub fn inv_ev(&mut self, t: TmId) -> R<InvEl> {
        if self.st.tms.len() > self.eqv_budget {
            return Err("over the audit's node budget".into());
        }
        let node = self.st.tmd(t).clone();
        match node {
            Tm::Var(v) => {
                if !self.st.vars[v as usize].marks.inv {
                    return Err("var: not marked inv".into());
                }
                if let Some(&el) = self.inv_hyp.get(&v) {
                    return Ok(el);
                }
                let tt = self.infer(t)?;
                let (b, x, y) = match self.st.tyd(tt).clone() {
                    Ty::Arr(b, x, y) => (b, x, y),
                    _ => return Err("var: not an arrow".into()),
                };
                let ct = self.st.ty(Ty::Eqv(b, x, y));
                let name = self.st.vars[v as usize].name.clone();
                let cv = self.st.fresh_var(&format!("c_{}", name), ct, Marks::default());
                let c = self.st.var(cv);
                let ac = self.eqv_abs(c)?;
                let dt = self.st.ty(Ty::Eqv(tt, ac, t));
                let dv = self.st.fresh_var(&format!("d_{}", name), dt, Marks::default());
                let d = self.st.var(dv);
                self.inv_hyp.insert(v, (c, d));
                Ok((c, d))
            }
            Tm::Coh(h, g) => {
                let info = self.check_head(h)?;
                if info.coh_case {
                    let c = self.st.tm(Tm::Path(t, Wit::Coh, false));
                    let d = self.st.tm(Tm::Path(t, Wit::Coh, true));
                    self.infer(c)?;
                    self.infer(d)?;
                    return Ok((c, d));
                }
                let name = self.st.head_names.get(&h).cloned().unwrap_or_default();
                let n = g.len();
                let is = |ck: &Checker, k: &str| ck.canon.get(k) == Some(&h);
                if ["comp0", "comp1", "comp2", "comp3"].iter().any(|k| is(self, k)) {
                    let (t1, t2) = (g[n - 3], g[n - 1]);
                    let i1 = self.inv_ev(t1);
                    let i2 = self.inv_ev(t2);
                    return match (i1, i2) {
                        (Ok(a), Ok(b)) => self.inv_comp(t1, a, t2, b),
                        (Err(e), _) | (_, Err(e)) => Err(e),
                    };
                }
                if false && is(self, "whiskL") {
                    // whiskL(f, α), α : g → h
                    let (f, al) = (g[2], g[6]);
                    let ia = self.inv_ev(al)?;
                    return self.inv_functor(al, ia, &mut |ck, x| ck.comp(f, x), &mut |ck, x| ck.whisk_l(f, x));
                }
                if false && is(self, "whiskR") {
                    let (al, hh) = (g[4], g[6]);
                    let ia = self.inv_ev(al)?;
                    return self.inv_functor(al, ia, &mut |ck, x| ck.comp(x, hh), &mut |ck, x| ck.whisk_r(x, hh));
                }
                self.inv_op(t).map_err(|e| format!("op-case head {}: {}", name, e))
            }
            _ if self.eqv_cmp_cell_pub(t) => {
                let c = self.st.tm(Tm::Path(t, Wit::Cmp, false));
                let d = self.st.tm(Tm::Path(t, Wit::Cmp, true));
                self.infer(c)?;
                self.infer(d)?;
                Ok((c, d))
            }
            Tm::Cm(Cmp::Lift, a, _) => {
                let i = self.inv_ev(a[3])?;
                let w = Wit::Lift(i.0, i.1);
                let c = self.st.tm(Tm::Path(t, w, false));
                let d = self.st.tm(Tm::Path(t, w, true));
                self.infer(c)?;
                self.infer(d)?;
                Ok((c, d))
            }
            Tm::Des(..) => Err("an inverse projection (gone: |c⁻¹| replaces it)".into()),
            Tm::Opq(..) => Err("an opaque head (opq-mark: an opaque definition exports Inv)".into()),
            Tm::Ev(..) => Err("evidence (gone: terms of type Inv replace it)".into()),
            n => Err(format!("another former: {}", format!("{:?}", n).split(|c: char| !c.is_alphanumeric()).next().unwrap_or(""))),
        }
    }

    /// Audit hook: called where an inv mark has been found.
    pub fn eqv_audit_inv(&mut self, t: TmId) {
        // no audit inside the audit
        let Some(mut a) = self.eqv_audit.take() else { return };
        self.eqv_budget = self.st.tms.len() + 200_000;
        let r = self.inv_ev(t);
        self.eqv_budget = usize::MAX;
        let a = &mut a;
        match r {
            Ok((c, d)) => {
                a.0 += 1;
                let sz = crate::stats::dag_size(&self.st, c) + crate::stats::dag_size(&self.st, d);
                self.eqv_sizes.0 = self.eqv_sizes.0.max(sz);
                self.eqv_sizes.1 += sz as u64;
            }
            Err(e) => {
                a.1 += 1;
                if std::env::var("KCHECK_EQV_DEBUG").is_ok() {
                    eprintln!("eqv-audit: {}: {}", self.pp(t), e);
                }
                let key: String = e.chars().take(90).collect();
                *a.2.entry(key).or_insert(0) += 1;
            }
        }
        self.eqv_audit = Some(std::mem::take(a));
    }
}

impl Checker {
    /// u : P(x) moved along p : x ≡ y to P(y), by ind on p
    pub fn eq_transport(&mut self, p: TmId, fam: &mut dyn FnMut(&mut Checker, TmId) -> R<TyId>, u: TmId) -> R<TmId> {
        let (b, x, y) = self.eqv_parts(p, "transport")?;
        let m = self.eq_mot(b, x, &mut |ck, bt, _| fam(ck, bt))?;
        let t = self.st.eq_ind(m, false, u, y, p);
        self.checked(t)
    }

    fn is_identity(&self, t: TmId) -> bool {
        match self.st.tmd(t) {
            Tm::Coh(h, _) => ["id0", "id1", "id2", "id3"].iter().any(|k| self.canon.get(k) == Some(h)),
            _ => false,
        }
    }

    /// (OP-inv) for an operation-case coherence h[σ] whose top cells are
    /// invertible or identities, by induction on one top cell at a time
    /// (ind into the telescope Inv, N §1.1). The top cell x : g → g′ taken
    /// is the last one whose value is not an identity; g′ must occur in no
    /// other entry. At refl, x is replaced by 1_g and the rest is the same
    /// procedure; with every top an identity, h[σ] is joined to the
    /// coherence κ : S → T by a coherence.
    pub fn inv_op(&mut self, t: TmId) -> R<InvEl> {
        let (h, sig) = match self.st.tmd(t).clone() {
            Tm::Coh(h, s) => (h, s),
            _ => return Err("inv_op: not a coherence".into()),
        };
        let hd = self.st.heads.get(h).clone();
        let es = self.st.ctxs.get(hd.ctx).clone();
        let n = es.len();
        // locally maximal entries of positive dimension
        let mut used = vec![false; n];
        for e in &es {
            let mut vs = vec![];
            self.lvls_in_ty(e.ty, &mut vs);
            for v in vs {
                if (v as usize) < n {
                    used[v as usize] = true;
                }
            }
        }
        // only the top cells of the result's dimension: a lower one is
        // whiskered, and stays as it is (INV-fac)
        let dim = self.st.ty_dim(hd.ty);
        let tops: Vec<usize> = (0..n).filter(|&i| !used[i] && self.st.ty_dim(es[i].ty) == dim).collect();
        let pick = tops.iter().rev().copied().find(|&i| !self.is_identity(sig[i]));
        let tt = self.infer(t)?;
        let (tb, s_, t_) = self.arr_parts(tt, "OP-inv")?;
        let Some(i) = pick else {
            // every top an identity: κ : S → T, and κ ≡ h[σ]. Both are
            // found in h's own context, at variables, and then instantiated.
            let _ = (tb, s_, t_);
            let mut xs: Vec<TmId> = vec![];
            for e in &es {
                let ty = self.st.inst_ty(e.ty, &xs);
                let v = self.st.fresh_var("x", ty, Marks::default());
                xs.push(self.st.var(v));
            }
            let mut sx = xs.clone();
            for &j in &tops {
                if let Tm::Coh(..) = self.st.tmd(sig[j]) {
                    // σ(x) = 1 on σ(src x): x ↦ 1_src, tgt x ↦ src x
                    if let Ty::Arr(_, a, b) = self.st.tyd(es[j].ty).clone() {
                        if let (Tm::Lvl(a), Tm::Lvl(b)) = (self.st.tmd(a).clone(), self.st.tmd(b).clone()) {
                            sx[b as usize] = sx[a as usize];
                        }
                    }
                }
            }
            // rebuild in order, so that each entry's type is over the new values
            let mut sx2: Vec<TmId> = vec![];
            for j in 0..n {
                let is_top_id = tops.contains(&j) && matches!(self.st.tmd(sig[j]), Tm::Coh(..));
                if is_top_id {
                    if let Ty::Arr(_, a, _) = self.st.tyd(es[j].ty).clone() {
                        if let Tm::Lvl(a) = self.st.tmd(a).clone() {
                            let ia = self.id(sx2[a as usize])?;
                            sx2.push(ia);
                            continue;
                        }
                    }
                }
                sx2.push(sx[j]);
            }
            let tx = self.st.tm(Tm::Coh(h, sx2));
            let ttx = self.infer(tx).map_err(|e| format!("OP-inv base: {}", e))?;
            let kx = self.fill(ttx).map_err(|e| format!("OP-inv base: {}", e))?;
            let tkx = self.infer(kx)?;
            let want = self.st.arr(tkx, kx, tx);
            let k2x = self.fill(want).map_err(|e| format!("OP-inv base: {}", e))?;
            let mut back = std::collections::HashMap::new();
            for (j, x) in xs.iter().enumerate() {
                if let Tm::Var(v) = self.st.tmd(*x).clone() {
                    back.insert(v, sig[j]);
                }
            }
            let mut m = std::collections::HashMap::new();
            let k = self.st.subst_tm(kx, &back, &mut m);
            let k2 = self.st.subst_tm(k2x, &back, &mut m);
            let c = self.st.tm(Tm::Path(k, Wit::Coh, false));
            self.infer(c).map_err(|e| format!("OP-inv base: {}", e))?;
            let po = self.st.tm(Tm::Path(k, Wit::Coh, true));
            let kh = self.st.tm(Tm::Path(k2, Wit::Coh, false));
            self.infer(kh).map_err(|e| format!("OP-inv base: {}", e))?;
            let d = self.eq_trans(po, kh)?;
            return self.inv_check(t, (c, d));
        };
        let (gs, gt) = match self.st.tyd(es[i].ty).clone() {
            Ty::Arr(_, a, b) => match (self.st.tmd(a).clone(), self.st.tmd(b).clone()) {
                (Tm::Lvl(a), Tm::Lvl(b)) => (a as usize, b as usize),
                _ => return Err("OP-inv: a top cell with a non-variable boundary".into()),
            },
            _ => return Err("OP-inv: a top cell that is not an arrow".into()),
        };
        // the variables that move with g′: g′, and the targets of later top
        // cells that are identities starting at a moved variable (those
        // cells become 1_b)
        let mut moved = vec![gt];
        let mut ids: Vec<usize> = vec![];
        loop {
            let mut changed = false;
            for (j, e) in es.iter().enumerate() {
                if j == i || ids.contains(&j) || moved.contains(&j) {
                    continue;
                }
                let mut vs = vec![];
                self.lvls_in_ty(e.ty, &mut vs);
                if !vs.iter().any(|v| moved.contains(&(*v as usize))) {
                    continue;
                }
                let ok = tops.contains(&j) && self.is_identity(sig[j]) && match self.st.tyd(e.ty).clone() {
                    Ty::Arr(_, a, b) => match (self.st.tmd(a).clone(), self.st.tmd(b).clone()) {
                        (Tm::Lvl(a), Tm::Lvl(b)) if moved.contains(&(a as usize)) => {
                            moved.push(b as usize);
                            true
                        }
                        _ => false,
                    },
                    _ => false,
                };
                if !ok {
                    // a target of an identity may be mentioned by its own cell only
                    let is_tgt_of_id = ids.iter().any(|&k| match self.st.tyd(es[k].ty) {
                        Ty::Arr(_, _, b) => matches!(self.st.tmd(*b), Tm::Lvl(x) if *x as usize == j),
                        _ => false,
                    });
                    if !is_tgt_of_id {
                        return Err(format!("OP-inv: the target of top cell {} occurs in entry {} (telescope ind not built)", i, j));
                    }
                    continue;
                }
                ids.push(j);
                changed = true;
            }
            if !changed {
                break;
            }
        }
        let (cx, dx) = self.inv_ev(sig[i])?;
        let g = sig[gs];
        let bty = self.infer(g)?;
        let sig0 = sig.clone();
        let ids2 = ids.clone();
        let moved2 = moved.clone();
        let mut hb = move |ck: &mut Checker, b: TmId, al: TmId| -> R<TmId> {
            let mut s = sig0.clone();
            for &m in &moved2 {
                s[m] = b;
            }
            s[i] = al;
            for &j in &ids2 {
                s[j] = ck.id(b)?;
            }
            let r = ck.st.tm(Tm::Coh(h, s));
            ck.infer(r)?;
            Ok(r)
        };
        // the base at (g, refl_g), from Inv(h[σ; g′ ↦ g, x ↦ 1_g])
        let ig = self.id(g)?;
        let t0 = hb(self, g, ig)?;
        let (c0, d0) = self.inv_ev(t0)?;
        let ar = self.abs_refl(g)?;
        let ar = self.eq_sym(ar)?;
        let s1 = self.eq_ap(ar, &mut |ck, a| hb(ck, g, a))?;
        let d2 = self.eq_trans(d0, s1)?;
        // A₁(b, k) := S ≡ T(b)
        let mut a1 = |ck: &mut Checker, b: TmId, k: TmId| -> R<TyId> {
            let ak = ck.eqv_abs(k)?;
            let hk = hb(ck, b, ak)?;
            let th = ck.infer(hk)?;
            let (bb, s, u) = ck.arr_parts(th, "OP-inv")?;
            Ok(ck.st.ty(Ty::Eqv(bb, s, u)))
        };
        let m1 = self.eq_mot(bty, g, &mut a1)?;
        let x1 = self.st.eq_ind(m1, false, c0, sig[gt], cx);
        let x1 = self.checked(x1)?;
        // A₂(b, k) := |ind(A₁; c₀; b, k)| ≡ h[σ; g′ ↦ b, x ↦ |k|]
        let mut a2 = |ck: &mut Checker, b: TmId, k: TmId| -> R<TyId> {
            let i1 = ck.st.eq_ind(m1, false, c0, b, k);
            let l = ck.eqv_abs(i1)?;
            let ak = ck.eqv_abs(k)?;
            let r = hb(ck, b, ak)?;
            let tl = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(tl, l, r)))
        };
        let m2 = self.eq_mot(bty, g, &mut a2)?;
        // its base: d2 moved along comp(A₁; c₀)⁻¹
        let rg = self.st.tm(Tm::Refl(g));
        let cm = self.st.eq_ind(m1, true, c0, g, rg);
        let cm = self.checked(cm)?;
        let cm = self.eq_sym(cm)?;
        let arg = self.eqv_abs(rg)?;
        let target = hb(self, g, arg)?;
        let e = self.eq_transport(cm, &mut |ck, a| {
            let l = ck.eqv_abs(a)?;
            let tl = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(tl, l, target)))
        }, d2)?;
        let x2 = self.st.eq_ind(m2, false, e, sig[gt], cx);
        let x2 = self.checked(x2)?;
        // move x along d_x : |c_x| ≡ σ(x)
        let gtv = sig[gt];
        let s2 = self.eq_ap(dx, &mut |ck, a| hb(ck, gtv, a))?;
        let d = self.eq_trans(x2, s2)?;
        self.inv_check(t, (x1, d))
    }

    fn lvls_in_ty(&mut self, t: TyId, out: &mut Vec<u32>) {
        let mut memo = std::collections::HashMap::new();
        self.st.map_ty(t, 0, &mut |_, n, _| {
            if let Tm::Lvl(v) = n {
                out.push(*v);
            }
            None
        }, &mut memo);
    }
}

impl Checker {
    /// sym(refl_x) ≡ refl_x, the computation of sym
    pub fn eq_sym_refl(&mut self, x: TmId) -> R<TmId> {
        let b = self.infer(x)?;
        let m = self.eq_mot(b, x, &mut |ck, bt, _| Ok(ck.st.ty(Ty::Eqv(b, bt, x))))?;
        let r = self.st.tm(Tm::Refl(x));
        let t = self.st.eq_ind(m, true, r, x, r);
        self.checked(t)
    }

    /// comp(|refl|, |sym refl|) ≡ 1 and comp(|sym refl|, |refl|) ≡ 1, at x
    fn unit_base(&mut self, x: TmId, sym_first: bool) -> R<TmId> {
        let r = self.st.tm(Tm::Refl(x));
        let sr = self.eq_sym(r)?;
        let asr = self.eqv_abs(sr)?;
        let ar = self.eqv_abs(r)?;
        let ix = self.id(x)?;
        // |sym refl| ≡ |refl| ≡ 1
        let e1 = self.eq_sym_refl(x)?;
        let e1 = self.eq_ap(e1, &mut |ck, t| ck.eqv_abs(t))?;
        let e2 = self.abs_refl(x)?;
        let e12 = self.eq_trans(e1, e2)?;
        let (s1, s2) = if sym_first {
            (self.eq_ap(e12, &mut |ck, t| ck.comp(t, ar))?, self.eq_ap(e2, &mut |ck, t| ck.comp(ix, t))?)
        } else {
            (self.eq_ap(e2, &mut |ck, t| ck.comp(t, asr))?, self.eq_ap(e12, &mut |ck, t| ck.comp(ix, t))?)
        };
        // 1 ; 1 ≡ 1, by ru′ at 1
        let ru = self.eq_runit(ix)?;
        let ru = self.eq_sym(ru)?;
        let d = self.eq_trans(s1, s2)?;
        self.eq_trans(d, ru)
    }

    /// |c| ; |c⁻¹| ≡ 1_a for c : a ≡ b, by ind on c
    pub fn eq_unit(&mut self, c: TmId) -> R<TmId> {
        let (b, a, y) = self.eqv_parts(c, "unit")?;
        let m = self.eq_mot(b, a, &mut |ck, _, k| {
            let ak = ck.eqv_abs(k)?;
            let sk = ck.eq_sym(k)?;
            let ask = ck.eqv_abs(sk)?;
            let l = ck.comp(ak, ask)?;
            let ia = ck.id(a)?;
            let tl = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(tl, l, ia)))
        })?;
        let base = self.unit_base(a, false)?;
        let t = self.st.eq_ind(m, false, base, y, c);
        self.checked(t)
    }

    /// |c⁻¹| ; |c| ≡ 1_b for c : a ≡ b, by ind on c
    pub fn eq_counit(&mut self, c: TmId) -> R<TmId> {
        let (b, a, y) = self.eqv_parts(c, "counit")?;
        let m = self.eq_mot(b, a, &mut |ck, bt, k| {
            let ak = ck.eqv_abs(k)?;
            let sk = ck.eq_sym(k)?;
            let ask = ck.eqv_abs(sk)?;
            let l = ck.comp(ask, ak)?;
            let ib = ck.id(bt)?;
            let tl = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(tl, l, ib)))
        })?;
        let base = self.unit_base(a, true)?;
        let t = self.st.eq_ind(m, false, base, y, c);
        self.checked(t)
    }

    /// (DES) derived (rules note §2): for x : u → v with Inv(x) = (c, d),
    /// x⁻¹ := |c⁻¹| : v → u, λ : x⁻¹ ; x ≡ 1_v and ρ : x ; x⁻¹ ≡ 1_u.
    pub fn des_eqv(&mut self, k: DesKind, x: TmId) -> R<TmId> {
        let (c, d) = self.inv_ev(x)?;
        let sc = self.eq_sym(c)?;
        let xi = self.eqv_abs(sc)?;
        match k {
            DesKind::L | DesKind::R => Ok(xi),
            DesKind::Lam => {
                let dd = self.eq_sym(d)?;
                let s1 = self.eq_ap(dd, &mut |ck, t| ck.comp(xi, t))?;
                let s2 = self.eq_counit(c)?;
                self.eq_trans(s1, s2)
            }
            DesKind::Rho => {
                let dd = self.eq_sym(d)?;
                let s1 = self.eq_ap(dd, &mut |ck, t| ck.comp(t, xi))?;
                let s2 = self.eq_unit(c)?;
                self.eq_trans(s1, s2)
            }
        }
    }
}
