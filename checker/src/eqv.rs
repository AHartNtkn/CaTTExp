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
        let k = self.fill(want)?;
        let t = self.st.tm(Tm::Path(k, Wit::Coh, false));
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
        let iy = self.id(y)?;
        let cid = self.comp(ac, iy)?;
        let s2 = self.eq_coh(ac, cid)?;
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
