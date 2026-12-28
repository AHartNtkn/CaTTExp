//! betaC at an arrow entry of a cone with arrows (slice 2, gap (a); plan in
//! `notes/checker-lim-mu-retirement.md`). The type is `betacl.rs`'s
//! path_B ⇛ path_A with the cone formers in place of the old ones.

use crate::check::Checker;
use crate::syntax::*;

type R<T> = Result<T, String>;

pub(crate) struct AcBcaTy {
    pub path_b: TmId,
    pub path_a: TmId,
}

impl Checker {
    /// (path_B, path_A) at the arrow entry g (1-based entry index) of the
    /// cone b, for cones c, c′ and components m (apex entry left out)
    pub(crate) fn ac_bca_type(&mut self, b: BrepId, w: TmId, c: &[TmId], c2: &[TmId], m: &[TmId], g: usize) -> R<AcBcaTy> {
        self.betacl_lib()?;
        let (xi, yi, theta) = self.ac_arrow_ends(b, g)?;
        let bu = self.sig_upsilon(b)?;
        let (pif, pix, piy) = (bu[g], bu[xi], bu[yi]);
        let mut sg1 = vec![w];
        sg1.extend_from_slice(c);
        let mut sg2 = vec![w];
        sg2.extend_from_slice(c2);
        let l1 = self.st.tm(Tm::Sg(SgK::Lift(0), b, sg1.clone()));
        let l2 = self.st.tm(Tm::Sg(SgK::Lift(0), b, sg2.clone()));
        self.infer(l1)?;
        self.infer(l2)?;
        let aa = self.ac_lamc(b, w, c, c2, m)?;
        let e = self.cone_beta_eq(b, &sg2, xi)?;
        let b2x = self.coh_abs(e)?;
        let e = self.cone_beta_eq(b, &sg1, xi)?;
        let b1x = self.coh_abs(e)?;
        let e = self.cone_beta_eq(b, &sg2, yi)?;
        let b2y = self.coh_abs(e)?;
        let e = self.cone_beta_eq(b, &sg1, yi)?;
        let b1y = self.coh_abs(e)?;
        let e = self.ac_beta_arrow(b, &sg1, g)?;
        let b1f = self.coh_abs(e)?;
        let e = self.ac_beta_arrow(b, &sg2, g)?;
        let b2f = self.coh_abs(e)?;
        let e = self.ac_betac_leg(b, w, c, c2, m, xi)?;
        let bcx = self.coh_abs(e)?;
        let e = self.ac_betac_leg(b, w, c, c2, m, yi)?;
        let bcy = self.coh_abs(e)?;
        let (mx, my, mf) = (m[xi - 1], m[yi - 1], m[g - 1]);
        let (c1f, c2f) = (c[g - 1], c2[g - 1]);
        let v = |ck: &mut Checker, xs: &[TmId]| -> R<TmId> {
            let mut acc = *xs.last().unwrap();
            for x in xs[..xs.len() - 1].iter().rev() {
                acc = ck.comp(*x, acc)?;
            }
            Ok(acc)
        };
        let l1pif = self.whisk_l(l1, pif)?;
        let l2pif = self.whisk_l(l2, pif)?;
        let a2 = self.assoc_r(l2, pix, theta)?;
        let a1 = self.assoc_r(l1, pix, theta)?;
        let b2xt = self.whisk_r(b2x, theta)?;
        let b1xt = self.whisk_r(b1x, theta)?;
        let aapy = self.whisk_r(aa, piy)?;
        let mxt = self.whisk_r(mx, theta)?;
        let rest = self.comp(a2, b2xt)?;
        let ich = self.lib_app("bcl_ich", &[aa, pif])?;
        let p1 = self.lib_app("bcl_wr3v", &[ich, rest])?;
        let p2 = self.lib_app("bcl_brk1", &[aapy, l2pif, a2, b2xt])?;
        let p3 = self.lib_app("bcl_wl3", &[aapy, b2f])?;
        let p4 = self.lib_app("bcl_va", &[aapy, b2y, c2f])?;
        let p5 = self.lib_app("bcl_wr3v", &[bcy, c2f])?;
        let p6 = self.lib_app("bcl_va'", &[b1y, my, c2f])?;
        let path_b = v(self, &[p1, p2, p3, p4, p5, p6])?;
        let pxt = self.comp(pix, theta)?;
        let aapxt = self.whisk_r(aa, pxt)?;
        let q1 = self.lib_app("bcl_brk2", &[l1pif, aapxt, a2, b2xt])?;
        let an = self.lib_app("bcl_anat", &[aa, pix, theta])?;
        let q2 = self.lib_app("bcl_mid3", &[l1pif, an, b2xt])?;
        let aapx = self.whisk_r(aa, pix)?;
        let aapxt2 = self.whisk_r(aapx, theta)?;
        let q3 = self.lib_app("bcl_brk3", &[l1pif, a1, aapxt2, b2xt])?;
        let w1 = self.lib_app("bcl_wrv'", &[aapx, b2x, theta])?;
        let w2 = self.lib_app("bcl_wr3", &[bcx, theta])?;
        let w3 = self.lib_app("bcl_wrv", &[b1x, mx, theta])?;
        let ww = v(self, &[w1, w2, w3])?;
        let q4 = self.lib_app("bcl_lst3", &[l1pif, a1, ww])?;
        let q5 = self.lib_app("bcl_brk4", &[l1pif, a1, b1xt, mxt])?;
        let q6 = self.lib_app("bcl_wr3v", &[b1f, mxt])?;
        let q7 = self.lib_app("bcl_va'", &[b1y, c1f, mxt])?;
        let q8 = self.lib_app("bcl_wl3", &[b1y, mf])?;
        let path_a = v(self, &[q1, q2, q3, q4, q5, q6, q7, q8])?;
        let tb = self.infer(path_b)?;
        let ta = self.infer(path_a)?;
        if tb != ta {
            return Err(format!("internal: betaC at an arrow: the two paths have types {} and {}", self.pp_ty(tb), self.pp_ty(ta)));
        }
        Ok(AcBcaTy { path_b, path_a })
    }
}
