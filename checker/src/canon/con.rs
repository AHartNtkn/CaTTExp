//! (con) as the evaluator uses it: a telescope E ▷ δ with an endpoint e, the
//! term p⦃e⦄ : C[e] that the rule gives from p : C[δ], and the cell
//! p⦃δ⦄ ≡ p. All cases of the rule have one interface, `Ctr`, so that the
//! clauses of point.rs are written once.
//!
//! `carry` is the only proof principle that point.rs needs for such terms: to
//! have l(e) ≡ r(e), it is enough to have it at δ.

use crate::check::Checker;
use crate::syntax::*;

pub type R<T> = Result<T, String>;

#[derive(Clone, Debug)]
pub enum Ctr {
    /// (mor), E = (τ⃗, h⃗) at σ
    Mor { b: BrepId, sg: Vec<TmId>, tau: Vec<TmId>, h: Vec<TmId> },
    /// (lift), E = h⃗ at [τ]
    Lft { b: BrepId, tau: Vec<TmId>, h: Vec<TmId> },
    /// (≡), E = (y, c) at (u, refl)
    Pt { flip: bool, u: TmId, y: TmId, c: TmId },
}

impl Ctr {
    /// generic variables for E, in the order of the binder
    pub fn gens(&self, ck: &mut Checker) -> R<Vec<VarId>> {
        match self {
            Ctr::Mor { b, sg, tau, .. } => {
                let (_, tt) = ck.sig_generic(*b, sg, tau.len())?;
                // new variables each time: a motive may stand inside another
                let mut vs = vec![];
                let mut ts: Vec<TmId> = vec![];
                let (_, es) = ck.sig_entries(*b)?;
                for e in &es {
                    let ty = if e.ty == ck.st.star { e.ty } else { ck.st.open_ty(e.ty, &ts) };
                    let v = ck.st.fresh_var("t", ty);
                    vs.push(v);
                    ts.push(ck.st.var(v));
                }
                debug_assert_eq!(tt.len(), ts.len());
                let mut hs: Vec<TmId> = vec![];
                for i in 0..es.len() {
                    let ty = ck.sig_mor_ty(*b, sg, &ts, &hs, i)?;
                    let v = ck.st.fresh_var("k", ty);
                    vs.push(v);
                    hs.push(ck.st.var(v));
                }
                Ok(vs)
            }
            Ctr::Lft { b, tau, h } => {
                let (last, _) = ck.sig_entries(*b)?;
                let up = ck.sig_upsilon(*b)?;
                let mut vs = vec![];
                let mut hs: Vec<TmId> = vec![];
                for i in 0..h.len() {
                    let ty = if last { ck.sig_mor_ty(*b, tau, &up, &hs, i)? } else { ck.sig_mor_ty(*b, &up, tau, &hs, i)? };
                    let v = ck.st.fresh_var("k", ty);
                    vs.push(v);
                    hs.push(ck.st.var(v));
                }
                Ok(vs)
            }
            Ctr::Pt { flip, u, .. } => {
                let tu = ck.infer(*u)?;
                let y = ck.st.fresh_var("y", tu);
                let yt = ck.st.var(y);
                let tc = if *flip { ck.eqt(tu, yt, *u) } else { ck.eqt(tu, *u, yt) };
                let c = ck.st.fresh_var("c", tc);
                Ok(vec![y, c])
            }
        }
    }

    /// e, as a list of terms for the binder of C
    pub fn end(&self) -> Vec<TmId> {
        match self {
            Ctr::Mor { tau, h, .. } => [&tau[..], &h[..]].concat(),
            Ctr::Lft { h, .. } => h.clone(),
            Ctr::Pt { y, c, .. } => vec![*y, *c],
        }
    }

    /// δ
    pub fn start(&self, ck: &mut Checker) -> R<Vec<TmId>> {
        Ok(match self {
            Ctr::Mor { b, sg, .. } => {
                let one = ck.sig_id(*b, sg)?;
                [&sg[..], &one[..]].concat()
            }
            Ctr::Lft { b, tau, h } => (0..h.len()).map(|i| ck.st.tm(Tm::Sg(SgK::Lift(i as u32), *b, tau.clone()))).collect(),
            Ctr::Pt { u, .. } => {
                let r = ck.refl(*u)?;
                vec![*u, r]
            }
        })
    }

    /// the same telescope at another endpoint
    pub fn at(&self, e: &[TmId]) -> Ctr {
        match self {
            Ctr::Mor { b, sg, .. } => Ctr::Mor { b: *b, sg: sg.clone(), tau: e[..sg.len()].to_vec(), h: e[sg.len()..].to_vec() },
            Ctr::Lft { b, tau, .. } => Ctr::Lft { b: *b, tau: tau.clone(), h: e.to_vec() },
            Ctr::Pt { flip, u, .. } => Ctr::Pt { flip: *flip, u: *u, y: e[0], c: e[1] },
        }
    }

    /// p⦃e⦄, for C closed over the binder
    pub fn mk(&self, ck: &mut Checker, c: TyId, p: TmId) -> TmId {
        match self {
            Ctr::Mor { b, sg, tau, h } => ck.nat_at(*b, c, sg, tau, h, p),
            Ctr::Lft { b, tau, h } => ck.st.tm(Tm::Sg(SgK::Unit(c), *b, [&tau[..], &h[..], &[p]].concat())),
            Ctr::Pt { flip, u, y, c: e } => ck.st.tm(Tm::Res(ResK::Pt(*flip, c), vec![*u, p, *y, *e])),
        }
    }

    /// p⦃δ⦄ ≡ p
    pub fn beta(&self, ck: &mut Checker, c: TyId, p: TmId) -> TmId {
        match self {
            Ctr::Mor { b, sg, .. } => ck.st.tm(Tm::Sg(SgK::NatB(c), *b, [&sg[..], &[p]].concat())),
            Ctr::Lft { b, tau, .. } => ck.st.tm(Tm::Sg(SgK::UnitB(c), *b, [&tau[..], &[p]].concat())),
            Ctr::Pt { flip, u, .. } => ck.st.tm(Tm::Res(ResK::PtB(*flip, c), vec![*u, p])),
        }
    }

    /// The type that `f` gives at generic endpoints, closed over the binder
    pub fn family(&self, ck: &mut Checker, f: &mut dyn FnMut(&mut Checker, &Ctr, &[TmId]) -> R<TyId>) -> R<TyId> {
        let vs = self.gens(ck)?;
        let ts: Vec<TmId> = vs.iter().map(|&v| ck.st.var(v)).collect();
        let g = self.at(&ts);
        let ty = f(ck, &g, &ts)?;
        Ok(ck.st.close_ty(ty, &vs))
    }

    /// l(e) ≡ r(e), from `base` : l(δ) ≡ r(δ). `lr` gives the two sides at an
    /// endpoint.
    pub fn carry(&self, ck: &mut Checker, base: TmId, lr: &mut dyn FnMut(&mut Checker, &Ctr, &[TmId]) -> R<(TmId, TmId)>) -> R<TmId> {
        let c = self.family(ck, &mut |ck, g, e| {
            let (l, r) = lr(ck, g, e)?;
            let t = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(t, l, r)))
        })?;
        let t = self.mk(ck, c, base);
        ck.infer(t)?;
        Ok(t)
    }
}

/// Read t as p⦃e⦄: the telescope, C (closed) and p
pub fn read(ck: &mut Checker, t: TmId) -> R<Option<(Ctr, TyId, TmId)>> {
    Ok(match ck.st.tmd(t).clone() {
        Tm::Sg(SgK::Nat(c), b, a) if ck.sig_stars(b).is_empty() => {
            let n = (a.len() - 1) / 3;
            Some((Ctr::Mor { b, sg: a[..n].to_vec(), tau: a[n..2 * n].to_vec(), h: a[2 * n..3 * n].to_vec() }, c, a[3 * n]))
        }
        Tm::Sg(SgK::Unit(c), b, a) if ck.sig_stars(b).is_empty() => {
            let n = (a.len() - 1) / 2;
            Some((Ctr::Lft { b, tau: a[..n].to_vec(), h: a[n..2 * n].to_vec() }, c, a[2 * n]))
        }
        Tm::Res(ResK::Pt(flip, c), a) => Some((Ctr::Pt { flip, u: a[0], y: a[2], c: a[3] }, c, a[1])),
        _ => None,
    })
}
