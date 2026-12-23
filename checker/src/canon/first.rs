//! First structures in the evaluator: closed points of an initial model and
//! the recursor (notes/canonicity-algorithm.md §2.3, the clause for rec, on
//! the formers of sheet §6 in sig.rs).
//!
//! Scope of this slice: maps out of ⊤ into U_X of a first signature whose
//! operations are points (⊤ ▸ X) or unary (X ▸ X), as ℕ. A closed point is
//! normalised to a left-nested composite υ_z ; υ_s ; … ; υ_s, and a lift
//! [σ]_X after it is computed entry by entry:
//!
//! ```text
//! υ_z ; [σ]_X            ≡  σ_z                    by β_z
//! (v ; υ_s) ; [σ]_X      ≡  v ; (υ_s ; [σ]_X)      assoc
//!                        ≡  v ; ([σ]_X ; σ_s)      β_s
//!                        ≡  (v ; [σ]_X) ; σ_s      assoc, then recursion on v
//! ```
//!
//! On the sheet the cell [σ]_e has the type (S⃗(1) ; υ_e)⟨[σ]⟩ ≡ S⃗([σ]) ; σ_e,
//! with a (nat) term on the left. β_e is that cell after the determination
//! cell D_e : p⟨h⟩ ≡ p ; h_X, which is itself (nat) at the type
//! C′ := (p⟨k⟩ ≡ p ; k_X) with its value at 1_σ given by (nat-β) and a unit
//! coherence (sheet §11, Determination). Every cell is checked by the kernel.

use super::Canon;
use crate::elab::Def;
use crate::syntax::{HeadId, OpqId, SgK, Tm, TmId, Ty, TyId};

type R<T> = Result<T, String>;

impl<'a> Canon<'a> {
    fn aux_head(&mut self, name: &str, src: &str) -> R<HeadId> {
        if let Some(Def::Head { head, .. }) = self.el.defs.get(name) {
            return Ok(*head);
        }
        if !self.run_src(src) {
            return Err(format!("internal: the auxiliary coherence {} was refused", name));
        }
        self.refresh_names();
        match self.el.defs.get(name) {
            Some(Def::Head { head, .. }) => Ok(*head),
            _ => Err(format!("internal: no head {}", name)),
        }
    }

    fn aux_via(&mut self, name: &str, src: &str) -> R<OpqId> {
        if let Some(o) = self.opq_by_name(name) {
            return Ok(o);
        }
        if !self.run_src(src) {
            return Err(format!("internal: the auxiliary cell {} was refused", name));
        }
        self.refresh_names();
        self.opq_by_name(name).ok_or_else(|| format!("internal: no cell {}", name))
    }

    fn ends(&mut self, t: TmId) -> R<(TmId, TmId)> {
        let ty = self.ck().infer(t)?;
        let (_, x, y) = self.el.ck.arr_parts(ty, "canon")?;
        Ok((x, y))
    }

    fn is_comp0(&self, t: TmId) -> Option<(TmId, TmId)> {
        let c0 = *self.el.ck.canon.get("comp0")?;
        match self.el.ck.st.tmd(t).clone() {
            Tm::Coh(h, a) if h == c0 && a.len() == 5 => Some((a[2], a[4])),
            _ => None,
        }
    }

    fn mk_comp(&mut self, f: TmId, g: TmId) -> R<TmId> {
        self.el.ck.comp(f, g)
    }

    /// sym : g ≡ f from c : f ≡ g, between maps
    fn sym(&mut self, c: TmId) -> R<TmId> {
        let h = self.aux_head("canon_sym", "coh canon_sym (x y : *) (f g : x -> y) (c : f == g) : g == f\n")?;
        let ty = self.ck().infer(c)?;
        let (b, f, g) = match self.el.ck.st.tyd(ty).clone() {
            Ty::Eqv(b, f, g) => (b, f, g),
            _ => return Err("internal: sym of a cell that is not of type ≡".into()),
        };
        let (_, x, y) = self.el.ck.arr_parts(b, "canon")?;
        Ok(self.el.ck.st.tm(Tm::Coh(h, vec![x, y, f, g, c])))
    }

    /// c ; d for c : f ≡ g, d : g ≡ h between maps
    fn cat(&mut self, c: TmId, d: TmId) -> R<TmId> {
        let h = self.aux_head("canon_ccat", "coh canon_ccat (x y : *) (f g : x -> y) (c : f == g) (h : x -> y) (d : g == h) : f == h\n")?;
        let tc = self.ck().infer(c)?;
        let td = self.ck().infer(d)?;
        let (b, f, g) = match self.el.ck.st.tyd(tc).clone() {
            Ty::Eqv(b, f, g) => (b, f, g),
            _ => return Err("internal: cat".into()),
        };
        let k = match self.el.ck.st.tyd(td).clone() {
            Ty::Eqv(_, g2, k) if g2 == g => k,
            _ => return Err("internal: cat, the cells do not meet".into()),
        };
        let (_, x, y) = self.el.ck.arr_parts(b, "canon")?;
        let t = self.el.ck.st.tm(Tm::Coh(h, vec![x, y, f, g, c, k, d]));
        self.ck().infer(t)?;
        Ok(t)
    }

    /// f ; (g ; h) ≡ (f ; g) ; h, or the other way
    fn assoc(&mut self, f: TmId, g: TmId, h: TmId, left: bool) -> R<TmId> {
        let hd = if left {
            self.aux_head("canon_assocl", "coh canon_assocl (x y : *) (f : x -> y) (z : *) (g : y -> z) (w : *) (h : z -> w) : comp(f, comp(g, h)) == comp(comp(f, g), h)\n")?
        } else {
            self.aux_head("canon_assocr", "coh canon_assocr (x y : *) (f : x -> y) (z : *) (g : y -> z) (w : *) (h : z -> w) : comp(comp(f, g), h) == comp(f, comp(g, h))\n")?
        };
        let (x, y) = self.ends(f)?;
        let (_, z) = self.ends(g)?;
        let (_, w) = self.ends(h)?;
        let t = self.el.ck.st.tm(Tm::Coh(hd, vec![x, y, f, z, g, w, h]));
        self.ck().infer(t)?;
        Ok(t)
    }

    /// comp(f, g) ≡ comp(f′, g) from w : f ≡ f′ (side 0), or in g (side 1)
    fn ap_comp(&mut self, f: TmId, g: TmId, v: TmId, w: TmId, side: u8) -> R<TmId> {
        let o = if side == 0 {
            self.aux_via("canon_apcl", "coh canon_apcl (x y : *) (f : x -> y) (z : *) (g : y -> z) (f2 : x -> y) (w : f == f2) : comp(f, g) == comp(f2, g) via [w] refl(comp(f, g))\n")?
        } else {
            self.aux_via("canon_apcr", "coh canon_apcr (x y : *) (f : x -> y) (z : *) (g : y -> z) (g2 : y -> z) (w : g == g2) : comp(f, g) == comp(f, g2) via [w] refl(comp(f, g))\n")?
        };
        let (x, y) = self.ends(f)?;
        let (_, z) = self.ends(g)?;
        let t = self.el.ck.st.tm(Tm::Opq(o, vec![x, y, f, z, g, v, w]));
        self.ck().infer(t)?;
        self.cong_steps += 1;
        Ok(t)
    }

    /// The witness chain `acc : t₀ ≡ cur` extended by `step : cur ≡ next`.
    fn ext(&mut self, acc: Option<TmId>, step: TmId) -> R<Option<TmId>> {
        Ok(Some(match acc {
            None => step,
            Some(a) => self.cat(a, step)?,
        }))
    }

    /// eval at a composite of maps; None if t is not one
    pub(super) fn eval_comp(&mut self, t: TmId) -> R<Option<(TmId, Option<TmId>)>> {
        let Some((f, g)) = self.is_comp0(t) else { return Ok(None) };
        // only maps out of objects (dimension 0)
        let ty = self.ck().infer(t)?;
        if !matches!(self.el.ck.st.tyd(ty), Ty::Arr(b, _, _) if *b == self.el.ck.st.star) {
            return Ok(None);
        }
        let mut acc = None;
        let (vf, wf) = self.eval(f)?;
        if let Some(w) = wf {
            let s = self.ap_comp(f, g, vf, w, 0)?;
            acc = self.ext(acc, s)?;
        }
        let (vg, wg) = self.eval(g)?;
        if let Some(w) = wg {
            let s = self.ap_comp(vf, g, vg, w, 1)?;
            acc = self.ext(acc, s)?;
        }
        let cur = self.mk_comp(vf, vg)?;
        let (v, w) = self.step_comp(vf, vg, cur)?;
        let acc = match w {
            Some(w) => self.ext(acc, w)?,
            None => acc,
        };
        Ok(Some((v, acc)))
    }

    /// vf ; vg with both values; `cur` is comp(vf, vg)
    fn step_comp(&mut self, vf: TmId, vg: TmId, cur: TmId) -> R<(TmId, Option<TmId>)> {
        // reassociate to the left: vf ; (g1 ; g2) ≡ (vf ; g1) ; g2
        if let Some((g1, g2)) = self.is_comp0(vg) {
            let a = self.assoc(vf, g1, g2, true)?;
            let inner = self.mk_comp(vf, g1)?;
            let (u, wu) = self.eval(inner)?;
            let mut acc = Some(a);
            if let Some(w) = wu {
                let s = self.ap_comp(inner, g2, u, w, 0)?;
                acc = self.ext(acc, s)?;
            }
            let nxt = self.mk_comp(u, g2)?;
            let (v, w) = self.step_comp(u, g2, nxt)?;
            if let Some(w) = w {
                acc = self.ext(acc, w)?;
            }
            return Ok((v, acc));
        }
        // the recursor at a carrier
        if let Tm::Sg(SgK::Lift(xi), b, sg) = self.el.ck.st.tmd(vg).clone() {
            if let Some(r) = self.rec_at(vf, vg, xi, b, &sg)? {
                return Ok(r);
            }
        }
        Ok((cur, None))
    }

    /// vf ; [σ]_X for a closed point vf of U
    fn rec_at(&mut self, vf: TmId, lift: TmId, xi: u32, b: crate::syntax::BrepId, sg: &[TmId]) -> R<Option<(TmId, Option<TmId>)>> {
        let (last, es) = self.el.ck.sig_entries(b)?;
        if last || es[xi as usize].ty != self.el.ck.st.star {
            return Ok(None);
        }
        // vf = υ_e, a point
        if let Tm::Sg(SgK::Up(e), b2, a) = self.el.ck.st.tmd(vf).clone() {
            if b2 == b && a.is_empty() {
                let beta = self.beta_entry(vf, lift, e, b, sg)?;
                let tb = self.ck().infer(beta)?;
                let rhs = match self.el.ck.st.tyd(tb).clone() {
                    Ty::Eqv(_, _, r) => r,
                    _ => return Ok(None),
                };
                let (v, w) = self.eval(rhs)?;
                let acc = match w {
                    Some(w) => Some(self.cat(beta, w)?),
                    None => Some(beta),
                };
                return Ok(Some((v, acc)));
            }
        }
        // vf = v′ ; υ_e, an operation (X ▸ X)
        if let Some((v1, op)) = self.is_comp0(vf) {
            if let Tm::Sg(SgK::Up(e), b2, a) = self.el.ck.st.tmd(op).clone() {
                if b2 == b && a.is_empty() {
                    let beta = self.beta_entry(op, lift, e, b, sg)?; // υ_e ; L ≡ L ; σ_e
                    let tb = self.ck().infer(beta)?;
                    let rhs = match self.el.ck.st.tyd(tb).clone() {
                        Ty::Eqv(_, _, r) => r,
                        _ => return Ok(None),
                    };
                    let Some((l2, se)) = self.is_comp0(rhs) else { return Ok(None) };
                    if l2 != lift {
                        return Ok(None);
                    }
                    let mut acc = Some(self.assoc(v1, op, lift, false)?); // (v1;op);L ≡ v1;(op;L)
                    let opl = self.mk_comp(op, lift)?;
                    let s = self.ap_comp(v1, opl, rhs, beta, 1)?;
                    acc = self.ext(acc, s)?;
                    let s = self.assoc(v1, lift, se, true)?; // v1;(L;σ_e) ≡ (v1;L);σ_e
                    acc = self.ext(acc, s)?;
                    let inner = self.mk_comp(v1, lift)?;
                    let (u, wu) = self.eval(inner)?;
                    if let Some(w) = wu {
                        let s = self.ap_comp(inner, se, u, w, 0)?;
                        acc = self.ext(acc, s)?;
                    }
                    let nxt = self.mk_comp(u, se)?;
                    let (v, w) = self.eval(nxt)?;
                    if let Some(w) = w {
                        acc = self.ext(acc, w)?;
                    }
                    return Ok(Some((v, acc)));
                }
            }
        }
        Ok(None)
    }

    /// β_e : υ_e ; [σ]_X ≡ S⃗([σ]) ; σ_e, from the sheet's cell [σ]_e and
    /// the determination cell D_e.
    fn beta_entry(&mut self, ups_e: TmId, lift: TmId, e: u32, b: crate::syntax::BrepId, sg: &[TmId]) -> R<TmId> {
        let le = self.el.ck.st.tm(Tm::Sg(SgK::Lift(e), b, sg.to_vec()));
        let tle = self.ck().infer(le)?;
        let lhs = match self.el.ck.st.tyd(tle).clone() {
            Ty::Eqv(_, l, _) => l,
            _ => return Err("internal: the lift at an entry is not of type ≡".into()),
        };
        let (c, bj, na) = match self.el.ck.st.tmd(lhs).clone() {
            Tm::Sg(SgK::Nat(c), bj, na) => (c, bj, na),
            _ => return Err("internal: the lift's left side is not (nat)".into()),
        };
        let j = (na.len() - 1) / 3;
        let p = na[na.len() - 1];
        let sgj = na[..j].to_vec();
        let tau = na[j..2 * j].to_vec();
        let h = na[2 * j..3 * j].to_vec();
        // the carrier the target of C is: read off p's type at σ
        let (src, tgt) = self.ends(p)?;
        let xk = match sgj.iter().position(|s| *s == tgt) {
            Some(k) => k,
            None => return Err("internal: the target of C is not a carrier of the prefix".into()),
        };
        // C′ := Nat(c)(σ, t⃗, k⃗, p) ≡ p ; k_X  over the binder (τ⃗ then h⃗)
        let st = &mut self.el.ck.st;
        let tv: Vec<TmId> = (0..j).map(|i| st.tm(Tm::BVar(0, i as u32))).collect();
        let kv: Vec<TmId> = (0..j).map(|i| st.tm(Tm::BVar(0, (j + i) as u32))).collect();
        let mut ia = sgj.clone();
        ia.extend(tv.iter().copied());
        ia.extend(kv.iter().copied());
        ia.push(p);
        let inner = st.tm(Tm::Sg(SgK::Nat(c), bj, ia));
        let c0 = self.el.ck.canon["comp0"];
        let st = &mut self.el.ck.st;
        let pk = st.tm(Tm::Coh(c0, vec![src, sgj[xk], p, tv[xk], kv[xk]]));
        let star = st.star;
        let base = st.arr(star, src, tv[xk]);
        let cp: TyId = st.ty(Ty::Eqv(base, inner, pk));
        // its value at 1_σ: (nat-β) then p ≡ p ; id
        let nb = self.el.ck.st.tm(Tm::Sg(SgK::NatB(c), bj, {
            let mut v = sgj.clone();
            v.push(p);
            v
        }));
        let ru = self.aux_head("canon_ru", "coh canon_ru (x y : *) (f : x -> y) : f == comp(f, id(y))\n")?;
        let rup = self.el.ck.st.tm(Tm::Coh(ru, vec![src, sgj[xk], p]));
        let pv = self.cat(nb, rup)?;
        let mut da = sgj.clone();
        da.extend(tau.iter().copied());
        da.extend(h.iter().copied());
        da.push(pv);
        let d = self.el.ck.st.tm(Tm::Sg(SgK::Nat(cp), bj, da));
        self.ck().infer(d).map_err(|m| format!("the determination cell D_e was refused: {}", m))?;
        // υ_e ; L ≡ p ; L  (p is υ_e, or id ; υ_e)
        let mut acc: Option<TmId> = None;
        if p != ups_e {
            let lu = self.aux_head("canon_lu2", "coh canon_lu2 (x y : *) (f : x -> y) (z : *) (g : y -> z) : comp(f, g) == comp(comp(id(x), f), g)\n")?;
            let (x, y) = self.ends(ups_e)?;
            let (_, z) = self.ends(lift)?;
            let s = self.el.ck.st.tm(Tm::Coh(lu, vec![x, y, ups_e, z, lift]));
            self.ck().infer(s)?;
            acc = Some(s);
        }
        let sd = self.sym(d)?;
        acc = self.ext(acc, sd)?;
        acc = self.ext(acc, le)?;
        self.beta_steps += 1;
        acc.ok_or_else(|| "internal".into())
    }
}
