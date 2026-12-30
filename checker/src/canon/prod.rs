//! The two operations of (prod) read backwards, at a point without inputs:
//! ⊤ → ⟦D⁰⟧ gives the point x, and A × B → ⟦×⟧ gives the pair of the two
//! parts. Both use that a map is fixed by |c|, and that points of ⊤, and of
//! A × B with the same parts, are ≡.

use super::con::{Ctr, R};
use super::point::{app, Pts, NEEDS_NULLARY, V};
use crate::fxmap::{HashMap, New};
use crate::syntax::*;

type W = Option<TmId>;

impl<'a> Pts<'a> {
    /// ⊤ → ⟦D⁰⟧ at the point of ⊤ is the point x
    pub(super) fn discard(&mut self, c: TmId, vals: &[V]) -> R<(V, W)> {
        if vals.iter().any(|v| matches!(v, V::Slot)) {
            return Err(NEEDS_NULLARY.into());
        }
        let (pt, _) = self.sides(c)?;
        let x = self.op_of(pt, 1)?;
        let xv = V::App(x, vec![]);
        // v ≡ |c|(x), both points of ⊤
        let v = self.arg(&vals[0])?;
        let ac = self.ck.coh_abs(c)?;
        let cx = app(self.ck, ac, &[x])?;
        let e = self.top_eq(v, cx)?;
        let w = self.cancel(c, e, &xv)?;
        self.step("(prod) without factors");
        Ok((xv, w))
    }

    /// A × B → ⟦×⟧ at a point v is m(a, b), for the parts a and b of v
    pub(super) fn unpair(&mut self, c: TmId, ab: &[TmId], vals: &[V]) -> R<(V, W)> {
        let (mix, times) = self.sides(c)?;
        let m = self.op_of(mix, 1)?;
        let v = vals[0].clone();
        let mut parts = vec![];
        let mut wits = vec![];
        for e in 1..=2 {
            let pr = self.op_of(times, e)?;
            let (a, w) = self.run(pr, vec![v.clone()])?;
            if !self.io_len(&a)? {
                return Err(NEEDS_NULLARY.into());
            }
            parts.push(a);
            wits.push(w);
        }
        // |c| ∘ m ≡ can ∘ m, and the point can(m(a, b)) has the parts a and b
        let over = self.over(ab)?;
        let (_, g) = self.sides(over)?;
        let ts = parts.iter().map(|x| self.arg(x)).collect::<R<Vec<_>>>()?;
        let over = self.cong(Some(over), &mut |ck, y| app(ck, y, &ts))?;
        let (k, wk) = self.run(g, parts.clone())?;
        let mut q = vec![];
        for e in 1..=2 {
            let pr = self.op_of(times, e)?;
            let (a, w) = self.run(pr, vec![k.clone()])?;
            if self.arg(&a)? != ts[e as usize - 1] {
                return Err("internal: a part of the pair".into());
            }
            let back = self.sym(wits[e as usize - 1])?;
            q.push(self.cat(w, back)?);
        }
        let (kt, vt) = (self.arg(&k)?, self.arg(&v)?);
        let e = self.same_parts(times, ab, kt, vt, &q)?;
        // v ≡ can(m(a, b)) ≡ |c|(m(a, b))
        let e = self.sym(e)?;
        let wk = self.sym(wk)?;
        let e = self.cat(e, wk)?;
        let over = self.sym(over)?;
        let e = self.cat(e, over)?;
        let ac = self.ck.coh_abs(c)?;
        let s = self.assoc(ac, &[m], &parts)?;
        let e = self.cat(e, s)?;
        let val = V::App(m, parts);
        let w = self.cancel(c, e, &val)?;
        self.step("(prod) with two factors");
        Ok((val, w))
    }

    /// ⟦×⟧ → A × B at a pair, by |c| ∘ m ≡ can ∘ m
    pub(super) fn pair(&mut self, c: TmId, ab: &[TmId], vals: &[V]) -> R<(V, W)> {
        let (mix, _) = self.sides(c)?;
        let m = self.op_of(mix, 1)?;
        let V::App(op, xs) = vals[0].clone() else { return Err("internal: a slot at a first structure".into()) };
        if op != m {
            return Err(format!("{}a point of the mixed tensor that is not a pair", super::point::STUCK));
        }
        let ac = self.ck.coh_abs(c)?;
        let a = self.assoc(ac, &[m], &xs)?;
        let a = self.sym(a)?;
        let over = self.over(ab)?;
        let (_, g) = self.sides(over)?;
        let ts = xs.iter().map(|x| self.arg(x)).collect::<R<Vec<_>>>()?;
        let w = self.cong(Some(over), &mut |ck, y| app(ck, y, &ts))?;
        let a = self.cat(a, w)?;
        self.step("(prod) with two factors");
        self.then(a, g, xs)
    }

    /// |prod2(A, B)| ∘ m ≡ can ∘ m
    fn over(&mut self, ab: &[TmId]) -> R<TmId> {
        let o = (0..self.ck.st.opqs.len()).find(|&i| self.ck.st.opqs[i].prim && self.ck.st.opqs[i].name == "prod2_over").ok_or("internal: prod2_over")?;
        Ok(self.ck.st.tm(Tm::Opq(o as OpqId, ab.to_vec())))
    }

    fn io_len(&mut self, v: &V) -> R<bool> {
        let t = self.tm(v)?;
        Ok(self.io(t)?.0.is_empty())
    }

    /// υ_e of the structure with this carrier
    fn op_of(&mut self, x: TmId, e: u32) -> R<TmId> {
        match self.ck.st.tmd(x).clone() {
            Tm::Sg(SgK::Car(_), b, _) => Ok(self.ck.st.tm(Tm::Sg(SgK::Up(e), b, vec![]))),
            _ => Err("internal: (prod) at an object without a structure".into()),
        }
    }

    /// |c⁻¹|(v) ≡ x, from e : v ≡ |c|(x)
    pub(super) fn cancel(&mut self, c: TmId, e: W, x: &V) -> R<W> {
        let (a, b) = self.sides(c)?;
        let ac = self.ck.coh_abs(c)?;
        let ci = self.ck.eqv_sym(c)?;
        let aci = self.ck.coh_abs(ci)?;
        let w = self.cong(e, &mut |ck, y| app(ck, aci, &[y]))?;
        let xt = self.arg(x)?;
        // |c⁻¹|(|c|(x)) ≡ (|c| ; |c⁻¹|)(x) ≡ 1(x) ≡ x, with x as one map
        let k = self.assoc(aci, &[ac], &[V::App(xt, vec![])])?;
        let k = self.sym(k)?;
        let w = self.cat(w, k)?;
        let h = self.ck.cone_gen_head("canon_abs_cancel", &mut |ck, g| {
            let star = ck.st.star;
            let a = g.v(ck, "x", star);
            let b = g.v(ck, "y", star);
            let ct = ck.eqt(star, a, b);
            let c = g.v(ck, "c", ct);
            let l = ck.coh_abs(c)?;
            let s = ck.eqv_sym(c)?;
            let r = ck.coh_abs(s)?;
            let lr = ck.comp(l, r)?;
            let i = ck.id(a)?;
            let t = ck.mapt(a, a);
            Ok(ck.eqt(t, lr, i))
        })?;
        let k = self.ck.coh_at(h, vec![a, b, c])?;
        let k = self.cong(Some(k), &mut |ck, y| app(ck, y, &[xt]))?;
        let w = self.cat(w, k)?;
        let (_, k) = self.run_id(V::App(xt, vec![]))?;
        self.cat(w, k)
    }

    /// ⟦D⁰⟧ and its point
    pub(super) fn free_point(&mut self) -> R<(StructureId, TmId)> {
        let star = self.ck.st.star;
        let x0 = self.ck.st.tm(Tm::BVar(0, 0));
        let pt = self.ck.st.multi(vec![], x0);
        let p = self.ck.sig_mk(false, vec![Entry { ty: star }, Entry { ty: pt }]);
        self.ck.check_structure(p)?;
        Ok((p, self.ck.st.tm(Tm::Sg(SgK::Up(1), p, vec![]))))
    }

    /// f ≡ g for f, g : ⟦D⁰⟧ → Z, from e : f ∘ x ≡ g ∘ x
    fn point_ext(&mut self, f: TmId, g: TmId, e: W) -> R<W> {
        if f == g {
            return Ok(None);
        }
        let (p, x) = self.free_point()?;
        let (_, z) = self.io(f)?;
        let z0 = app(self.ck, g, &[x])?;
        let hat = self.ck.st.tm(Tm::Sg(SgK::Lift(0), p, vec![z, z0]));
        let mut es = vec![];
        for (t, e) in [(f, e), (g, None)] {
            // t is a morphism ⟦D⁰⟧ → (Z, z0): x⟨t⟩ ≡ t ∘ x ≡ z0
            let up = self.ck.sig_upsilon(p)?;
            let ty = self.ck.sig_mor_ty(p, &up, &[z, z0], &[t], 1)?;
            let Ty::Eqv(_, l, _) = self.ck.st.tyd(ty).clone() else { return Err("internal: point_ext".into()) };
            let (c, cty, q) = super::con::read(self.ck, l)?.ok_or("internal: point_ext")?;
            let h = self.at_carrier(&c, cty, q, 0)?;
            let h = self.cat(Some(h), e)?.unwrap();
            let c = Ctr::Lft { b: p, tau: vec![z, z0], h: vec![t, h] };
            let r = self.ck.refl(hat)?;
            es.push(Some(c.carry(self.ck, r, &mut |_, _, e| Ok((hat, e[0])))?));
        }
        let l = self.sym(es[0])?;
        self.cat(l, es[1])
    }

    /// k ≡ v for points of A × B, from q : the parts of k ≡ the parts of v
    fn same_parts(&mut self, times: TmId, ab: &[TmId], k: TmId, v: TmId, q: &[W]) -> R<W> {
        if k == v {
            return Ok(None);
        }
        let (p, x) = self.free_point()?;
        let mut hats = vec![];
        let mut betas = vec![];
        for t in [k, v] {
            hats.push(self.ck.st.tm(Tm::Sg(SgK::Lift(0), p, vec![times, t])));
            betas.push(Some(self.rec_beta(p, &[times, t], 1, 0)?)); // hat ∘ x ≡ t
        }
        let mut qs = vec![];
        for e in 1..=2u32 {
            let pr = self.op_of(times, e)?;
            let mut ends = vec![];
            let mut ws = vec![];
            for i in 0..2 {
                // (pr ∘ hat) ∘ x ≡ pr ∘ (hat ∘ x) ≡ pr ∘ t
                ends.push(app(self.ck, pr, &[hats[i]])?);
                let a = self.assoc(pr, &[hats[i]], &[V::App(x, vec![])])?;
                let b = self.cong(betas[i], &mut |ck, y| app(ck, pr, &[y]))?;
                ws.push(self.cat(a, b)?);
            }
            let w = self.cat(ws[0], q[e as usize - 1])?;
            let r = self.sym(ws[1])?;
            let w = self.cat(w, r)?;
            qs.push(match self.point_ext(ends[0], ends[1], w)? {
                Some(w) => w,
                None => self.ck.refl(ends[0])?,
            });
        }
        let (params, body) = self.ck.core.get("puniq").cloned().ok_or("internal: the lemma on pairs is not loaded")?;
        let d0 = self.io(hats[0])?.0[0];
        let args = [ab[0], ab[1], d0, hats[0], hats[1], qs[0], qs[1]];
        let mut s = HashMap::new();
        for (v, a) in params.iter().zip(args) {
            s.insert(*v, a);
        }
        let u = self.ck.st.subst_tm(body, &s, &mut HashMap::new());
        let u = self.cong(Some(u), &mut |ck, y| app(ck, y, &[x]))?;
        let l = self.sym(betas[0])?;
        let w = self.cat(l, u)?;
        self.cat(w, betas[1])
    }
}
