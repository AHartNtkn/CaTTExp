//! (arrow), sheet §6 "Inputs beside the carrier", case j = 0. Let
//! I := ⟦D¹⟧, the first structure of two points and an arrow i : 0 → 1.
//!
//! ```text
//! (lift)   p, q : (X⃗, Y⃗ ▸ A),  r : p → q in the gap after X⃗   ⟹  [p, q, r] : (X⃗, I, Y⃗ ▸ A)
//!          [p, q, r][0] ≡ p,   [p, q, r][1] ≡ q,   mv([p, q, r][i]; κ₀, κ₁) ≡ r
//! (unit)   c : (X⃗, I, Y⃗ ▸ A) with κ₀ : c[0] ≡ p, κ₁ : c[1] ≡ q, κᵢ : mv(c[i]; κ₀, κ₁) ≡ r:
//!          (c, κ₀, κ₁, κᵢ) contracted to [p, q, r] with the cells of (lift)
//! ```
//!
//! c[0], c[1], c[i] put x₀, x₁, i of I into the slot of I (an mcomp with
//! identities at the other inputs); c[i] is a cell in the gap after X⃗.
//! mv(m; k_a, k_b) : a′ → b′ is m : a → b moved along k_a : a ≡ a′ and
//! k_b : b ≡ b′: one coherence, which contracts along k_a and k_b.
//!
//! The residual case: σ : (A, W⃗ ▸ C) ⟹ [σ] : (W⃗ ▸ A\C) (the former
//! `CutC(L)`), with the cell [σ] ; υ ≡ σ, and (unit): f : (W⃗ ▸ A\C) with
//! κ : f ; υ ≡ σ, (f, κ) contracted to [σ] with that cell; C/A likewise.
//!
//! Not here: the case j ≥ 1 (cylinders between j-cells, with the displayed
//! ∂ᵢ).

use crate::check::Checker;
use std::collections::HashMap;
use crate::syntax::*;

type R<T> = Result<T, String>;

impl Checker {
    /// I := ⟦D¹⟧ = μ(X, x₀ : ( ▸ X), x₁ : ( ▸ X), i : x₀ → x₁)
    pub(crate) fn interval(&mut self) -> R<BrepId> {
        let star = self.st.star;
        let x = self.st.tm(Tm::BVar(0, 0));
        let pt = self.st.multi(vec![], x);
        let (x0, x1) = (self.st.tm(Tm::BVar(0, 1)), self.st.tm(Tm::BVar(0, 2)));
        let ity = self.st.arr(pt, x0, x1);
        let m = Marks::default();
        let es = vec![Entry { ty: star, marks: m }, Entry { ty: pt, marks: m }, Entry { ty: pt, marks: m }, Entry { ty: ity, marks: m }];
        let b = self.st.breps.intern(Brep::Sig(false, es));
        self.st.brep_names.entry(b).or_insert(vec!["X".into(), "x0".into(), "x1".into(), "i".into()]);
        self.check_brep(b)?;
        self.sig_table(b)?;
        Ok(b)
    }

    /// p, q : (X⃗, Y⃗ ▸ A) and r : p → q in gap k = |X⃗|: the inputs, A and k
    pub(crate) fn arrow_parts(&mut self, p: TmId, q: TmId, r: TmId) -> R<(Vec<TmId>, TmId, u32, TyId, TyId)> {
        let tp = self.infer(p)?;
        let (ins, out) = self.op_parts(tp).filter(|_| tp != self.st.star).ok_or("(arrow): p is a map or multimap")?;
        let tq = self.infer(q)?;
        if tq != tp {
            return Err(format!("(arrow): p has type {} and q has type {}", self.pp_ty(tp), self.pp_ty(tq)));
        }
        let tr = self.infer(r)?;
        let (b, s, u) = self.cell_parts(tr, "(arrow)")?;
        if b != tp || s != p || u != q {
            return Err(format!("(arrow): r has type {}, a cell p → q is expected", self.pp_ty(tr)));
        }
        let k = self.cell_gap(tr)?;
        Ok((ins, out, k, tp, tr))
    }

    /// c[x]: entry x (1 = x₀, 2 = x₁, 3 = i) of I put into the slot k of c
    pub(crate) fn arrow_end(&mut self, bi: BrepId, c: TmId, k: u32, x: u32) -> R<TmId> {
        let mut tc = self.infer(c)?;
        // c a multimap, or a cell between multimaps (j ≥ 1)
        while self.op_parts(tc).is_none() {
            tc = match self.st.tyd(tc) {
                Ty::Arr(b, _, _) | Ty::Gap(_, b, _, _) => *b,
                _ => return Err("(arrow): c is a multimap or a cell between multimaps".into()),
            };
        }
        let (ins, _) = self.op_parts(tc).ok_or("(arrow): c is a multimap")?;
        let mut a = vec![c];
        for (j, &y) in ins.iter().enumerate() {
            if j as u32 == k {
                a.push(self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![])));
            } else {
                a.push(self.id(y)?);
            }
        }
        let t = self.mcomp_canon(a)?;
        self.infer(t)?;
        Ok(t)
    }

    /// mv(m; k_a, k_b) for a cell m : a → b between maps or multimaps, in
    /// any gap: one coherence over (S⃗, T, a, a′, k_a, b, b′, k_b, m)
    pub(crate) fn mv(&mut self, m: TmId, ka: TmId, kb: TmId) -> R<TmId> {
        let star = self.st.star;
        let tm = self.infer(m)?;
        let (base, a, b) = self.cell_parts(tm, "mv")?;
        let g = self.cell_gap(tm)?;
        let (ins, out) = self.op_parts(base).filter(|_| base != star).ok_or("mv: m is a cell between maps or multimaps")?;
        let tka = self.infer(ka)?;
        let tkb = self.infer(kb)?;
        let a2 = match self.st.tyd(tka).clone() {
            Ty::Eqv(t, x, y) if t == base && x == a => y,
            _ => return Err("mv: k_a is a cell a ≡ a′".into()),
        };
        let b2 = match self.st.tyd(tkb).clone() {
            Ty::Eqv(t, x, y) if t == base && x == b => y,
            _ => return Err("mv: k_b is a cell b ≡ b′".into()),
        };
        let n = ins.len() as u32;
        let m0 = Marks::default();
        let mut es: Vec<Entry> = (0..=n).map(|_| Entry { ty: star, marks: m0 }).collect();
        let lins: Vec<TmId> = (0..n).map(|i| self.st.lvl(i)).collect();
        let lout = self.st.lvl(n);
        let lb = self.st.multi(lins, lout);
        let l = |ck: &mut Checker, i: u32| ck.st.lvl(n + 1 + i);
        let (la, la2, lka, lbb, lb2, lkb) = (l(self, 0), l(self, 1), l(self, 2), l(self, 3), l(self, 4), l(self, 5));
        let _ = (lka, lkb);
        es.push(Entry { ty: lb, marks: m0 });
        es.push(Entry { ty: lb, marks: m0 });
        let e1 = self.st.ty(Ty::Eqv(lb, la, la2));
        es.push(Entry { ty: e1, marks: m0 });
        es.push(Entry { ty: lb, marks: m0 });
        es.push(Entry { ty: lb, marks: m0 });
        let e2 = self.st.ty(Ty::Eqv(lb, lbb, lb2));
        es.push(Entry { ty: e2, marks: m0 });
        let cell = |ck: &mut Checker, s: TmId, t: TmId| if g == n { ck.st.arr(lb, s, t) } else { ck.st.ty(Ty::Gap(g, lb, s, t)) };
        let mty = cell(self, la, lbb);
        es.push(Entry { ty: mty, marks: m0 });
        let ty = cell(self, la2, lb2);
        let h = self.mk_head(es, ty, "mv");
        let mut args = ins.clone();
        args.extend([out, a, a2, ka, b, b2, kb, m]);
        let t = self.st.tm(Tm::Coh(h, args));
        self.infer(t)?;
        Ok(t)
    }

    /// the arrow's three cells, for c with κ₀, κ₁: their types
    pub(crate) fn arrow_cells_ty(&mut self, bi: BrepId, c: TmId, k: u32, p: TmId, q: TmId, r: TmId, tp: TyId, tr: TyId, k0: TmId, k1: TmId) -> R<(TyId, TyId, TyId)> {
        let c0 = self.arrow_end(bi, c, k, 1)?;
        let c1 = self.arrow_end(bi, c, k, 2)?;
        let ci = self.arrow_end(bi, c, k, 3)?;
        let t0 = self.st.ty(Ty::Eqv(tp, c0, p));
        let t1 = self.st.ty(Ty::Eqv(tp, c1, q));
        let mv = self.mv(ci, k0, k1)?;
        let ti = self.st.ty(Ty::Eqv(tr, mv, r));
        Ok((t0, t1, ti))
    }

    /// generic (c, κ₀, κ₁, κᵢ) over p, q, r, for a displayed C
    pub(crate) fn arrow_generic(&mut self, p: TmId, q: TmId, r: TmId, names: &[String]) -> R<Vec<VarId>> {
        let bi = self.interval()?;
        let lift = self.st.tm(Tm::Sg(SgK::ArrL, bi, vec![p, q, r]));
        let cty = self.infer(lift)?;
        let (_, _, g, tp, tr) = self.arrow_parts(p, q, r)?;
        let m = Marks::default();
        let cv = self.st.fresh_var(&names[0], cty, m);
        let c = self.st.var(cv);
        let c0 = self.arrow_end(bi, c, g, 1)?;
        let c1 = self.arrow_end(bi, c, g, 2)?;
        let ci = self.arrow_end(bi, c, g, 3)?;
        let t0 = self.st.ty(Ty::Eqv(tp, c0, p));
        let t1 = self.st.ty(Ty::Eqv(tp, c1, q));
        let k0v = self.st.fresh_var(&names[1], t0, m);
        let k1v = self.st.fresh_var(&names[2], t1, m);
        let (k0, k1) = (self.st.var(k0v), self.st.var(k1v));
        let mv = self.mv(ci, k0, k1)?;
        let ti = self.st.ty(Ty::Eqv(tr, mv, r));
        let kiv = self.st.fresh_var(&names[3], ti, m);
        Ok(vec![cv, k0v, k1v, kiv])
    }

    /// the binary composite of two cells between maps or multimaps, in their
    /// common gap (a globular coherence, read in that gap)
    pub(crate) fn vcomp2(&mut self, x: TmId, y: TmId) -> R<TmId> {
        let tx = self.infer(x)?;
        let ty = self.infer(y)?;
        let (b, f, g) = self.cell_parts(tx, "vcomp")?;
        let (_, g2, h) = self.cell_parts(ty, "vcomp")?;
        if g2 != g {
            return Err(format!("vcomp: {} does not end where {} starts", self.pp(x), self.pp(y)));
        }
        let (ins, out) = self.op_parts(b).ok_or("vcomp: cells between maps or multimaps")?;
        let src = if ins.len() == 1 { ins[0] } else { self.mm(Mm::Lst, ins) };
        let hd = self.comp_head(1);
        let t = self.st.tm(Tm::Coh(hd, vec![src, out, f, g, x, h, y]));
        self.infer(t)?;
        Ok(t)
    }

    /// The sphere of a cell between multimaps (any gap, any dimension):
    /// its multimap type and the pairs (s_m, t_m) of its boundary, lowest
    /// first. A multimap itself has no pairs.
    pub(crate) fn hsphere(&self, ty: TyId) -> Option<(TyId, Vec<(TmId, TmId)>)> {
        let star = self.st.star;
        let mut pairs = vec![];
        let mut t = ty;
        loop {
            if t != star && self.op_parts(t).is_some() {
                pairs.reverse();
                return Some((t, pairs));
            }
            match self.st.tyd(t) {
                Ty::Arr(b, x, y) | Ty::Gap(_, b, x, y) if *b != star => {
                    pairs.push((*x, *y));
                    t = *b;
                }
                _ => return None,
            }
        }
    }

    /// the globular sphere of a multimap type: its source (the list of its
    /// inputs, or the one input) and its output
    fn gsph(&mut self, base: TyId) -> R<Vec<TmId>> {
        let (ins, out) = self.op_parts(base).ok_or("internal: a multimap type")?;
        let src = if ins.len() == 1 { ins[0] } else { self.mm(Mm::Lst, ins) };
        Ok(vec![src, out])
    }

    fn sph_args(&mut self, ty: TyId) -> R<Vec<TmId>> {
        let (base, pairs) = self.hsphere(ty).ok_or("internal: a cell between multimaps")?;
        let mut a = self.gsph(base)?;
        for (x, y) in pairs {
            a.extend([x, y]);
        }
        Ok(a)
    }

    /// x ; y, the composite of two cells between multimaps along their
    /// common boundary one dimension down (a globular coherence, read in
    /// their gap)
    pub(crate) fn hcomp(&mut self, x: TmId, y: TmId) -> R<TmId> {
        let tx = self.infer(x)?;
        let ty = self.infer(y)?;
        let (b, f, g) = self.cell_parts(tx, "composite")?;
        let (_, g2, h) = self.cell_parts(ty, "composite")?;
        if g2 != g {
            return Err(format!("composite: {} does not end where {} starts", self.pp(x), self.pp(y)));
        }
        let mut args = self.sph_args(b)?;
        let k = args.len() as u32 / 2;
        args.extend([f, g, x, h, y]);
        let hd = self.comp_head(k);
        let t = self.st.tm(Tm::Coh(hd, args));
        self.infer(t)?;
        Ok(t)
    }

    /// x whiskered by w along the boundary of w's source: on the left (w :
    /// p′ → p, w first) or on the right (w : q → q′, w last), for x a cell
    /// over p → q at any height
    pub(crate) fn hwhisk(&mut self, w: TmId, x: TmId, left: bool) -> R<TmId> {
        let tw = self.infer(w)?;
        let (c, w0, w1) = self.cell_parts(tw, "whisker")?;
        let mut tow = vec![];
        let mut a = self.infer(x)?;
        let (p, q) = loop {
            match self.st.tyd(a).clone() {
                Ty::Arr(b, s0, u0) | Ty::Gap(_, b, s0, u0) if b == c => break (s0, u0),
                Ty::Arr(b, s0, u0) | Ty::Gap(_, b, s0, u0) if b != self.st.star => {
                    tow.push((s0, u0));
                    a = b;
                }
                _ => return Err(format!("whisker: {} is not a cell over the type of {}", self.pp(x), self.pp(w))),
            }
        };
        tow.reverse();
        if (left && w1 != p) || (!left && w0 != q) {
            return Err(format!("whisker: {} does not meet {}", self.pp(w), self.pp(x)));
        }
        let mut args = self.sph_args(c)?;
        let k = args.len() as u32 / 2;
        if left {
            args.extend([w0, p, w, q]);
        } else {
            args.extend([p, q]);
        }
        for (s0, u0) in &tow {
            args.extend([*s0, *u0]);
        }
        args.push(x);
        if !left {
            args.extend([w1, w]);
        }
        let hd = self.whisk_head(k, tow.len() as u32 + 1, left);
        let t = self.st.tm(Tm::Coh(hd, args));
        self.infer(t)?;
        Ok(t)
    }

    /// x with z in the slot k (an mcomp with identities at the other inputs)
    fn at_slot(&mut self, objs: &[TmId], k: u32, x: TmId, z: TmId) -> R<TmId> {
        let n = objs.len() - 1;
        let mut v = vec![x];
        for (i, &y) in objs[..n].iter().enumerate() {
            v.push(if i as u32 == k { z } else { self.id(y)? });
        }
        let r = self.mcomp_canon(v)?;
        self.infer(r)?;
        Ok(r)
    }

    fn cell_in(&mut self, k: u32, b: TyId, x: TmId, y: TmId) -> TyId {
        match self.op_parts(b) {
            Some((ins, _)) if b != self.st.star && (k as usize) < ins.len() => self.st.ty(Ty::Gap(k, b, x, y)),
            _ => self.st.arr(b, x, y),
        }
    }

    /// x[e] for a cell x between multimaps with J in the slot k (x a
    /// multimap: one mcomp; x a d-cell, d ≥ 1: the head of (arrow) at j =
    /// d), where e : a → b is an arrow of J
    pub(crate) fn cyl(&mut self, objs: &[TmId], k: u32, x: TmId, a: TmId, b: TmId, e: TmId) -> R<TmId> {
        let tx = self.infer(x)?;
        if tx != self.st.star && self.op_parts(tx).is_some() {
            return self.at_slot(objs, k, x, e);
        }
        let (_, pairs) = self.hsphere(tx).ok_or("(arrow): a cell between multimaps")?;
        let h = self.arrow_head(objs.len() as u32 - 1, k, pairs.len() as u32, false)?;
        let mut args = objs.to_vec();
        for (s0, t0) in pairs {
            args.extend([s0, t0]);
        }
        args.extend([x, a, b, e]);
        let t = self.st.tm(Tm::Coh(h, args));
        self.infer(t)?;
        Ok(t)
    }

    /// ∂ᵢ for a d-cell c over the sphere `pairs`, with ends ca := c[a] and
    /// cb := c[b]: the source and target of c[e], from the lax Gray
    /// cylinder, ∂^ε(c ⊗ e) = ∂^ε c ⊗ e ∪ c ⊗ ∂^{(−1)^d ε} e. As composites:
    /// source s_{d−1}[e] ; P(c[z⁻]), target P(c[z⁺]) ; t_{d−1}[e], with z⁻
    /// = b for d odd and a for d even, and P(c[z]) c[z] whiskered at each
    /// lower dimension m by s_m[e] on the left or t_m[e] on the right (left
    /// when z = b and m is even, or z = a and m is odd). At d = 1 this is
    /// s[e] ; c[b] → c[a] ; t[e].
    fn cyl_bdry(&mut self, objs: &[TmId], k: u32, pairs: &[(TmId, TmId)], ca: TmId, cb: TmId, a: TmId, b: TmId, e: TmId) -> R<(TmId, TmId)> {
        let d = pairs.len();
        let mut ye = vec![];
        for &(s0, t0) in pairs {
            let se = self.cyl(objs, k, s0, a, b, e)?;
            let te = self.cyl(objs, k, t0, a, b, e)?;
            ye.push((se, te));
        }
        let pad = |ck: &mut Checker, w0: TmId, zb: bool| -> R<TmId> {
            let mut w = w0;
            for m in 0..d.saturating_sub(1) {
                let left = zb == (m % 2 == 0);
                w = if left { ck.hwhisk(ye[m].0, w, true)? } else { ck.hwhisk(ye[m].1, w, false)? };
            }
            Ok(w)
        };
        let zminus_b = d % 2 == 1;
        let (cm, cp) = if zminus_b { (cb, ca) } else { (ca, cb) };
        let pm = pad(self, cm, zminus_b)?;
        let pp = pad(self, cp, !zminus_b)?;
        let src = self.hcomp(ye[d - 1].0, pm)?;
        let tgt = self.hcomp(pp, ye[d - 1].1)?;
        Ok((src, tgt))
    }

    /// (arrow) at j = d ≥ 1: the coherence head over (X⃗, J, Y⃗, A, the
    /// sphere u, v, s₁, t₁, …, c : s_{d−1} → t_{d−1} before J, a, b : ( ▸
    /// J), e : a → b) of c[e] : ∂ᵢ, and with `moved` also (p, κ₀ : c[a] ≡
    /// p, q, κ₁ : c[b] ≡ q): c[e] moved to ∂ᵢ(…; p, q). The rule checks it.
    fn arrow_head(&mut self, n: u32, k: u32, d: u32, moved: bool) -> R<HeadId> {
        let star = self.st.star;
        let m0 = Marks::default();
        let mut vs: Vec<VarId> = vec![];
        let nv = |ck: &mut Checker, nm: &str, ty: TyId, vs: &mut Vec<VarId>| -> TmId {
            let v = ck.st.fresh_var(nm, ty, m0);
            vs.push(v);
            ck.st.var(v)
        };
        let mut objs = vec![];
        for i in 0..n {
            objs.push(nv(self, &format!("X{}", i), star, &mut vs));
        }
        let la = nv(self, "A", star, &mut vs);
        let lj = objs[k as usize];
        let sty = self.st.multi(objs.clone(), la);
        objs.push(la);
        let mut pairs = vec![];
        let mut below = sty;
        for m in 0..d {
            let x = nv(self, &format!("s{}", m), below, &mut vs);
            let y = nv(self, &format!("t{}", m), below, &mut vs);
            pairs.push((x, y));
            below = self.cell_in(k, below, x, y);
        }
        let c = nv(self, "c", below, &mut vs);
        let pt = self.st.multi(vec![], lj);
        let a = nv(self, "a", pt, &mut vs);
        let b = nv(self, "b", pt, &mut vs);
        let ety = self.st.arr(pt, a, b);
        let e = nv(self, "e", ety, &mut vs);
        let ca = self.at_slot(&objs, k, c, a)?;
        let cb = self.at_slot(&objs, k, c, b)?;
        let (p, q) = if moved {
            let tca = self.infer(ca)?;
            let tcb = self.infer(cb)?;
            let p = nv(self, "p", tca, &mut vs);
            let k0 = self.st.ty(Ty::Eqv(tca, ca, p));
            nv(self, "k0", k0, &mut vs);
            let q = nv(self, "q", tcb, &mut vs);
            let k1 = self.st.ty(Ty::Eqv(tcb, cb, q));
            nv(self, "k1", k1, &mut vs);
            (p, q)
        } else {
            (ca, cb)
        };
        let (l, r) = self.cyl_bdry(&objs, k, &pairs, p, q, a, b, e)?;
        let tl = self.infer(l)?;
        let ty = self.st.arr(tl, l, r);
        let map: HashMap<VarId, TmId> = vs.iter().enumerate().map(|(i, &v)| (v, self.st.lvl(i as u32))).collect();
        let mut memo = HashMap::new();
        let mut es = vec![];
        for &v in &vs {
            let vt = self.st.vars[v as usize].ty;
            let lt = self.st.subst_ty(vt, &map, &mut memo);
            es.push(Entry { ty: lt, marks: m0 });
        }
        let lty = self.st.subst_ty(ty, &map, &mut memo);
        let h = self.mk_head(es, lty, if moved { "mvi" } else { "ci" });
        self.check_head(h)?;
        Ok(h)
    }

    /// (arrow) at j ≥ 1: s, t parallel (j−1)-cells between multimaps (X⃗,
    /// I, Y⃗ ▸ A), p : s[0] → t[0], q : s[1] → t[1], r : ∂ᵢ(s, t; p, q).
    /// Returns X⃗ with A, the slot k of I, the sphere of [p, q, r] (its
    /// pairs, ending in (s, t)), and the type of p, of q, of r, and of
    /// [p, q, r].
    fn arrow_frame1(&mut self, bi: BrepId, f: &[TmId]) -> R<(Vec<TmId>, u32, Vec<(TmId, TmId)>, [TyId; 4])> {
        let (s, t, p, q, r) = (f[0], f[1], f[2], f[3], f[4]);
        let ts = self.infer(s)?;
        let tt = self.infer(t)?;
        if ts != tt {
            return Err(format!("(arrow), j ≥ 1: s has type {} and t has type {}", self.pp_ty(ts), self.pp_ty(tt)));
        }
        let (base, mut pairs) = self.hsphere(ts).filter(|_| ts != self.st.star).ok_or("(arrow), j ≥ 1: s and t are multimaps or cells between multimaps")?;
        pairs.push((s, t));
        let j = pairs.len();
        let (fins, out) = self.op_parts(base).unwrap();
        let u = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        let mut objs = fins.clone();
        objs.push(out);
        let tp = self.infer(p)?;
        let tq = self.infer(q)?;
        let tr = self.infer(r)?;
        let ups: Vec<TmId> = (1..=3).map(|x| self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]))).collect();
        for kk in 0..fins.len() as u32 {
            if fins[kk as usize] != u {
                continue;
            }
            if j >= 2 && self.cell_gap(ts).ok() != Some(kk) {
                continue;
            }
            let (s0, t0) = (self.arrow_end(bi, s, kk, 1)?, self.arrow_end(bi, t, kk, 1)?);
            let (s1, t1) = (self.arrow_end(bi, s, kk, 2)?, self.arrow_end(bi, t, kk, 2)?);
            let ok = |ck: &mut Checker, ty: TyId, a: TmId, b: TmId| -> bool {
                matches!(ck.cell_parts(ty, ""), Ok((_, x, y)) if x == a && y == b) && ck.cell_gap(ty).ok() == Some(kk)
            };
            if !ok(self, tp, s0, t0) || !ok(self, tq, s1, t1) {
                continue;
            }
            let (l, rr) = self.cyl_bdry(&objs, kk, &pairs, p, q, ups[0], ups[1], ups[2])?;
            let tl = self.infer(l)?;
            let fwd = self.st.arr(tl, l, rr);
            let bwd = self.st.arr(tl, rr, l);
            // review R-1: the sheet states j ≥ 1 for the cell before I only;
            // the cell after I is derived (sheet §11, "The other side of I")
            if tr == bwd && tr != fwd {
                return Err("(arrow), j ≥ 1: r has the type of ∂ᵢ reversed, which is the cell after I; the rule is for the cell before I, and the cell after I is derived through j = 0 and j = 1 (sheet, \"The other side of I\")".into());
            } else if tr != fwd {
                return Err(format!("(arrow), j = {}: r has type {}, expected ∂ᵢ(s, t; p, q) = {}", j, self.pp_ty(tr), self.pp_ty(fwd)));
            }
            let cty = self.cell_in(kk, ts, s, t);
            return Ok((objs, kk, pairs, [tp, tq, tr, cty]));
        }
        Err("(arrow), j ≥ 1: p must be a cell s[0] → t[0] and q a cell s[1] → t[1], in the gap of a slot of I, where s and t are".into())
    }

    /// c[i] moved along κ₀ : c[0] ≡ p and κ₁ : c[1] ≡ q, at j ≥ 1
    fn arrow_mv1(&mut self, bi: BrepId, objs: &[TmId], k: u32, pairs: &[(TmId, TmId)], c: TmId, p: TmId, k0: TmId, q: TmId, k1: TmId) -> R<TmId> {
        let n = objs.len() as u32 - 1;
        let mut args = objs.to_vec();
        for &(x, y) in pairs {
            args.extend([x, y]);
        }
        args.push(c);
        for x in 1..=3 {
            args.push(self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![])));
        }
        args.extend([p, k0, q, k1]);
        self.arrow_mv_args(n, k, pairs.len() as u32, args)
    }

    fn arrow_mv_args(&mut self, n: u32, k: u32, d: u32, args: Vec<TmId>) -> R<TmId> {
        let h = self.arrow_head(n, k, d, true)?;
        let t = self.st.tm(Tm::Coh(h, args));
        self.infer(t)?;
        Ok(t)
    }

    /// x[i] for a cell x between multimaps with an input I, x before it
    /// (surface `dcyl(x)`): the slot is the I whose gap x is in
    pub(crate) fn dcyl(&mut self, x: TmId) -> R<TmId> {
        let bi = self.interval()?;
        let tx = self.infer(x)?;
        let (base, pairs) = self.hsphere(tx).ok_or("dcyl: x is a multimap or a cell between multimaps")?;
        let (ins, out) = self.op_parts(base).unwrap();
        let u = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        let k = if pairs.is_empty() {
            ins.iter().position(|&y| y == u).ok_or("dcyl: x has no input I")? as u32
        } else {
            let g = self.cell_gap(tx)?;
            if ins.get(g as usize) != Some(&u) {
                return Err("dcyl: x is a cell in the gap before an input I".into());
            }
            g
        };
        let mut objs = ins;
        objs.push(out);
        let ups: Vec<TmId> = (1..=3).map(|j| self.st.tm(Tm::Sg(SgK::Up(j), bi, vec![]))).collect();
        self.cyl(&objs, k, x, ups[0], ups[1], ups[2])
    }

    /// x[e] for e : a → b with a, b : ( ▸ J) (surface `gcyl(x, e)`): x a
    /// multimap with an input J at slot k, or a cell in the gap before an
    /// input J. The cell of the arrow head at that slot; dcyl is the case
    /// J = I, e = i.
    pub(crate) fn gcyl(&mut self, x: TmId, e: TmId) -> R<TmId> {
        let te = self.infer(e)?;
        let (pt, a, b) = match self.st.tyd(te).clone() {
            Ty::Arr(pt, a, b) => (pt, a, b),
            _ => return Err("gcyl: e must be a cell a → b of points".into()),
        };
        let j = match self.op_parts(pt) {
            Some((ins, j)) if ins.is_empty() => j,
            _ => return Err("gcyl: e must be a cell between points ( ▸ J)".into()),
        };
        let tx = self.infer(x)?;
        let (base, pairs) = self.hsphere(tx).ok_or("gcyl: x is a multimap or a cell between multimaps")?;
        let (ins, out) = self.op_parts(base).unwrap();
        let k = if pairs.is_empty() {
            let ks: Vec<usize> = ins.iter().enumerate().filter(|(_, y)| **y == j).map(|(i, _)| i).collect();
            if ks.len() != 1 {
                return Err("gcyl: a multimap x needs exactly one input of e's object".into());
            }
            ks[0] as u32
        } else {
            let g = self.cell_gap(tx)?;
            if ins.get(g as usize) != Some(&j) {
                return Err("gcyl: x must be a cell in the gap before an input of e's object".into());
            }
            g
        };
        let mut objs = ins;
        objs.push(out);
        self.cyl(&objs, k, x, a, b, e)
    }

    /// c[e] moved along κ₀ : c[a] ≡ p and κ₁ : c[b] ≡ q, for e : a → b
    /// points of the input J at c's gap (surface `gmv(c, e, κ₀, κ₁)`; dmv
    /// is the case J = I, e = i)
    pub(crate) fn gen_move_c(&mut self, c: TmId, e: TmId, k0: TmId, k1: TmId) -> R<TmId> {
        let te = self.infer(e)?;
        let (pt, a, b) = match self.st.tyd(te).clone() {
            Ty::Arr(pt, a, b) => (pt, a, b),
            _ => return Err("gmv: e must be a cell a → b of points".into()),
        };
        let j = match self.op_parts(pt) {
            Some((ins, j)) if ins.is_empty() => j,
            _ => return Err("gmv: e must be a cell between points ( ▸ J)".into()),
        };
        let tc = self.infer(c)?;
        let (base, pairs) = self.hsphere(tc).ok_or("gmv: c is a cell between multimaps")?;
        let (ins, out) = self.op_parts(base).unwrap();
        let kk = self.cell_gap(tc)?;
        if ins.get(kk as usize) != Some(&j) {
            return Err("gmv: c must be a cell in the gap before an input of e's object".into());
        }
        let tk0 = self.infer(k0)?;
        let tk1 = self.infer(k1)?;
        let (Ty::Eqv(_, _, p), Ty::Eqv(_, _, q)) = (self.st.tyd(tk0).clone(), self.st.tyd(tk1).clone()) else {
            return Err("gmv: κ₀ and κ₁ must be of type ≡".into());
        };
        let n = ins.len() as u32;
        let mut args = ins;
        args.push(out);
        let d = pairs.len() as u32;
        for (x, y) in pairs {
            args.extend([x, y]);
        }
        args.extend([c, a, b, e, p, k0, q, k1]);
        self.arrow_mv_args(n, kk, d, args)
    }

    /// c[i] moved along κ₀ : c[x₀] ≡ p and κ₁ : c[x₁] ≡ q, read off c's
    /// own type (surface `dmv(c, κ₀, κ₁)`; `dmove` with the frame)
    pub(crate) fn arrow_move_c(&mut self, c: TmId, k0: TmId, k1: TmId) -> R<TmId> {
        let bi = self.interval()?;
        let tc = self.infer(c)?;
        let (base, pairs) = self.hsphere(tc).ok_or("dmv: c is a cell between multimaps")?;
        let (ins, out) = self.op_parts(base).unwrap();
        let kk = self.cell_gap(tc)?;
        let u = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        if ins.get(kk as usize) != Some(&u) {
            return Err("dmv: c must be a cell in the gap before an input I".into());
        }
        let mut objs = ins;
        objs.push(out);
        let tk0 = self.infer(k0)?;
        let tk1 = self.infer(k1)?;
        let (Ty::Eqv(_, _, p), Ty::Eqv(_, _, q)) = (self.st.tyd(tk0).clone(), self.st.tyd(tk1).clone()) else {
            return Err("dmv: κ₀ and κ₁ must be of type ≡".into());
        };
        self.arrow_mv1(bi, &objs, kk, &pairs, c, p, k0, q, k1)
    }

    /// c[i] moved along κ₀, κ₁ at j ≥ 1, for the frame f = (s, t, p, q, r)
    pub(crate) fn arrow_move1(&mut self, f: &[TmId], c: TmId, k0: TmId, k1: TmId) -> R<TmId> {
        let bi = self.interval()?;
        let (objs, kk, pairs, _) = self.arrow_frame1(bi, f)?;
        self.arrow_mv1(bi, &objs, kk, &pairs, c, f[2], k0, f[3], k1)
    }

    /// the three cells' types at j = 1, for c with κ₀, κ₁
    fn arrow_cells_ty1(&mut self, bi: BrepId, f: &[TmId], c: TmId, k0: Option<TmId>, k1: Option<TmId>) -> R<(TyId, TyId, Option<TyId>)> {
        let (objs, kk, pairs, [tp, tq, tr, _]) = self.arrow_frame1(bi, f)?;
        let c0 = self.arrow_end(bi, c, kk, 1)?;
        let c1 = self.arrow_end(bi, c, kk, 2)?;
        let t0 = self.st.ty(Ty::Eqv(tp, c0, f[2]));
        let t1 = self.st.ty(Ty::Eqv(tq, c1, f[3]));
        let ti = match (k0, k1) {
            (Some(k0), Some(k1)) => {
                let m = self.arrow_mv1(bi, &objs, kk, &pairs, c, f[2], k0, f[3], k1)?;
                Some(self.st.ty(Ty::Eqv(tr, m, f[4])))
            }
            _ => None,
        };
        Ok((t0, t1, ti))
    }

    fn infer_arrow1(&mut self, k: SgK, bi: BrepId, a: &[TmId]) -> R<TyId> {
        let f = a[..5].to_vec();
        let (_, _, _, [_, _, _, cty]) = self.arrow_frame1(bi, &f)?;
        let lift = self.st.tm(Tm::Sg(SgK::ArrL, bi, f.clone()));
        let kk0 = self.st.tm(Tm::Sg(SgK::ArrK0, bi, f.clone()));
        let kk1 = self.st.tm(Tm::Sg(SgK::ArrK1, bi, f.clone()));
        let kki = self.st.tm(Tm::Sg(SgK::ArrKi, bi, f.clone()));
        match k {
            SgK::ArrL => Ok(cty),
            SgK::ArrK0 => Ok(self.arrow_cells_ty1(bi, &f, lift, None, None)?.0),
            SgK::ArrK1 => Ok(self.arrow_cells_ty1(bi, &f, lift, None, None)?.1),
            SgK::ArrKi => Ok(self.arrow_cells_ty1(bi, &f, lift, Some(kk0), Some(kk1))?.2.unwrap()),
            SgK::ArrU(c) | SgK::ArrUB(c) => {
                let unit = matches!(k, SgK::ArrU(_));
                let lc = vec![lift, kk0, kk1, kki];
                let exp = self.st.open_ty(c, &lc);
                self.check_ty(exp)?;
                let pc = a[a.len() - 1];
                let tpc = self.infer(pc)?;
                if tpc != exp {
                    return Err(format!("(arrow)'s (con) at (lift): p = {} has type {}, expected C at the lift = {}", self.pp(pc), self.pp_ty(tpc), self.pp_ty(exp)));
                }
                if unit {
                    let (c0, k0, k1, ki) = (a[5], a[6], a[7], a[8]);
                    let tc = self.infer(c0)?;
                    if tc != cty {
                        return Err(format!("(arrow)'s (con) at (lift): c has type {}, expected {}", self.pp_ty(tc), self.pp_ty(cty)));
                    }
                    let (t0, t1, _) = self.arrow_cells_ty1(bi, &f, c0, None, None)?;
                    for (x, t, nm) in [(k0, t0, "κ₀"), (k1, t1, "κ₁")] {
                        let tx = self.infer(x)?;
                        if tx != t {
                            return Err(format!("(arrow)'s (con) at (lift): {} = {} has type {}, expected {}", nm, self.pp(x), self.pp_ty(tx), self.pp_ty(t)));
                        }
                    }
                    let ti = self.arrow_cells_ty1(bi, &f, c0, Some(k0), Some(k1))?.2.unwrap();
                    let tx = self.infer(ki)?;
                    if tx != ti {
                        return Err(format!("(arrow)'s (con) at (lift): κᵢ = {} has type {}, expected {}", self.pp(ki), self.pp_ty(tx), self.pp_ty(ti)));
                    }
                    Ok(self.st.open_ty(c, &[c0, k0, k1, ki]))
                } else {
                    let mut na = f.clone();
                    na.extend(lc);
                    na.push(pc);
                    let lhs = self.st.tm(Tm::Sg(SgK::ArrU(c), bi, na));
                    Ok(self.st.ty(Ty::Eqv(exp, lhs, pc)))
                }
            }
            _ => unreachable!(),
        }
    }

    /// generic (c, κ₀, κ₁, κᵢ) over s, t, p, q, r at j = 1
    pub(crate) fn arrow_generic1(&mut self, f: &[TmId], names: &[String]) -> R<Vec<VarId>> {
        let bi = self.interval()?;
        let lift = self.st.tm(Tm::Sg(SgK::ArrL, bi, f.to_vec()));
        let cty = self.infer(lift)?;
        let m = Marks::default();
        let cv = self.st.fresh_var(&names[0], cty, m);
        let c = self.st.var(cv);
        let (t0, t1, _) = self.arrow_cells_ty1(bi, f, c, None, None)?;
        let k0v = self.st.fresh_var(&names[1], t0, m);
        let k1v = self.st.fresh_var(&names[2], t1, m);
        let (k0, k1) = (self.st.var(k0v), self.st.var(k1v));
        let ti = self.arrow_cells_ty1(bi, f, c, Some(k0), Some(k1))?.2.unwrap();
        let kiv = self.st.fresh_var(&names[3], ti, m);
        Ok(vec![cv, k0v, k1v, kiv])
    }

    pub(crate) fn infer_arrow(&mut self, k: SgK, b: BrepId, a: &[TmId]) -> R<TyId> {
        let bi = self.interval()?;
        if b != bi {
            return Err("(arrow) is over the interval I".into());
        }
        // [p, q, r] at j = 0 carries p, q, r; at j = 1 also s and t
        let npre = match k {
            SgK::ArrU(_) => a.len().saturating_sub(5),
            SgK::ArrUB(_) => a.len().saturating_sub(1),
            _ => a.len(),
        };
        if npre == 5 {
            return self.infer_arrow1(k, b, a);
        }
        if a.len() < 3 {
            return Err("(arrow): p, q, r".into());
        }
        let (p, q, r) = (a[0], a[1], a[2]);
        let (ins, out, g, tp, tr) = self.arrow_parts(p, q, r)?;
        let u = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        let mut ins2 = ins[..g as usize].to_vec();
        ins2.push(u);
        ins2.extend_from_slice(&ins[g as usize..]);
        let cty = self.st.multi(ins2, out);
        let pqr = vec![p, q, r];
        let lift = self.st.tm(Tm::Sg(SgK::ArrL, bi, pqr.clone()));
        let kk0 = self.st.tm(Tm::Sg(SgK::ArrK0, bi, pqr.clone()));
        let kk1 = self.st.tm(Tm::Sg(SgK::ArrK1, bi, pqr.clone()));
        let kki = self.st.tm(Tm::Sg(SgK::ArrKi, bi, pqr.clone()));
        match k {
            SgK::ArrL => {
                if a.len() != 3 {
                    return Err("(arrow): [p, q, r] takes three arguments".into());
                }
                Ok(cty)
            }
            SgK::ArrK0 | SgK::ArrK1 | SgK::ArrKi => {
                if a.len() != 3 {
                    return Err("(arrow): its cells take three arguments".into());
                }
                // κ₀ and κ₁ first: κᵢ's type mentions them
                match k {
                    SgK::ArrK0 | SgK::ArrK1 => {
                        let x = if k == SgK::ArrK0 { 1 } else { 2 };
                        let cx = self.arrow_end(bi, lift, g, x)?;
                        Ok(self.st.ty(Ty::Eqv(tp, cx, if x == 1 { p } else { q })))
                    }
                    _ => Ok(self.arrow_cells_ty(bi, lift, g, p, q, r, tp, tr, kk0, kk1)?.2),
                }
            }
            SgK::ArrU(c) | SgK::ArrUB(c) => {
                let unit = matches!(k, SgK::ArrU(_));
                let want = if unit { 8 } else { 4 };
                if a.len() != want {
                    return Err(format!("(arrow)'s (con) at (lift): {} arguments, expected {}", a.len(), want));
                }
                let lc = vec![lift, kk0, kk1, kki];
                let exp = self.st.open_ty(c, &lc);
                self.check_ty(exp)?;
                let pc = a[a.len() - 1];
                let tpc = self.infer(pc)?;
                if tpc != exp {
                    return Err(format!("(arrow)'s (con) at (lift): p = {} has type {}, expected C at the lift = {}", self.pp(pc), self.pp_ty(tpc), self.pp_ty(exp)));
                }
                if unit {
                    let (c0, k0, k1, ki) = (a[3], a[4], a[5], a[6]);
                    let tc = self.infer(c0)?;
                    if tc != cty {
                        return Err(format!("(arrow)'s (con) at (lift): c has type {}, expected {}", self.pp_ty(tc), self.pp_ty(cty)));
                    }
                    let (t0, t1, ti) = self.arrow_cells_ty(bi, c0, g, p, q, r, tp, tr, k0, k1)?;
                    for (x, t, nm) in [(k0, t0, "κ₀"), (k1, t1, "κ₁"), (ki, ti, "κᵢ")] {
                        let tx = self.infer(x)?;
                        if tx != t {
                            return Err(format!("(arrow)'s (con) at (lift): {} = {} has type {}, expected {}", nm, self.pp(x), self.pp_ty(tx), self.pp_ty(t)));
                        }
                    }
                    Ok(self.st.open_ty(c, &[c0, k0, k1, ki]))
                } else {
                    let mut na = pqr.clone();
                    na.extend(lc);
                    na.push(pc);
                    let lhs = self.st.tm(Tm::Sg(SgK::ArrU(c), bi, na));
                    Ok(self.st.ty(Ty::Eqv(exp, lhs, pc)))
                }
            }
            _ => unreachable!(),
        }
    }

    /// σ's inputs, output, and the type (W⃗ ▸ A\C) of [σ]
    fn res_parts(&mut self, row: Row, s: TmId) -> R<(Vec<TmId>, TmId, TyId, TyId)> {
        let ts = self.infer(s)?;
        let (ins, z) = self.op_parts(ts).filter(|_| ts != self.st.star).ok_or("the residual case: σ is a map or multimap")?;
        if ins.is_empty() {
            return Err("the residual case: σ needs an input to curry".into());
        }
        let n = ins.len();
        let (h, o) = match row {
            Row::L => (ins[1..].to_vec(), self.mm(Mm::LRes, vec![ins[0], z])),
            Row::R => (ins[..n - 1].to_vec(), self.mm(Mm::RRes, vec![z, ins[n - 1]])),
            _ => return Err("the residual case is at A\\C or C/A".into()),
        };
        let fty = self.st.multi(h, o);
        Ok((ins, z, ts, fty))
    }

    /// κ's type f ; υ ≡ σ, for f : (W⃗ ▸ A\C)
    fn res_cell_ty(&mut self, row: Row, s: TmId, f: TmId) -> R<TyId> {
        let (ins, z, ts, fty) = self.res_parts(row, s)?;
        let (h, o) = self.op_parts(fty).unwrap();
        let fe = self.row_restrict(row, f, &h, o, &ins, z)?;
        self.infer(fe)?;
        Ok(self.st.ty(Ty::Eqv(ts, fe, s)))
    }

    /// generic (f, κ) over σ, for a displayed C
    pub(crate) fn res_generic(&mut self, row: Row, s: TmId, names: &[String]) -> R<Vec<VarId>> {
        let (_, _, _, fty) = self.res_parts(row, s)?;
        let m = Marks::default();
        let fv = self.st.fresh_var(&names[0], fty, m);
        let f = self.st.var(fv);
        let kt = self.res_cell_ty(row, s, f)?;
        let kv = self.st.fresh_var(&names[1], kt, m);
        Ok(vec![fv, kv])
    }

    pub(crate) fn infer_res(&mut self, k: ResK, a: &[TmId]) -> R<TyId> {
        let row = match k {
            ResK::Cell(r) | ResK::U(r, _) | ResK::UB(r, _) => r,
        };
        if a.is_empty() {
            return Err("the residual case: σ first".into());
        }
        let s = a[0];
        let (_, _, _, fty) = self.res_parts(row, s)?;
        let lift = self.mm(Mm::CutC(row), vec![s]);
        let tl = self.infer(lift)?;
        if tl != fty {
            return Err(format!("internal: [σ] has type {}, expected {}", self.pp_ty(tl), self.pp_ty(fty)));
        }
        let cell = self.st.tm(Tm::Res(ResK::Cell(row), vec![s]));
        match k {
            ResK::Cell(_) => {
                if a.len() != 1 {
                    return Err("the residual cell takes σ".into());
                }
                self.res_cell_ty(row, s, lift)
            }
            ResK::U(_, c) | ResK::UB(_, c) => {
                let unit = matches!(k, ResK::U(..));
                let want = if unit { 4 } else { 2 };
                if a.len() != want {
                    return Err(format!("the residual (con) at (lift): {} arguments, expected {}", a.len(), want));
                }
                let exp = self.st.open_ty(c, &[lift, cell]);
                self.check_ty(exp)?;
                let pc = a[a.len() - 1];
                let tpc = self.infer(pc)?;
                if tpc != exp {
                    return Err(format!("the residual (con) at (lift): p = {} has type {}, expected C at [σ] = {}", self.pp(pc), self.pp_ty(tpc), self.pp_ty(exp)));
                }
                if unit {
                    let (f, kap) = (a[1], a[2]);
                    let tf = self.infer(f)?;
                    if tf != fty {
                        return Err(format!("the residual (con) at (lift): f has type {}, expected {}", self.pp_ty(tf), self.pp_ty(fty)));
                    }
                    let kt = self.res_cell_ty(row, s, f)?;
                    let tk = self.infer(kap)?;
                    if tk != kt {
                        return Err(format!("the residual (con) at (lift): κ = {} has type {}, expected {}", self.pp(kap), self.pp_ty(tk), self.pp_ty(kt)));
                    }
                    Ok(self.st.open_ty(c, &[f, kap]))
                } else {
                    let lhs = self.st.tm(Tm::Res(ResK::U(row, c), vec![s, lift, cell, pc]));
                    Ok(self.st.ty(Ty::Eqv(exp, lhs, pc)))
                }
            }
        }
    }
}
