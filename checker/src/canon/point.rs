//! Closed points and their canonical values (notes/canonicity-algorithm.md §2).
//!
//! A closed point is a term t : (⊤, …, ⊤ ▸ A) or ( ▸ A). `run` takes a
//! multimap f and values of its inputs, and gives the value of the composite
//! with a witness, a cell of type ≡ that the checker verifies.
//!
//! Values:
//! - at a first structure: an operation υ_e at values (a numeral is υ_s of a
//!   numeral, a point of U ⊗ V is m(u, v));
//! - at a last structure and at a function object: a *closure*, a map into it
//!   at values. It is evaluated when a leg or an evaluation is applied to it;
//! - at ⊤: the point itself.
//!
//! Cells are never evaluated, and values are never compared.

use super::over::{sy3, tr3};
use super::word::{ends, sides};
use super::con::{read, Ctr, R};
use crate::check::Checker;
use crate::fxmap::{HashMap, New};
use crate::grpd::Gen;
use crate::syntax::*;

/// A value: a multimap at values. The empty slot is the identity of ⊤, an
/// input of the term that is still there.
#[derive(Clone, Debug)]
pub enum V {
    Slot,
    App(TmId, Vec<V>),
}

/// A tree of multimaps, for the coherences that move brackets
#[derive(Clone, Debug)]
enum Tr {
    Leaf(TmId),
    Node(TmId, Vec<Tr>),
}

/// What a coherence is read as: the map h itself, or |h| or |h⁻¹| for a cell
/// h between objects
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Of {
    Map,
    Abs,
    Inv,
}

/// |c| or |c⁻¹|
fn along(ck: &mut Checker, c: TmId, inv: bool) -> R<TmId> {
    let c = if inv { ck.eqv_sym(c)? } else { c };
    ck.coh_abs(c)
}

/// a witness; None is the identity
type W = Option<TmId>;

/// `wit` : `of` ≡ `value`, where `of` is the given point t, or t(∗, …, ∗)
pub struct Point {
    pub of: TmId,
    pub value: TmId,
    pub wit: Option<TmId>,
}

pub struct Pts<'a> {
    pub ck: &'a mut Checker,
    /// steps by kind, for the report
    pub steps: std::collections::BTreeMap<&'static str, usize>,
    memo: HashMap<(TmId, Vec<TmId>), (V, W)>,
    rec_memo: HashMap<(StructureId, Vec<TmId>, u32), TmId>,
    pat_memo: HashMap<(HeadId, Of), HeadId>,
    fuel: usize,
    /// the term has no free variables, so that no evaluation may stop
    closed: bool,
}

pub(super) const STUCK: &str = "no clause: ";

impl<'a> Pts<'a> {
    pub fn new(ck: &'a mut Checker, closed: bool) -> Self {
        Pts { ck, steps: Default::default(), memo: HashMap::new(), rec_memo: HashMap::new(), pat_memo: HashMap::new(), fuel: 200_000, closed }
    }

    pub(super) fn step(&mut self, k: &'static str) {
        *self.steps.entry(k).or_insert(0) += 1;
    }

    // ---------------------------------------------------------------
    // terms

    fn top(&mut self) -> TmId {
        self.ck.top_obj()
    }
    fn slot(&mut self) -> R<TmId> {
        let t = self.top();
        self.ck.slot(t)
    }
    /// the term of a value as an argument
    pub(super) fn arg(&mut self, v: &V) -> R<TmId> {
        match v {
            V::Slot => self.slot(),
            V::App(f, a) => {
                let ts = a.iter().map(|x| self.arg(x)).collect::<R<Vec<_>>>()?;
                app(self.ck, *f, &ts)
            }
        }
    }
    /// the term of a value by itself
    pub fn tm(&mut self, v: &V) -> R<TmId> {
        match v {
            V::Slot => {
                let t = self.top();
                self.ck.id(t)
            }
            _ => self.arg(v),
        }
    }
    pub(super) fn io(&mut self, f: TmId) -> R<(Vec<TmId>, TmId)> {
        let t = self.ck.infer(f)?;
        self.ck.op_parts(t).filter(|_| t != self.ck.st.star).ok_or_else(|| format!("{} is not a map", self.ck.pp(f)))
    }
    fn is_top(&mut self, x: TmId) -> bool {
        x == self.top()
    }
    fn tree(&mut self, v: &V) -> R<Tr> {
        Ok(match v {
            V::Slot => Tr::Leaf(self.top()),
            v => {
                let t = self.arg(v)?;
                let (ins, _) = self.io(t)?;
                Tr::Node(t, ins.into_iter().map(Tr::Leaf).collect())
            }
        })
    }

    // ---------------------------------------------------------------
    // cells of type ≡

    pub(super) fn cat(&mut self, a: W, b: W) -> R<W> {
        Ok(match (a, b) {
            (None, x) | (x, None) => x,
            (Some(a), Some(b)) => Some(match self.between(a)? {
                Some((x, y)) => {
                    let (p, q) = self.sides(a)?;
                    let (_, r) = self.sides(b)?;
                    let h = self.object_cells("canon_cat_eqv", &mut |ck, g, ty| {
                        let p = g.v(ck, "p", ty);
                        let q = g.v(ck, "q", ty);
                        let t = ck.eqt(ty, p, q);
                        g.v(ck, "a", t);
                        let r = g.v(ck, "r", ty);
                        let t = ck.eqt(ty, q, r);
                        g.v(ck, "b", t);
                        Ok(ck.eqt(ty, p, r))
                    })?;
                    self.ck.coh_at(h, vec![x, y, p, q, a, r, b])?
                }
                None => self.ck.etr_any(a, b)?,
            }),
        })
    }
    pub(super) fn sym(&mut self, a: W) -> R<W> {
        Ok(match a {
            None => None,
            Some(a) => Some(match self.between(a)? {
                Some((x, y)) => {
                    let (p, q) = self.sides(a)?;
                    let h = self.object_cells("canon_sym_eqv", &mut |ck, g, ty| {
                        let p = g.v(ck, "p", ty);
                        let q = g.v(ck, "q", ty);
                        let t = ck.eqt(ty, p, q);
                        g.v(ck, "a", t);
                        Ok(ck.eqt(ty, q, p))
                    })?;
                    self.ck.coh_at(h, vec![x, y, p, q, a])?
                }
                None => self.ck.esym1(a)?,
            }),
        })
    }
    /// X, Y for w : c ≡ d with c, d : X ≡ Y cells between objects
    fn between(&mut self, w: TmId) -> R<Option<(TmId, TmId)>> {
        let t = self.ck.infer(w)?;
        let Ty::Eqv(b, _, _) = self.ck.st.tyd(t).clone() else { return Err("internal: a witness is not of type ≡".into()) };
        Ok(match self.ck.st.tyd(b).clone() {
            Ty::Eqv(s, x, y) if s == self.ck.st.star => Some((x, y)),
            _ => None,
        })
    }
    /// a coherence over (x y : ⋆) and cells x ≡ y
    fn object_cells(&mut self, key: &str, f: &mut dyn FnMut(&mut Checker, &mut Gen, TyId) -> R<TyId>) -> R<HeadId> {
        self.ck.cone_gen_head(key, &mut |ck, g| {
            let star = ck.st.star;
            let x = g.v(ck, "x", star);
            let y = g.v(ck, "y", star);
            let t = ck.eqt(star, x, y);
            f(ck, g, t)
        })
    }
    pub(super) fn sides(&mut self, w: TmId) -> R<(TmId, TmId)> {
        let t = self.ck.infer(w)?;
        match self.ck.st.tyd(t).clone() {
            Ty::Eqv(_, a, b) => Ok((a, b)),
            _ => Err("internal: a witness is not of type ≡".into()),
        }
    }
    /// F[a] ≡ F[b] from w : a ≡ b
    pub(super) fn cong(&mut self, w: W, f: &mut dyn FnMut(&mut Checker, TmId) -> R<TmId>) -> R<W> {
        let Some(w) = w else { return Ok(None) };
        let (a, b) = self.sides(w)?;
        Ok(Some(self.ck.cong1(false, a, b, w, f)?))
    }
    /// f(…, a, …) ≡ f(…, v, …) at the argument i, for w : a ≡ v, where
    /// `args` has the terms of the other arguments. A value that is the slot
    /// stands for the identity of ⊤, which a unit law removes.
    fn cong_arg(&mut self, f: TmId, args: &[TmId], i: usize, a: TmId, v: &V, w: W) -> R<W> {
        let c = {
            let (pre, post) = (args[..i].to_vec(), args[i + 1..].to_vec());
            self.cong(w, &mut |ck, y| app(ck, f, &[&pre[..], &[y], &post[..]].concat()))?
        };
        if !matches!(v, V::Slot) || self.ck.is_slot(a) {
            return Ok(c);
        }
        let mut ch = vec![];
        for (j, &x) in args.iter().enumerate() {
            ch.push(if j == i || self.ck.is_slot(x) {
                Tr::Leaf(self.top())
            } else {
                let (ins, _) = self.io(x)?;
                Tr::Node(x, ins.into_iter().map(Tr::Leaf).collect())
            });
        }
        let u = self.coh("unit", &Tr::Node(f, ch), &mut |ck, t| {
            let Tr::Node(f, ch) = t else { return Err("internal: unit".into()) };
            let mut l = vec![];
            for (j, c) in ch.iter().enumerate() {
                l.push(match c {
                    Tr::Leaf(x) if j == i => ck.id(*x)?,
                    c => flat(ck, c)?,
                });
            }
            Ok((app(ck, *f, &l)?, flat(ck, t)?))
        }, i)?;
        self.cat(c, u)
    }

    /// The coherence l ≡ r between two composites of one tree. `lr` gives them
    /// from the tree, and is used at the tree itself and at a generic one.
    fn coh(&mut self, tag: &str, t: &Tr, lr: &mut dyn FnMut(&mut Checker, &Tr) -> R<(TmId, TmId)>, k: usize) -> R<W> {
        let (l, r) = lr(self.ck, t)?;
        if l == r {
            return Ok(None);
        }
        let key = format!("canon_{}{}_{}", tag, k, shape(t));
        let h = self.ck.cone_gen_head(&key, &mut |ck, g| {
            let (gt, _) = generic(ck, g, t)?;
            let (l, r) = lr(ck, &gt)?;
            let ty = ck.infer(l)?;
            Ok(ck.st.ty(Ty::Eqv(ty, l, r)))
        })?;
        let mut args = vec![];
        self.tree_args(t, &mut args)?;
        Ok(Some(self.ck.coh_at(h, args)?))
    }
    fn tree_args(&mut self, t: &Tr, out: &mut Vec<TmId>) -> R<()> {
        match t {
            Tr::Leaf(x) => out.push(*x),
            Tr::Node(f, ch) => {
                for c in ch {
                    self.tree_args(c, out)?;
                }
                let (_, z) = self.io(*f)?;
                out.push(z);
                out.push(*f);
            }
        }
        Ok(())
    }

    /// g(a₁, …, aₙ) at values ≡ g(a₁ at its values, …), for g ∘ a⃗ = `whole`
    pub(super) fn assoc(&mut self, g: TmId, parts: &[TmId], vals: &[V]) -> R<W> {
        let mut ch = vec![];
        let mut k = 0;
        for &a in parts {
            if self.ck.is_slot(a) {
                ch.push(self.tree(&vals[k])?);
                k += 1;
            } else {
                let n = self.io(a)?.0.len();
                let sub = vals[k..k + n].iter().map(|v| self.tree(v)).collect::<R<Vec<_>>>()?;
                ch.push(Tr::Node(a, sub));
                k += n;
            }
        }
        let slots: Vec<bool> = parts.iter().map(|&a| self.ck.is_slot(a)).collect();
        let tag = format!("as{}_", slots.iter().map(|&b| if b { '1' } else { '0' }).collect::<String>());
        self.coh(&tag, &Tr::Node(g, ch), &mut |ck, t| {
            let Tr::Node(g, ch) = t else { return Err("internal: assoc".into()) };
            let (mut inner, mut leaves, mut r) = (vec![], vec![], vec![]);
            for (c, &s) in ch.iter().zip(&slots) {
                match (c, s) {
                    (Tr::Node(a, sub), false) => {
                        inner.push(*a);
                        let xs = sub.iter().map(|x| flat(ck, x)).collect::<R<Vec<_>>>()?;
                        r.push(app(ck, *a, &xs)?);
                        leaves.extend(xs);
                    }
                    (c, _) => {
                        let x = match c {
                            Tr::Leaf(x) => *x,
                            Tr::Node(f, _) => {
                                let t = ck.infer(*f)?;
                                ck.op_parts(t).ok_or("internal: assoc")?.1
                            }
                        };
                        inner.push(ck.slot(x)?);
                        let x = flat(ck, c)?;
                        leaves.push(x);
                        r.push(x);
                    }
                }
            }
            let w = app(ck, *g, &inner)?;
            Ok((app(ck, w, &leaves)?, app(ck, *g, &r)?))
        }, 0)
    }

    // ---------------------------------------------------------------
    // evaluation

    /// The value of the closed point t. If the value does not use its input ⊤
    /// exactly once, it is found for t(∗, …, ∗), with ∗ the point
    /// of ⊤ without inputs.
    pub fn point(&mut self, t: TmId) -> R<Point> {
        let (ins, _) = self.io(t)?;
        for &x in &ins {
            if !self.is_top(x) {
                return Err("not a point: an input other than ⊤".into());
            }
        }
        let n = ins.len();
        match self.run(t, vec![V::Slot; n]) {
            Err(e) if e == NEEDS_NULLARY => {}
            r => {
                let (v, w) = r?;
                return Ok(Point { of: t, value: self.tm(&v)?, wit: w });
            }
        }
        self.steps.clear();
        let tt = self.star_point()?;
        let of = app(self.ck, t, &vec![tt; n])?;
        let (v, w) = self.run(t, vec![V::App(tt, vec![]); n])?;
        Ok(Point { of, value: self.tm(&v)?, wit: w })
    }

    /// The value of f at values, with f(v⃗) ≡ its term
    pub(super) fn run(&mut self, f: TmId, vals: Vec<V>) -> R<(V, W)> {
        let ts = vals.iter().map(|v| self.arg(v)).collect::<R<Vec<_>>>()?;
        let key = (f, ts.clone());
        if let Some(r) = self.memo.get(&key) {
            return Ok(r.clone());
        }
        if self.fuel == 0 {
            return Err("out of steps".into());
        }
        self.fuel -= 1;
        let r = match self.run1(f, vals.clone()) {
            // in a context, what waits for the value of a variable is a value
            Err(e) if !self.closed && e.starts_with(STUCK) => (V::App(f, vals), None),
            r => r?,
        };
        if let (_, Some(w)) = &r {
            // the invariant, checked at every step: a wrong step is an error
            // here and not a refusal at the end
            let l = app(self.ck, f, &ts)?;
            let v = self.tm(&r.0)?;
            let (a, b) = self.sides(*w)?;
            if a != l || b != v {
                return Err(format!("internal: at {}, the witness has the wrong ends", self.ck.pp(f)));
            }
        }
        self.memo.insert(key, r.clone());
        Ok(r)
    }

    /// w, then the value of f at vals: for a step that ends in f(v⃗)
    pub(super) fn then(&mut self, w: W, f: TmId, vals: Vec<V>) -> R<(V, W)> {
        let (v, w2) = self.run(f, vals)?;
        Ok((v, self.cat(w, w2)?))
    }

    /// `then`, for w that ends in f ∘ x with x written as a term by itself
    fn then_at(&mut self, w: TmId, f: TmId, x: &V) -> R<(V, W)> {
        let mut w = Some(w);
        if matches!(x, V::Slot) {
            let one = self.tm(x)?;
            let u = self.cong_arg(f, &[one], 0, one, x, None)?;
            w = self.cat(w, u)?;
        }
        self.then(w, f, vec![x.clone()])
    }

    fn run1(&mut self, f: TmId, vals: Vec<V>) -> R<(V, W)> {
        let (_, out) = self.io(f)?;
        if self.is_top(out) {
            return self.at_top(f, vals);
        }
        match self.ck.st.tmd(f).clone() {
            Tm::Coh(h, a) => self.run_coh(f, h, &a, vals),
            Tm::MM(k, a) => match k {
                Mm::Comp => self.run_comp(a[0], &a[1..], vals),
                Mm::Pair | Mm::CutC(Row::L) | Mm::CutC(Row::R) => Ok((V::App(f, vals), None)),
                Mm::EvL => self.observe(f, 1, vals),
                Mm::EvR => self.observe(f, 0, vals),
                _ => Err(format!("{}{}", STUCK, self.ck.pp(f))),
            },
            Tm::Sg(k, b, a) => {
                if matches!(k, SgK::ArrL) {
                    return self.run_arrow(b, &a, vals);
                }
                if !self.ck.sig_stars(b).is_empty() {
                    if let (SgK::Up(e), false) = (k, self.ck.sig_entries(b)?.0) {
                        return self.run_star(f, b, e, vals);
                    }
                    return Err(format!("{}a signature over ⋆", STUCK));
                }
                let (last, es) = self.ck.sig_entries(b)?;
                match k {
                    SgK::Up(_) if !last => Ok((V::App(f, vals), None)),
                    SgK::Up(e) => {
                        let (ins, _) = self.ck.sig_entry_parts(es[e as usize].ty)?;
                        let i = ins.iter().position(|&x| self.ck.st.has_dangling_bvar(x)).ok_or("internal: a leg without its carrier")?;
                        self.observe(f, i, vals)
                    }
                    SgK::Lift(_) if last => Ok((V::App(f, vals), None)),
                    SgK::Lift(x) => self.eliminate(f, b, x, &a, vals),
                    SgK::Nat(_) | SgK::Unit(_) => self.run_con(f, vals),
                    _ => Err(format!("{}{}", STUCK, self.ck.pp(f))),
                }
            }
            Tm::Res(ResK::Pt(..), _) => self.run_con(f, vals),
            Tm::Opq(o, a) => self.run_prim(f, o, &a, vals),
            Tm::Var(_) => Err(format!("{}a variable", STUCK)),
            _ => Err(format!("{}{}", STUCK, self.ck.pp(f))),
        }
    }

    /// g ∘ (a₁, …, aₙ) at values
    fn run_comp(&mut self, g: TmId, parts: &[TmId], vals: Vec<V>) -> R<(V, W)> {
        let mut acc = self.assoc(g, parts, &vals)?;
        let mut args = vec![];
        let mut src = vec![];
        let mut k = 0;
        for &a in parts {
            if self.ck.is_slot(a) {
                src.push((None, vals[k].clone()));
                args.push(self.arg(&vals[k])?);
                k += 1;
            } else {
                let n = self.io(a)?.0.len();
                let vs = vals[k..k + n].to_vec();
                let ts = vs.iter().map(|v| self.arg(v)).collect::<R<Vec<_>>>()?;
                args.push(app(self.ck, a, &ts)?);
                src.push((Some(a), V::App(a, vs)));
                k += n;
            }
        }
        let mut out = vec![];
        for (i, (a, v)) in src.into_iter().enumerate() {
            let v2 = match (a, v) {
                (Some(a), V::App(_, vs)) => {
                    let (v2, w) = self.run(a, vs)?;
                    let old = args[i];
                    let c = self.cong_arg(g, &args, i, old, &v2, w)?;
                    acc = self.cat(acc, c)?;
                    args[i] = self.arg(&v2)?;
                    v2
                }
                (_, v) => v,
            };
            out.push(v2);
        }
        self.then(acc, g, out)
    }

    /// a coherence that is a map: the composite of the maps in it
    fn run_coh(&mut self, f: TmId, h: HeadId, a: &[TmId], vals: Vec<V>) -> R<(V, W)> {
        if h == self.ck.canon["comp0"] {
            return self.run_comp(a[4], &[a[2]], vals);
        }
        if h == self.ck.canon["id0"] {
            let v = vals.into_iter().next().ok_or("internal: id")?;
            return self.run_id(v);
        }
        if self.ck.canon.get("abs0") == Some(&h) {
            return self.run_abs(a[2], vals);
        }
        let p = self.pattern(h, Of::Map)?;
        self.step("coherence");
        let c = self.ck.coh_at(p, a.to_vec())?;
        let (l, r) = self.sides(c)?;
        if l != f {
            return Err("internal: a pattern".into());
        }
        self.replace(c, r, vals)
    }

    /// 1(v) ≡ v
    pub(super) fn run_id(&mut self, v: V) -> R<(V, W)> {
        if matches!(v, V::Slot) {
            return Ok((v, None));
        }
        let t = self.arg(&v)?;
        let w = self.lid(t)?;
        Ok((v, w))
    }

    /// 1 ∘ t ≡ t
    pub(super) fn lid(&mut self, t: TmId) -> R<W> {
        let (ins, _) = self.io(t)?;
        let t = Tr::Node(t, ins.into_iter().map(Tr::Leaf).collect());
        self.coh("lid", &t, &mut |ck, t| {
            let Tr::Node(x, _) = t else { return Err("internal: lid".into()) };
            let ty = ck.infer(*x)?;
            let (_, z) = ck.op_parts(ty).ok_or("internal: lid")?;
            let i = ck.id(z)?;
            Ok((app(ck, i, &[*x])?, *x))
        }, 0)
    }

    /// f(v⃗) for c : f ≡ g
    fn replace(&mut self, c: TmId, g: TmId, vals: Vec<V>) -> R<(V, W)> {
        let ts = vals.iter().map(|v| self.arg(v)).collect::<R<Vec<_>>>()?;
        let w = self.cong(Some(c), &mut |ck, y| app(ck, y, &ts))?;
        self.then(w, g, vals)
    }

    /// The coherence h ≡ T over h's own context, where T is a composite of
    /// the maps in the context and of |c^±1| for its cells c between objects.
    /// Its side condition, checked by the rule, says that T is the value of h.
    fn pattern(&mut self, h: HeadId, of: Of) -> R<HeadId> {
        if let Some(&p) = self.pat_memo.get(&(h, of)) {
            return Ok(p);
        }
        let hd = self.ck.st.heads.get(h).clone();
        let es = self.ck.st.ctxs.get(hd.ctx).clone();
        let mut g = Gen { vs: vec![] };
        let mut xs: Vec<TmId> = vec![];
        for (i, e) in es.iter().enumerate() {
            let ty = self.ck.st.inst_ty(e.ty, &xs);
            let x = g.v(self.ck, &format!("g{}", i), ty);
            xs.push(x);
        }
        let c = self.ck.st.tm(Tm::Coh(h, xs.clone()));
        let c = match of {
            Of::Map => c,
            of => along(self.ck, c, of == Of::Inv)?,
        };
        let ty = self.ck.infer(c)?;
        // the maps of the context
        let mut maps: Vec<(Vec<TmId>, TmId, TmId)> = vec![];
        let star = self.ck.st.star;
        for &x in &xs {
            let t = self.ck.infer(x)?;
            if t == star {
                continue;
            }
            if let Some((i, o)) = self.ck.op_parts(t) {
                maps.push((i, o, x));
            } else if let Ty::Eqv(b, u, v) = self.ck.st.tyd(t).clone() {
                if b == star {
                    let c = self.ck.coh_abs(x)?;
                    maps.push((vec![u], v, c));
                    let s = self.ck.eqv_sym(x)?;
                    let c = self.ck.coh_abs(s)?;
                    maps.push((vec![v], u, c));
                }
            }
        }
        let (ins, out) = self.ck.op_parts(ty).ok_or("internal: a pattern at a cell")?;
        let mut used = vec![false; maps.len()];
        let t = build(self.ck, &maps, &mut used, out, &ins)?.ok_or_else(|| format!("{}a coherence without a composite, {}", STUCK, self.ck.st.head_names.get(&h).cloned().unwrap_or_default()))?;
        let t = match t {
            Some(t) => t,
            None => self.ck.id(out)?,
        };
        let e = self.ck.st.ty(Ty::Eqv(ty, c, t));
        let p = self.ck.gen_head(&g, e, "canon_pattern")?;
        self.pat_memo.insert((h, of), p);
        Ok(p)
    }

    /// |c| at a value, for a closed c : A ≡ B between objects
    fn run_abs(&mut self, c: TmId, vals: Vec<V>) -> R<(V, W)> {
        match self.ck.st.tmd(c).clone() {
            Tm::Coh(h, a) if self.ck.canon.get("sym0") == Some(&h) => self.run_along(a[2], true, vals),
            _ => self.run_along(c, false, vals),
        }
    }

    /// |c| or |c⁻¹| at a value, by the form of c
    fn run_along(&mut self, c: TmId, inv: bool, vals: Vec<V>) -> R<(V, W)> {
        if let Tm::Coh(h, a) = self.ck.st.tmd(c).clone() {
            // the composite of the |x^±1| for the cells x in it
            self.step("coherence");
            let p = self.pattern(h, if inv { Of::Inv } else { Of::Abs })?;
            let e = self.ck.coh_at(p, a)?;
            let (_, m) = self.sides(e)?;
            return self.replace(e, m, vals);
        }
        if let Some((ctr, cty, p)) = read(self.ck, c)? {
            // |p⦃e⦄| ≡ |p|⦃e⦄
            self.step("(con)");
            let q = along(self.ck, p, inv)?;
            let cty2 = ctr.family(self.ck, &mut |ck, g, _| {
                let x = g.mk(ck, cty, p);
                let m = along(ck, x, inv)?;
                ck.infer(m)
            })?;
            let b1 = ctr.beta(self.ck, cty, p);
            let b1 = self.cong(Some(b1), &mut |ck, y| along(ck, y, inv))?;
            let b2 = ctr.beta(self.ck, cty2, q);
            let b2 = self.sym(Some(b2))?;
            let base = self.cat(b1, b2)?.unwrap();
            let w = ctr.carry(self.ck, base, &mut |ck, g, _| {
                let x = g.mk(ck, cty, p);
                Ok((along(ck, x, inv)?, g.mk(ck, cty2, q)))
            })?;
            let g = ctr.mk(self.ck, cty2, q);
            return self.replace(w, g, vals);
        }
        if self.total(c)?.is_some() {
            return self.run_total(c, inv, vals);
        }
        let Tm::Opq(o, a) = self.ck.st.tmd(c).clone() else { return Err(format!("{}the equivalence {}", STUCK, self.ck.pp(c))) };
        let d = &self.ck.st.opqs[o as usize];
        match (d.prim, d.name.as_str(), inv) {
            (true, "eqv", false) => {
                // |eqv(t, s, l, s′, r)| ≡ t
                let n = a.len();
                let e = self.ck.eqv_op(a[n - 5], a[n - 4], a[n - 3], a[n - 2], a[n - 1], true)?;
                self.step("equivalence");
                self.replace(e, a[n - 5], vals)
            }
            (true, "eqv", true) => {
                self.step("equivalence");
                let (e, s) = self.eqv_inverse(c, &a)?;
                self.replace(e, s, vals)
            }
            (true, "prod0", true) => self.discard(c, &vals),
            (true, "prod2", true) => self.unpair(c, &a, &vals),
            (true, "prod2", false) => self.pair(c, &a, &vals),
            _ => {
                let (w, g) = self.prim_con(c, o, &a)?;
                let w = self.cong(Some(w), &mut |ck, y| along(ck, y, inv))?.unwrap();
                let m = along(self.ck, g, inv)?;
                self.replace(w, m, vals)
            }
        }
    }

    /// |c⁻¹| ≡ s for c = eqv(t, s, l, s′, r), from |c| ≡ t and l : s ; t ≡ 1
    fn eqv_inverse(&mut self, c: TmId, a: &[TmId]) -> R<(TmId, TmId)> {
        let n = a.len();
        let (t, s, l) = (a[n - 5], a[n - 4], a[n - 3]);
        let d = self.ck.eqv_op(t, s, l, a[n - 2], a[n - 1], true)?;
        let (x, y) = self.sides(c)?;
        // s ; |c| ≡ s ; t ≡ 1
        let sc = self.cong(Some(d), &mut |ck, m| app(ck, m, &[s]))?;
        let m = self.cat(sc, Some(l))?.unwrap();
        // so s ≡ 1 ; |c⁻¹| ≡ |c⁻¹|
        let h = self.ck.cone_gen_head("canon_eqv_inverse", &mut |ck, g| {
            let star = ck.st.star;
            let w = g.v(ck, "w", star);
            let x = g.v(ck, "x", star);
            let st = ck.mapt(w, x);
            let s = g.v(ck, "s", st);
            let y = g.v(ck, "y", star);
            let ct = ck.eqt(star, x, y);
            let c = g.v(ck, "c", ct);
            let kt = ck.mapt(w, y);
            let k = g.v(ck, "k", kt);
            let ac = ck.coh_abs(c)?;
            let sc = ck.comp(s, ac)?;
            let mt = ck.eqt(kt, sc, k);
            g.v(ck, "m", mt);
            let ci = ck.eqv_sym(c)?;
            let aci = ck.coh_abs(ci)?;
            let r = ck.comp(k, aci)?;
            Ok(ck.eqt(st, s, r))
        })?;
        let iy = self.ck.id(y)?;
        let e = self.ck.coh_at(h, vec![y, x, s, y, c, iy, m])?;
        let ci = self.ck.eqv_sym(c)?;
        let aci = self.ck.coh_abs(ci)?;
        let u = self.ck.cone_lueq(aci)?;
        let e = self.ck.etr_any(e, u)?;
        let e = self.ck.esym1(e)?;
        Ok((e, s))
    }

    // ---------------------------------------------------------------
    // ⊤

    /// Every point of ⊤ from ⊤ is the identity, and every one without inputs
    /// is x ; !, the image of the free point. A point of ⊤ needs no value: only its inputs matter.
    fn at_top(&mut self, f: TmId, vals: Vec<V>) -> R<(V, W)> {
        let ts = vals.iter().map(|v| self.arg(v)).collect::<R<Vec<_>>>()?;
        let t = app(self.ck, f, &ts)?;
        let (ins, _) = self.io(t)?;
        if ins.len() == 1 {
            let i = self.tm(&V::Slot)?;
            let w = self.top_eq(t, i)?;
            return Ok((V::Slot, w));
        }
        if ins.is_empty() {
            let tt = self.star_point()?;
            let w = self.top_eq(t, tt)?;
            return Ok((V::App(tt, vec![]), w));
        }
        // a point of ⊤ that depends on several inputs
        Err(NEEDS_NULLARY.into())
    }

    /// the point of ⊤ without inputs, x ; ! for the free point x
    fn star_point(&mut self) -> R<TmId> {
        let (p, x) = self.free_point()?;
        let top = self.top();
        let Tm::Sg(SgK::Car(0), b, _) = self.ck.st.tmd(top).clone() else { return Err("internal: ⊤".into()) };
        let c = self.ck.st.tm(Tm::Sg(SgK::Car(0), p, vec![]));
        let bang = self.ck.st.tm(Tm::Sg(SgK::Lift(0), b, vec![c]));
        app(self.ck, bang, &[x])
    }

    /// f ≡ g for two maps into ⊤ with the same input, or with none
    pub(super) fn top_eq(&mut self, f: TmId, g: TmId) -> R<W> {
        if f == g {
            return Ok(None);
        }
        self.step("point of ⊤");
        let (ins, top) = self.io(f)?;
        let Tm::Sg(SgK::Car(0), b, _) = self.ck.st.tmd(top).clone() else { return Err("internal: ⊤".into()) };
        if ins.is_empty() {
            // maps out of the free object on a point, restricted to the point
            let (p, x) = self.free_point()?;
            let mut es = vec![];
            let mut hats = vec![];
            for t in [f, g] {
                let hat = self.ck.st.tm(Tm::Sg(SgK::Lift(0), p, vec![top, t]));
                es.push(self.rec_beta(p, &[top, t], 1, 0)?); // hat(x) ≡ t
                hats.push(hat);
            }
            let c = self.top_eq(hats[0], hats[1])?;
            let c = self.cong(c, &mut |ck, y| app(ck, y, &[x]))?;
            let l = self.sym(Some(es[0]))?;
            let w = self.cat(l, c)?;
            return self.cat(w, Some(es[1]));
        }
        if ins.len() != 1 {
            return Err(NEEDS_NULLARY.into());
        }
        let bang = self.ck.st.tm(Tm::Sg(SgK::Lift(0), b, vec![ins[0]]));
        let mut es = vec![];
        for t in [f, g] {
            es.push(if t == bang {
                None
            } else {
                let c = Ctr::Lft { b, tau: vec![ins[0]], h: vec![t] };
                let r = self.ck.refl(bang)?;
                Some(c.carry(self.ck, r, &mut |_, _, e| Ok((bang, e[0])))?)
            });
        }
        let l = self.sym(es[0])?;
        self.cat(l, es[1])
    }

    // ---------------------------------------------------------------
    // first structures

    /// [σ]_X at a value υ_e(x⃗)
    fn eliminate(&mut self, f: TmId, b: StructureId, xi: u32, sg: &[TmId], vals: Vec<V>) -> R<(V, W)> {
        let V::App(op, xs) = vals.into_iter().next().ok_or("internal: a lift without input")? else {
            return Err("internal: a slot at a first structure".into());
        };
        let e = match self.ck.st.tmd(op).clone() {
            Tm::Sg(SgK::Up(e), b2, _) if b2 == b => e,
            _ => return Err(format!("{}{} is not an operation of the first structure", STUCK, self.ck.pp(op))),
        };
        // [σ](υ_e(x⃗)) ≡ ([σ] ∘ υ_e)(x⃗) ≡ (σ_e ∘ S⃗([σ]))(x⃗)
        let a = self.assoc(f, &[op], &xs)?;
        let a = self.sym(a)?;
        let beta = self.rec_beta(b, sg, e, xi)?;
        self.step("β of a first structure");
        let (_, r) = self.sides(beta)?;
        let ts = xs.iter().map(|v| self.arg(v)).collect::<R<Vec<_>>>()?;
        let w = self.cong(Some(beta), &mut |ck, y| app(ck, y, &ts))?;
        let w = self.cat(a, w)?;
        self.then(w, r, xs)
    }

    /// β at an operation: [σ]_X ∘ υ_e ≡ σ_e ∘ S⃗([σ])
    pub(super) fn rec_beta(&mut self, b: StructureId, sg: &[TmId], e: u32, xi: u32) -> R<TmId> {
        let key = (b, sg.to_vec(), e);
        if let Some(&c) = self.rec_memo.get(&key) {
            return Ok(c);
        }
        let le = self.ck.st.tm(Tm::Sg(SgK::Lift(e), b, sg.to_vec()));
        let (l, _) = self.sides(le)?; // (S⃗(1) ; υ_e)⟨[σ]⟩ ≡ S⃗([σ]) ; σ_e
        let (c, cty, p) = read(self.ck, l)?.ok_or("internal: the lift at an entry")?;
        let d = self.at_carrier(&c, cty, p, xi as usize)?; // ≡ [σ]_X ∘ (S⃗(1) ; υ_e)
        let lift = self.ck.st.tm(Tm::Sg(SgK::Lift(xi), b, sg.to_vec()));
        let ups = self.ck.st.tm(Tm::Sg(SgK::Up(e), b, vec![]));
        let u = self.strip_ones(p, ups)?; // S⃗(1) ; υ_e ≡ υ_e
        let u = self.cong(u, &mut |ck, y| app(ck, lift, &[y]))?;
        let u = self.sym(u)?;
        let d = self.sym(Some(d))?;
        let w = self.cat(u, d)?;
        let w = self.cat(w, Some(le))?.unwrap();
        self.rec_memo.insert(key, w);
        Ok(w)
    }

    /// p⟨h⟩ ≡ h_X ∘ p, for C with the carrier number x as its target
    pub(super) fn at_carrier(&mut self, c: &Ctr, cty: TyId, p: TmId, x: usize) -> R<TmId> {
        let Ctr::Mor { sg, .. } = c else { return Err("internal: at_carrier".into()) };
        let n = sg.len();
        let u = self.lid(p)?;
        let u = self.sym(u)?;
        let beta = c.beta(self.ck, cty, p);
        let base = self.cat(Some(beta), u)?.unwrap();
        c.carry(self.ck, base, &mut |ck, g, e| Ok((g.mk(ck, cty, p), app(ck, e[n + x], &[p])?)))
    }

    /// q ∘ (1 or S⟨1⟩, …) ≡ q
    fn strip_ones(&mut self, p: TmId, q: TmId) -> R<W> {
        if p == q {
            return Ok(None);
        }
        let mut args: Vec<TmId> = match self.ck.st.tmd(p).clone() {
            Tm::Coh(h, a) if h == self.ck.canon["comp0"] && a[4] == q => vec![a[2]],
            Tm::MM(Mm::Comp, a) if a[0] == q => a[1..].to_vec(),
            _ => return Err(format!("internal: {} is not {} at identities", self.ck.pp(p), self.ck.pp(q))),
        };
        let mut acc = None;
        for i in 0..args.len() {
            if self.ck.is_slot(args[i]) {
                continue;
            }
            // S⟨1⟩ ≡ 1 by (con-β)
            if let Some((c, cty, one)) = read(self.ck, args[i])? {
                let b = c.beta(self.ck, cty, one);
                let (pre, post) = (args[..i].to_vec(), args[i + 1..].to_vec());
                let w = self.cong(Some(b), &mut |ck, y| app(ck, q, &[&pre[..], &[y], &post[..]].concat()))?;
                acc = self.cat(acc, w)?;
                args[i] = one;
            }
        }
        let u = self.unit_args(q, &args)?;
        self.cat(acc, u)
    }

    /// q ∘ (1 or an empty slot, …) ≡ q
    fn unit_args(&mut self, q: TmId, args: &[TmId]) -> R<W> {
        let ids: Vec<bool> = args.iter().map(|&a| !self.ck.is_slot(a)).collect();
        let (ins, _) = self.io(q)?;
        let t = Tr::Node(q, ins.into_iter().map(Tr::Leaf).collect());
        let tag = format!("ones{}_", ids.iter().map(|&b| if b { '1' } else { '0' }).collect::<String>());
        self.coh(&tag, &t, &mut |ck, t| {
            let Tr::Node(q, ch) = t else { return Err("internal: ones".into()) };
            let mut l = vec![];
            for (c, &one) in ch.iter().zip(&ids) {
                let Tr::Leaf(x) = c else { return Err("internal: ones".into()) };
                l.push(if one { ck.id(*x)? } else { ck.slot(*x)? });
            }
            Ok((app(ck, *q, &l)?, *q))
        }, 0)
    }

    // ---------------------------------------------------------------
    // last structures and function objects

    /// A leg υ_e, or an evaluation, at values. The value number i is a
    /// closure, a point of the last structure or of the function object.
    fn observe(&mut self, f: TmId, i: usize, vals: Vec<V>) -> R<(V, W)> {
        let V::App(g, qs) = vals[i].clone() else { return Err("internal: a slot at a last structure".into()) };
        let mut parts = vec![];
        for (j, x) in self.io(f)?.0.into_iter().enumerate() {
            parts.push(if j == i { g } else { self.ck.slot(x)? });
        }
        let flat: Vec<V> = [&vals[..i], &qs[..], &vals[i + 1..]].concat();
        let a = self.assoc(f, &parts, &flat)?;
        let a = self.sym(a)?; // f(…, g(q⃗), …) ≡ (f ∘ g)(…, q⃗, …)
        let fg = app(self.ck, f, &parts)?;
        let (c, r) = match self.ck.st.tmd(g).clone() {
            Tm::MM(Mm::CutC(row), s) => {
                self.step("β of a function object");
                (self.ck.st.tm(Tm::Res(ResK::Cell(row), vec![s[0]])), s[0])
            }
            Tm::Sg(SgK::Lift(_), b, sg) => {
                if !self.ck.sig_entries(b)?.0 {
                    // [σ](n) of a first structure, for n that is no operation:
                    // it waits for a variable
                    return Err(format!("{}{} at {}", STUCK, self.ck.pp(f), self.ck.pp(g)));
                }
                let Tm::Sg(SgK::Up(e), b2, _) = self.ck.st.tmd(f).clone() else { return Err("internal: a leg".into()) };
                if b != b2 {
                    return Err("internal: a leg of another structure".into());
                }
                // (S⃗(1) ; σ_e)⟨[σ]⟩ ≡ S⃗([σ]) ; υ_e
                let le = self.ck.st.tm(Tm::Sg(SgK::Lift(e), b, sg));
                let (l, r) = self.sides(le)?;
                if r != fg {
                    return Err(format!("{}a leg from X.N, {}", STUCK, self.ck.pp(f)));
                }
                self.step("β of a last structure");
                (self.ck.esym1(le)?, l)
            }
            _ if self.total_abs(g)?.is_some() => {
                // |w.i| ≡ (m, f, c) by w.j
                let (_, j) = self.total_abs(g)?.unwrap();
                self.step("point of the total object of a value");
                let c = self.cong(Some(j), &mut |ck, y| {
                    let ps: Vec<TmId> = parts.iter().enumerate().map(|(k, &x)| if k == i { y } else { x }).collect();
                    app(ck, f, &ps)
                })?.unwrap();
                (c, self.sides(c)?.1)
            }
            _ => match read(self.ck, g)? {
                Some((c, cty, p)) => {
                    self.step("(con) moved past a leg");
                    self.push_leg(&c, cty, p, f, i)?
                }
                None => return Err(format!("{}{} at {}", STUCK, self.ck.pp(f), self.ck.pp(g))),
            },
        };
        let ts = flat.iter().map(|v| self.arg(v)).collect::<R<Vec<_>>>()?;
        let w = self.cong(Some(c), &mut |ck, y| app(ck, y, &ts))?;
        let w = self.cat(a, w)?;
        self.then(w, r, flat)
    }

    /// f ∘ (…, p⦃e⦄, …) ≡ (f₀ ∘ (…, p, …))⦃e⦄ for a leg or an evaluation f of
    /// the target of C, with f₀ the one at δ
    fn push_leg(&mut self, c: &Ctr, cty: TyId, p: TmId, f: TmId, i: usize) -> R<(TmId, TmId)> {
        let fd = self.ck.st.tmd(f).clone();
        // the leg at an endpoint, and the composite with a point x there
        let leg = |ck: &mut Checker, t: TyId| -> R<TmId> {
            let (_, out) = ck.op_parts(t).ok_or("internal: push_leg")?;
            Ok(match (&fd, ck.st.tmd(out).clone()) {
                (Tm::Sg(SgK::Up(e), _, _), Tm::Sg(SgK::Car(_), b, _)) => ck.st.tm(Tm::Sg(SgK::Up(*e), b, vec![])),
                (Tm::MM(Mm::EvL, _), Tm::MM(Mm::LRes, a)) => ck.st.tm(Tm::MM(Mm::EvL, vec![a[0], a[1]])),
                (Tm::MM(Mm::EvR, _), Tm::MM(Mm::RRes, a)) => ck.st.tm(Tm::MM(Mm::EvR, vec![a[1], a[0]])),
                _ => return Err("internal: push_leg, the target of C".into()),
            })
        };
        let put = |ck: &mut Checker, l: TmId, x: TmId| -> R<TmId> {
            let t = ck.infer(l)?;
            let (ins, _) = ck.op_parts(t).ok_or("internal: push_leg")?;
            let mut a = vec![];
            for (j, y) in ins.into_iter().enumerate() {
                a.push(if j == i { x } else { ck.slot(y)? });
            }
            app(ck, l, &a)
        };
        let d = c.start(self.ck)?;
        let t0 = self.ck.st.open_ty(cty, &d);
        let l0 = leg(self.ck, t0)?;
        let q = put(self.ck, l0, p)?;
        let mut same = true;
        let cty2 = c.family(self.ck, &mut |ck, g, e| {
            let t = ck.st.open_ty(cty, e);
            let l = leg(ck, t)?;
            let x = g.mk(ck, cty, p);
            let r = put(ck, l, x)?;
            let ty = ck.infer(r)?;
            let vs: Vec<VarId> = e.iter().filter_map(|&x| if let Tm::Var(v) = ck.st.tmd(x) { Some(*v) } else { None }).collect();
            if let Some((ins, _)) = ck.op_parts(ty) {
                same &= !ins.iter().any(|&x| ck.st.mentions_var(x, &vs));
            }
            Ok(ty)
        })?;
        if !same && !matches!(c, Ctr::Pt { .. }) {
            return Err(format!("{}(con) at a function object whose input depends on the endpoint", STUCK));
        }
        let b1 = c.beta(self.ck, cty, p);
        let b1 = self.cong(Some(b1), &mut |ck, y| put(ck, l0, y))?;
        let b2 = c.beta(self.ck, cty2, q);
        let b2 = self.sym(Some(b2))?;
        let base = self.cat(b1, b2)?.unwrap();
        let w = c.carry(self.ck, base, &mut |ck, g, e| {
            let t = ck.st.open_ty(cty, e);
            let l = leg(ck, t)?;
            let x = g.mk(ck, cty, p);
            Ok((put(ck, l, x)?, g.mk(ck, cty2, q)))
        })?;
        Ok((w, c.mk(self.ck, cty2, q)))
    }

    // ---------------------------------------------------------------
    // (con)

    /// p⦃e⦄ at values, for p a map and C a type of maps. First the arguments
    /// go inside, p⦃e⦄(v⃗) ≡ (p(v⃗))⦃e⦄, and p(v⃗) is evaluated. What is left is
    /// x⦃e⦄ for a value x, by cases on the target of C.
    fn run_con(&mut self, f: TmId, vals: Vec<V>) -> R<(V, W)> {
        let (c, cty, p) = read(self.ck, f)?.ok_or_else(|| format!("{}{}", STUCK, self.ck.pp(f)))?;
        let ts = vals.iter().map(|v| self.arg(v)).collect::<R<Vec<_>>>()?;
        self.step("(con)");
        // C with the inputs of the arguments
        let mut same = true;
        let cty2 = c.family(self.ck, &mut |ck, g, e| {
            let vs: Vec<VarId> = e.iter().filter_map(|&x| if let Tm::Var(v) = ck.st.tmd(x) { Some(*v) } else { None }).collect();
            let t = ck.st.open_ty(cty, e);
            let (ins, _) = ck.op_parts(t).ok_or("internal: (con) at a map")?;
            if ins.iter().any(|&x| ck.st.mentions_var(x, &vs)) {
                same = false;
                return Ok(t);
            }
            let x = g.mk(ck, cty, p);
            let r = app(ck, x, &ts)?;
            ck.infer(r)
        })?;
        if !same {
            self.step("(con) moved past an input");
            let (w, g) = self.pull_inputs(&c, cty, p)?;
            return self.replace(w, g, vals);
        }
        let q = app(self.ck, p, &ts)?;
        let mut acc = None;
        if q != p {
            let b1 = c.beta(self.ck, cty, p);
            let b1 = self.cong(Some(b1), &mut |ck, y| app(ck, y, &ts))?;
            let b2 = c.beta(self.ck, cty2, q);
            let b2 = self.sym(Some(b2))?;
            let base = self.cat(b1, b2)?.unwrap();
            acc = Some(c.carry(self.ck, base, &mut |ck, g, _| {
                let x = g.mk(ck, cty, p);
                Ok((app(ck, x, &ts)?, g.mk(ck, cty2, q)))
            })?);
        }
        let (x, w) = self.run(p, vals)?;
        let w = self.cong(w, &mut |ck, y| Ok(c.mk(ck, cty2, y)))?;
        let acc = self.cat(acc, w)?;
        let (v, w) = self.con_value(&c, cty2, &x)?;
        Ok((v, self.cat(acc, w)?))
    }

    /// p⦃y, c⦄ ≡ (p ∘ (…, tᵢ, …))⦃y, c⦄ where C has the inputs Fᵢ(y), and
    /// tᵢ : Fᵢ(y) ▸ Fᵢ(u) is the identity contracted back along c. On the right
    /// the inputs are fixed.
    fn pull_inputs(&mut self, c: &Ctr, cty: TyId, p: TmId) -> R<(TmId, TmId)> {
        let Ctr::Pt { flip, u, .. } = c else {
            return Err(format!("{}(con) at a type of maps whose input depends on the endpoint", STUCK));
        };
        let (flip, u) = (*flip, *u);
        // the inputs and the output of C at an endpoint
        let parts = |ck: &mut Checker, e: &[TmId]| -> R<(Vec<TmId>, TmId)> {
            let t = ck.st.open_ty(cty, e);
            ck.op_parts(t).ok_or_else(|| "internal: pull_inputs".to_string())
        };
        let vs = c.gens(self.ck)?;
        let e: Vec<TmId> = vs.iter().map(|&v| self.ck.st.var(v)).collect();
        let (ins, _) = parts(self.ck, &e)?;
        let mut dep = vec![];
        for &x in &ins {
            if self.ck.st.mentions_var(x, &vs[1..]) {
                return Err(format!("{}(con) at a type of maps whose input depends on the cell", STUCK));
            }
            dep.push(self.ck.st.mentions_var(x, &vs[..1]));
        }
        // the back maps at (y, c), and p after them
        let back = |ck: &mut Checker, y: TmId, k: TmId| -> R<Vec<TmId>> {
            let (ins, _) = parts(ck, &[y, k])?;
            let ctr = Ctr::Pt { flip: !flip, u: y, y: u, c: k };
            let mut out = vec![];
            for (i, &x) in ins.iter().enumerate() {
                if !dep[i] {
                    out.push(ck.slot(x)?);
                    continue;
                }
                let one = ck.id(x)?;
                let fam = ctr.family(ck, &mut |ck, _, e| {
                    let (j, _) = parts(ck, &[e[0], k])?;
                    Ok(ck.st.multi(vec![x], j[i]))
                })?;
                out.push(ctr.mk(ck, fam, one));
            }
            Ok(out)
        };
        let rhs = |ck: &mut Checker, g: &Ctr, e: &[TmId]| -> R<(TyId, TmId, TmId)> {
            let (ins, _) = parts(ck, e)?;
            let fam = g.family(ck, &mut |ck, _, e2| {
                let (_, o) = parts(ck, e2)?;
                Ok(ck.st.multi(ins.clone(), o))
            })?;
            let b = back(ck, e[0], e[1])?;
            let q = app(ck, p, &b)?;
            Ok((fam, q, g.mk(ck, fam, q)))
        };
        // at the point: both are p
        let d = c.start(self.ck)?;
        let at = c.at(&d);
        let (fam, q, _) = rhs(self.ck, &at, &d)?;
        let mut acc = Some(c.beta(self.ck, cty, p));
        let mut r = Some(at.beta(self.ck, fam, q));
        let mut args = back(self.ck, d[0], d[1])?;
        for i in 0..args.len() {
            if !dep[i] {
                continue;
            }
            let (k, f, one) = read(self.ck, args[i])?.ok_or("internal: pull_inputs")?;
            let b = k.beta(self.ck, f, one);
            let (pre, post) = (args[..i].to_vec(), args[i + 1..].to_vec());
            let w = self.cong(Some(b), &mut |ck, y| app(ck, p, &[&pre[..], &[y], &post[..]].concat()))?;
            r = self.cat(r, w)?;
            args[i] = one;
        }
        let w = self.unit_args(p, &args)?;
        r = self.cat(r, w)?;
        let r = self.sym(r)?;
        acc = self.cat(acc, r)?;
        let w = c.carry(self.ck, acc.unwrap(), &mut |ck, g, e| Ok((g.mk(ck, cty, p), rhs(ck, g, e)?.2)))?;
        let (_, g) = self.sides(w)?;
        Ok((w, g))
    }

    /// x⦃e⦄ for a value x
    fn con_value(&mut self, c: &Ctr, cty: TyId, x: &V) -> R<(V, W)> {
        let xt = self.tm(x)?;
        // the target of C at generic endpoints
        let vs = c.gens(self.ck)?;
        let e: Vec<TmId> = vs.iter().map(|&v| self.ck.st.var(v)).collect();
        let t = self.ck.st.open_ty(cty, &e);
        let (_, out) = self.ck.op_parts(t).ok_or("internal: (con) at a map")?;
        if !self.ck.st.mentions_var(out, &vs) {
            // C is constant: x⦃e⦄ ≡ x
            let base = c.beta(self.ck, cty, xt);
            let w = c.carry(self.ck, base, &mut |ck, g, _| Ok((g.mk(ck, cty, xt), xt)))?;
            return Ok((x.clone(), Some(w)));
        }
        match self.ck.st.tmd(out).clone() {
            // a carrier: x⟨h⟩ ≡ h_X(x)
            Tm::Var(_) => {
                if let Ctr::Pt { flip, u, c: k, .. } = c {
                    // the end of a cell between objects: x⦃y, c⦄ ≡ |c|(x)
                    if out != e[0] {
                        return Err("internal: an unknown object".into());
                    }
                    let along = |ck: &mut Checker, k: TmId| along(ck, k, *flip);
                    let d = c.start(self.ck)?;
                    let m0 = along(self.ck, d[1])?;
                    // |refl| ≡ 1 is a coherence, and 1(x) ≡ x
                    let h = self.ck.cone_gen_head(if *flip { "canon_abs_refl_o" } else { "canon_abs_refl" }, &mut |ck, g| {
                        let star = ck.st.star;
                        let z = g.v(ck, "x", star);
                        let r = ck.refl(z)?;
                        let m = along(ck, r)?;
                        let i = ck.id(z)?;
                        let t = ck.mapt(z, z);
                        Ok(ck.eqt(t, m, i))
                    })?;
                    let b = self.ck.coh_at(h, vec![*u])?;
                    if self.sides(b)?.0 != m0 {
                        return Err("internal: |refl|".into());
                    }
                    let b = self.cong(Some(b), &mut |ck, m| app(ck, m, &[xt]))?;
                    let l = self.lid(xt)?;
                    let b = self.cat(b, l)?;
                    let b = self.sym(b)?;
                    let b0 = c.beta(self.ck, cty, xt);
                    let base = self.cat(Some(b0), b)?.unwrap();
                    let w = c.carry(self.ck, base, &mut |ck, g, e| {
                        let m = along(ck, e[1])?;
                        Ok((g.mk(ck, cty, xt), app(ck, m, &[xt])?))
                    })?;
                    let m = along(self.ck, *k)?;
                    return self.then_at(w, m, x);
                }
                let Ctr::Mor { sg, h, .. } = c else { return Err(format!("{}(con) at (lift) at an object that varies", STUCK)) };
                let i = e[..sg.len()].iter().position(|&y| y == out).ok_or("internal: a carrier")?;
                let w = self.at_carrier(c, cty, xt, i)?;
                self.then_at(w, h[i], x)
            }
            // a last structure or a function object: a closure
            Tm::Sg(SgK::Car(_), b, _) if self.ck.sig_entries(b)?.0 => Ok((V::App(c.mk(self.ck, cty, xt), vec![]), None)),
            Tm::MM(Mm::LRes, _) | Tm::MM(Mm::RRes, _) => Ok((V::App(c.mk(self.ck, cty, xt), vec![]), None)),
            // a first structure, or ⊗: x = υ_e(x⃗), and (con) goes to the x⃗
            Tm::Sg(SgK::Car(_), _, _) | Tm::MM(Mm::Tensor, _) => self.push_op(c, cty, x),
            _ => Err(format!("{}(con) at the target {}", STUCK, self.ck.pp(out))),
        }
    }

    /// (υ_e(x⃗))⦃e⦄ ≡ υ_e(x⃗⦃e⦄)
    fn push_op(&mut self, c: &Ctr, cty: TyId, x: &V) -> R<(V, W)> {
        let V::App(op, xs) = x else { return Err("internal: push_op".into()) };
        let od = self.ck.st.tmd(*op).clone();
        if !matches!(od, Tm::Sg(SgK::Up(_), ..) | Tm::MM(Mm::Pair, _)) {
            return Err(format!("{}(con) at a point without an operation", STUCK));
        }
        let xt = self.tm(x)?;
        self.step("(con) moved past an operation");
        // the operation at an endpoint
        let oper = |ck: &mut Checker, t: TyId| -> R<TmId> {
            let (_, out) = ck.op_parts(t).ok_or("internal: push_op")?;
            Ok(match (&od, ck.st.tmd(out).clone()) {
                (Tm::Sg(SgK::Up(e), _, _), Tm::Sg(SgK::Car(_), b, _)) => ck.st.tm(Tm::Sg(SgK::Up(*e), b, vec![])),
                (Tm::MM(Mm::Pair, _), Tm::MM(Mm::Tensor, a)) => ck.st.tm(Tm::MM(Mm::Pair, a)),
                _ => return Err("internal: push_op, the target of C".into()),
            })
        };
        // the arguments: their terms, and the family each lies in
        let ts = xs.iter().map(|v| self.arg(v)).collect::<R<Vec<_>>>()?;
        let mut fams: Vec<Option<TyId>> = vec![];
        for (i, &a) in ts.iter().enumerate() {
            if self.ck.is_slot(a) {
                fams.push(None);
                continue;
            }
            let (srcs, _) = self.io(a)?;
            let mut dep = false;
            let fam = c.family(self.ck, &mut |ck, _, e| {
                let vs: Vec<VarId> = e.iter().filter_map(|&x| if let Tm::Var(v) = ck.st.tmd(x) { Some(*v) } else { None }).collect();
                let t = ck.st.open_ty(cty, e);
                let o = oper(ck, t)?;
                let to = ck.infer(o)?;
                let (ins, _) = ck.op_parts(to).ok_or("internal: push_op")?;
                dep = ck.st.mentions_var(ins[i], &vs);
                Ok(ck.st.multi(srcs.clone(), ins[i]))
            })?;
            fams.push(dep.then_some(fam));
        }
        let d = c.start(self.ck)?;
        let t0 = self.ck.st.open_ty(cty, &d);
        let o0 = oper(self.ck, t0)?;
        if o0 != *op {
            return Err(format!("{}(con) at a point without an operation", STUCK));
        }
        let mut base = Some(c.beta(self.ck, cty, xt));
        let mut cur = ts.clone();
        for i in 0..ts.len() {
            let Some(fam) = fams[i] else { continue };
            let b = c.beta(self.ck, fam, ts[i]);
            let b = self.sym(Some(b))?;
            let (pre, post) = (cur[..i].to_vec(), cur[i + 1..].to_vec());
            let w = self.cong(b, &mut |ck, y| app(ck, o0, &[&pre[..], &[y], &post[..]].concat()))?;
            base = self.cat(base, w)?;
            let g = c.at(&d);
            cur[i] = g.mk(self.ck, fam, ts[i]);
        }
        let side = |ck: &mut Checker, g: &Ctr, e: &[TmId]| -> R<(TmId, Vec<TmId>)> {
            let t = ck.st.open_ty(cty, e);
            let o = oper(ck, t)?;
            let a = ts.iter().zip(&fams).map(|(&t, f)| match f { Some(f) => g.mk(ck, *f, t), None => t }).collect();
            Ok((o, a))
        };
        let mut acc = Some(c.carry(self.ck, base.unwrap(), &mut |ck, g, e| {
            let (o, a) = side(ck, g, e)?;
            Ok((g.mk(ck, cty, xt), app(ck, o, &a)?))
        })?);
        let end = c.end();
        let (o, mut args) = side(self.ck, c, &end)?;
        // and the arguments are evaluated
        let mut out = vec![];
        for i in 0..xs.len() {
            let Some(fam) = fams[i] else {
                out.push(xs[i].clone());
                continue;
            };
            let (v, w) = self.con_value(c, fam, &xs[i])?;
            let old = args[i];
            let w = self.cong_arg(o, &args, i, old, &v, w)?;
            acc = self.cat(acc, w)?;
            args[i] = self.arg(&v)?;
            out.push(v);
        }
        Ok((V::App(o, out), acc))
    }

    /// a head of `con`: J[τ, y, c], with J_β, is p⦃y, c⦄
    fn run_prim(&mut self, f: TmId, o: OpqId, a: &[TmId], vals: Vec<V>) -> R<(V, W)> {
        let (w, g) = self.prim_con(f, o, a)?;
        self.replace(w, g, vals)
    }

    /// J[τ, y, c] ≡ p⦃y, c⦄
    pub(super) fn prim_con(&mut self, f: TmId, o: OpqId, a: &[TmId]) -> R<(TmId, TmId)> {
        let d = self.ck.st.opqs[o as usize].clone();
        if !d.prim {
            return Err("internal: an opaque definition is left".into());
        }
        let bn = format!("{}_beta", d.name);
        let n = a.len();
        let cands: Vec<OpqId> = (0..self.ck.st.opqs.len()).rev().filter(|&i| self.ck.st.opqs[i].name == bn && self.ck.st.opqs[i].prim).map(|i| i as OpqId).collect();
        for b in cands {
            // J_β : J[Γ, u, refl u] ≡ p, over Γ
            if self.ck.st.ctxs.get(self.ck.st.opqs[b as usize].ctx).len() + 2 != n {
                continue;
            }
            let bt = self.ck.st.tm(Tm::Opq(b, a[..n - 2].to_vec()));
            let Ok((l, p)) = self.sides(bt) else { continue };
            let Tm::Opq(o2, la) = self.ck.st.tmd(l).clone() else { continue };
            if o2 != o {
                continue;
            }
            let (u, y, c) = (la[n - 2], a[n - 2], a[n - 1]);
            // the direction of c is in the declaration: u and y may be equal here
            let Some(&(_, t)) = self.ck.con_terms.get(&o).as_ref() else { return Err("internal: con".into()) };
            let Tm::Res(ResK::Pt(flip, _), _) = *self.ck.st.tmd(*t) else { return Err("internal: con".into()) };
            let ctr = Ctr::Pt { flip, u, y, c };
            let head = |ck: &mut Checker, e: &[TmId]| ck.st.tm(Tm::Opq(o, [&a[..n - 2], e].concat()));
            let cty = ctr.family(self.ck, &mut |ck, _, e| {
                let t = head(ck, e);
                ck.infer(t)
            })?;
            let pb = ctr.beta(self.ck, cty, p);
            let between_maps = match sides(self.ck, p) { Ok((s, _)) => ends(self.ck, s).is_ok(), _ => false };
            let base = if between_maps {
                let pb = sy3(self.ck, pb)?;
                tr3(self.ck, bt, pb)?
            } else {
                let pb = self.sym(Some(pb))?;
                self.cat(Some(bt), pb)?.unwrap()
            };
            let w = ctr.carry(self.ck, base, &mut |ck, g, e| Ok((head(ck, e), g.mk(ck, cty, p))))?;
            let g = ctr.mk(self.ck, cty, p);
            return Ok((w, g));
        }
        Err(format!("{}{}", STUCK, self.ck.pp(f)))
    }

    // ---------------------------------------------------------------
    // (arrow)

    /// [p, q, r] at values: the input I has the value 0 or 1
    fn run_arrow(&mut self, bi: StructureId, a: &[TmId], vals: Vec<V>) -> R<(V, W)> {
        let (_, _, k, _, _) = self.ck.arrow_parts(a[0], a[1], a[2])?;
        let k = k as usize;
        let V::App(x, _) = vals[k].clone() else { return Err("internal: a slot at I".into()) };
        let Tm::Sg(SgK::Up(e @ (1 | 2)), b2, _) = self.ck.st.tmd(x).clone() else { return Err(format!("{}a point of I", STUCK)) };
        if b2 != bi {
            return Err(format!("{}a point of I", STUCK));
        }
        let c = self.ck.st.tm(Tm::Sg(SgK::ArrL, bi, a.to_vec()));
        let mut parts = vec![];
        for (j, y) in self.io(c)?.0.into_iter().enumerate() {
            parts.push(if j == k { x } else { self.ck.slot(y)? });
        }
        let rest: Vec<V> = [&vals[..k], &vals[k + 1..]].concat();
        let w = self.assoc(c, &parts, &rest)?;
        let w = self.sym(w)?;
        let kk = self.ck.st.tm(Tm::Sg(if e == 1 { SgK::ArrK0 } else { SgK::ArrK1 }, bi, a.to_vec()));
        self.step("β of the free arrow");
        let ts = rest.iter().map(|v| self.arg(v)).collect::<R<Vec<_>>>()?;
        let c = self.cong(Some(kk), &mut |ck, y| app(ck, y, &ts))?;
        let w = self.cat(w, c)?;
        self.then(w, a[e as usize - 1], rest)
    }
}

/// The value needs its inputs ⊤ to be discarded, which works for a point
/// without inputs.
pub const NEEDS_NULLARY: &str = "an input ⊤ is discarded";

/// (⊤, …, ⊤ ▸ A) or ( ▸ A)
pub fn is_point_type(ck: &mut Checker, ty: TyId) -> bool {
    let top = ck.top_obj();
    ty != ck.st.star && ck.op_parts(ty).is_some_and(|(i, _)| i.iter().all(|&x| x == top))
}

/// f at arguments; f itself if they are all empty slots
pub fn app(ck: &mut Checker, f: TmId, a: &[TmId]) -> R<TmId> {
    if a.is_empty() {
        return Ok(f);
    }
    ck.mcomp_canon([&[f], a].concat())
}

/// the term of a tree with each node applied to its children; a leaf is a slot
fn flat(ck: &mut Checker, t: &Tr) -> R<TmId> {
    match t {
        Tr::Leaf(x) => ck.slot(*x),
        Tr::Node(f, ch) => {
            let a = ch.iter().map(|c| flat(ck, c)).collect::<R<Vec<_>>>()?;
            app(ck, *f, &a)
        }
    }
}

fn shape(t: &Tr) -> String {
    match t {
        Tr::Leaf(_) => "x".into(),
        Tr::Node(_, ch) => format!("({})", ch.iter().map(shape).collect::<String>()),
    }
}

/// the generic tree of the same shape, and its object
fn generic(ck: &mut Checker, g: &mut Gen, t: &Tr) -> R<(Tr, TmId)> {
    let star = ck.st.star;
    match t {
        Tr::Leaf(_) => {
            let x = g.v(ck, "x", star);
            Ok((Tr::Leaf(x), x))
        }
        Tr::Node(_, ch) => {
            let (mut cs, mut ins) = (vec![], vec![]);
            for c in ch {
                let (c, x) = generic(ck, g, c)?;
                cs.push(c);
                ins.push(x);
            }
            let z = g.v(ck, "z", star);
            let ty = ck.st.multi(ins, z);
            let f = g.v(ck, "f", ty);
            Ok((Tr::Node(f, cs), z))
        }
    }
}

/// A composite of the given maps, each used at most once, with these inputs
/// and this output. Some(None) is the identity.
fn build(ck: &mut Checker, maps: &[(Vec<TmId>, TmId, TmId)], used: &mut Vec<bool>, out: TmId, ins: &[TmId]) -> R<Option<Option<TmId>>> {
    if ins == [out] {
        return Ok(Some(None));
    }
    for i in 0..maps.len() {
        if used[i] || maps[i].1 != out {
            continue;
        }
        used[i] = true;
        if let Some(args) = split(ck, maps, used, &maps[i].0, ins)? {
            return Ok(Some(Some(app(ck, maps[i].2, &args)?)));
        }
        used[i] = false;
    }
    Ok(None)
}

/// arguments for the outputs `outs` that together have the inputs `ins`
fn split(ck: &mut Checker, maps: &[(Vec<TmId>, TmId, TmId)], used: &mut Vec<bool>, outs: &[TmId], ins: &[TmId]) -> R<Option<Vec<TmId>>> {
    let Some((&o, rest)) = outs.split_first() else { return Ok(ins.is_empty().then(Vec::new)) };
    for k in 0..=ins.len() {
        let save = used.clone();
        if let Some(t) = build(ck, maps, used, o, &ins[..k])? {
            if let Some(mut more) = split(ck, maps, used, rest, &ins[k..])? {
                let a = match t { Some(t) => t, None => ck.slot(o)? };
                more.insert(0, a);
                return Ok(Some(more));
            }
        }
        *used = save;
    }
    Ok(None)
}
