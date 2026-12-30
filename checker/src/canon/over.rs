//! Points of a structure over ⋆ (notes/canonicity-algorithm.md §8.7): the
//! total object E of a family over a glued base X, its map p : E → X, and the
//! equivalences w.i : W ≡ Pb(p, d) of its values.
//!
//! The one step that is not a β rule is |w.i⁻¹| at a point (e, s, g) of
//! Pb(p, d), where g : e ; p ≡ s ; d is a closed cell of the base. g is
//! written as a word: first the cell w′.c of the value that e lies in, then
//! letters r^±1 with a value over them, and cells that move s. The point is
//! then z ; |w′.i| ; |e₀^±1| ; … with one |e₀^±1| for each letter. The lemmas
//! are in over.ktt, and the words in word.rs.

use super::cell::{round, split, swap};
use super::con::{Ctr, R};
use super::point::{app, Pts, STUCK, V};
use super::word::*;
use crate::check::Checker;
use crate::syntax::*;

type W = Option<TmId>;

/// what an entry of a signature over ⋆ is
pub enum Role {
    /// an operation: a map given by the signature
    Op,
    /// p of a family
    P,
    /// the map m of a value (m, c, i, j) at an operation; the part of m
    M(u32),
    /// the equivalence i of a value
    I,
    Other,
}

/// an object Pb(p, d)
#[derive(Clone, Copy, PartialEq, Eq)]
struct Pb {
    e: TmId,
    s: TmId,
    x: TmId,
    p: TmId,
    d: TmId,
}

/// a cell between maps that is no coherence, whiskered by words
#[derive(Clone, PartialEq, Eq)]
pub struct Atom {
    pre: Vec<TmId>,
    cell: TmId,
    inv: bool,
    post: Vec<TmId>,
}

/// a point (e, s, g) of Pb(p, d), with pi : it ≡ t
struct St {
    pb: Pb,
    s: TmId,
    g: TmId,
    t: TmId,
    pi: TmId,
}

fn no<T>(ck: &Checker, what: &str, t: TmId) -> R<T> {
    Err(format!("{}{} {}", STUCK, what, ck.pp(t)))
}

/// u ≡ v for maps u, v with one input
pub fn is_cell_type(ck: &Checker, t: TyId) -> bool {
    let Ty::Eqv(m, ..) = ck.st.tyd(t) else { return false };
    matches!(ck.st.tyd(*m), Ty::Arr(b, ..) if *b == ck.st.star)
}

/// the maps of a composite, in order
fn maps(ck: &mut Checker, t: TmId) -> R<Vec<TmId>> {
    let mut w = Wd::default();
    w.read(ck, t)?;
    Ok(w.maps)
}

pub(super) fn flat_b(n: usize) -> B {
    (0..n).map(B::L).reduce(c).unwrap_or(B::I(0))
}
/// u ≡ the same composite bracketed to the left
fn cast(ck: &mut Checker, u: TmId) -> R<TmId> {
    let mut w = Wd::default();
    let b = w.read(ck, u)?;
    let n = w.maps.len();
    w.pure(ck, &b, &flat_b(n))
}
/// the identity cell of a cell between maps
fn free_refl(ck: &mut Checker, g: TmId) -> R<TmId> {
    let (u, v) = sides(ck, g)?;
    let mut c = Par::new(ck, u)?;
    let (u, v) = (c.map(u), c.map(v));
    let g = c.add(g, Kind::Cell(u, v));
    c.coh(ck, "refl3".into(), &mut |_, l| Ok((l[g], l[g])))
}
/// (f ; g) ; h ≡ f ; (g ; h)
fn ase(ck: &mut Checker, f: TmId, g: TmId, h: TmId) -> R<TmId> {
    let ((x, y), (z, w)) = (ends(ck, f)?, ends(ck, h)?);
    lemma(ck, "over.ASE", &[x, y, z, w, f, g, h])
}
/// composite of two cells between cells
pub(super) fn tr3(ck: &mut Checker, a: TmId, b: TmId) -> R<TmId> {
    let ((x, y), (_, z)) = (sides(ck, a)?, sides(ck, b)?);
    let (u, v) = sides(ck, x)?;
    let mut c = Par::new(ck, u)?;
    let (u, v) = (c.map(u), c.map(v));
    let (x, y, z) = (c.add(x, Kind::Cell(u, v)), c.add(y, Kind::Cell(u, v)), c.add(z, Kind::Cell(u, v)));
    c.add(a, Kind::Cell2(x, y));
    c.add(b, Kind::Cell2(y, z));
    c.coh(ck, "tr3".into(), &mut |_, l| Ok((l[x], l[z])))
}
pub(super) fn sy3(ck: &mut Checker, a: TmId) -> R<TmId> {
    let (x, y) = sides(ck, a)?;
    let (u, v) = sides(ck, x)?;
    let mut c = Par::new(ck, u)?;
    let (u, v) = (c.map(u), c.map(v));
    let (x, y) = (c.add(x, Kind::Cell(u, v)), c.add(y, Kind::Cell(u, v)));
    c.add(a, Kind::Cell2(x, y));
    c.coh(ck, "sy3".into(), &mut |_, l| Ok((l[y], l[x])))
}

/// the cell of an atom, between composites bracketed to the left
fn flat_atom(ck: &mut Checker, a: &Atom) -> R<TmId> {
    let k = atom_cell(ck, a)?;
    let (u, v) = sides(ck, k)?;
    let (pu, pv) = (cast(ck, u)?, cast(ck, v)?);
    conj(ck, pu, k, pv)
}
fn atom_cell(ck: &mut Checker, a: &Atom) -> R<TmId> {
    let (p, q) = (line(ck, &a.pre)?, line(ck, &a.post)?);
    let x = dir(ck, a.cell, a.inv)?;
    at(ck, p, x, q)
}
/// φ⁻¹ ; (k ; ψ)
pub(super) fn conj(ck: &mut Checker, phi: TmId, k: TmId, psi: TmId) -> R<TmId> {
    let r = tr(ck, k, psi)?;
    let l = sy(ck, phi)?;
    tr(ck, l, r)
}
/// φ ; (k ; ψ⁻¹), or φ ; ψ⁻¹
pub(super) fn unconj(ck: &mut Checker, phi: TmId, k: Option<TmId>, psi: TmId) -> R<TmId> {
    let r = sy(ck, psi)?;
    let r = match k { Some(k) => tr(ck, k, r)?, None => r };
    tr(ck, phi, r)
}
/// the normal form of a cell u ≡ v: a pure coherence if there are no atoms
fn normal(ck: &mut Checker, u: TmId, atoms: &[Atom], v: TmId) -> R<TmId> {
    if atoms.is_empty() {
        return pure(ck, u, v);
    }
    let fs = atoms.iter().map(|a| flat_atom(ck, a)).collect::<R<Vec<_>>>()?;
    let f = fold(ck, fs[0], &fs[1..])?;
    let (pu, pv) = (cast(ck, u)?, cast(ck, v)?);
    unconj(ck, pu, Some(f), pv)
}

/// a context of parallel maps x → y and cells between them, for coherences
/// between composites of the cells
pub(super) struct Par {
    /// the leaves, and for each its kind
    pub(super) args: Vec<TmId>,
    pub(super) kinds: Vec<Kind>,
}
#[derive(Clone, Copy)]
pub(super) enum Kind {
    Obj,
    Map(usize, usize),
    /// a cell between two maps
    Cell(usize, usize),
    /// a cell between two cells
    Cell2(usize, usize),
}
impl Par {
    pub(super) fn new(ck: &mut Checker, f: TmId) -> R<Par> {
        let (x, y) = ends(ck, f)?;
        Ok(Par { args: vec![x, y], kinds: vec![Kind::Obj, Kind::Obj] })
    }
    pub(super) fn add(&mut self, t: TmId, k: Kind) -> usize {
        self.args.push(t);
        self.kinds.push(k);
        self.args.len() - 1
    }
    pub(super) fn map(&mut self, t: TmId) -> usize {
        self.add(t, Kind::Map(0, 1))
    }
    /// the type of the leaf i, over the leaves l
    pub(super) fn leaf(&self, ck: &mut Checker, l: &[TmId], i: usize) -> R<TyId> {
        Ok(match self.kinds[i] {
            Kind::Obj => ck.st.star,
            Kind::Map(x, y) => ck.mapt(l[x], l[y]),
            Kind::Cell(a, b) | Kind::Cell2(a, b) => {
                let t = ck.infer(l[a])?;
                ck.eqt(t, l[a], l[b])
            }
        })
    }
    pub(super) fn coh(&self, ck: &mut Checker, key: String, lr: &mut dyn FnMut(&mut Checker, &[TmId]) -> R<(TmId, TmId)>) -> R<TmId> {
        free(ck, key, &self.args, &mut |ck, l, i| {
            if i == self.args.len() {
                let (a, b) = lr(ck, l)?;
                let t = ck.infer(a)?;
                return Ok(ck.eqt(t, a, b));
            }
            Ok(match self.kinds[i] {
                Kind::Obj => ck.st.star,
                Kind::Map(x, y) => ck.mapt(l[x], l[y]),
                Kind::Cell(a, b) | Kind::Cell2(a, b) => {
                    let t = ck.infer(l[a])?;
                    ck.eqt(t, l[a], l[b])
                }
            })
        })
    }
}

/// kk ≡ φ ; (the atoms ; ψ⁻¹) from c1 : kk ≡ π ; (k ; π′⁻¹), r : k ≡ its
/// normal form with these atoms, and the triangles π ; φ₂ ≡ φ, π′ ; ψ₂ ≡ ψ
fn absorb(ck: &mut Checker, c1: TmId, [pi, pi2]: [TmId; 2], [wa, wb]: [TmId; 2], atoms: &[Atom], r: TmId) -> R<TmId> {
    let (kk, _) = sides(ck, c1)?;
    let (ua, ub) = sides(ck, kk)?;
    let (k2, val2) = sides(ck, r)?;
    let (u2, v2) = sides(ck, k2)?;
    // then k2 by its value
    let mut c = Par::new(ck, ua)?;
    let (a, b, a2, b2) = (c.map(ua), c.map(ub), c.map(u2), c.map(v2));
    let (p1, p2) = (c.add(pi, Kind::Cell(a, a2)), c.add(pi2, Kind::Cell(b, b2)));
    let (k, kv) = (c.add(k2, Kind::Cell(a2, b2)), c.add(val2, Kind::Cell(a2, b2)));
    c.add(r, Kind::Cell2(k, kv));
    let c2 = c.coh(ck, "inner".into(), &mut |ck, t| Ok((unconj(ck, t[p1], Some(t[k]), t[p2])?, unconj(ck, t[p1], Some(t[kv]), t[p2])?)))?;
    // and the pure cells together
    let (fa, fb) = (cast(ck, ua)?, cast(ck, ub)?);
    let c3 = if atoms.is_empty() {
        // π ; (pure ; π′⁻¹) ≡ φ ; ψ⁻¹
        let mut c = Par::new(ck, ua)?;
        let (fa2, fb2) = (cast(ck, u2)?, cast(ck, v2)?);
        let l = sides(ck, fa)?.1;
        let pp = pure_cast(ck, u2, v2)?; // pure(u2, v2) ≡ φ₂ ; ψ₂⁻¹
        let (a, b, a2, b2, l) = (c.map(ua), c.map(ub), c.map(u2), c.map(v2), c.map(l));
        let (p1, p2) = (c.add(pi, Kind::Cell(a, a2)), c.add(pi2, Kind::Cell(b, b2)));
        let (q1, q2) = (c.add(fa2, Kind::Cell(a2, l)), c.add(fb2, Kind::Cell(b2, l)));
        let (r1, r2) = (c.add(fa, Kind::Cell(a, l)), c.add(fb, Kind::Cell(b, l)));
        let v = c.add(val2, Kind::Cell(a2, b2));
        with_hyps(ck, &c, "outer pure".into(), &[wa, wb, pp], &mut |ck, t, i| {
            Ok(match i {
                0 => (tr(ck, t[p1], t[q1])?, t[r1]),
                1 => (tr(ck, t[p2], t[q2])?, t[r2]),
                2 => (t[v], unconj(ck, t[q1], None, t[q2])?),
                _ => (unconj(ck, t[p1], Some(t[v]), t[p2])?, unconj(ck, t[r1], None, t[r2])?),
            })
        })?
    } else {
        let fs = atoms.iter().map(|a| flat_atom(ck, a)).collect::<R<Vec<_>>>()?;
        let f = fold(ck, fs[0], &fs[1..])?;
        let mut c = Par::new(ck, ua)?;
        let (fa2, fb2) = (cast(ck, u2)?, cast(ck, v2)?);
        let (l, m) = sides(ck, f)?;
        let (a, b, a2, b2, l, m) = (c.map(ua), c.map(ub), c.map(u2), c.map(v2), c.map(l), c.map(m));
        let (p1, p2) = (c.add(pi, Kind::Cell(a, a2)), c.add(pi2, Kind::Cell(b, b2)));
        let (q1, q2) = (c.add(fa2, Kind::Cell(a2, l)), c.add(fb2, Kind::Cell(b2, m)));
        let (r1, r2) = (c.add(fa, Kind::Cell(a, l)), c.add(fb, Kind::Cell(b, m)));
        let f = c.add(f, Kind::Cell(l, m));
        with_hyps(ck, &c, "outer".into(), &[wa, wb], &mut |ck, t, i| {
            Ok(match i {
                0 => (tr(ck, t[p1], t[q1])?, t[r1]),
                1 => (tr(ck, t[p2], t[q2])?, t[r2]),
                _ => {
                    let v = unconj(ck, t[q1], Some(t[f]), t[q2])?;
                    (unconj(ck, t[p1], Some(v), t[p2])?, unconj(ck, t[r1], Some(t[f]), t[r2])?)
                }
            })
        })?
    };
    let w = tr3(ck, c1, c2)?;
    tr3(ck, w, c3)
}

/// a coherence over `c` and hypotheses between cells, given by their ends
pub(super) fn with_hyps(ck: &mut Checker, c: &Par, key: String, hyps: &[TmId], f: &mut dyn FnMut(&mut Checker, &[TmId], usize) -> R<(TmId, TmId)>) -> R<TmId> {
    let n = c.args.len();
    free(ck, key, &[&c.args[..], hyps].concat(), &mut |ck, l, i| {
        if i >= n {
            let (a, b) = f(ck, l, i - n)?;
            let t = ck.infer(a)?;
            return Ok(ck.eqt(t, a, b));
        }
        Ok(match c.kinds[i] {
            Kind::Obj => ck.st.star,
            Kind::Map(x, y) => ck.mapt(l[x], l[y]),
            Kind::Cell(a, b) | Kind::Cell2(a, b) => {
                let t = ck.infer(l[a])?;
                ck.eqt(t, l[a], l[b])
            }
        })
    })
}

/// pure(u, v) ≡ φ ; ψ⁻¹
fn pure_cast(ck: &mut Checker, u: TmId, v: TmId) -> R<TmId> {
    let (w, a, b) = same_word(ck, u, v)?;
    w.coh(ck, format!("pure cast {} {}", a.key(), b.key()), &mut |ck, w| {
        let (u, v) = (w.mk(ck, &a)?, w.mk(ck, &b)?);
        let (pu, pv) = (cast(ck, u)?, cast(ck, v)?);
        Ok((w.pure(ck, &a, &b)?, unconj(ck, pu, None, pv)?))
    })
}

/// pure(u, v) ; φ_v ≡ φ_u, where u and v are brackets a, b over the maps ms,
/// and φ is over the maps in these
fn coarse_tri(ck: &mut Checker, ms: &[TmId], a: &B, b: &B) -> R<TmId> {
    let mut wd = Wd::default();
    let bs = ms.iter().map(|&m| wd.read(ck, m)).collect::<R<Vec<_>>>()?;
    let key = format!("coarse tri {} {} {}", bs.iter().map(|b| b.key()).collect::<Vec<_>>().join(" "), a.key(), b.key());
    wd.coh(ck, key, &mut |ck, w| {
        let ms = bs.iter().map(|b| w.mk(ck, b)).collect::<R<Vec<_>>>()?;
        let w = Wd::of(ck, &ms)?;
        let (u, v) = (w.mk(ck, a)?, w.mk(ck, b)?);
        let (pu, pv) = (cast(ck, u)?, cast(ck, v)?);
        let p = w.pure(ck, a, b)?;
        Ok((tr(ck, p, pv)?, pu))
    })
}

/// π, π′ from π ; (k ; π′⁻¹), written with the heads of `tr` and `sy`
fn unconj_parts(ck: &mut Checker, t: TmId) -> R<(TmId, TmId)> {
    let bad = || "internal: a conjugate".to_string();
    let last = |ck: &Checker, t: TmId, k: usize| match ck.st.tmd(t) {
        Tm::Coh(_, a) if a.len() >= k => Ok(a[a.len() - k]),
        _ => Err(bad()),
    };
    // tr over (x y f g, c : f ≡ g, h, d : g ≡ h), sy over (x y f g, c)
    let r = last(ck, t, 1)?;
    let pi = last(ck, t, 3)?;
    let s = last(ck, r, 1)?;
    Ok((pi, last(ck, s, 1)?))
}

/// The maps at the two sides of a nested whiskering, from the leaves of the
/// words: pre ; ((p ; (a ; q)) ; post) and (pre·p) ; (a ; (q·post))
struct Nest {
    wd: Wd,
    /// brackets of the entries of pre, p, q, post
    bs: [Vec<B>; 4],
    /// the brackets of the middle map; a leaf for `nest`
    mid: B,
    /// the leaf before which the middle stands
    at: usize,
}
fn nest_word(ck: &mut Checker, pre: &[TmId], p: &[TmId], mid: TmId, q: &[TmId], post: &[TmId], fine: bool) -> R<Nest> {
    let mut wd = Wd::default();
    let go = |ck: &mut Checker, ms: &[TmId], wd: &mut Wd| ms.iter().map(|&m| wd.read(ck, m)).collect::<R<Vec<_>>>();
    let a = go(ck, pre, &mut wd)?;
    let b = go(ck, p, &mut wd)?;
    if wd.objs.is_empty() {
        let (x, _) = ends(ck, mid)?;
        wd.objs.push(x);
    }
    let at = wd.maps.len();
    let m = if fine {
        wd.read(ck, mid)?
    } else {
        let (_, y) = ends(ck, mid)?;
        wd.maps.push(mid);
        wd.objs.push(y);
        B::L(at)
    };
    let c = go(ck, q, &mut wd)?;
    let d = go(ck, post, &mut wd)?;
    Ok(Nest { wd, bs: [a, b, c, d], mid: m, at })
}
impl Nest {
    fn key(&self) -> String {
        let k = |v: &Vec<B>| v.iter().map(|b| b.key()).collect::<Vec<_>>().join(" ");
        format!("{}|{}|{}|{}|{}", k(&self.bs[0]), k(&self.bs[1]), self.mid.key(), k(&self.bs[2]), k(&self.bs[3]))
    }
    /// the whiskers as given, and those of the longer words
    fn whiskers(&self, ck: &mut Checker, w: &Wd) -> R<([Option<TmId>; 4], [Option<TmId>; 2])> {
        let mut ls = [None; 4];
        for (i, b) in self.bs.iter().enumerate() {
            let m = b.iter().map(|b| w.mk(ck, b)).collect::<R<Vec<_>>>()?;
            ls[i] = line(ck, &m)?;
        }
        let mut n = vec![];
        self.mid.leaves(&mut n);
        let p = line(ck, &w.maps[..self.at])?;
        let q = line(ck, &w.maps[self.at + n.len()..])?;
        Ok((ls, [p, q]))
    }
}
impl B {
    fn leaves(&self, out: &mut Vec<usize>) {
        match self {
            B::L(i) => out.push(*i),
            B::I(_) => {}
            B::C(a, b) => {
                a.leaves(out);
                b.leaves(out);
            }
        }
    }
}

/// pre ; ((p ; (x ; q)) ; post) ≡ π ; ((pre·p ; (x ; q·post)) ; π′⁻¹), for a
/// cell x, over the maps around it, its ends, and x
fn nest(ck: &mut Checker, pre: &[TmId], p: &[TmId], x: TmId, inv: bool, q: &[TmId], post: &[TmId]) -> R<TmId> {
    let (a, b) = sides(ck, x)?;
    let n = nest_word(ck, pre, p, a, q, post, false)?;
    let (no, nm) = (n.wd.objs.len(), n.wd.maps.len());
    let args = [&n.wd.objs[..], &n.wd.maps[..], &[b, x]].concat();
    free(ck, format!("nest {} {}", n.key(), inv), &args, &mut |ck, l, i| {
        if i < no {
            return Ok(ck.st.star);
        }
        if i < no + nm {
            return Ok(ck.mapt(l[i - no], l[i - no + 1]));
        }
        if i == no + nm {
            return Ok(ck.mapt(l[n.at], l[n.at + 1]));
        }
        let (a, b) = (l[no + n.at], l[no + nm]);
        if i == no + nm + 1 {
            let t = ck.infer(a)?;
            return Ok(ck.eqt(t, a, b));
        }
        let w = Wd { objs: l[..no].to_vec(), maps: l[no..no + nm].to_vec() };
        let (ls, big) = n.whiskers(ck, &w)?;
        let xd = dir(ck, l[no + nm + 1], inv)?;
        let k = at(ck, ls[1], xd, ls[2])?;
        let k = at(ck, ls[0], k, ls[3])?;
        let k2 = at(ck, big[0], xd, big[1])?;
        let ((u, v), (u2, v2)) = (sides(ck, k)?, sides(ck, k2)?);
        let (p1, p2) = (pure(ck, u, u2)?, pure(ck, v, v2)?);
        let r = unconj(ck, p1, Some(k2), p2)?;
        let t = ck.infer(k)?;
        Ok(ck.eqt(t, k, r))
    })
}

/// π ; φ₂ ≡ φ at the start of a nested whiskering, or at its end
#[allow(clippy::too_many_arguments)]
fn tri(ck: &mut Checker, pre: &[TmId], p: &[TmId], x: TmId, inv: bool, q: &[TmId], post: &[TmId], end: bool) -> R<TmId> {
    let (a, b) = sides(ck, x)?;
    let m = if end != inv { b } else { a };
    // the coherence π is stated over the word with m as one map
    let n = nest_word(ck, pre, p, m, q, post, true)?;
    n.wd.clone().coh(ck, format!("tri {}", n.key()), &mut |ck, w| {
        let m = w.mk(ck, &n.mid)?;
        let (ls, big) = n.whiskers(ck, w)?;
        let u = around(ck, ls[1], m, ls[2])?;
        let u = around(ck, ls[0], u, ls[3])?;
        let u2 = around(ck, big[0], m, big[1])?;
        // the word with m as one leaf
        let coarse = |ck: &mut Checker, wd: &mut Wd, first: &[Option<TmId>], second: &[Option<TmId>], whole: &dyn Fn(Vec<Option<B>>, B) -> B| -> R<B> {
            let mut out = vec![];
            for f in first {
                out.push(match f { Some(f) => Some(wd.read(ck, *f)?), None => None });
            }
            if wd.objs.is_empty() {
                let (x, _) = ends(ck, m)?;
                wd.objs.push(x);
            }
            let (_, y) = ends(ck, m)?;
            wd.maps.push(m);
            wd.objs.push(y);
            let l = B::L(wd.maps.len() - 1);
            for f in second {
                out.push(match f { Some(f) => Some(wd.read(ck, *f)?), None => None });
            }
            Ok(whole(out, l))
        };
        let wrap = |p: Option<B>, a: B, q: Option<B>| {
            let t = match q { Some(q) => c(a, q), None => a };
            match p { Some(p) => c(p, t), None => t }
        };
        let (mut w1, mut w2) = (Wd::default(), Wd::default());
        let b1 = coarse(ck, &mut w1, &[ls[0], ls[1]], &[ls[2], ls[3]], &|o, l| {
            let i = wrap(o[1].clone(), l, o[2].clone());
            wrap(o[0].clone(), i, o[3].clone())
        })?;
        let b2 = coarse(ck, &mut w2, &[big[0]], &[big[1]], &|o, l| wrap(o[0].clone(), l, o[1].clone()))?;
        if w1.maps != w2.maps {
            return Err("internal: the words of a nested whiskering".into());
        }
        let pi = w1.pure(ck, &b1, &b2)?;
        let (f, f2) = (cast(ck, u)?, cast(ck, u2)?);
        Ok((tr(ck, pi, f2)?, f))
    })
}

/// the normal form with these atoms ≡ the one without the atoms i and i+1,
/// which are a and a⁻¹
fn cancel_pair(ck: &mut Checker, u: TmId, v: TmId, atoms: &[Atom], i: usize, rest: &[Atom]) -> R<TmId> {
    let fs = atoms.iter().map(|a| flat_atom(ck, a)).collect::<R<Vec<_>>>()?;
    // F(a⁻¹) ≡ F(a)⁻¹
    let (a, b) = (&atoms[i], &atoms[i + 1]);
    let inv = {
        let (lp, lq) = (line(ck, &a.pre)?, line(ck, &a.post)?);
        let (m, n) = sides(ck, a.cell)?;
        let (x, y) = ends(ck, m)?;
        let mut c = Par { args: vec![x, y], kinds: vec![Kind::Obj, Kind::Obj] };
        let (mut x0, mut y0) = (0, 1);
        let mut wh = [None, None];
        if let Some(p) = lp {
            let e = ends(ck, p)?.0;
            x0 = c.add(e, Kind::Obj);
            wh[0] = Some(c.add(p, Kind::Map(x0, 0)));
        }
        if let Some(q) = lq {
            let e = ends(ck, q)?.1;
            y0 = c.add(e, Kind::Obj);
            wh[1] = Some(c.add(q, Kind::Map(1, y0)));
        }
        let (mi, ni) = (c.add(m, Kind::Map(0, 1)), c.add(n, Kind::Map(0, 1)));
        let x = c.add(a.cell, Kind::Cell(mi, ni));
        let (um, un) = (around(ck, lp, m, lq)?, around(ck, lp, n, lq)?);
        let (fm, fnn) = (cast(ck, um)?, cast(ck, un)?);
        let (lm, ln) = (sides(ck, fm)?.1, sides(ck, fnn)?.1);
        let (lm, ln) = (c.add(lm, Kind::Map(x0, y0)), c.add(ln, Kind::Map(x0, y0)));
        let k = c.args.len();
        let (a_inv, b_inv) = (a.inv, b.inv);
        let kinds = c.kinds.clone();
        free(ck, format!("inverse atom {} {} {}", lp.is_some(), lq.is_some(), a.inv), &[&c.args[..], &[fm, fnn]].concat(), &mut |ck, l, i| {
            if i < k {
                return Ok(match kinds[i] {
                    Kind::Obj => ck.st.star,
                    Kind::Map(x, y) => ck.mapt(l[x], l[y]),
                    Kind::Cell(a, b) | Kind::Cell2(a, b) => {
                        let t = ck.infer(l[a])?;
                        ck.eqt(t, l[a], l[b])
                    }
                });
            }
            let (p, q) = (wh[0].map(|i| l[i]), wh[1].map(|i| l[i]));
            if i < k + 2 {
                let (m, t) = if i == k { (mi, lm) } else { (ni, ln) };
                let w = around(ck, p, l[m], q)?;
                let ty = ck.infer(w)?;
                return Ok(ck.eqt(ty, w, l[t]));
            }
            let mut f = |inv: bool| -> R<TmId> {
                let d = dir(ck, l[x], inv)?;
                let c = at(ck, p, d, q)?;
                let (s, t) = if inv { (k + 1, k) } else { (k, k + 1) };
                conj(ck, l[s], c, l[t])
            };
            let (r, s) = (f(b_inv)?, f(a_inv)?);
            let s = sy(ck, s)?;
            let t = ck.infer(r)?;
            Ok(ck.eqt(t, r, s))
        })?
    };
    let mut c = Par::new(ck, u)?;
    let (pu, pv) = (cast(ck, u)?, cast(ck, v)?);
    let l0 = sides(ck, pu)?.1;
    let (ui, vi) = (c.map(u), c.map(v));
    let l0 = c.map(l0);
    let pui = c.add(pu, Kind::Cell(ui, l0));
    let (mut l, mut before) = (l0, l0);
    let mut ks = vec![];
    for (j, &f) in fs.iter().enumerate() {
        if j == i {
            before = l;
        }
        let m = if j == i + 1 { before } else { let m = sides(ck, f)?.1; c.map(m) };
        ks.push(c.add(f, Kind::Cell(l, m)));
        l = m;
    }
    let pvi = c.add(pv, Kind::Cell(vi, l));
    // with nothing left, the result is a pure cell
    let last = if rest.is_empty() { Some(pure_cast(ck, u, v)?) } else { None };
    let pc = match last { Some(w) => { let p = sides(ck, w)?.0; Some(c.add(p, Kind::Cell(ui, vi))) } None => None };
    let n = fs.len();
    let hyps: Vec<TmId> = [Some(inv), last].into_iter().flatten().collect();
    let nh = hyps.len();
    with_hyps(ck, &c, format!("cancel {} {}", n, i), &hyps, &mut |ck, t, h| {
        if h == 0 {
            let s = sy(ck, t[ks[i]])?;
            return Ok((t[ks[i + 1]], s));
        }
        if h < nh {
            return Ok((t[pc.unwrap()], unconj(ck, t[pui], None, t[pvi])?));
        }
        let all: Vec<TmId> = ks.iter().map(|&k| t[k]).collect();
        let f = fold(ck, all[0], &all[1..])?;
        let x = unconj(ck, t[pui], Some(f), t[pvi])?;
        let less = [&all[..i], &all[i + 2..]].concat();
        let y = match pc {
            Some(p) => t[p],
            None => {
                let f = fold(ck, less[0], &less[1..])?;
                unconj(ck, t[pui], Some(f), t[pvi])?
            }
        };
        Ok((x, y))
    })
}

impl<'a> Pts<'a> {
    /// c^±1, whiskered by the words pre and post, ≡ its normal form
    fn norm(&mut self, pre: &[TmId], x: TmId, inv: bool, post: &[TmId]) -> R<(Vec<Atom>, TmId)> {
        let ck = &mut *self.ck;
        let (lp, lq) = (line(ck, pre)?, line(ck, post)?);
        let xd = dir(ck, x, inv)?;
        let k = at(ck, lp, xd, lq)?;
        let (u, v) = sides(ck, k)?;
        // a coherence that is no composite of the cells in it is a letter
        let parts = match ck.st.tmd(x).clone() {
            Tm::Coh(h, vals) => match chain(ck, h, inv) {
                Ok(els) => Some((h, vals, els)),
                Err(e) if e.contains("internal") => return Err(e),
                Err(_) => None,
            },
            _ => None,
        };
        let Some((h, vals, els)) = parts else {
            if let Some(r) = self.leg_cell(pre, x, inv, post, k)? {
                return Ok(r);
            }
            // a cell that has a step
            if let Some(w) = self.cell_step(x)? {
                let c = swap(self.ck, lp, w, inv, lq)?;
                let x2 = sides(self.ck, w)?.1;
                let (atoms, r) = self.norm(pre, x2, inv, post)?;
                return Ok((atoms, tr3(self.ck, c, r)?));
            }
            // a cell of a first structure before a map out of it, and a
            // uniqueness cell after a generator
            for before in [false, true] {
                let w = match if before { pre.last() } else { post.first() } {
                    Some(&f) if before => self.cell_before(f, x)?,
                    Some(&f) => self.cell_after(x, f)?,
                    None => None,
                };
                let Some(w) = w else { continue };
                let (pre2, post2) = if before { (&pre[..pre.len() - 1], post) } else { (pre, &post[1..]) };
                let ck = &mut *self.ck;
                let c1 = split(ck, pre, x, inv, post, before)?;
                let (_, rhs) = sides(ck, c1)?;
                let (p1, p2) = unconj_parts(ck, rhs)?;
                let y = sides(ck, w)?.1;
                let (lp, lq) = (line(ck, pre2)?, line(ck, post2)?);
                let c2 = swap(ck, lp, w, inv, lq)?;
                let (atoms, r) = self.norm(pre2, y, inv, post2)?;
                let ck = &mut *self.ck;
                let r = tr3(ck, c2, r)?;
                // the pure cells of `split` have the ends of x as leaves
                let (np, nq) = (pre.len(), post.len());
                let fine = round(np, 1, nq);
                let lifted = if before { round(np - 1, 2, nq) } else { round(np, 2, nq - 1) };
                let (s, t) = sides(ck, x)?;
                let (s, t) = if inv { (t, s) } else { (s, t) };
                let mut tri = |m: TmId| coarse_tri(ck, &[pre, &[m], post].concat(), &fine, &lifted);
                let (wa, wb) = (tri(s)?, tri(t)?);
                let w = absorb(ck, c1, [p1, p2], [wa, wb], &atoms, r)?;
                return Ok((atoms, w));
            }
            let ck = &mut *self.ck;
            // a cell that is no coherence: φ ; ((φ⁻¹ ; (k ; ψ)) ; ψ⁻¹) ≡ k
            let a = Atom { pre: pre.to_vec(), cell: x, inv, post: post.to_vec() };
            let (pu, pv) = (cast(ck, u)?, cast(ck, v)?);
            let mut c = Par::new(ck, u)?;
            let (_, l) = sides(ck, pu)?;
            let (_, m) = sides(ck, pv)?;
            let (u, v, l, m) = (c.map(u), c.map(v), c.map(l), c.map(m));
            let (k, p, q) = (c.add(k, Kind::Cell(u, v)), c.add(pu, Kind::Cell(u, l)), c.add(pv, Kind::Cell(v, m)));
            let w = c.coh(ck, "atom".into(), &mut |ck, t| {
                let f = conj(ck, t[p], t[k], t[q])?;
                Ok((t[k], unconj(ck, t[p], Some(f), t[q])?))
            })?;
            return Ok((vec![a], w));
        };
        let j = joined(ck, h, &vals, inv, &els)?;
        let ks = els.iter().map(|e| step(ck, &vals, e)).collect::<R<Vec<_>>>()?;
        // k ≡ pre ; ((k₁ ; … ; kₙ) ; post) ≡ the composite of the pre ; (kᵢ ; post)
        let n = ks.len();
        let w1 = {
            let mut c = Par { args: vec![], kinds: vec![] };
            let f0 = sides(ck, ks[0])?.0;
            let (x0, y0) = ends(ck, f0)?;
            let (xo, yo) = (c.add(x0, Kind::Obj), c.add(y0, Kind::Obj));
            let mut whisk = [None, None];
            if let Some(p) = lp {
                let o = ends(ck, p)?.0;
                let o = c.add(o, Kind::Obj);
                whisk[0] = Some(c.add(p, Kind::Map(o, xo)));
            }
            if let Some(q) = lq {
                let o = ends(ck, q)?.1;
                let o = c.add(o, Kind::Obj);
                whisk[1] = Some(c.add(q, Kind::Map(yo, o)));
            }
            let first = c.add(f0, Kind::Map(xo, yo));
            let mut last = first;
            let mut cs = vec![];
            for &k in &ks {
                let g = sides(ck, k)?.1;
                let g = c.add(g, Kind::Map(xo, yo));
                cs.push(c.add(k, Kind::Cell(last, g)));
                last = g;
            }
            let whole = c.add(xd, Kind::Cell(first, last));
            // j : x ≡ k₁ ; … ; kₙ has a composite end, so it is added by hand
            let (args, kinds) = (c.args.clone(), c.kinds.clone());
            let pq = |l: &[TmId]| (whisk[0].map(|i| l[i]), whisk[1].map(|i| l[i]));
            let key = format!("whisk {} {}{}", n, lp.is_some(), lq.is_some());
            free(ck, key, &[&args[..], &[j]].concat(), &mut |ck, l, i| {
                if i < kinds.len() {
                    return Ok(match kinds[i] {
                        Kind::Obj => ck.st.star,
                        Kind::Map(x, y) => ck.mapt(l[x], l[y]),
                        Kind::Cell(a, b) | Kind::Cell2(a, b) => {
                            let t = ck.infer(l[a])?;
                            ck.eqt(t, l[a], l[b])
                        }
                    });
                }
                if i == kinds.len() {
                    let t = ck.infer(l[whole])?;
                    let f = fold(ck, l[cs[0]], &cs[1..].iter().map(|&k| l[k]).collect::<Vec<_>>())?;
                    return Ok(ck.eqt(t, l[whole], f));
                }
                let (p, q) = pq(l);
                let a = at(ck, p, l[whole], q)?;
                let bs = cs.iter().map(|&k| at(ck, p, l[k], q)).collect::<R<Vec<_>>>()?;
                let b = fold(ck, bs[0], &bs[1..])?;
                let t = ck.infer(a)?;
                Ok(ck.eqt(t, a, b))
            })?
        };
        // each kᵢ
        let mut us = vec![u];
        let mut items: Vec<(TmId, TmId, TmId, Vec<Atom>)> = vec![];
        for (e, &ki) in els.iter().zip(&ks) {
            let ck = &mut *self.ck;
            let kk = at(ck, lp, ki, lq)?;
            let (ua, ub) = sides(ck, kk)?;
            let (atoms, w) = self.item(pre, &vals, e, kk, post)?;
            let ck = &mut *self.ck;
            let (_, val) = sides(ck, w)?;
            if ua != *us.last().unwrap() {
                return Err("internal: a chain whose steps do not meet".into());
            }
            us.push(ub);
            items.push((kk, val, w, atoms));
        }
        let ck = &mut *self.ck;
        // the composite of the kᵢ ≡ the composite of their values
        let w2 = {
            let mut c = Par::new(ck, u)?;
            let ms: Vec<usize> = us.iter().map(|&u| c.map(u)).collect();
            let (mut a, mut b) = (vec![], vec![]);
            for (i, (k, v, w, _)) in items.iter().enumerate() {
                a.push(c.add(*k, Kind::Cell(ms[i], ms[i + 1])));
                b.push(c.add(*v, Kind::Cell(ms[i], ms[i + 1])));
                c.add(*w, Kind::Cell2(a[i], b[i]));
            }
            c.coh(ck, format!("fold {}", n), &mut |ck, l| {
                let x = fold(ck, l[a[0]], &a[1..].iter().map(|&i| l[i]).collect::<Vec<_>>())?;
                let y = fold(ck, l[b[0]], &b[1..].iter().map(|&i| l[i]).collect::<Vec<_>>())?;
                Ok((x, y))
            })?
        };
        let atoms: Vec<Atom> = items.iter().flat_map(|i| i.3.iter().cloned()).collect();
        let w3 = if atoms.is_empty() {
            // everything is pure
            let mut wd = Wd::default();
            wd.read(ck, u)?;
            let bs = us.iter().map(|&u| Wd::default().read(ck, u)).collect::<R<Vec<_>>>()?;
            let key = format!("pures {}", bs.iter().map(|b| b.key()).collect::<Vec<_>>().join(" "));
            wd.coh(ck, key, &mut |ck, w| {
                let ms = bs.iter().map(|b| w.mk(ck, b)).collect::<R<Vec<_>>>()?;
                let ps = ms.iter().map(|&m| cast(ck, m)).collect::<R<Vec<_>>>()?;
                let cs = (0..ps.len() - 1).map(|i| unconj(ck, ps[i], None, ps[i + 1])).collect::<R<Vec<_>>>()?;
                Ok((fold(ck, cs[0], &cs[1..])?, pure(ck, ms[0], *ms.last().unwrap())?))
            })?
        } else {
            let mut c = Par::new(ck, u)?;
            let mut phis = vec![];
            let mut fs: Vec<Vec<usize>> = vec![];
            let p0 = cast(ck, u)?;
            let l0 = sides(ck, p0)?.1;
            let mut l = c.map(l0);
            for i in 0..us.len() {
                if i > 0 {
                    let mut row = vec![];
                    for a in &items[i - 1].3 {
                        let f = flat_atom(ck, a)?;
                        let m = sides(ck, f)?.1;
                        let m = c.map(m);
                        row.push(c.add(f, Kind::Cell(l, m)));
                        l = m;
                    }
                    fs.push(row);
                }
                let p = cast(ck, us[i])?;
                let m = c.map(us[i]);
                phis.push(c.add(p, Kind::Cell(m, l)));
            }
            let key = format!("merge {:?}", fs.iter().map(|r| r.len()).collect::<Vec<_>>());
            c.coh(ck, key, &mut |ck, t| {
                let mut cs = vec![];
                for (i, r) in fs.iter().enumerate() {
                    let r: Vec<TmId> = r.iter().map(|&k| t[k]).collect();
                    let f = if r.is_empty() { None } else { Some(fold(ck, r[0], &r[1..])?) };
                    cs.push(unconj(ck, t[phis[i]], f, t[phis[i + 1]])?);
                }
                let all: Vec<TmId> = fs.iter().flatten().map(|&k| t[k]).collect();
                let f = fold(ck, all[0], &all[1..])?;
                Ok((fold(ck, cs[0], &cs[1..])?, unconj(ck, t[phis[0]], Some(f), t[*phis.last().unwrap()])?))
            })?
        };
        let w = tr3(ck, w1, w2)?;
        let w = tr3(ck, w, w3)?;
        let (a, b) = sides(ck, w)?;
        if a != k || b != normal(ck, u, &atoms, v)? {
            return Err("internal: the normal form of a cell has the wrong ends".into());
        }
        Ok((atoms, w))
    }


    /// kk = pre ; (kᵢ ; post) ≡ φ ; (its atoms ; ψ⁻¹), for one step of a chain
    fn item(&mut self, pre: &[TmId], vals: &[TmId], e: &El, kk: TmId, post: &[TmId]) -> R<(Vec<Atom>, TmId)> {
        let ck = &mut *self.ck;
        match e {
            El::P(w, o, a, b) => {
                // all from the maps of the whole word
                let mid = w.iter().map(|&i| vals[i]).collect::<Vec<_>>();
                let mut wd = Wd::default();
                let start = if pre.is_empty() { vals[*o] } else { ends(ck, pre[0])?.0 };
                wd.objs.push(start);
                let leaf = |ck: &mut Checker, wd: &mut Wd, ms: &[TmId]| ms.iter().map(|&m| wd.read(ck, m)).collect::<R<Vec<_>>>();
                let bp = leaf(ck, &mut wd, pre)?;
                let at_mid = wd.objs.len() - 1;
                let bm = leaf(ck, &mut wd, &mid)?;
                let bq = leaf(ck, &mut wd, post)?;
                let key = format!("pure step {}|{}|{} {} {}", pre.len(), bm.iter().map(|b| b.key()).collect::<Vec<_>>().join(" "), post.len(), a.key(), b.key());
                let w = wd.coh(ck, key, &mut |ck, w| {
                    let mk = |ck: &mut Checker, bs: &[B]| bs.iter().map(|b| w.mk(ck, b)).collect::<R<Vec<_>>>();
                    let (p, m, q) = (mk(ck, &bp)?, mk(ck, &bm)?, mk(ck, &bq)?);
                    let mut inner = Wd::of(ck, &m)?;
                    if inner.objs.is_empty() {
                        inner.objs.push(w.objs[at_mid]);
                    }
                    let k = inner.pure(ck, a, b)?;
                    let (p, q) = (line(ck, &p)?, line(ck, &q)?);
                    let k = at(ck, p, k, q)?;
                    let (u, v) = sides(ck, k)?;
                    let (pu, pv) = (cast(ck, u)?, cast(ck, v)?);
                    Ok((k, unconj(ck, pu, None, pv)?))
                })?;
                Ok((vec![], w))
            }
            El::A(p, x, inv, q) => {
                let (vp, vq): (Vec<TmId>, Vec<TmId>) = (p.iter().map(|&i| vals[i]).collect(), q.iter().map(|&i| vals[i]).collect());
                let fine = |ck: &mut Checker, vs: &[TmId]| -> R<Vec<TmId>> {
                    let mut out = vec![];
                    for &v in vs {
                        out.extend(maps(ck, v)?);
                    }
                    Ok(out)
                };
                let pre2 = [pre, &fine(ck, &vp)?[..]].concat();
                let post2 = [&fine(ck, &vq)?[..], post].concat();
                let x = vals[*x];
                let (atoms, r) = self.norm(&pre2, x, *inv, &post2)?;
                let ck = &mut *self.ck;
                // kk ≡ π ; (k2 ; π′⁻¹) with a, b, x as leaves
                let c1 = nest(ck, pre, &vp, x, *inv, &vq, post)?;
                let (_, rhs) = sides(ck, c1)?;
                let (pi, pi2) = unconj_parts(ck, rhs)?;
                let (wa, wb) = (tri(ck, pre, &vp, x, *inv, &vq, post, false)?, tri(ck, pre, &vp, x, *inv, &vq, post, true)?);
                let w = absorb(ck, c1, [pi, pi2], [wa, wb], &atoms, r)?;
                Ok((atoms, w))
            }
        }
    }


    /// The cell of a pullback at a point, whiskered: q ; (o ; post) for a map q
    /// from ⊤ that has a value (e, s, g). By the β rule of the cell it is a
    /// composite of g and of the β cells of the two maps.
    fn leg_cell(&mut self, pre: &[TmId], x: TmId, inv: bool, post: &[TmId], k: TmId) -> R<Option<(Vec<Atom>, TmId)>> {
        let Tm::Sg(SgK::Up(3), b, _) = *self.ck.st.tmd(x) else { return Ok(None) };
        if pre.is_empty() || !self.ck.sig_stars(b).is_empty() || !self.ck.sig_entries(b)?.0 {
            return Ok(None);
        }
        let q = line(self.ck, pre)?.unwrap();
        let top = self.ck.top_obj();
        let (q0, o) = ends(self.ck, q)?;
        let Ok(pb) = self.pullback(o, b) else { return Ok(None) };
        if q0 != top {
            return Ok(None);
        }
        // κ : q ≡ z ; (e, s, g)
        let (v, mut w) = self.run(q, vec![V::Slot])?;
        let V::App(mut g, zs) = v else { return Err("internal: a slot at a pullback".into()) };
        let ts = zs.iter().map(|v| self.arg(v)).collect::<R<Vec<_>>>()?;
        if let Some((_, j)) = self.total_abs(g)? {
            let c = self.cong(Some(j), &mut |ck, y| app(ck, y, &ts))?;
            w = self.cat(w, c)?;
            g = self.sides(j)?.1;
        }
        let Tm::Sg(SgK::Lift(0), b2, sg) = self.ck.st.tmd(g).clone() else { return no(self.ck, "the cell of a pullback at", g) };
        if b2 != b {
            return Err("internal: a point of another pullback".into());
        }
        self.step("β of the cell of a pullback");
        let z = if matches!(zs[0], V::Slot) { None } else { Some(ts[0]) };
        let beta = self.lem("POB", pb, &sg)?;
        let ck = &mut *self.ck;
        let (_, rr) = sides(ck, beta)?;
        let (a, bb) = sides(ck, x)?;
        let lp = line(ck, post)?;
        // the leaves
        let mut c = Par { args: vec![], kinds: vec![] };
        let obj = |c: &mut Par, t: TmId| c.add(t, Kind::Obj);
        let (g0, _) = ends(ck, g)?;
        let xo = ends(ck, a)?.1;
        let vo = obj(&mut c, q0);
        let go = if z.is_some() { obj(&mut c, g0) } else { vo };
        let (oo, xo) = (obj(&mut c, o), obj(&mut c, xo));
        let zi = z.map(|z| c.add(z, Kind::Map(vo, go)));
        let gi = c.add(g, Kind::Map(go, oo));
        let qi = w.map(|_| c.add(q, Kind::Map(vo, oo)));
        let (ai, bi) = (c.add(a, Kind::Map(oo, xo)), c.add(bb, Kind::Map(oo, xo)));
        let xi = c.add(x, Kind::Cell(ai, bi));
        let pi = match lp {
            Some(p) => {
                let e = ends(ck, p)?.1;
                let e = c.add(e, Kind::Obj);
                Some(c.add(p, Kind::Map(xo, e)))
            }
            None => None,
        };
        let (n, kinds) = (c.args.len(), c.kinds.clone());
        // C : q ; a ≡ q ; b, from κ and the value R of (e, s, g) ; o
        let cell = |ck: &mut Checker, l: &[TmId], kappa: Option<TmId>, r: TmId| -> R<TmId> {
            let mut t = r;
            if let Some(z) = zi {
                let l1 = ase(ck, l[z], l[gi], l[ai])?;
                let l2 = ase(ck, l[z], l[gi], l[bi])?;
                let m = wl(ck, l[z], t)?;
                t = unconj(ck, l1, Some(m), l2)?;
            }
            if let Some(k) = kappa {
                let (l1, l2) = (wr(ck, k, l[ai])?, wr(ck, k, l[bi])?);
                t = unconj(ck, l1, Some(t), l2)?;
            }
            Ok(t)
        };
        let mut args = c.args.clone();
        args.extend(w);
        args.extend([rr, beta]);
        let nk = n + w.is_some() as usize;
        let key = format!("leg {} {} {} {}", z.is_some(), w.is_some(), pi.is_some(), inv);
        let value = cell(ck, &c.args, w, rr)?;
        let c1 = free(ck, key, &args, &mut |ck, l, i| {
            if i < n {
                return Ok(match kinds[i] {
                    Kind::Obj => ck.st.star,
                    Kind::Map(x, y) => ck.mapt(l[x], l[y]),
                    Kind::Cell(a, b) | Kind::Cell2(a, b) => {
                        let t = ck.infer(l[a])?;
                        ck.eqt(t, l[a], l[b])
                    }
                });
            }
            if i < nk {
                let qv = match zi { Some(z) => ck.comp(l[z], l[gi])?, None => l[gi] };
                let t = ck.mapt(l[vo], l[oo]);
                return Ok(ck.eqt(t, l[qi.unwrap()], qv));
            }
            if i <= nk + 1 {
                let gx = wl(ck, l[gi], l[xi])?;
                let t = ck.infer(gx)?;
                return Ok(if i == nk { t } else { ck.eqt(t, gx, l[nk]) });
            }
            let qt = match (qi, zi) {
                (Some(q), _) => l[q],
                (None, Some(z)) => ck.comp(l[z], l[gi])?,
                _ => l[gi],
            };
            let xd = dir(ck, l[xi], inv)?;
            let kk = at(ck, Some(qt), xd, pi.map(|p| l[p]))?;
            let v = cell(ck, l, qi.map(|_| l[n]), l[nk])?;
            let v = dir(ck, v, inv)?;
            let v = match pi {
                Some(p) => {
                    let m = wr(ck, v, l[p])?;
                    let (a, b) = if inv { (bi, ai) } else { (ai, bi) };
                    let (l1, l2) = (ase(ck, qt, l[a], l[p])?, ase(ck, qt, l[b], l[p])?);
                    let (l1, l2) = (sy(ck, l1)?, sy(ck, l2)?);
                    unconj(ck, l1, Some(m), l2)?
                }
                None => v,
            };
            let t = ck.infer(kk)?;
            Ok(ck.eqt(t, kk, v))
        })?;
        if sides(ck, c1)?.0 != k {
            return Err("internal: the cell of a pullback at a point".into());
        }
        let (atoms, r) = self.norm(&[], value, inv, post)?;
        let ck = &mut *self.ck;
        if pi.is_none() {
            return Ok(Some((atoms, tr3(ck, c1, r)?)));
        }
        let (_, rhs) = sides(ck, c1)?;
        let (p1, p2) = unconj_parts(ck, rhs)?;
        let mut tri = |m: TmId| -> R<TmId> {
            let mut wd = Wd::default();
            let bs = [q, m, lp.unwrap()].map(|t| wd.read(ck, t));
            let [b1, b2, b3] = bs;
            let (b1, b2, b3) = (b1?, b2?, b3?);
            wd.coh(ck, format!("leg tri {} {} {}", b1.key(), b2.key(), b3.key()), &mut |ck, w| {
                let (q, m, p) = (w.mk(ck, &b1)?, w.mk(ck, &b2)?, w.mk(ck, &b3)?);
                let a = ase(ck, q, m, p)?;
                let (u2, u) = sides(ck, a)?;
                let a = sy(ck, a)?;
                let (f, f2) = (cast(ck, u)?, cast(ck, u2)?);
                Ok((tr(ck, a, f2)?, f))
            })
        };
        let (wa, wb) = if inv { (tri(bb)?, tri(a)?) } else { (tri(a)?, tri(bb)?) };
        let w = absorb(self.ck, c1, [p1, p2], [wa, wb], &atoms, r)?;
        Ok(Some((atoms, w)))
    }

    /// `norm` of a whole cell, with a ; a⁻¹ and a⁻¹ ; a removed
    fn reduced(&mut self, g: TmId) -> R<(Vec<Atom>, TmId)> {
        let (mut atoms, mut w) = self.norm(&[], g, false, &[])?;
        let ck = &mut *self.ck;
        let (u, v) = sides(ck, g)?;
        while let Some(i) = (1..atoms.len()).find(|&i| {
            let (a, b) = (&atoms[i - 1], &atoms[i]);
            a.cell == b.cell && a.pre == b.pre && a.post == b.post && a.inv != b.inv
        }) {
            let i = i - 1;
            let rest = [&atoms[..i], &atoms[i + 2..]].concat();
            let c = cancel_pair(ck, u, v, &atoms, i, &rest)?;
            w = tr3(ck, w, c)?;
            atoms = rest;
        }
        Ok((atoms, w))
    }

    /// A cell between maps as a word, with its normal form and the witness
    pub(super) fn cell_word(&mut self, g: TmId) -> R<(String, TmId, TmId)> {
        let (atoms, w) = self.reduced(g)?;
        let ck = &mut *self.ck;
        let v = sides(ck, w)?.1;
        let mut out = vec![];
        for a in &atoms {
            let mut t = ck.pp(a.cell);
            if a.inv {
                t = format!("{}⁻¹", t);
            }
            let pre: String = a.pre.iter().map(|&m| format!("{} ▹ ", ck.pp(m))).collect();
            let post: String = a.post.iter().map(|&m| format!(" ▹ {}", ck.pp(m))).collect();
            out.push(format!("{}{}{}", pre, t, post));
        }
        Ok((if out.is_empty() { "1".into() } else { out.join(" · ") }, v, w))
    }

    /// g ≡ g′ for two cells with the same normal form
    fn same(&mut self, g: TmId, g2: TmId) -> R<TmId> {
        let (a, w) = self.reduced(g)?;
        let (b, w2) = self.reduced(g2)?;
        if a != b {
            return Err("internal: two paths in the base are not the same word".into());
        }
        let w2 = sy3(self.ck, w2)?;
        tr3(self.ck, w, w2)
    }

    pub(super) fn role(&mut self, b: StructureId, e: u32) -> R<Role> {
        for s in self.ck.sig_stars(b) {
            if e < s.at {
                continue;
            }
            match (&s.k, e - s.at) {
                (StarK::El(_), 1) => return Ok(Role::P),
                (StarK::El(_), 0..=7) => return Ok(Role::Other),
                (StarK::OverV(_), 0) => return Ok(Role::M(s.at)),
                (StarK::OverV(_), 2) => return Ok(Role::I),
                (StarK::OverV(_), 1 | 3) | (StarK::OverC(..), 0 | 1) => return Ok(Role::Other),
                _ => {}
            }
        }
        let u = self.ck.st.tm(Tm::Sg(SgK::Up(e), b, vec![]));
        let t = self.ck.infer(u)?;
        Ok(if self.ck.op_parts(t).is_some() { Role::Op } else { Role::Other })
    }
    fn part(&mut self, b: StructureId, e: u32) -> TmId {
        self.ck.st.tm(Tm::Sg(SgK::Up(e), b, vec![]))
    }

    /// The equivalence i of a value (m, c, i, j), if c is one: its j
    pub(super) fn total(&mut self, c: TmId) -> R<Option<TmId>> {
        if let Tm::Sg(SgK::Up(e), b, _) = *self.ck.st.tmd(c) {
            if !self.ck.sig_stars(b).is_empty() && matches!(self.role(b, e)?, Role::I) {
                return Ok(Some(self.part(b, e + 1)));
            }
        }
        Ok(None)
    }
    /// The same for |c|
    pub(super) fn total_abs(&mut self, m: TmId) -> R<Option<(TmId, TmId)>> {
        if let Tm::Coh(h, a) = self.ck.st.tmd(m).clone() {
            if self.ck.canon.get("abs0") == Some(&h) {
                return Ok(self.total(a[2])?.map(|j| (a[2], j)));
            }
        }
        Ok(None)
    }

    /// a generator of a structure over ⋆ at values
    pub(super) fn run_star(&mut self, f: TmId, b: StructureId, e: u32, vals: Vec<V>) -> R<(V, W)> {
        match self.role(b, e)? {
            Role::Op | Role::M(_) => Ok((V::App(f, vals), None)),
            Role::P => {
                // (z ; m) ; p ≡ z ; (f ; d)
                let V::App(m, zs) = vals[0].clone() else { return Err("internal: a slot at a family".into()) };
                let at = match self.ck.st.tmd(m).clone() {
                    Tm::Sg(SgK::Up(k), b2, _) if b2 == b => match self.role(b, k)? { Role::M(at) => Some(at), _ => None },
                    _ => None,
                };
                let Some(at) = at else { return no(self.ck, "the base point of", m) };
                self.step("base point of a value over ⋆");
                let a = self.assoc(f, &[m], &zs)?;
                let a = self.sym(a)?;
                let c = self.part(b, at + 1);
                let (_, r) = self.sides(c)?;
                let ts = zs.iter().map(|v| self.arg(v)).collect::<R<Vec<_>>>()?;
                let w = self.cong(Some(c), &mut |ck, y| app(ck, y, &ts))?;
                let w = self.cat(a, w)?;
                self.then(w, r, zs)
            }
            _ => no(self.ck, "the map", f),
        }
    }

    /// |c| or |c⁻¹| at a value, for the equivalence c = w.i of a value over ⋆
    pub(super) fn run_total(&mut self, c: TmId, inv: bool, vals: Vec<V>) -> R<(V, W)> {
        let ac = self.ck.coh_abs(c)?;
        if !inv {
            return Ok((V::App(ac, vals), None));
        }
        let ci = self.ck.eqv_sym(c)?;
        let aci = self.ck.coh_abs(ci)?;
        let V::App(g, zs) = vals[0].clone() else { return Err("internal: a slot at a pullback".into()) };
        if g == ac {
            let z = zs.into_iter().next().ok_or("internal: |i|")?;
            let w = self.cancel(c, None, &z)?;
            return Ok((z, w));
        }
        let ts = zs.iter().map(|v| self.arg(v)).collect::<R<Vec<_>>>()?;
        if let Some((_, j)) = self.total_abs(g)? {
            let (_, pk) = self.sides(j)?;
            let w = self.cong(Some(j), &mut |ck, y| { let y = app(ck, y, &ts)?; app(ck, aci, &[y]) })?;
            return self.then(w, aci, vec![V::App(pk, zs)]);
        }
        let Tm::Sg(SgK::Lift(0), b, sg) = self.ck.st.tmd(g).clone() else { return no(self.ck, "the fibre coordinate of", g) };
        let (_, o) = self.io(g)?;
        let pb = self.pullback(o, b)?;
        let top = self.ck.top_obj();
        if matches!(zs[0], V::Slot) {
            // a point (e, s, g) from ⊤
            let (w, t) = self.transport(pb, g, sg[1], sg[2], sg[3])?;
            let (v, w2) = self.run(t, vec![V::Slot])?;
            let w = self.cat(Some(w), w2)?;
            let w = self.cong(w, &mut |ck, y| app(ck, aci, &[y]))?;
            return self.then(w, aci, vec![v]);
        }
        // q ; (e, s, g) ≡ (q ; e, q ; s, …)
        let q = self.arg(&zs[0])?;
        if self.io(q)?.0 != [top] {
            return no(self.ck, "a point over ⋆ without the input ⊤,", q);
        }
        let w = self.lem("PULL", pb, &[sg[0], sg[1], sg[2], sg[3], top, q])?;
        let (_, g2) = self.sides(w)?;
        let w = self.cong(Some(w), &mut |ck, y| app(ck, aci, &[y]))?;
        self.then(w, aci, vec![V::App(g2, vec![V::Slot])])
    }

    /// E, S, X, p, d for the object o = Pb(p, d) with the signature b
    fn pullback(&mut self, o: TmId, b: StructureId) -> R<Pb> {
        let n = self.ck.sig_entries(b)?.1.len();
        if n == 4 {
            let (pe, ps, po) = (self.part(b, 1), self.part(b, 2), self.part(b, 3));
            if let Ok((l, r)) = sides(self.ck, po) {
                let c = self.ck.canon["comp0"];
                if let (Tm::Coh(h, a), Tm::Coh(h2, a2)) = (self.ck.st.tmd(l).clone(), self.ck.st.tmd(r).clone()) {
                    if h == c && h2 == c && a[2] == pe && a2[2] == ps {
                        return Ok(Pb { e: a[1], s: a2[1], x: a[3], p: a[4], d: a2[4] }).and_then(|p: Pb| {
                            let (e, x) = ends(self.ck, p.p)?;
                            let (s, _) = ends(self.ck, p.d)?;
                            Ok(Pb { e, s, x, ..p })
                        });
                    }
                }
            }
        }
        no(self.ck, "an object that is no pullback,", o)
    }
    /// a lemma that starts with (E, S, X, p, d)
    fn lem(&mut self, n: &str, pb: Pb, rest: &[TmId]) -> R<TmId> {
        lemma(self.ck, &format!("over.{}", n), &[&[pb.e, pb.s, pb.x, pb.p, pb.d], rest].concat())
    }

    /// pk = (e, s, g) : ⊤ → Pb(p, d) ≡ z ; |w′.i| ; |e₀^±1| ; …
    fn transport(&mut self, pb: Pb, pk: TmId, e: TmId, s: TmId, g: TmId) -> R<(TmId, TmId)> {
        self.step("point moved along a cell of the base");
        let top = self.ck.top_obj();
        let (mut atoms, _) = self.reduced(g)?;
        // first the cells that move e, up to a value: e ≡ z ; m
        let mut k = None;
        let mut em = e;
        loop {
            let Some(a) = atoms.first() else { return no(self.ck, "a path in the base without a value,", g) };
            if a.post.last() != Some(&pb.p) {
                break;
            }
            let inner = Atom { post: a.post[..a.post.len() - 1].to_vec(), ..a.clone() };
            let c = atom_cell(self.ck, &inner)?;
            let (from, to) = sides(self.ck, c)?;
            if em != from {
                let u = pure(self.ck, em, from)?;
                k = self.cat(k, Some(u))?;
            }
            k = self.cat(k, Some(c))?;
            em = to;
            atoms.remove(0);
            self.step("move in the total object");
        }
        // then the cell of the value
        let a = atoms[0].clone();
        let found = match *self.ck.st.tmd(a.cell) {
            Tm::Sg(SgK::Up(n), b, _) if n > 0 && !self.ck.sig_stars(b).is_empty() => match self.role(b, n - 1)? { Role::M(at) => Some((b, at)), _ => None },
            _ => None,
        };
        let Some((b, at)) = found.filter(|_| !a.inv && a.post.is_empty()) else { return no(self.ck, "a path in the base that starts with", a.cell) };
        let (wm, wc, wi, wj) = (self.part(b, at), self.part(b, at + 1), self.part(b, at + 2), self.part(b, at + 3));
        let z = match line(self.ck, &a.pre)? { Some(z) => z, None => self.ck.id(top)? };
        let zm = self.ck.comp(z, wm)?;
        if em != zm {
            let u = pure(self.ck, em, zm)?;
            k = self.cat(k, Some(u))?;
            em = zm;
        }
        let (mut acc, mut g1) = (None, g);
        if let Some(k) = k {
            // g ≡ (k ▹ p) ; g1
            let (from, to) = (self.ck.comp(em, pb.p)?, self.ck.comp(s, pb.d)?);
            g1 = normal(self.ck, from, &atoms, to)?;
            let kp = wr(self.ck, k, pb.p)?;
            let g2 = tr(self.ck, kp, g1)?;
            let q = self.same(g, g2)?;
            let w = self.lem("MOVG", pb, &[top, e, s, g, g2, q])?;
            let w2 = self.lem("MVF", pb, &[top, e, s, em, k, g1])?;
            acc = self.cat(Some(w), Some(w2))?;
        }
        let (_, fd) = self.sides(wc)?;
        let (w0, o) = self.sides(wi)?;
        let Tm::Sg(SgK::Car(0), b0, _) = self.ck.st.tmd(o).clone() else { return no(self.ck, "an object that is no pullback,", o) };
        let pb0 = self.pullback(o, b0)?;
        if (pb0.p, pb0.e) != (pb.p, pb.e) {
            return no(self.ck, "a value of another family,", wm);
        }
        let Tm::Coh(_, a) = self.ck.st.tmd(fd).clone() else { return Err("internal: the cell of a value".into()) };
        let f = a[2];
        let pi = self.lem("START", pb0, &[w0, wm, f, wc, wi, wj, top, z])?;
        let mut st = self.state(pb0, pi)?;
        for a in &atoms[1..] {
            if let Some((x, _)) = self.letter_of(pb.p, a)? {
                if !a.post.is_empty() {
                    return no(self.ck, "a path in the base through", a.cell);
                }
                if x != st.pb.d {
                    // the same point over x, as a closure
                    st = self.rebase(st, em, x, &a.pre)?;
                }
                let w = self.letter(&st, a)?;
                // (e, s, g) ; |e₀| ≡ (e, s, g′)
                let (l, _) = self.sides(w.1)?;
                let Tm::Coh(_, la) = self.ck.st.tmd(l).clone() else { return Err("internal: a letter".into()) };
                let c = wr(self.ck, st.pi, la[4])?;
                let back = self.ck.esym1(w.1)?;
                let pi = self.ck.etr_any(back, c)?;
                st = self.state(w.0, pi)?;
                self.step("letter of a path");
                continue;
            }
            // a cell that moves s
            let mut dw = maps(self.ck, st.pb.d)?;
            if !a.post.ends_with(&dw) {
                // it moves a part of the map to the base too: read the point
                // over the part that stays
                let n = dw.iter().rev().zip(a.post.iter().rev()).take_while(|(x, y)| x == y).count();
                let Some(d) = line(self.ck, &a.post[a.post.len() - n..])? else { return no(self.ck, "a path in the base through", a.cell) };
                let all = [maps(self.ck, st.s)?, dw.clone()].concat();
                let s2 = match line(self.ck, &all[..all.len() - n])? { Some(s) => s, None => self.ck.id(top)? };
                let pb2 = Pb { s: ends(self.ck, d)?.0, d, ..st.pb };
                let (u, v) = (self.ck.comp(st.s, st.pb.d)?, self.ck.comp(s2, d)?);
                let c = pure(self.ck, u, v)?;
                let g = tr(self.ck, st.g, c)?;
                let (w, _) = self.change(st, pb2, em, s2, g)?;
                st = self.state(pb2, w)?;
                dw = dw[dw.len() - n..].to_vec();
            }
            if a.post.is_empty() {
                return no(self.ck, "a path in the base through", a.cell);
            }
            let inner = Atom { post: a.post[..a.post.len() - dw.len()].to_vec(), ..a.clone() };
            let k = atom_cell(self.ck, &inner)?;
            let (from, to) = sides(self.ck, k)?;
            st = self.shift(st, from)?;
            let w = self.lem("MVS", st.pb, &[top, em, st.s, st.g, to, k])?;
            let w = self.ck.esym1(w)?;
            let pi = self.ck.etr_any(w, st.pi)?;
            st = self.state(st.pb, pi)?;
            self.step("move of the parameter");
        }
        let (last, t) = if st.pb == pb {
            st = self.shift(st, s)?;
            let q = self.same(g1, st.g)?;
            let w = self.lem("MOVG", pb, &[top, em, s, g1, st.g, q])?;
            (self.ck.etr_any(w, st.pi)?, st.t)
        } else {
            self.change(st, pb, em, s, g1)?
        };
        let acc = self.cat(acc, Some(last))?.unwrap();
        if self.sides(acc)? != (pk, t) {
            return Err("internal: a moved point has the wrong ends".into());
        }
        Ok((acc, t))
    }

    /// The point (e, s, g) over d as (e, a, g) over x, for s ; d and a ; x the
    /// same word. With π : (e, s, g) ≡ t it is made from t, as
    /// (t ; pe, a, (t ▹ o) ; (κ ▹ d)) with κ : t ; pb ≡ s. So its path is read
    /// off the value of t, and the letters of g do not come back.
    fn rebase(&mut self, st: St, e: TmId, x: TmId, a: &[TmId]) -> R<St> {
        self.step("point over another map to the base");
        let top = self.ck.top_obj();
        let s = match line(self.ck, a)? { Some(s) => s, None => self.ck.id(top)? };
        let d = st.pb.d;
        let pb = Pb { s: ends(self.ck, x)?.0, d: x, ..st.pb };
        let (u, v) = (self.ck.comp(st.s, d)?, self.ck.comp(s, x)?);
        let c = pure(self.ck, u, v)?;
        let g = tr(self.ck, st.g, c)?;
        let (q, t) = self.sides(st.pi)?;
        let (_, o) = self.io(q)?;
        let Tm::Sg(SgK::Car(0), b, _) = self.ck.st.tmd(o).clone() else { return Err("internal: base change".into()) };
        let (pe, ps, po) = (self.part(b, 1), self.part(b, 2), self.part(b, 3));
        let old = [top, e, st.s, st.g];
        let (ke, kb) = (self.lem("PKE", st.pb, &old)?, self.lem("PKB", st.pb, &old)?);
        // the path of y, for k : y ; pb ≡ s
        let along = |ck: &mut Checker, y: TmId, k: TmId| -> R<TmId> {
            let l = wl(ck, y, po)?;
            let (e1, w1) = sides(ck, l)?;
            let e2 = ck.comp(y, pe)?;
            let from = ck.comp(e2, pb.p)?;
            let h = pure(ck, from, e1)?;
            let m = wr(ck, k, d)?;
            let to = sides(ck, m)?.0;
            let j = pure(ck, w1, to)?;
            let l = tr(ck, h, l)?;
            let l = tr(ck, l, j)?;
            let l = tr(ck, l, m)?;
            tr(ck, l, c)
        };
        // (e, a, g) ≡ (q ; pe, a, its path)
        let gq = along(self.ck, q, kb)?;
        let e1 = self.ck.comp(q, pe)?;
        let w = self.lem("MVF", pb, &[top, e1, s, e, ke, g])?;
        let kp = wr(self.ck, ke, pb.p)?;
        let g2 = tr(self.ck, kp, g)?;
        let sm = self.same(g2, gq)?;
        let w2 = self.lem("MOVG", pb, &[top, e1, s, g2, gq, sm])?;
        let w = self.ck.esym1(w)?;
        let w = self.ck.etr_any(w, w2)?;
        // then along π, with κ = (π⁻¹ ▹ pb) ; kb
        let ctr = Ctr::Pt { flip: false, u: q, y: t, c: st.pi };
        let kappa = |ck: &mut Checker, z: TmId| -> R<TmId> {
            let z = wr(ck, z, ps)?;
            let z = sy(ck, z)?;
            tr(ck, z, kb)
        };
        let r = self.ck.refl(q)?;
        let k1 = kappa(self.ck, r)?;
        let gr = along(self.ck, q, k1)?;
        let sm = self.along_refl(q, pe, ps, po, kb, d, pb, c, gq, gr)?;
        let w3 = self.lem("MOVG", pb, &[top, e1, s, gq, gr, sm])?;
        let (l, r1) = self.sides(w3)?;
        let Tm::Sg(k0, b0, _) = self.ck.st.tmd(r1).clone() else { return Err("internal: base change".into()) };
        let w3 = ctr.carry(self.ck, w3, &mut |ck, _, e| {
            let k = kappa(ck, e[1])?;
            let g = along(ck, e[0], k)?;
            let y = ck.comp(e[0], pe)?;
            Ok((l, ck.st.tm(Tm::Sg(k0.clone(), b0, vec![top, y, s, g]))))
        })?;
        let w = self.ck.etr_any(w, w3)?;
        self.state(pb, w)
    }

    /// the path of q with κ = kb is the one with κ = (1 ▹ pb)⁻¹ ; kb
    #[allow(clippy::too_many_arguments)]
    fn along_refl(&mut self, q: TmId, pe: TmId, ps: TmId, po: TmId, kb: TmId, d: TmId, pb: Pb, c: TmId, gq: TmId, gr: TmId) -> R<TmId> {
        let ck = &mut *self.ck;
        // both end in ((l ; m) ; c), with m = kb ▹ d
        let _ = (pe, po, pb);
        let (from, _) = sides(ck, gq)?;
        let split = |ck: &Checker, g: TmId| -> R<(TmId, TmId)> {
            // tr(tr(l, m), c)
            let Tm::Coh(_, a) = ck.st.tmd(g) else { return Err("internal: a path".into()) };
            let Tm::Coh(_, b) = ck.st.tmd(a[a.len() - 3]) else { return Err("internal: a path".into()) };
            Ok((b[b.len() - 3], b[b.len() - 1]))
        };
        let (l, _) = split(ck, gq)?;
        let qs = ck.comp(q, ps)?;
        let (x, y) = ends(ck, q)?;
        let _ = y;
        let r = ck.refl(q)?;
        let z = { let z = wr(ck, r, ps)?; sy(ck, z)? };
        // (1 ▹ pb)⁻¹ ≡ 1
        let one = {
            let mut w = Wd::default();
            let bq = w.read(ck, q)?;
            let bs = w.read(ck, ps)?;
            w.coh(ck, format!("refl whisk {} {}", bq.key(), bs.key()), &mut |ck, w| {
                let (q, ps) = (w.mk(ck, &bq)?, w.mk(ck, &bs)?);
                let r = ck.refl(q)?;
                let z = wr(ck, r, ps)?;
                let z = sy(ck, z)?;
                let u = ck.comp(q, ps)?;
                Ok((z, ck.refl(u)?))
            })?
        };
        let (s, f) = (sides(ck, kb)?.1, from);
        let sx = ends(ck, qs)?.1;
        let bx = ends(ck, d)?.1;
        let end = sides(ck, c)?.1;
        let args = [x, sx, bx, d, qs, s, f, end, l, z, kb, c, one];
        let w = free(ck, "along refl".into(), &args, &mut |ck, t, i| {
            let e = |ck: &mut Checker, a: TmId, b: TmId| -> R<TyId> { let t = ck.infer(a)?; Ok(ck.eqt(t, a, b)) };
            match i {
                0..=2 => Ok(ck.st.star),
                3 => Ok(ck.mapt(t[1], t[2])),
                4 | 5 => Ok(ck.mapt(t[0], t[1])),
                6 | 7 => Ok(ck.mapt(t[0], t[2])),
                8 => { let b = ck.comp(t[4], t[3])?; e(ck, t[6], b) }
                9 => e(ck, t[4], t[4]),
                10 => e(ck, t[4], t[5]),
                11 => { let a = ck.comp(t[5], t[3])?; e(ck, a, t[7]) }
                12 => { let r = ck.refl(t[4])?; e(ck, t[9], r) }
                _ => {
                    let mut one = |ck: &mut Checker, k: TmId| -> R<TmId> { let m = wr(ck, k, t[3])?; let l = tr(ck, t[8], m)?; tr(ck, l, t[11]) };
                    let a = one(ck, t[10])?;
                    let k = tr(ck, t[9], t[10])?;
                    let b = one(ck, k)?;
                    e(ck, a, b)
                }
            }
        })?;
        if sides(ck, w)? != (gq, gr) {
            return Err("internal: the path of a point".into());
        }
        Ok(w)
    }

    /// (e, s, g) over d, for the point st over D = b ; d: it is st ; B with the
    /// map B : Pb(p, b ; d) → Pb(p, d)
    fn change(&mut self, st: St, pb: Pb, e: TmId, s: TmId, g: TmId) -> R<(TmId, TmId)> {
        let top = self.ck.top_obj();
        let (dw, ds) = (maps(self.ck, pb.d)?, maps(self.ck, st.pb.d)?);
        if !ds.ends_with(&dw) {
            return no(self.ck, "a path in the base that ends over", st.pb.d);
        }
        self.step("base change");
        let (q, _) = self.sides(st.pi)?;
        let (_, o) = self.io(q)?;
        let Tm::Sg(SgK::Car(0), b, _) = self.ck.st.tmd(o).clone() else { return Err("internal: base change".into()) };
        let (pe, ps, po) = (self.part(b, 1), self.part(b, 2), self.part(b, 3));
        let s1 = match line(self.ck, &ds[..ds.len() - dw.len()])? { Some(b) => self.ck.comp(ps, b)?, None => ps };
        let (u, v) = (self.ck.comp(ps, st.pb.d)?, self.ck.comp(s1, pb.d)?);
        let c = pure(self.ck, u, v)?;
        let o1 = tr(self.ck, po, c)?;
        let pull = self.lem("PULL", pb, &[o, pe, s1, o1, top, q])?; // q ; B ≡ (q;pe, q;s1, …)
        let (qb, _) = self.sides(pull)?;
        let Tm::Coh(_, qa) = self.ck.st.tmd(qb).clone() else { return Err("internal: base change".into()) };
        // the s of it moves to s: q ; pb ≡ s′ by β, and the rest is pure
        let sg = [e, st.s, st.g];
        let kb = self.lem("PKB", st.pb, &[top, sg[0], sg[1], sg[2]])?;
        let k = match line(self.ck, &ds[..ds.len() - dw.len()])? { Some(b) => wr(self.ck, kb, b)?, None => kb };
        let (from, to) = sides(self.ck, k)?;
        let pi = self.ck.esym1(pull)?;
        let mut cur = self.state(pb, pi)?;
        let e1 = self.ck.comp(q, pe)?;
        cur = self.shift(cur, from)?;
        let w = self.lem("MVS", pb, &[top, e1, cur.s, cur.g, to, k])?;
        let w = self.ck.esym1(w)?;
        let pi = self.ck.etr_any(w, cur.pi)?;
        cur = self.state(pb, pi)?;
        cur = self.shift(cur, s)?;
        // and its e to e
        let ke = self.lem("PKE", st.pb, &[top, sg[0], sg[1], sg[2]])?;
        let w = self.lem("MVF", pb, &[top, e1, s, e, ke, g])?;
        let kp = wr(self.ck, ke, pb.p)?;
        let g2 = tr(self.ck, kp, g)?;
        let sm = self.same(g2, cur.g)?;
        let w2 = self.lem("MOVG", pb, &[top, e1, s, g2, cur.g, sm])?;
        let w = self.ck.esym1(w)?;
        let w = self.ck.etr_any(w, w2)?;
        let w = self.ck.etr_any(w, cur.pi)?; // (e, s, g) ≡ q ; B
        let c = wr(self.ck, st.pi, qa[4])?;
        let w = self.ck.etr_any(w, c)?;
        let (_, t) = self.sides(w)?;
        Ok((w, t))
    }

    /// s ≡ s′ by a pure coherence
    fn shift(&mut self, st: St, s2: TmId) -> R<St> {
        if st.s == s2 {
            return Ok(st);
        }
        let top = self.ck.top_obj();
        let k = pure(self.ck, st.s, s2)?;
        let (l, _) = self.sides(st.pi)?;
        let Tm::Sg(_, _, sg) = self.ck.st.tmd(l).clone() else { return Err("internal: a moved point".into()) };
        let w = self.lem("MVS", st.pb, &[top, sg[1], st.s, st.g, s2, k])?;
        let w = self.ck.esym1(w)?;
        let pi = self.ck.etr_any(w, st.pi)?;
        self.state(st.pb, pi)
    }
    fn state(&mut self, pb: Pb, pi: TmId) -> R<St> {
        let (l, t) = self.sides(pi)?;
        match self.ck.st.tmd(l).clone() {
            Tm::Sg(SgK::Lift(0), _, a) if a.len() == 4 => Ok(St { pb, s: a[2], g: a[3], t, pi }),
            _ => Err("internal: a moved point".into()),
        }
    }
    /// the ends of an atom that is a letter r^±1 with a value over it, in the
    /// family p
    fn letter_of(&mut self, p: TmId, a: &Atom) -> R<Option<(TmId, TmId)>> {
        let Tm::Sg(SgK::Up(k), b, _) = *self.ck.st.tmd(a.cell) else { return Ok(None) };
        let stars = self.ck.sig_stars(b);
        if !stars.iter().any(|s| s.at == k + 1 && matches!(s.k, StarK::OverC(..))) {
            return Ok(None);
        }
        if !stars.iter().any(|s| matches!(s.k, StarK::El(_)) && self.ck.st.tm(Tm::Sg(SgK::Up(s.at + 1), b, vec![])) == p) {
            return Ok(None);
        }
        let (x, y) = self.sides(a.cell)?;
        Ok(Some(if a.inv { (y, x) } else { (x, y) }))
    }

    /// the step at an atom that is a letter r^±1 with a value over it, and the
    /// pullback it ends in
    fn letter(&mut self, st: &St, a: &Atom) -> R<(Pb, TmId)> {
        let Tm::Sg(SgK::Up(k), b, _) = *self.ck.st.tmd(a.cell) else { return Err("internal: a letter".into()) };
        let stars = self.ck.sig_stars(b);
        let mut el = None;
        for s in &stars {
            match &s.k {
                StarK::El(vs) => {
                    if self.part(b, s.at + 1) == st.pb.p {
                        el = Some((s.at, *vs));
                    }
                }
                StarK::OverC(h, c, inv) if s.at == k + 1 && inv.len() == 2 => {
                    let Some((at, vs)) = el else { continue };
                    if vs.cart {
                        return no(self.ck, "a cartesian family,", st.pb.p);
                    }
                    let ups = self.ck.sig_upsilon(b)?;
                    let ups = &ups[..s.at as usize];
                    let (x, y) = self.sides(a.cell)?;
                    let mut args = vec![st.pb.x, st.pb.s];
                    args.extend((at..at + 8).map(|i| ups[i as usize]));
                    args.extend([x, y, a.cell]);
                    for t in [*h, *c, inv[0], inv[1]] {
                        args.push(self.ck.st.open_tm(t, ups));
                    }
                    args.extend([self.part(b, s.at), self.part(b, s.at + 1)]);
                    let (l, _) = self.sides(st.pi)?;
                    let Tm::Sg(_, _, sg) = self.ck.st.tmd(l).clone() else { return Err("internal: a moved point".into()) };
                    args.extend([sg[1], st.s, st.g]);
                    let n = format!("{}.{}", if vs.before { "over" } else { "after" }, if a.inv { "LET1I" } else { "LET1" });
                    let w = lemma(self.ck, &n, &args)?;
                    return Ok((Pb { d: if a.inv { x } else { y }, ..st.pb }, w));
                }
                _ => {}
            }
        }
        no(self.ck, "a letter without inverse data,", a.cell)
    }
}
