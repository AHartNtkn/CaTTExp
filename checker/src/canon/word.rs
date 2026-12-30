//! Closed cells of type ≡ between maps, as words (notes/canonicity-algorithm.md
//! §8.7). A composite of maps is read as a word of maps with its brackets, and
//! a coherence between maps as a chain of *pure* coherences (associativity and
//! units only) and of cells of its context whiskered by maps.
//!
//! Every equation here is one coherence, given by a function of its leaves.
//! It is used at new variables, for the head, and at the actual terms. So the
//! same term may occur at two leaves.

use super::con::R;
use crate::check::Checker;
use crate::syntax::*;

/// Brackets over a word. The leaves are numbered from the left. An identity
/// has the number of leaves before it, which says at which object it is.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum B {
    L(usize),
    C(Box<B>, Box<B>),
    I(usize),
}

pub fn c(a: B, b: B) -> B {
    B::C(Box::new(a), Box::new(b))
}

impl B {
    pub fn key(&self) -> String {
        match self {
            B::L(_) => "x".into(),
            B::I(_) => "1".into(),
            B::C(a, b) => format!("({}{})", a.key(), b.key()),
        }
    }
    /// the brackets with every number moved by k
    pub fn shift(&self, k: usize) -> B {
        match self {
            B::L(i) => B::L(i + k),
            B::I(i) => B::I(i + k),
            B::C(a, b) => c(a.shift(k), b.shift(k)),
        }
    }
}

/// a word of maps, with its objects
#[derive(Clone, Default, Debug)]
pub struct Wd {
    pub objs: Vec<TmId>,
    pub maps: Vec<TmId>,
}

/// the source and the target of a map with one input
pub fn ends(ck: &mut Checker, f: TmId) -> R<(TmId, TmId)> {
    let t = ck.infer(f)?;
    match ck.st.tyd(t).clone() {
        Ty::Arr(b, x, y) if b == ck.st.star => Ok((x, y)),
        _ => Err(format!("{}a cell between maps without inputs or with several", super::point::STUCK)),
    }
}
/// f, g for c : f ≡ g
pub fn sides(ck: &mut Checker, c: TmId) -> R<(TmId, TmId)> {
    let t = ck.infer(c)?;
    match ck.st.tyd(t).clone() {
        Ty::Eqv(_, a, b) => Ok((a, b)),
        _ => Err("internal: not a cell of type ≡".into()),
    }
}

impl Wd {
    /// t as brackets over new leaves at the end of the word
    pub fn read(&mut self, ck: &mut Checker, t: TmId) -> R<B> {
        if self.objs.is_empty() {
            let (x, _) = ends(ck, t)?;
            self.objs.push(x);
        }
        if let Tm::Coh(h, a) = ck.st.tmd(t).clone() {
            if h == ck.canon["comp0"] {
                let f = self.read(ck, a[2])?;
                return Ok(c(f, self.read(ck, a[4])?));
            }
            if h == ck.canon["id0"] {
                return Ok(B::I(self.maps.len()));
            }
        }
        let (_, y) = ends(ck, t)?;
        self.maps.push(t);
        self.objs.push(y);
        Ok(B::L(self.maps.len() - 1))
    }
    pub fn of(ck: &mut Checker, maps: &[TmId]) -> R<Wd> {
        let mut w = Wd::default();
        for &m in maps {
            let (x, y) = ends(ck, m)?;
            if w.objs.is_empty() {
                w.objs.push(x);
            }
            w.objs.push(y);
            w.maps.push(m);
        }
        Ok(w)
    }
    pub fn mk(&self, ck: &mut Checker, b: &B) -> R<TmId> {
        Ok(match b {
            B::L(i) => self.maps[*i],
            B::I(i) => ck.id(self.objs[*i])?,
            B::C(a, b) => {
                let (a, b) = (self.mk(ck, a)?, self.mk(ck, b)?);
                ck.comp(a, b)?
            }
        })
    }
    /// l ≡ r, both given by the word: one coherence over its maps
    pub fn coh(&self, ck: &mut Checker, key: String, lr: &mut dyn FnMut(&mut Checker, &Wd) -> R<(TmId, TmId)>) -> R<TmId> {
        let n = self.objs.len();
        let args = [&self.objs[..], &self.maps[..]].concat();
        ck.coh_with("canon_word", format!("canon {} {}", n, key), &args, &mut |ck, l, i| {
            if i < n {
                return Ok(ck.st.star);
            }
            if i < 2 * n - 1 {
                return Ok(ck.mapt(l[i - n], l[i - n + 1]));
            }
            let (a, b) = lr(ck, &Wd { objs: l[..n].to_vec(), maps: l[n..].to_vec() })?;
            let t = ck.infer(a)?;
            Ok(ck.eqt(t, a, b))
        })
    }
    /// the pure coherence between two ways to bracket the word
    pub fn pure(&self, ck: &mut Checker, a: &B, b: &B) -> R<TmId> {
        self.coh(ck, format!("pure {} {}", a.key(), b.key()), &mut |ck, w| Ok((w.mk(ck, a)?, w.mk(ck, b)?)))
    }
}

/// two maps with the same word, and the pure coherence between them
pub fn pure(ck: &mut Checker, u: TmId, v: TmId) -> R<TmId> {
    let (w, a, b) = same_word(ck, u, v)?;
    w.pure(ck, &a, &b)
}
pub fn same_word(ck: &mut Checker, u: TmId, v: TmId) -> R<(Wd, B, B)> {
    let (mut w, mut w2) = (Wd::default(), Wd::default());
    let a = w.read(ck, u)?;
    let b = w2.read(ck, v)?;
    if w.maps != w2.maps {
        return Err(format!("{}{} and {} are not the same composite", super::point::STUCK, ck.pp(u), ck.pp(v)));
    }
    Ok((w, a, b))
}

/// a coherence whose leaves are `n` objects and then the given terms, with
/// the types that `ty` gives
pub fn free(ck: &mut Checker, key: String, args: &[TmId], f: &mut dyn FnMut(&mut Checker, &[TmId], usize) -> R<TyId>) -> R<TmId> {
    ck.coh_with("canon_cells", format!("canon cells {}", key), args, f)
}

/// a lemma of over.ktt at its arguments
pub fn lemma(ck: &mut Checker, name: &str, args: &[TmId]) -> R<TmId> {
    let (params, body) = ck.core.get(name).cloned().ok_or_else(|| format!("internal: the lemma {} is not loaded", name))?;
    if params.len() != args.len() {
        return Err(format!("internal: {} has {} parameters, not {}", name, params.len(), args.len()));
    }
    let s = params.into_iter().zip(args.iter().copied()).collect();
    let t = ck.st.subst_tm(body, &s, &mut Default::default());
    ck.infer(t).map_err(|e| format!("internal: {}: {}", name, e))?;
    Ok(t)
}
pub fn tr(ck: &mut Checker, a: TmId, b: TmId) -> R<TmId> {
    let (f, g) = sides(ck, a)?;
    let (_, h) = sides(ck, b)?;
    let (x, y) = ends(ck, f)?;
    lemma(ck, "over.TR", &[x, y, f, g, h, a, b])
}
pub fn sy(ck: &mut Checker, a: TmId) -> R<TmId> {
    let (f, g) = sides(ck, a)?;
    let (x, y) = ends(ck, f)?;
    lemma(ck, "over.SY", &[x, y, f, g, a])
}
pub fn wl(ck: &mut Checker, h: TmId, a: TmId) -> R<TmId> {
    let (f, g) = sides(ck, a)?;
    let (x, y) = ends(ck, h)?;
    let (_, z) = ends(ck, f)?;
    lemma(ck, "over.WL", &[x, y, z, h, f, g, a])
}
pub fn wr(ck: &mut Checker, a: TmId, h: TmId) -> R<TmId> {
    let (f, g) = sides(ck, a)?;
    let (x, y) = ends(ck, f)?;
    let (_, z) = ends(ck, h)?;
    lemma(ck, "over.WR", &[x, y, z, f, g, h, a])
}
/// pre ; (a ; post), where each may be missing
pub fn around(ck: &mut Checker, pre: Option<TmId>, a: TmId, post: Option<TmId>) -> R<TmId> {
    let t = match post { Some(q) => ck.comp(a, q)?, None => a };
    match pre { Some(p) => ck.comp(p, t), None => Ok(t) }
}
/// the same for a cell
pub fn at(ck: &mut Checker, pre: Option<TmId>, a: TmId, post: Option<TmId>) -> R<TmId> {
    let t = match post { Some(q) => wr(ck, a, q)?, None => a };
    match pre { Some(p) => wl(ck, p, t), None => Ok(t) }
}
/// c or c⁻¹
pub fn dir(ck: &mut Checker, a: TmId, inv: bool) -> R<TmId> {
    if inv { sy(ck, a) } else { Ok(a) }
}
/// a composite of maps, bracketed to the left; None if there are none
pub fn line(ck: &mut Checker, maps: &[TmId]) -> R<Option<TmId>> {
    let mut acc = None;
    for &m in maps {
        acc = Some(match acc { None => m, Some(a) => ck.comp(a, m)? });
    }
    Ok(acc)
}

/// A step of the chain that a coherence is. The numbers are entries of its
/// context.
#[derive(Clone, Debug)]
pub enum El {
    /// a pure coherence: the word, its first object, the two bracketings
    P(Vec<usize>, usize, B, B),
    /// the cell x or x⁻¹, with words before and after it
    A(Vec<usize>, usize, bool, Vec<usize>),
}

/// The chain of a coherence h between maps with one input, from its source to
/// its target, or back. The search is over the words of the context: a cell
/// of type ≡ replaces one of its ends by the other. The coherence that joins h
/// to its chain (`joined`) is checked by the rule, so a wrong chain is refused.
pub fn chain(ck: &mut Checker, h: HeadId, inv: bool) -> R<Vec<El>> {
    let hd = ck.st.heads.get(h).clone();
    let es = ck.st.ctxs.get(hd.ctx).clone();
    let xs = ck.head_gens_pub(h);
    let no = |ck: &Checker| format!("{}a coherence that is no composite of the cells in it, {}", super::point::STUCK, ck.st.head_names.get(&h).cloned().unwrap_or_default());
    let star = ck.st.star;
    let ty = ck.st.inst_ty(hd.ty, &xs);
    let Ty::Eqv(m, l, r) = ck.st.tyd(ty).clone() else { return Err(no(ck)) };
    let Ty::Arr(b, x0, _) = ck.st.tyd(m).clone() else { return Err(no(ck)) };
    if b != star {
        return Err(format!("{}a cell between cells", super::point::STUCK));
    }
    let num = |t: TmId| xs.iter().position(|&x| x == t);
    // a composite, as a word of entries
    let word = |ck: &mut Checker, t: TmId| -> R<Option<(Vec<usize>, B)>> {
        let mut w = Wd::default();
        let b = w.read(ck, t)?;
        Ok(w.maps.iter().map(|&m| num(m)).collect::<Option<Vec<_>>>().map(|v| (v, b)))
    };
    let mut cells = vec![];
    for (i, &x) in xs.iter().enumerate() {
        let t = ck.st.inst_ty(es[i].ty, &xs);
        if let Ty::Eqv(m, u, v) = ck.st.tyd(t).clone() {
            if matches!(ck.st.tyd(m), Ty::Arr(b, ..) if *b == star) {
                if let (Some(u), Some(v)) = (word(ck, u)?, word(ck, v)?) {
                    let (o, _) = { let (f, _) = sides(ck, x)?; ends(ck, f)? };
                    cells.push((i, num(o), u, v));
                }
            }
        }
    }
    let (Some(from), Some(to)) = (word(ck, l)?, word(ck, r)?) else { return Err(no(ck)) };
    let (from, to) = if inv { (to, from) } else { (from, to) };
    let first = num(x0).ok_or_else(|| no(ck))?;
    let mut outs = vec![0; xs.len()];
    for (i, e) in es.iter().enumerate() {
        let t = ck.st.inst_ty(e.ty, &xs);
        if let Ty::Arr(b, _, y) = ck.st.tyd(t).clone() {
            if b == star {
                outs[i] = num(y).ok_or_else(|| no(ck))?;
            }
        }
    }
    // breadth first over words
    let mut seen: Vec<(Vec<usize>, usize, usize, bool, usize)> = vec![(from.0.clone(), 0, 0, false, 0)];
    let mut k = 0;
    while seen[k].0 != to.0 {
        let w = seen[k].0.clone();
        for (ci, (_, o, u, v)) in cells.iter().enumerate() {
            for back in [false, true] {
                let (a, b) = if back { (&v.0, &u.0) } else { (&u.0, &v.0) };
                for p in 0..=w.len() {
                    if !w[p..].starts_with(a) {
                        continue;
                    }
                    let here = if p == 0 { first } else { outs[w[p - 1]] };
                    if Some(here) != *o {
                        continue;
                    }
                    let n = [&w[..p], &b[..], &w[p + a.len()..]].concat();
                    if !seen.iter().any(|s| s.0 == n) {
                        seen.push((n, k, ci, back, p));
                    }
                }
            }
        }
        k += 1;
        if k >= seen.len() || k > 2000 {
            return Err(no(ck));
        }
    }
    let mut path = vec![];
    while k != 0 {
        let (_, prev, ci, back, p) = seen[k].clone();
        path.push((ci, back, p));
        k = prev;
    }
    path.reverse();
    let left = |lo: usize, n: usize| (lo..lo + n).map(B::L).reduce(c);
    let round = |pre: usize, a: &B, an: usize, post: usize| {
        let mut t = a.shift(pre);
        if let Some(q) = left(pre + an, post) {
            t = c(t, q);
        }
        match left(0, pre) { Some(p) => c(p, t), None => t }
    };
    let mut out = vec![];
    let (mut w, mut b) = from;
    for (ci, back, p) in path {
        let (i, _, u, v) = &cells[ci];
        let (s, t) = if back { (v, u) } else { (u, v) };
        let (pre, post) = (w[..p].to_vec(), w[p + s.0.len()..].to_vec());
        out.push(El::P(w.clone(), first, b, round(pre.len(), &s.1, s.0.len(), post.len())));
        b = round(pre.len(), &t.1, t.0.len(), post.len());
        w = [&pre[..], &t.0[..], &post[..]].concat();
        out.push(El::A(pre, *i, back, post));
    }
    out.push(El::P(w, first, b, to.1));
    Ok(out)
}

/// the cell of a step, at values of the entries
pub fn step(ck: &mut Checker, vals: &[TmId], e: &El) -> R<TmId> {
    match e {
        El::P(w, o, a, b) => entry_word(ck, vals, w, *o)?.pure(ck, a, b),
        El::A(pre, x, inv, post) => {
            let p = line(ck, &pre.iter().map(|&i| vals[i]).collect::<Vec<_>>())?;
            let q = line(ck, &post.iter().map(|&i| vals[i]).collect::<Vec<_>>())?;
            let x = dir(ck, vals[*x], *inv)?;
            at(ck, p, x, q)
        }
    }
}
pub fn entry_word(ck: &mut Checker, vals: &[TmId], w: &[usize], o: usize) -> R<Wd> {
    let mut wd = Wd::of(ck, &w.iter().map(|&i| vals[i]).collect::<Vec<_>>())?;
    if wd.objs.is_empty() {
        wd.objs.push(vals[o]);
    }
    Ok(wd)
}
/// the composite of cells, bracketed to the left
pub fn fold(ck: &mut Checker, first: TmId, rest: &[TmId]) -> R<TmId> {
    let mut acc = first;
    for &k in rest {
        acc = tr(ck, acc, k)?;
    }
    Ok(acc)
}

/// h[vals], or its inverse, ≡ the composite of its chain
pub fn joined(ck: &mut Checker, h: HeadId, vals: &[TmId], inv: bool, els: &[El]) -> R<TmId> {
    let hd = ck.st.heads.get(h).clone();
    let es = ck.st.ctxs.get(hd.ctx).clone();
    free(ck, format!("chain {} {}", h, inv), vals, &mut |ck, l, i| {
        if i < es.len() {
            return Ok(ck.st.inst_ty(es[i].ty, l));
        }
        let x = ck.st.tm(Tm::Coh(h, l.to_vec()));
        let x = dir(ck, x, inv)?;
        let ks = els.iter().map(|e| step(ck, l, e)).collect::<R<Vec<_>>>()?;
        let y = fold(ck, ks[0], &ks[1..])?;
        let t = ck.infer(x)?;
        Ok(ck.eqt(t, x, y))
    })
}
