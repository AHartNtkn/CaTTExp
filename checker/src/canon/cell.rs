//! Closed cells of type ≡ between maps (notes/canonicity-algorithm.md §7 and
//! §8.8): the steps for a cell that is no coherence. Each gives an equal cell
//! with less in it, until it is a word of generators.
//!
//! - (con) at a type of cells u(e) ≡ v(e): p⦃e⦄ ≡ N_u ; (p′ ; N_v⁻¹), where
//!   N_u moves the end through the composite u, and p′ is p, or p ▹ h_X at
//!   (mor);
//! - a map [σ] out of a first structure after a cell c_d of it: σ_d, between
//!   the β cells of the ends.

use super::con::{read, Ctr, R};
use super::over::{conj, flat_b, tr3, unconj, with_hyps, Kind, Par};
use super::point::Pts;
use super::word::*;
use crate::check::Checker;
use crate::syntax::*;

/// A word with two ways to bracket it. The maps are leaves even where they are
/// composites or identities, so that a path has one form at every endpoint.
type Seg = (Wd, B, B);

/// the cells in order, with a pure cell before each and after the last
fn path(ck: &mut Checker, segs: &[Seg], cells: &[TmId]) -> R<TmId> {
    let mut out = vec![];
    for (i, (w, a, b)) in segs.iter().enumerate() {
        out.push(w.pure(ck, a, b)?);
        out.extend(cells.get(i));
    }
    fold(ck, out[0], &out[1..])
}
/// The brackets pre ; (mid ; post), for mid of k maps after i others and
/// before q
pub(super) fn round(i: usize, k: usize, q: usize) -> B {
    let flat = |lo: usize, n: usize| (lo..lo + n).map(B::L).reduce(c);
    let m = flat(i, k).unwrap();
    let m = match flat(i + k, q) { Some(q) => c(m, q), None => m };
    match flat(0, i) { Some(p) => c(p, m), None => m }
}

/// u ; 1 ≡ u, with u as one map
fn unit(ck: &mut Checker, u: TmId) -> R<TmId> {
    Wd::of(ck, &[u])?.pure(ck, &c(B::L(0), B::I(1)), &B::L(0))
}

/// u(t) ≡ u(y) from k : t ≡ y, for the word w with the brackets b, where t is
/// at the places `hit`
fn move_all(ck: &mut Checker, w: &Wd, b: &B, hit: &[usize], y: TmId, k: TmId) -> R<TmId> {
    let n = w.maps.len();
    let mut cur = w.clone();
    let mut from = b.clone();
    let (mut segs, mut cells) = (vec![], vec![]);
    for &i in hit {
        let to = round(i, 1, n - i - 1);
        segs.push((cur.clone(), from, to.clone()));
        let (p, q) = (line(ck, &cur.maps[..i])?, line(ck, &cur.maps[i + 1..])?);
        cells.push(at(ck, p, k, q)?);
        cur.maps[i] = y;
        from = to;
    }
    segs.push((cur, from, b.clone()));
    path(ck, &segs, &cells)
}

/// the ends of a cell type u ≡ v between maps, or None
fn cell_type(ck: &Checker, t: TyId) -> Option<(TmId, TmId)> {
    match *ck.st.tyd(t) {
        Ty::Eqv(m, u, v) if matches!(ck.st.tyd(m), Ty::Arr(b, ..) if *b == ck.st.star) => Some((u, v)),
        _ => None,
    }
}

impl<'a> Pts<'a> {
    /// x ≡ x′ by one step, for a cell x that is no coherence. None if there is
    /// no step: x is a letter.
    pub(super) fn cell_step(&mut self, x: TmId) -> R<Option<TmId>> {
        if let Some((ctr, cty, p)) = read(self.ck, x)? {
            // at the point of the telescope, (con-β)
            if ctr.end() == ctr.start(self.ck)? {
                self.step("(con-β) at a cell");
                return Ok(Some(ctr.beta(self.ck, cty, p)));
            }
        }
        if let Tm::Opq(o, a) = self.ck.st.tmd(x).clone() {
            match self.ck.st.opqs[o as usize].name.as_str() {
                "eqv" => return self.cell_eqv(x, &a),
                "eqvo" => return Ok(None),
                _ => {}
            }
            return Ok(self.prim_con(x, o, &a).ok().map(|r| r.0));
        }
        let Some((ctr, cty, p)) = read(self.ck, x)? else { return Ok(None) };
        let e = ctr.end();
        let t = self.ck.st.open_ty(cty, &e);
        if cell_type(self.ck, t).is_none() {
            return Ok(None);
        }
        match ctr {
            Ctr::Pt { .. } => self.cell_pt(&ctr, cty, p),
            Ctr::Mor { .. } => match self.cell_lift(x, &ctr, p)? {
                Some(w) => Ok(Some(w)),
                None => self.cell_mor(&ctr, cty, p),
            },
            // the generators may stand in the ends of the cell
            Ctr::Lft { .. } => Ok(self.cell_before(&[], x)?.map(|r| r.0)),
        }
    }

    /// (eqv) at an arrow t that is |c| for a cell c, up to a cell e : t ≡ |c|:
    /// then eqv(t, …) ≡ c, since the two have equal arrows
    fn cell_eqv(&mut self, x: TmId, a: &[TmId]) -> R<Option<TmId>> {
        let n = a.len();
        let t = a[n - 5];
        let Some((c, e)) = self.lift_arrow(t)? else { return Ok(None) };
        self.step("(eqv) at the arrow of a cell");
        let ck = &mut *self.ck;
        let o = ck.eqv_op(t, a[n - 4], a[n - 3], a[n - 2], a[n - 1], true)?; // |x| ≡ t
        let e = arrows_tr(ck, o, e)?;
        let (u, v) = sides(ck, x)?;
        let (z, q) = ends(ck, u)?;
        let tt = ck.infer(t)?;
        let name = if matches!(ck.st.tyd(tt), Ty::Gap(..)) { "first.K" } else { "last.K" };
        Ok(Some(lemma(ck, name, &[z, q, u, v, x, c, e])?))
    }

    /// c and t ≡ |c| for an arrow t between maps: |c|, or a coherence of
    /// arrows that have such cells
    fn lift_arrow(&mut self, t: TmId) -> R<Option<(TmId, TmId)>> {
        let Tm::Coh(h, a) = self.ck.st.tmd(t).clone() else { return Ok(None) };
        let ck = &mut *self.ck;
        let tt = ck.infer(t)?;
        let (_, f, g) = ck.cell_parts(tt, "an arrow")?;
        if let Some(&c) = a.last() {
            if matches!(sides(ck, c), Ok(s) if s == (f, g)) && ck.abs_like(c, tt)? == t {
                let e = ck.refl(t)?;
                return Ok(Some((c, e)));
            }
        }
        // the entries that are arrows between maps
        let hd = ck.st.heads.get(h).clone();
        let es = ck.st.ctxs.get(hd.ctx).clone();
        let mut lifts = vec![None; a.len()];
        for i in 0..a.len() {
            let ti = self.ck.infer(a[i])?;
            if ti == self.ck.st.star || matches!(self.ck.st.tyd(ti), Ty::Eqv(..)) {
                continue;
            }
            let Ok((b, ..)) = self.ck.cell_parts(ti, "an entry") else { return Ok(None) };
            if b == self.ck.st.star {
                continue;
            }
            let Some(l) = self.lift_arrow(a[i])? else { return Ok(None) };
            lifts[i] = Some(l);
        }
        let ck = &mut *self.ck;
        // with the arrow i replaced by |cᵢ|; an entry after it whose type has
        // the arrow is not allowed for
        let n = a.len();
        let at: Vec<usize> = (0..n).filter(|&i| lifts[i].is_some()).collect();
        let xs = ck.head_gens_pub(h);
        let vs: Vec<VarId> = at.iter().filter_map(|&i| match ck.st.tmd(xs[i]) { Tm::Var(v) => Some(*v), _ => None }).collect();
        for e in &es {
            let ty = ck.st.inst_ty(e.ty, &xs);
            if ck.st.mentions_var_ty(ty, &vs) {
                return Ok(None);
            }
        }
        // the cell: a coherence over the same entries, with cᵢ for the arrows
        let args: Vec<TmId> = (0..n).map(|i| lifts[i].map_or(a[i], |l| l.0)).collect();
        let cell_ty = |ck: &mut Checker, l: &[TmId], i: usize| -> R<TyId> {
            let ty = ck.st.inst_ty(es[i].ty, l);
            if !at.contains(&i) {
                return Ok(ty);
            }
            let (_, x, y) = ck.cell_parts(ty, "an arrow")?;
            eq(ck, x, y)
        };
        let mk = |ck: &mut Checker, l: &[TmId]| -> R<TmId> {
            free(ck, format!("lift {}", h), l, &mut |ck, l, i| {
                if i < n {
                    return cell_ty(ck, l, i);
                }
                let ty = ck.st.inst_ty(hd.ty, l);
                let (_, x, y) = ck.cell_parts(ty, "an arrow")?;
                eq(ck, x, y)
            })
        };
        let c = mk(ck, &args)?;
        // and t ≡ |c| over the arrows, the cells and tᵢ ≡ |cᵢ|
        let all: Vec<TmId> = [&a[..], &at.iter().map(|&i| lifts[i].unwrap().0).collect::<Vec<_>>(), &at.iter().map(|&i| lifts[i].unwrap().1).collect::<Vec<_>>()].concat();
        let k = at.len();
        let e = free(ck, format!("lift abs {}", h), &all, &mut |ck, l, i| {
            if i < n {
                return Ok(ck.st.inst_ty(es[i].ty, l));
            }
            if i < n + k {
                return cell_ty(ck, l, at[i - n]);
            }
            if i < n + 2 * k {
                let j = i - n - k;
                let ti = ck.infer(l[at[j]])?;
                let r = ck.abs_like(l[n + j], ti)?;
                return Ok(ck.eqt(ti, l[at[j]], r));
            }
            let mut m = l[..n].to_vec();
            for j in 0..k {
                m[at[j]] = l[n + j];
            }
            let c = mk(ck, &m)?;
            let t = ck.st.tm(Tm::Coh(h, l[..n].to_vec()));
            let tt = ck.infer(t)?;
            let r = ck.abs_like(c, tt)?;
            Ok(ck.eqt(tt, t, r))
        })?;
        Ok(Some((c, e)))
    }

    /// (≡) at a cell c between maps: p⦃y, c⦄ ≡ N_u(c)⁻¹ ; (p ; N_v(c)), where
    /// N_u(c) : u(t) ≡ u(y) puts c at each y in the composite u
    fn cell_pt(&mut self, c: &Ctr, cty: TyId, p: TmId) -> R<Option<TmId>> {
        let Ctr::Pt { flip, u: t, .. } = *c else { return Ok(None) };
        if ends(self.ck, t).is_err() {
            return Ok(None);
        }
        let ck = &mut *self.ck;
        // the cell may not occur in the type, and y only as a map of a word
        let vs = c.gens(ck)?;
        let ts: Vec<TmId> = vs.iter().map(|&v| ck.st.var(v)).collect();
        let ty = ck.st.open_ty(cty, &ts);
        let Some((u, v)) = cell_type(ck, ty) else { return Ok(None) };
        for s in [u, v] {
            let mut w = Wd::default();
            w.read(ck, s)?;
            if w.maps.iter().chain(&w.objs).any(|&m| m != ts[0] && ck.st.mentions_var(m, &vs)) {
                return Ok(None);
            }
        }
        // each side with t at the places of y
        let mut ws = vec![];
        for s in [u, v] {
            let mut w = Wd::default();
            let b = w.read(ck, s)?;
            let hit: Vec<usize> = (0..w.maps.len()).filter(|&i| w.maps[i] == ts[0]).collect();
            for &i in &hit {
                w.maps[i] = t;
            }
            ws.push((w, b, hit));
        }
        let side = |ck: &mut Checker, i: usize, e: &[TmId]| -> R<TmId> {
            let (w, b, hit) = &ws[i];
            let k = dir(ck, e[1], flip)?;
            move_all(ck, w, b, hit, e[0], k)
        };
        // at the point every cell is the identity
        let beta = c.beta(ck, cty, p);
        let mut ns = vec![];
        for (w, b, hit) in &ws {
            // the places of t are one map
            let mut objs = w.objs.clone();
            let mut maps = w.maps.clone();
            let _ = (&mut objs, &mut maps);
            let args = [&objs[..], &maps[..], &[t]].concat();
            let no = objs.len();
            let first = hit.first().copied();
            let key = format!("move refl {} {:?} {}", b.key(), hit, flip);
            // one leaf for t: it is the last one, and the places repeat it
            let mut order: Vec<usize> = (0..no).collect();
            order.extend((0..maps.len()).filter(|i| !hit.contains(i)).map(|i| no + i));
            if first.is_some() {
                order.push(args.len() - 1);
            }
            let vals: Vec<TmId> = order.iter().map(|&i| args[i]).collect();
            let n = maps.len();
            let all = |l: &[TmId]| -> Wd {
                let mut m = vec![l[0]; n];
                for (k, &i) in order.iter().enumerate() {
                    if i >= no && i < no + n {
                        m[i - no] = l[k];
                    }
                }
                for &i in hit {
                    m[i] = l[order.len() - 1];
                }
                Wd { objs: l[..no].to_vec(), maps: m }
            };
            ns.push(free(ck, key, &vals, &mut |ck, l, i| {
                if i < no {
                    return Ok(ck.st.star);
                }
                if i < order.len() {
                    let k = if order[i] == args.len() - 1 { first.unwrap() } else { order[i] - no };
                    return Ok(ck.mapt(l[k], l[k + 1]));
                }
                let w = all(l);
                let x = match first {
                    Some(_) => {
                        let t = l[order.len() - 1];
                        let k = ck.refl(t)?;
                        let k = dir(ck, k, flip)?;
                        move_all(ck, &w, b, hit, t, k)?
                    }
                    None => w.pure(ck, b, b)?,
                };
                let u = w.mk(ck, b)?;
                let y = ck.refl(u)?;
                let ty = ck.infer(x)?;
                Ok(ck.eqt(ty, x, y))
            })?);
        }
        let mk0 = sides(ck, beta)?.0;
        let base = {
            let (a, b) = sides(ck, p)?;
            let mut c = Par::new(ck, a)?;
            let (ai, bi) = (c.map(a), c.map(b));
            let (n1, n2) = (sides(ck, ns[0])?.0, sides(ck, ns[1])?.0);
            let (m, pi) = (c.add(mk0, Kind::Cell(ai, bi)), c.add(p, Kind::Cell(ai, bi)));
            let (n1, n2) = (c.add(n1, Kind::Cell(ai, ai)), c.add(n2, Kind::Cell(bi, bi)));
            with_hyps(ck, &c, "con point".into(), &[beta, ns[0], ns[1]], &mut |ck, l, h| {
                Ok(match h {
                    0 => (l[m], l[pi]),
                    1 => (l[n1], ck.refl(l[ai])?),
                    2 => (l[n2], ck.refl(l[bi])?),
                    _ => (l[m], conj(ck, l[n1], l[pi], l[n2])?),
                })
            })?
        };
        let w = c.carry(ck, base, &mut |ck, g, e| {
            let (n1, n2) = (side(ck, 0, e)?, side(ck, 1, e)?);
            Ok((g.mk(ck, cty, p), conj(ck, n1, p, n2)?))
        })?;
        self.step("(con) at a cell between maps");
        Ok(Some(w))
    }

    /// (mor) at cells into a carrier X, for composites that end in an operation
    /// σ_d from an object over Γ: p⟨h⟩ ≡ N_u⁻¹ ; ((p ▹ h_X) ; N_v), with
    /// N_u : u(σ) ; h_X ≡ u(τ)
    fn cell_mor(&mut self, c: &Ctr, cty: TyId, p: TmId) -> R<Option<TmId>> {
        Ok(self.mor_parts(c, cty, p)?.map(|m| m.0))
    }

    /// The step, with p ▹ h_X, N_u and N_v
    fn mor_parts(&mut self, c: &Ctr, cty: TyId, p: TmId) -> R<Option<(TmId, [TmId; 3])>> {
        let Ctr::Mor { sg, .. } = c else { return Ok(None) };
        let n = sg.len();
        let sg = sg.clone();
        let vs = c.gens(self.ck)?;
        let ts: Vec<TmId> = vs.iter().map(|&v| self.ck.st.var(v)).collect();
        let ty = self.ck.st.open_ty(cty, &ts);
        let Some((u, v)) = cell_type(self.ck, ty) else { return Ok(None) };
        let (_, xo) = ends(self.ck, u)?;
        let Some(xi) = ts[..n].iter().position(|&t| t == xo) else { return Ok(None) };
        let dl = c.start(self.ck)?;
        let mut ss = vec![];
        for s in [u, v] {
            let Some(s) = self.side(s, &sg, &ts, &vs, xi, &dl)? else { return Ok(None) };
            ss.push(s);
        }
        // the naturality cell of an operation is a letter
        if let (Side::At(a, _), Side::Word(o)) = (&ss[0], &ss[1]) {
            if p == a.base && o.over.is_some() && o.w.maps.len() == 2 {
                return Ok(None);
            }
        }
        self.step("(con) at a cell, moved past a map");
        let ck = &mut *self.ck;
        let beta = c.beta(ck, cty, p);
        let (g1, g2) = (ss[0].gamma(ck)?, ss[1].gamma(ck)?);
        let (n1, n2) = (ss[0].at_start(ck, &dl)?, ss[1].at_start(ck, &dl)?);
        let mk0 = sides(ck, beta)?.0;
        let unit2 = |ck: &mut Checker, a: TmId, g: Option<TmId>| -> R<TmId> {
            let u = unit(ck, a)?;
            match g { Some(g) => tr(ck, u, g), None => Ok(u) }
        };
        let q = inner(ck, g1, p, g2)?;
        let base = {
            let (a, b) = sides(ck, q)?;
            let (a1, b1) = sides(ck, p)?;
            let mut c = Par::new(ck, a)?;
            let (ai, bi) = (c.map(a), c.map(b));
            let a1 = if g1.is_some() { c.map(a1) } else { ai };
            let b1 = if g2.is_some() { c.map(b1) } else { bi };
            let g1i = g1.map(|g| c.add(g, Kind::Cell(ai, a1)));
            let g2i = g2.map(|g| c.add(g, Kind::Cell(bi, b1)));
            let (m, pi) = (c.add(mk0, Kind::Cell(a1, b1)), c.add(p, Kind::Cell(a1, b1)));
            let np = c.args.len();
            let args = [&c.args[..], &[sides(ck, n1)?.0, sides(ck, n2)?.0, beta, n1, n2]].concat();
            free(ck, format!("con mor {}{}", g1.is_some(), g2.is_some()), &args, &mut |ck, l, i| {
                if i < np {
                    return c.leaf(ck, l, i);
                }
                let (g1, g2) = (g1i.map(|i| l[i]), g2i.map(|i| l[i]));
                match i - np {
                    0 => { let r = unit2(ck, l[ai], g1)?; ck.infer(r) }
                    1 => { let r = unit2(ck, l[bi], g2)?; ck.infer(r) }
                    2 => eq(ck, l[m], l[pi]),
                    3 => { let r = unit2(ck, l[ai], g1)?; eq(ck, l[np], r) }
                    4 => { let r = unit2(ck, l[bi], g2)?; eq(ck, l[np + 1], r) }
                    _ => {
                        let one = ck.id(l[1])?;
                        let q = inner(ck, g1, l[pi], g2)?;
                        let k = wr(ck, q, one)?;
                        let r = conj(ck, l[np], k, l[np + 1])?;
                        eq(ck, l[m], r)
                    }
                }
            })?
        };
        let parts = |ck: &mut Checker, e: &[TmId]| -> R<[TmId; 3]> {
            Ok([wr(ck, q, e[n + xi])?, ss[0].cell(ck, e)?, ss[1].cell(ck, e)?])
        };
        let w = c.carry(ck, base, &mut |ck, g, e| {
            let [k, n1, n2] = parts(ck, e)?;
            Ok((g.mk(ck, cty, p), conj(ck, n1, k, n2)?))
        })?;
        let ps = parts(ck, &c.end())?;
        Ok(Some((w, ps)))
    }

    /// The naturality cell of l = q⟨h⟩ over the telescope ts = (τ⃗, h⃗), with q
    fn natural(&mut self, l: TmId, sg: &[TmId], ts: &[TmId], vs: &[VarId], xi: usize) -> R<Option<(Ac, TmId)>> {
        let n = sg.len();
        let Some((g, gty, q)) = read(self.ck, l)? else { return Ok(None) };
        let Ctr::Mor { sg: gs, .. } = &g else { return Ok(None) };
        let m = gs.len();
        if self.ck.st.mentions_var(q, vs) || gs[..] != sg[..m] || g.end() != [&ts[..m], &ts[n..n + m]].concat() {
            return Ok(None);
        }
        let beta = g.beta(self.ck, gty, q);
        let lid = self.lid(q)?.ok_or("internal: the unit law")?;
        let ac = self.at_carrier(&g, gty, q, xi)?;
        let Some((g, act, base)) = read(self.ck, ac)? else { return Err("internal: at_carrier".into()) };
        Ok(Some((Ac { n, m, xi, g, act, base, beta, lid }, q)))
    }

    /// u ▹ p⦃h⦄ ≡ M_u ; ((u ▹ p) ; M_v⁻¹), for a cell made by (con) at (lift),
    /// where u is the end of `pre` that is needed, a composite of k generators.
    /// A side is a composite in which h_X stands once or not at all. Before h_X
    /// there have to be generators υ_d, back to one from an object that is no
    /// carrier. For their composite s, M : s ; h_X ≡ s ; [τ] is N at h and then
    /// N⁻¹ at [τ], with N : s ; h_X ≡ s(τ⃗). Gives the cell and k.
    pub(super) fn cell_before(&mut self, pre: &[TmId], x: TmId) -> R<Option<(TmId, usize)>> {
        let Some((c, cty, p)) = read(self.ck, x)? else { return Ok(None) };
        let Ctr::Lft { b, tau, .. } = &c else { return Ok(None) };
        let (b, tau) = (*b, tau.clone());
        if self.ck.sig_entries(b)?.0 {
            return Ok(None);
        }
        let vs = c.gens(self.ck)?;
        let ts: Vec<TmId> = vs.iter().map(|&v| self.ck.st.var(v)).collect();
        let ty = self.ck.st.open_ty(cty, &ts);
        let Some((u, v)) = cell_type(self.ck, ty) else { return Ok(None) };
        let up = self.ck.sig_upsilon(b)?;
        let entry = |t: TmId| up.iter().position(|&y| y == t);
        // each side, with the place of h_X in it and the generators before
        let (mut found, mut k) = (vec![], 0);
        for s in [u, v] {
            let mut w = Wd::default();
            let br = w.read(self.ck, s)?;
            let at: Vec<usize> = (0..w.maps.len()).filter(|&i| self.ck.st.mentions_var(w.maps[i], &vs)).collect();
            let hit = match at[..] {
                [] => None,
                [j] => {
                    let Some(xi) = ts.iter().position(|&t| t == w.maps[j]) else { return Ok(None) };
                    let mut ds = vec![];
                    for &m in w.maps[..j].iter().rev().chain(pre.iter().rev()) {
                        let Some(d) = entry(m) else { return Ok(None) };
                        ds.insert(0, d);
                        let o = ends(self.ck, m)?.0;
                        if entry(o).is_none() {
                            break;
                        }
                    }
                    let Some(&d) = ds.first() else { return Ok(None) };
                    let o = ends(self.ck, up[d])?.0;
                    if entry(o).is_some() {
                        return Ok(None);
                    }
                    k = k.max(ds.len().saturating_sub(j));
                    Some((j, xi, ds))
                }
                _ => return Ok(None),
            };
            found.push((w, br, hit));
        }
        let fs = &pre[pre.len() - k..];
        let f = line(self.ck, fs)?;
        // the generators over a morphism from υ⃗
        let one = self.ck.sig_id(b, &up)?;
        let dm = [&up[..], &one[..]].concat();
        let mor = Ctr::Mor { b, sg: up.clone(), tau: up.clone(), h: one };
        let ms = mor.gens(self.ck)?;
        let mts: Vec<TmId> = ms.iter().map(|&v| self.ck.st.var(v)).collect();
        let mut sides_ = vec![];
        for (w, br, hit) in found {
            let br = if k > 0 { super::word::c(flat_b(k), br.shift(k)) } else { br };
            let w = Wd::of(self.ck, &[fs, &w.maps[..]].concat())?;
            let leg = match hit {
                None => None,
                Some((j, xi, ds)) => {
                    let gs: Vec<TmId> = ds.iter().map(|&d| mts[d]).collect();
                    let s = line(self.ck, &gs)?.unwrap();
                    let Some(Side::Word(n)) = self.side(s, &up, &mts, &ms, xi, &dm)? else { return Ok(None) };
                    Some(Leg { w, br, i0: j + k - ds.len(), j: j + k, xi, n })
                }
            };
            sides_.push(leg);
        }
        self.step("uniqueness cell after generators");
        let ck = &mut *self.ck;
        let dl = c.start(ck)?;
        let mut n0 = vec![];
        for l in &sides_ {
            n0.push(match l { Some(l) => Some(l.n.cell(ck, &[&tau[..], &dl[..]].concat())?), None => None });
        }
        let legs = |ck: &mut Checker, h: &[TmId]| -> R<Vec<Option<TmId>>> {
            let e = [&tau[..], h].concat();
            sides_.iter().zip(&n0).map(|(l, n0)| match (l, n0) {
                (Some(l), Some(n0)) => { let m = l.n.cell(ck, &e)?; l.cell(ck, &l.w, h[l.xi], dl[l.xi], m, *n0).map(Some) }
                _ => Ok(None),
            }).collect()
        };
        // at [τ] each M is the identity
        let ls = legs(ck, &dl)?;
        let mut one = vec![];
        for (l, n0) in sides_.iter().zip(&n0) {
            let (Some(l), Some(n0)) = (l, *n0) else { one.push(None); continue };
            let mut maps = l.w.maps.clone();
            maps[l.j] = dl[l.xi];
            let (no, nm) = (l.w.objs.len(), maps.len());
            let t0 = sides(ck, n0)?.1;
            let args = [&l.w.objs[..], &maps, &[t0, n0]].concat();
            one.push(Some(free(ck, format!("leg at 1 {} {} {}", l.br.key(), l.i0, l.j), &args, &mut |ck, a, i| {
                if i < no {
                    return Ok(ck.st.star);
                }
                if i < no + nm {
                    return Ok(ck.mapt(a[i - no], a[i - no + 1]));
                }
                if i == no + nm {
                    return Ok(ck.mapt(a[l.i0], a[l.j + 1]));
                }
                let w = Wd { objs: a[..no].to_vec(), maps: a[no..no + nm].to_vec() };
                if i == no + nm + 1 {
                    let s = line(ck, &w.maps[l.i0..=l.j])?.unwrap();
                    return eq(ck, s, a[no + nm]);
                }
                let n0 = a[no + nm + 1];
                let x = w.maps[l.j];
                let t = l.cell(ck, &w, x, x, n0, n0)?;
                let s = sides(ck, t)?.0;
                let r = ck.refl(s)?;
                eq(ck, t, r)
            })?));
        }
        let beta = c.beta(ck, cty, p);
        let sw = swap(ck, f, beta, false, None)?;
        let base = {
            let (k0, k) = sides(ck, sw)?;
            let (a, b) = sides(ck, k)?;
            let mut c = Par::new(ck, a)?;
            let (a, b) = (c.map(a), c.map(b));
            let (k0, k) = (c.add(k0, Kind::Cell(a, b)), c.add(k, Kind::Cell(a, b)));
            let li: Vec<Option<usize>> = ls.iter().zip([a, b]).map(|(l, a)| l.map(|l| c.add(l, Kind::Cell(a, a)))).collect();
            let hyps: Vec<TmId> = [Some(sw), one[0], one[1]].into_iter().flatten().collect();
            let own: Vec<(usize, usize)> = li.iter().zip([a, b]).filter_map(|(l, a)| l.map(|l| (l, a))).collect();
            with_hyps(ck, &c, format!("uniqueness {} {}", li[0].is_some(), li[1].is_some()), &hyps, &mut |ck, t, i| {
                if i == 0 {
                    return Ok((t[k0], t[k]));
                }
                if let Some(&(l, a)) = own.get(i - 1) {
                    return Ok((t[l], ck.refl(t[a])?));
                }
                Ok((t[k0], inner(ck, li[0].map(|i| t[i]), t[k], li[1].map(|i| t[i]))?))
            })?
        };
        let w = c.carry(ck, base, &mut |ck, g, e| {
            let x = g.mk(ck, cty, p);
            let ls = legs(ck, e)?;
            Ok((at(ck, f, x, None)?, { let q = at(ck, f, p, None)?; inner(ck, ls[0], q, ls[1])? }))
        })?;
        Ok(Some((w, k)))
    }

    /// The side s of a family of cells over a morphism (τ⃗, h⃗)
    fn side(&mut self, s: TmId, sg: &[TmId], ts: &[TmId], vs: &[VarId], xi: usize, dl: &[TmId]) -> R<Option<Side>> {
        let n = sg.len();
        // q⟨h⟩ ≡ q ; h_X by the clause for operations. The signature of an
        // earlier part of Δ is a part of Δ, and so is its telescope.
        if let Some((a, q)) = self.natural(s, sg, ts, vs, xi)? {
            return Ok(Some(Side::At(a, q)));
        }
        let mut w = Wd::default();
        let b = w.read(self.ck, s)?;
        // maps that do not vary, then h_X or an operation from an object that
        // does not vary, then operations between carriers
        let Some(i0) = w.maps.iter().position(|&m| self.ck.st.mentions_var(m, vs)) else { return Ok(None) };
        let carrier = |t: TmId| ts[..n].iter().position(|&x| x == t);
        let over = ts[n..].iter().position(|&t| t == w.maps[i0]);
        let mut ops = vec![];
        for i in i0 + over.is_some() as usize..w.maps.len() {
            let Some(d) = carrier(w.maps[i]) else { return Ok(None) };
            let Some(xi) = carrier(w.objs[i + 1]) else { return Ok(None) };
            let src = carrier(w.objs[i]);
            if src.is_none() && i != i0 {
                return Ok(None);
            }
            // h_d : q⟨h⟩ ≡ τ_d with q = σ_d, or ≡ h ; τ_d with q = 1 ; σ_d
            let (l, r) = sides(self.ck, ts[n + d])?;
            let (q0, r0) = match src {
                None => (sg[d], ts[d]),
                Some(x) => {
                    let one = self.ck.id(sg[x])?;
                    (self.ck.comp(one, sg[d])?, self.ck.comp(ts[n + x], ts[d])?)
                }
            };
            let Some((ac, q)) = self.natural(l, sg, ts, vs, xi)? else { return Ok(None) };
            if q != q0 || r != r0 {
                return Ok(None);
            }
            // the component of the identity at d has to be β ; lid⁻¹ ; lid
            let sl = self.ck.esym1(ac.lid)?;
            if self.ck.etr_any(dl[n + d], sl)? != ac.base {
                return Ok(None);
            }
            ops.push(Op { ac, d, src, s: sg[d] });
        }
        if ops.is_empty() && i0 == 0 {
            return Ok(None);
        }
        // the word at σ⃗, without h_X
        let mut maps = w.maps[..i0].to_vec();
        let mut objs = w.objs[..=i0].to_vec();
        if let Some(x) = over {
            objs[i0] = sg[x];
        } else if let Some(x) = carrier(objs[i0]) {
            objs[i0] = sg[x];
        }
        for o in &ops {
            maps.push(o.s);
            objs.push(sg[o.ac.xi]);
        }
        Ok(Some(Side::Word(Word { n, xi, i0, over, ops, s: Wd { objs, maps }, w, b })))
    }

    /// υ_r⟨the β cells of [σ]⟩ ≡ σ_r
    fn cell_lift(&mut self, x: TmId, c: &Ctr, p: TmId) -> R<Option<TmId>> {
        let (Ctr::Mor { h, .. }, &Tm::Sg(SgK::Up(r), b, _)) = (c, self.ck.st.tmd(p)) else { return Ok(None) };
        let Some(&h0) = h.first() else { return Ok(None) };
        let Tm::Sg(SgK::Lift(_), b2, sg) = self.ck.st.tmd(h0).clone() else { return Ok(None) };
        if b != b2 || self.ck.sig_entries(b)?.0 {
            return Ok(None);
        }
        let l = self.ck.st.tm(Tm::Sg(SgK::Lift(r), b, sg));
        if self.sides(l)?.0 != x {
            return Ok(None);
        }
        self.step("β of a cell of a first structure");
        Ok(Some(l))
    }

    /// υ_r ▹ [σ] ≡ N_u ; (σ_r ; N_v⁻¹), for a cell υ_r of a first structure
    pub(super) fn cell_after(&mut self, x: TmId, f: TmId) -> R<Option<TmId>> {
        let (&Tm::Sg(SgK::Up(r), b, _), &Tm::Sg(SgK::Lift(xi), b2, _)) = (self.ck.st.tmd(x), self.ck.st.tmd(f)) else { return Ok(None) };
        if b != b2 || !self.ck.sig_stars(b).is_empty() || self.ck.sig_entries(b)?.0 {
            return Ok(None);
        }
        let Tm::Sg(_, _, sg) = self.ck.st.tmd(f).clone() else { return Ok(None) };
        let l = self.ck.st.tm(Tm::Sg(SgK::Lift(r), b, sg));
        let (nat, s) = self.sides(l)?;
        let Some((ctr, cty, p)) = read(self.ck, nat)? else { return Ok(None) };
        if p != x || !matches!(&ctr, Ctr::Mor { h, .. } if h.get(xi as usize) == Some(&f)) {
            return Ok(None);
        }
        let Some((w, [k, n1, n2])) = self.mor_parts(&ctr, cty, p)? else { return Ok(None) };
        let ck = &mut *self.ck;
        // from nat ≡ N_u⁻¹ ; (k ; N_v) and nat ≡ σ_r
        let (a, b) = sides(ck, k)?;
        let (u, v) = sides(ck, s)?;
        let mut c = Par::new(ck, a)?;
        let (a, b, u, v) = (c.map(a), c.map(b), c.map(u), c.map(v));
        let (k, n1, n2) = (c.add(k, Kind::Cell(a, b)), c.add(n1, Kind::Cell(a, u)), c.add(n2, Kind::Cell(b, v)));
        let (nat, s) = (c.add(nat, Kind::Cell(u, v)), c.add(s, Kind::Cell(u, v)));
        Ok(Some(with_hyps(ck, &c, "cell after".into(), &[w, l], &mut |ck, t, i| {
            Ok(match i {
                0 => (t[nat], conj(ck, t[n1], t[k], t[n2])?),
                1 => (t[nat], t[s]),
                _ => (t[k], unconj(ck, t[n1], Some(t[s]), t[n2])?),
            })
        })?))
    }
}

/// g₁ ; (p ; g₂⁻¹), where g₁ and g₂ may be missing
fn inner(ck: &mut Checker, g1: Option<TmId>, p: TmId, g2: Option<TmId>) -> R<TmId> {
    let r = match g2 { Some(g) => { let g = sy(ck, g)?; tr(ck, p, g)? } None => p };
    match g1 { Some(g) => tr(ck, g, r), None => Ok(r) }
}
/// a ≡ c from a ≡ b and b ≡ c, for arrows between maps
fn arrows_tr(ck: &mut Checker, p: TmId, q: TmId) -> R<TmId> {
    let ((a, b), (_, d)) = (sides(ck, p)?, sides(ck, q)?);
    let ta = ck.infer(a)?;
    let first = matches!(ck.st.tyd(ta), Ty::Gap(..));
    let (_, f, g) = ck.cell_parts(ta, "an arrow")?;
    let (x, y) = ends(ck, f)?;
    free(ck, format!("arrows tr {}", first), &[x, y, f, g, a, b, d, p, q], &mut |ck, l, i| {
        match i {
            0 | 1 => Ok(ck.st.star),
            2 | 3 => Ok(ck.mapt(l[0], l[1])),
            4..=6 => { let m = ck.mapt(l[0], l[1]); Ok(if first { ck.st.ty(Ty::Gap(0, m, l[2], l[3])) } else { ck.st.arr(m, l[2], l[3]) }) }
            _ => { let (a, b) = [(4, 5), (5, 6), (4, 6)][i - 7]; let t = ck.infer(l[a])?; Ok(ck.eqt(t, l[a], l[b])) }
        }
    })
}
fn eq(ck: &mut Checker, a: TmId, b: TmId) -> R<TyId> {
    let t = ck.infer(a)?;
    Ok(ck.eqt(t, a, b))
}

/// A side of a cell over a morphism from [τ]: the word w with the brackets br
/// has h_X at j, after the generators from i0 on, whose cell is n
struct Leg {
    w: Wd,
    br: B,
    i0: usize,
    j: usize,
    xi: usize,
    n: Word,
}
impl Leg {
    /// w with x at j ≡ w with x0 at j, by m ; m0⁻¹
    fn cell(&self, ck: &mut Checker, w: &Wd, x: TmId, x0: TmId, m: TmId, m0: TmId) -> R<TmId> {
        let put = |x: TmId| { let mut w = w.clone(); w.maps[self.j] = x; w };
        let mid = round(self.i0, self.j - self.i0 + 1, w.maps.len() - self.j - 1);
        let i = sy(ck, m0)?;
        let mm = tr(ck, m, i)?;
        let (pre, post) = (line(ck, &w.maps[..self.i0])?, line(ck, &w.maps[self.j + 1..])?);
        let t = at(ck, pre, mm, post)?;
        path(ck, &[(put(x), self.br.clone(), mid.clone()), (put(x0), mid, self.br.clone())], &[t])
    }
}

/// The cell q⟨h⟩ ≡ q ; h_X at every end of a morphism: (con) at `g` with the
/// family `act`, from `base` = β ; lid⁻¹. The telescope has n entries, and g
/// has the first m.
struct Ac {
    n: usize,
    m: usize,
    xi: usize,
    g: Ctr,
    act: TyId,
    base: TmId,
    /// q⟨1⟩ ≡ q
    beta: TmId,
    /// 1 ∘ q ≡ q
    lid: TmId,
}
impl Ac {
    fn at(&self, ck: &mut Checker, e: &[TmId]) -> (Ctr, TmId) {
        let g = self.g.at(&[&e[..self.m], &e[self.n..self.n + self.m]].concat());
        let t = g.mk(ck, self.act, self.base);
        (g, t)
    }
}

/// A side s of a family of cells over a morphism h: the map s₀ before h_X,
/// with N : s₀ ; h_X ≡ s(h). At the identity N is (s₀ ; 1 ≡ s₀) ; γ.
enum Side {
    /// q⟨h⟩, with s₀ = q and γ = β⁻¹
    At(Ac, TmId),
    /// a composite, with s₀ = the composite at σ⃗ without h_X, and γ = the unit
    /// law if h_X is in it
    Word(Word),
}
impl Side {
    fn cell(&self, ck: &mut Checker, e: &[TmId]) -> R<TmId> {
        match self {
            Side::At(a, _) => { let a = a.at(ck, e).1; sy(ck, a) }
            Side::Word(x) => x.cell(ck, e),
        }
    }
    /// γ : s₀ ≡ s(1)
    fn gamma(&self, ck: &mut Checker) -> R<Option<TmId>> {
        Ok(match self {
            Side::At(a, _) => Some(sy(ck, a.beta)?),
            Side::Word(x) if x.over.is_some() => Some(x.gamma(ck, &x.s)?),
            Side::Word(_) => None,
        })
    }
    /// N at the identity ≡ (s₀ ; 1 ≡ s₀) ; γ
    fn at_start(&self, ck: &mut Checker, dl: &[TmId]) -> R<TmId> {
        match self {
            Side::At(a, q) => {
                let (g, ac) = a.at(ck, dl);
                let c3 = g.beta(ck, a.act, a.base); // ac ≡ β ; lid⁻¹
                let (l0, _) = sides(ck, ac)?;
                let (x, y) = ends(ck, *q)?;
                let Tm::Coh(lh, _) = *ck.st.tmd(a.lid) else { return Err("internal: the unit law".into()) };
                free(ck, "natural at 1".into(), &[x, y, *q, l0, a.beta, ac, c3], &mut |ck, l, i| {
                    let lid = |ck: &mut Checker| ck.coh_at(lh, vec![l[0], l[1], l[2]]);
                    match i {
                        0 | 1 => Ok(ck.st.star),
                        2 | 3 => Ok(ck.mapt(l[0], l[1])),
                        4 => eq(ck, l[3], l[2]),
                        5 => { let k = lid(ck)?; let q1 = sides(ck, k)?.0; eq(ck, l[3], q1) }
                        6 => { let k = lid(ck)?; let k = ck.esym1(k)?; let r = ck.etr_any(l[4], k)?; eq(ck, l[5], r) }
                        _ => {
                            let (a, b) = (sy(ck, l[5])?, sy(ck, l[4])?);
                            let u = unit(ck, l[2])?;
                            let r = tr(ck, u, b)?;
                            eq(ck, a, r)
                        }
                    }
                })
            }
            Side::Word(x) => x.at_start(ck, dl),
        }
    }
}

/// An operation in a composite: σ_d ; h_X ≡ τ_d, or (1 ; σ_d) ; h_X ≡ h_Y ; τ_d
/// if its source is the carrier Y, from the naturality cell and h_d
struct Op {
    ac: Ac,
    d: usize,
    src: Option<usize>,
    /// σ_d
    s: TmId,
}
impl Op {
    fn cell(&self, ck: &mut Checker, e: &[TmId]) -> R<TmId> {
        let ac = self.ac.at(ck, e).1;
        let s = sy(ck, ac)?;
        tr(ck, s, e[self.ac.n + self.d])
    }
    /// the source and the target of the cell at the identity, over the word σ_d
    fn ends1(from: bool) -> (B, B) {
        let t = if from { c(B::I(0), B::L(0)) } else { B::L(0) };
        (c(t.clone(), B::I(1)), t)
    }
    /// the cell at the identity ≡ the unit law
    fn at_start(&self, ck: &mut Checker, dl: &[TmId]) -> R<TmId> {
        let (g, ac) = self.ac.at(ck, dl);
        let c3 = g.beta(ck, self.ac.act, self.ac.base); // ac ≡ h_d ; lid⁻¹
        let (l0, q) = sides(ck, ac)?;
        let h = dl[self.ac.n + self.d];
        let sd = sides(ck, h)?.1;
        let mut c = Par::new(ck, sd)?;
        let (s, qi, l0) = (c.map(sd), c.map(q), c.map(l0));
        let (b1, lam, ac) = (c.add(h, Kind::Cell(l0, s)), c.add(self.ac.lid, Kind::Cell(qi, s)), c.add(ac, Kind::Cell(l0, qi)));
        let w1 = with_hyps(ck, &c, "unit of a morphism".into(), &[c3], &mut |ck, l, h| {
            if h == 0 {
                let i = ck.esym1(l[lam])?;
                return Ok((l[ac], ck.etr_any(l[b1], i)?));
            }
            let i = sy(ck, l[ac])?;
            Ok((tr(ck, i, l[b1])?, l[lam]))
        })?;
        let Tm::Coh(lh, _) = *ck.st.tmd(self.ac.lid) else { return Err("internal: the unit law".into()) };
        let from = self.src.is_some();
        let w2 = Wd::of(ck, &[self.s])?.coh(ck, format!("lid pure {}", from), &mut |ck, w| {
            let (a, b) = Op::ends1(from);
            let q = w.mk(ck, &b)?;
            Ok((ck.coh_at(lh, vec![w.objs[0], w.objs[1], q])?, w.pure(ck, &a, &b)?))
        })?;
        tr3(ck, w1, w2)
    }
}

/// a composite in the ends of a family of cells
struct Word {
    n: usize,
    /// the carrier at its end
    xi: usize,
    /// the number of maps before the first one that varies
    i0: usize,
    /// the carrier of h_X, if that is the first map that varies
    over: Option<usize>,
    ops: Vec<Op>,
    /// at σ⃗, without h_X
    s: Wd,
    /// at generic (τ⃗, h⃗)
    w: Wd,
    b: B,
}
impl Word {
    /// the brackets of s₀
    fn b0(&self) -> B {
        if self.over.is_some() { flat_b(self.s.maps.len()) } else { self.b.clone() }
    }
    /// s₀ ; h_X ≡ s(h), where h_X goes to the left past one operation after
    /// the other. `h` gives the component at an object
    /// of s, with its target, `ts`
    /// the operations at τ⃗, and `ms` their cells.
    fn path(&self, ck: &mut Checker, s: &Wd, h: &dyn Fn(usize) -> (TmId, TmId), ts: &[TmId], ms: &[TmId]) -> R<TmId> {
        let (hx, x) = h(s.maps.len());
        let mut cur = Wd { objs: [&s.objs[..], &[x]].concat(), maps: [&s.maps[..], &[hx]].concat() };
        let mut from = c(self.b0(), B::L(s.maps.len()));
        let (mut segs, mut cells) = (vec![], vec![]);
        for j in (0..self.ops.len()).rev() {
            let o = &self.ops[j];
            let i = self.i0 + j;
            let q = cur.maps.len() - i - 2;
            let around = |mid: B, k: usize| {
                let flat = |lo: usize, n: usize| (lo..lo + n).map(B::L).reduce(c);
                let m = match flat(i + k, q) { Some(q) => c(mid, q), None => mid };
                match flat(0, i) { Some(p) => c(p, m), None => m }
            };
            let first = if o.src.is_some() { c(B::I(i), B::L(i)) } else { B::L(i) };
            segs.push((cur.clone(), from, around(c(first, B::L(i + 1)), 2)));
            let (pre, post) = (line(ck, &cur.maps[..i])?, line(ck, &cur.maps[i + 2..])?);
            cells.push(at(ck, pre, ms[j], post)?);
            match o.src {
                Some(_) => {
                    let (hy, y) = h(i);
                    cur.maps[i] = hy;
                    cur.maps[i + 1] = ts[j];
                    cur.objs[i + 1] = y;
                    from = around(c(B::L(i), B::L(i + 1)), 2);
                }
                None => {
                    cur.maps.splice(i..i + 2, [ts[j]]);
                    cur.objs.remove(i + 1);
                    from = around(B::L(i), 1);
                }
            }
        }
        segs.push((cur, from, self.b.clone()));
        path(ck, &segs, &cells)
    }
    fn cell(&self, ck: &mut Checker, e: &[TmId]) -> R<TmId> {
        let ms = self.ops.iter().map(|o| o.cell(ck, e)).collect::<R<Vec<_>>>()?;
        let ts: Vec<TmId> = self.ops.iter().map(|o| e[o.d]).collect();
        let at = |i: usize| match i.checked_sub(self.i0 + 1) {
            Some(j) => self.ops[j].ac.xi,
            None => self.over.unwrap_or(self.xi),
        };
        self.path(ck, &self.s, &|i| (e[self.n + at(i)], e[at(i)]), &ts, &ms)
    }
    /// s₀ ≡ the word with 1 for h_X
    fn gamma(&self, ck: &mut Checker, s: &Wd) -> R<TmId> {
        fn drop(b: &B, i: usize) -> B {
            match b {
                B::L(k) if *k == i => B::I(i),
                B::L(k) if *k > i => B::L(k - 1),
                B::I(k) if *k > i => B::I(k - 1),
                B::C(x, y) => c(drop(x, i), drop(y, i)),
                b => b.clone(),
            }
        }
        s.pure(ck, &self.b0(), &drop(&self.b, self.i0))
    }
    fn at_start(&self, ck: &mut Checker, dl: &[TmId]) -> R<TmId> {
        let (no, nm, k) = (self.s.objs.len(), self.s.maps.len(), self.ops.len());
        let ms = self.ops.iter().map(|o| o.cell(ck, dl)).collect::<R<Vec<_>>>()?;
        let rs = self.ops.iter().map(|o| o.at_start(ck, dl)).collect::<R<Vec<_>>>()?;
        let key = format!("word at 1 {} {:?} {} {:?}", self.b.key(), self.over.is_some(), self.i0, self.ops.iter().map(|o| o.src.is_some()).collect::<Vec<_>>());
        let args = [&self.s.objs[..], &self.s.maps, &ms, &rs].concat();
        free(ck, key, &args, &mut |ck, l, i| {
            if i < no {
                return Ok(ck.st.star);
            }
            if i < no + nm {
                return Ok(ck.mapt(l[i - no], l[i - no + 1]));
            }
            let s = Wd { objs: l[..no].to_vec(), maps: l[no..no + nm].to_vec() };
            if i < no + nm + 2 * k {
                let j = (i - no - nm) % k;
                let (a, b) = Op::ends1(self.ops[j].src.is_some());
                let u = Wd::of(ck, &[s.maps[self.i0 + j]])?.pure(ck, &a, &b)?;
                return if i < no + nm + k { ck.infer(u) } else { eq(ck, l[no + nm + j], u) };
            }
            let x = {
                let ones = s.objs.iter().map(|&x| ck.id(x)).collect::<R<Vec<_>>>()?;
                self.path(ck, &s, &|i| (ones[i], s.objs[i]), &s.maps[self.i0..], &l[no + nm..no + nm + k])?
            };
            let s0 = s.mk(ck, &self.b0())?;
            let u = unit(ck, s0)?;
            let y = if self.over.is_some() { let g = self.gamma(ck, &s)?; tr(ck, u, g)? } else { u };
            eq(ck, x, y)
        })
    }
}

/// pre ; (x^±1 ; post) ≡ the same with x′, for w : x ≡ x′
pub(super) fn swap(ck: &mut Checker, pre: Option<TmId>, w: TmId, inv: bool, post: Option<TmId>) -> R<TmId> {
    let (x, x2) = sides(ck, w)?;
    let (u, v) = sides(ck, x)?;
    let (a, b) = ends(ck, u)?;
    let mut c = Par { args: vec![a, b], kinds: vec![Kind::Obj, Kind::Obj] };
    let p = match pre {
        Some(p) => { let o = ends(ck, p)?.0; let o = c.add(o, Kind::Obj); Some(c.add(p, Kind::Map(o, 0))) }
        None => None,
    };
    let q = match post {
        Some(q) => { let o = ends(ck, q)?.1; let o = c.add(o, Kind::Obj); Some(c.add(q, Kind::Map(1, o))) }
        None => None,
    };
    let (u, v) = (c.map(u), c.map(v));
    let (x, x2) = (c.add(x, Kind::Cell(u, v)), c.add(x2, Kind::Cell(u, v)));
    c.add(w, Kind::Cell2(x, x2));
    c.coh(ck, format!("swap {}{}{}", p.is_some(), inv, q.is_some()), &mut |ck, l| {
        let mut one = |x: TmId| { let x = dir(ck, x, inv)?; at(ck, p.map(|i| l[i]), x, q.map(|i| l[i])) };
        Ok((one(l[x])?, one(l[x2])?))
    })
}

/// pre ; (x^±1 ; post) ≡ pure ; (pre′ ; ((x ; f)^±1 ; post′) ; pure⁻¹) for the
/// first map f of post, or, for before = k > 0, with f ; x for the composite f
/// of the last k maps of pre
pub(super) fn split(ck: &mut Checker, pre: &[TmId], x: TmId, inv: bool, post: &[TmId], before: usize) -> R<TmId> {
    let (u, v) = sides(ck, x)?;
    let (a, _) = ends(ck, u)?;
    let mut o = if pre.is_empty() { a } else { ends(ck, pre[0])?.0 };
    let mut c = Par { args: vec![o], kinds: vec![Kind::Obj] };
    let mut oi = 0;
    let mut run = |ck: &mut Checker, c: &mut Par, ms: &[TmId]| -> R<Vec<usize>> {
        let mut out = vec![];
        for &m in ms {
            o = ends(ck, m)?.1;
            let y = c.add(o, Kind::Obj);
            out.push(c.add(m, Kind::Map(oi, y)));
            oi = y;
        }
        Ok(out)
    };
    let ps = run(ck, &mut c, pre)?;
    let ui = run(ck, &mut c, &[u])?[0];
    let Kind::Map(ai, bi) = c.kinds[ui] else { unreachable!() };
    let vi = c.add(v, Kind::Map(ai, bi));
    let qs = run(ck, &mut c, post)?;
    let xi = c.add(x, Kind::Cell(ui, vi));
    c.coh(ck, format!("split {} {} {} {}", ps.len(), inv, qs.len(), before), &mut |ck, l| {
        let ps: Vec<TmId> = ps.iter().map(|&i| l[i]).collect();
        let qs: Vec<TmId> = qs.iter().map(|&i| l[i]).collect();
        let (p, q) = (line(ck, &ps)?, line(ck, &qs)?);
        let xd = dir(ck, l[xi], inv)?;
        let k = at(ck, p, xd, q)?;
        let (y, p2, q2) = if before > 0 {
            let n = ps.len() - before;
            let f = line(ck, &ps[n..])?;
            (at(ck, f, l[xi], None)?, line(ck, &ps[..n])?, q)
        } else {
            (wr(ck, l[xi], qs[0])?, p, line(ck, &qs[1..])?)
        };
        let y = dir(ck, y, inv)?;
        let k2 = at(ck, p2, y, q2)?;
        let ((a, b), (a2, b2)) = (sides(ck, k)?, sides(ck, k2)?);
        let (p1, p2) = (pure(ck, a, a2)?, pure(ck, b, b2)?);
        Ok((k, unconj(ck, p1, Some(k2), p2)?))
    })
}
