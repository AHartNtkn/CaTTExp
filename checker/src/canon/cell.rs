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

/// (pre ; f) ; h ≡ pre ; g from m : f ; h ≡ g, for the word w = pre, g
fn move_last(ck: &mut Checker, w: &Wd, b: &B, f: TmId, h: TmId, m: TmId) -> R<TmId> {
    let i = w.maps.len() - 1;
    let x = ends(ck, f)?.1;
    let w0 = Wd {
        objs: [&w.objs[..=i], &[x, w.objs[i + 1]]].concat(),
        maps: [&w.maps[..i], &[f, h]].concat(),
    };
    let p = line(ck, &w.maps[..i])?;
    let k = at(ck, p, m, None)?;
    path(ck, &[(w0, c(b.clone(), B::L(i + 1)), round(i, 2, 0)), (w.clone(), round(i, 1, 0), b.clone())], &[k])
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
            if ["eqv", "eqvo"].contains(&self.ck.st.opqs[o as usize].name.as_str()) {
                return Ok(None);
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
            Ctr::Lft { .. } => Ok(None),
        }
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
        if let (Side::At(a, _), Side::Over(o)) = (&ss[0], &ss[1]) {
            if p == a.base && o.w.maps.len() == 2 {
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

    /// υ_d ▹ p⦃h⦄ ≡ M_u ; ((υ_d ▹ p) ; M_v⁻¹), for a cell made by (con) at
    /// (lift) between composites that start with h_X or do not mention h, where
    /// M : υ_d ; h_X ≡ υ_d ; [τ] is made from h_d and the β cell of [τ]
    pub(super) fn cell_before(&mut self, f: TmId, x: TmId) -> R<Option<TmId>> {
        let Tm::Sg(SgK::Up(d), b, _) = *self.ck.st.tmd(f) else { return Ok(None) };
        let Some((c, cty, p)) = read(self.ck, x)? else { return Ok(None) };
        let Ctr::Lft { b: b2, tau, .. } = &c else { return Ok(None) };
        if b != *b2 || self.ck.sig_entries(b)?.0 {
            return Ok(None);
        }
        let (d, tau) = (d as usize, tau.clone());
        let vs = c.gens(self.ck)?;
        let ts: Vec<TmId> = vs.iter().map(|&v| self.ck.st.var(v)).collect();
        let ty = self.ck.st.open_ty(cty, &ts);
        let Some((u, v)) = cell_type(self.ck, ty) else { return Ok(None) };
        let mut ws = vec![];
        let mut xi = None;
        for s in [u, v] {
            let mut w = Wd::default();
            let br = w.read(self.ck, s)?;
            if w.maps.iter().skip(1).any(|&m| self.ck.st.mentions_var(m, &vs)) {
                return Ok(None);
            }
            let hit = match w.maps.first() {
                Some(&m) if self.ck.st.mentions_var(m, &vs) => {
                    let Some(i) = ts.iter().position(|&t| t == m) else { return Ok(None) };
                    xi = Some(i);
                    true
                }
                _ => false,
            };
            ws.push((w, br, hit));
        }
        let Some(xi) = xi else { return Ok(None) };
        // N : υ_d ; h_X ≡ τ_d
        let up = self.ck.sig_upsilon(b)?;
        let full = [&tau[..], &ts[..]].concat();
        let l = sides(self.ck, ts[d])?.0;
        let Some((ac, q)) = self.natural(l, &up, &full, &vs, xi)? else { return Ok(None) };
        if q != f {
            return Ok(None);
        }
        self.step("uniqueness cell after a generator");
        let ck = &mut *self.ck;
        let n = tau.len();
        let nat = |ck: &mut Checker, h: &[TmId]| -> R<TmId> {
            let a = ac.at(ck, &[&tau[..], h].concat()).1;
            let a = sy(ck, a)?;
            tr(ck, a, h[d])
        };
        debug_assert_eq!(n, ts.len());
        let dl = c.start(ck)?;
        let n0 = nat(ck, &dl)?;
        // M ▹ the rest of the side, between the brackets of the side
        let leg = |ck: &mut Checker, w: &Wd, br: &B, f: TmId, x: TmId, x0: TmId, m: TmId, m0: TmId| -> R<TmId> {
            let k = w.maps.len();
            let word = |x: TmId, o: TmId| Wd { objs: [&[o], &w.objs[..]].concat(), maps: [&[f, x], &w.maps[1..]].concat() };
            let o = ends(ck, f)?.0;
            let whole = super::word::c(B::L(0), br.shift(1));
            let flat = round(0, 2, k - 1);
            let i = sy(ck, m0)?;
            let mm = tr(ck, m, i)?;
            let rest = line(ck, &w.maps[1..])?;
            let t = at(ck, None, mm, rest)?;
            path(ck, &[(word(x, o), whole.clone(), flat.clone()), (word(x0, o), flat, whole)], &[t])
        };
        let legs = |ck: &mut Checker, h: &[TmId]| -> R<Vec<Option<TmId>>> {
            let m = nat(ck, h)?;
            ws.iter().map(|(w, br, hit)| if *hit { leg(ck, w, br, f, h[xi], dl[xi], m, n0).map(Some) } else { Ok(None) }).collect()
        };
        // at [τ] each M is the identity
        let ls = legs(ck, &dl)?;
        let mut one = vec![];
        for ((w, br, _), l) in ws.iter().zip(&ls) {
            if l.is_none() {
                one.push(None);
                continue;
            }
            let mut maps = w.maps.clone();
            maps[0] = dl[xi];
            let (o, z) = (ends(ck, f)?.0, w.objs[1]);
            let (no, nm) = (w.objs.len(), maps.len());
            let t0 = sides(ck, n0)?.1;
            let _ = z;
            let args = [&[o][..], &w.objs, &[f], &maps, &[t0, n0]].concat();
            one.push(Some(free(ck, format!("leg at 1 {}", br.key()), &args, &mut |ck, l, i| {
                let (fi, mi, ti) = (no + 1, no + 2, no + 2 + nm);
                if i <= no {
                    return Ok(ck.st.star);
                }
                if i == fi {
                    return Ok(ck.mapt(l[0], l[1]));
                }
                if i < ti {
                    return Ok(ck.mapt(l[i - mi + 1], l[i - mi + 2]));
                }
                if i == ti {
                    return Ok(ck.mapt(l[0], l[2]));
                }
                if i == ti + 1 {
                    let k = ck.comp(l[fi], l[mi])?;
                    return eq(ck, k, l[ti]);
                }
                let w = Wd { objs: l[1..=no].to_vec(), maps: l[mi..ti].to_vec() };
                let k = leg(ck, &w, br, l[fi], l[mi], l[mi], l[ti + 1], l[ti + 1])?;
                let s = sides(ck, k)?.0;
                let r = ck.refl(s)?;
                eq(ck, k, r)
            })?));
        }
        let beta = c.beta(ck, cty, p);
        let sw = swap(ck, Some(f), beta, false, None)?;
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
            let k = wl(ck, f, p)?;
            Ok((wl(ck, f, x)?, inner(ck, ls[0], k, ls[1])?))
        })?;
        Ok(Some(w))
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
        let Some((&last, pre)) = w.maps.split_last() else { return Ok(None) };
        if pre.iter().any(|&m| self.ck.st.mentions_var(m, vs)) {
            return Ok(None);
        }
        if last == ts[n + xi] && !pre.is_empty() {
            return Ok(Some(Side::Over(Over { n, xi, w, b })));
        }
        let Some(d) = ts[..n].iter().position(|&t| t == last) else { return Ok(None) };
        let (l, r) = sides(self.ck, ts[n + d])?;
        let Some((ac, q)) = self.natural(l, sg, ts, vs, xi)? else { return Ok(None) };
        if q != sg[d] || r != ts[d] {
            return Ok(None);
        }
        // the component of the identity at d has to be β ; lid⁻¹
        let sl = self.ck.esym1(ac.lid)?;
        if self.ck.etr_any(dl[n + d], sl)? != ac.base {
            return Ok(None);
        }
        Ok(Some(Side::Op(Nat { ac, d, q, w, b })))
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
fn eq(ck: &mut Checker, a: TmId, b: TmId) -> R<TyId> {
    let t = ck.infer(a)?;
    Ok(ck.eqt(t, a, b))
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
    /// pre ; τ_d, with s₀ = pre ; σ_d and no γ
    Op(Nat),
    /// q⟨h⟩, with s₀ = q and γ = β⁻¹
    At(Ac, TmId),
    /// pre ; h_X, with s₀ = pre and γ = the unit law
    Over(Over),
}
struct Over {
    n: usize,
    xi: usize,
    w: Wd,
    b: B,
}
impl Over {
    fn gamma(&self, ck: &mut Checker, pre: &[TmId], objs: &[TmId]) -> R<TmId> {
        fn drop(b: &B, i: usize) -> B {
            match b {
                B::L(k) if *k == i => B::I(i),
                B::C(x, y) => c(drop(x, i), drop(y, i)),
                b => b.clone(),
            }
        }
        let i = pre.len();
        Wd { objs: objs.to_vec(), maps: pre.to_vec() }.pure(ck, &flat_b(i), &drop(&self.b, i))
    }
}
impl Side {
    fn cell(&self, ck: &mut Checker, e: &[TmId]) -> R<TmId> {
        match self {
            Side::Op(x) => x.side(ck, e),
            Side::At(a, _) => { let a = a.at(ck, e).1; sy(ck, a) }
            Side::Over(o) => {
                let i = o.w.maps.len() - 1;
                let mut w = o.w.clone();
                w.maps[i] = e[o.n + o.xi];
                w.objs[i + 1] = e[o.xi];
                w.pure(ck, &c(flat_b(i), B::L(i)), &o.b)
            }
        }
    }
    /// γ : s₀ ≡ s(1)
    fn gamma(&self, ck: &mut Checker) -> R<Option<TmId>> {
        Ok(match self {
            Side::Op(_) => None,
            Side::At(a, _) => { let b = a.beta; Some(sy(ck, b)?) }
            Side::Over(o) => {
                let i = o.w.maps.len() - 1;
                Some(o.gamma(ck, &o.w.maps[..i], &o.w.objs[..=i])?)
            }
        })
    }
    /// N at the identity ≡ (s₀ ; 1 ≡ s₀) ; γ
    fn at_start(&self, ck: &mut Checker, dl: &[TmId]) -> R<TmId> {
        match self {
            Side::Op(x) => x.at_start(ck, dl),
            Side::At(a, q) => {
                let (g, ac) = a.at(ck, dl);
                let c3 = g.beta(ck, a.act, a.base); // ac ≡ β ; lid⁻¹
                let (l0, _) = sides(ck, ac)?;
                let (x, y) = ends(ck, *q)?;
                let be = a.beta;
                let Tm::Coh(lh, _) = *ck.st.tmd(a.lid) else { return Err("internal: the unit law".into()) };
                free(ck, "natural at 1".into(), &[x, y, *q, l0, be, ac, c3], &mut |ck, l, i| {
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
            Side::Over(o) => {
                let i = o.w.maps.len() - 1;
                let w = Wd { objs: o.w.objs[..=i].to_vec(), maps: o.w.maps[..i].to_vec() };
                w.coh(ck, format!("over at 1 {}", o.b.key()), &mut |ck, w| {
                    let one = ck.id(w.objs[i])?;
                    let w1 = Wd { objs: [&w.objs[..], &[w.objs[i]]].concat(), maps: [&w.maps[..], &[one]].concat() };
                    let l = w1.pure(ck, &c(flat_b(i), B::L(i)), &o.b)?;
                    let s = line(ck, &w.maps)?.unwrap();
                    let (u, g) = (unit(ck, s)?, o.gamma(ck, &w.maps, &w.objs)?);
                    Ok((l, tr(ck, u, g)?))
                })
            }
        }
    }
}

/// N : (pre ; σ_d) ; h_X ≡ pre ; τ_d, from σ_d⟨h⟩ ≡ σ_d ; h_X and
/// h_d : σ_d⟨h⟩ ≡ τ_d
struct Nat {
    ac: Ac,
    d: usize,
    /// σ_d
    q: TmId,
    /// pre ; τ_d at generic τ
    w: Wd,
    b: B,
}
impl Nat {
    fn word(&self, e: &[TmId]) -> Wd {
        let i = self.w.maps.len() - 1;
        let mut w = self.w.clone();
        w.maps[i] = e[self.d];
        w.objs[i + 1] = e[self.ac.xi];
        w
    }
    /// σ_d ; h_X ≡ τ_d
    fn cell(&self, ck: &mut Checker, e: &[TmId]) -> R<TmId> {
        let ac = self.ac.at(ck, e).1;
        let s = sy(ck, ac)?;
        tr(ck, s, e[self.ac.n + self.d])
    }
    fn side(&self, ck: &mut Checker, e: &[TmId]) -> R<TmId> {
        let m = self.cell(ck, e)?;
        move_last(ck, &self.word(e), &self.b, self.q, e[self.ac.n + self.ac.xi], m)
    }
    /// at the identity morphism N is the unit law u ; 1 ≡ u
    fn at_start(&self, ck: &mut Checker, dl: &[TmId]) -> R<TmId> {
        let sd = self.q;
        let (g, ac) = self.ac.at(ck, dl);
        let c3 = g.beta(ck, self.ac.act, self.ac.base); // ac ≡ h_d ; lid⁻¹
        // sy(ac) ; h_d ≡ lid ≡ pure
        let (l0, q) = sides(ck, ac)?;
        let mut c = Par::new(ck, sd)?;
        let (s, qi, l0) = (c.map(sd), c.map(q), c.map(l0));
        let (b1, lam, ac) = (c.add(dl[self.ac.n + self.d], Kind::Cell(l0, s)), c.add(self.ac.lid, Kind::Cell(qi, s)), c.add(ac, Kind::Cell(l0, qi)));
        let w1 = with_hyps(ck, &c, "unit of a morphism".into(), &[c3], &mut |ck, l, h| {
            if h == 0 {
                let i = ck.esym1(l[lam])?;
                return Ok((l[ac], ck.etr_any(l[b1], i)?));
            }
            let i = sy(ck, l[ac])?;
            Ok((tr(ck, i, l[b1])?, l[lam]))
        })?;
        let Tm::Coh(lh, _) = *ck.st.tmd(self.ac.lid) else { return Err("internal: the unit law".into()) };
        let w2 = Wd::of(ck, &[sd])?.coh(ck, "lid pure".into(), &mut |ck, w| {
            let l = ck.coh_at(lh, vec![w.objs[0], w.objs[1], w.maps[0]])?;
            let t = sides(ck, l)?.1;
            Ok((l, unit(ck, t)?))
        })?;
        let r = tr3(ck, w1, w2)?;
        let w = self.word(dl);
        let (no, nm) = (w.objs.len(), w.maps.len());
        let m = self.cell(ck, dl)?;
        free(ck, format!("move unit {}", self.b.key()), &[&w.objs[..], &w.maps[..], &[m, r]].concat(), &mut |ck, l, i| {
            if i < no {
                return Ok(ck.st.star);
            }
            if i < no + nm {
                return Ok(ck.mapt(l[i - no], l[i - no + 1]));
            }
            let f = l[no + nm - 1];
            let u = unit(ck, f)?;
            if i == no + nm {
                return ck.infer(u);
            }
            let (x, y) = if i == no + nm + 1 {
                (l[no + nm], u)
            } else {
                let w = Wd { objs: l[..no].to_vec(), maps: l[no..no + nm].to_vec() };
                let one = ck.id(l[no - 1])?;
                let to = w.mk(ck, &self.b)?;
                (move_last(ck, &w, &self.b, f, one, l[no + nm])?, unit(ck, to)?)
            };
            let t = ck.infer(x)?;
            Ok(ck.eqt(t, x, y))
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
/// first map f of post, or with f ; x for the last map f of pre
pub(super) fn split(ck: &mut Checker, pre: &[TmId], x: TmId, inv: bool, post: &[TmId], before: bool) -> R<TmId> {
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
        let (y, p2, q2) = if before {
            (wl(ck, *ps.last().unwrap(), l[xi])?, line(ck, &ps[..ps.len() - 1])?, q)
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
