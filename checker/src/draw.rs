//! Drawn 2-cells (S198, notes/drawn-two-cells.md): an UNTRUSTED producer and
//! a display. A layout is a string diagram whose vertices have heights: a
//! word of maps and a list of 2-cells, each with the wires on its left. It is
//! written as an ordinary kernel term and read back from one.
//!
//! Two layouts of one picture are different 2-cells. A drag moves a vertex
//! past the next one, by the interchanger: the right one was first, and then
//! the left one is. `drag_cell` composes the drags from one layout to
//! another, and says which two vertices stand in the way when there is no
//! such composite. Everything built here is checked by the kernel.

use crate::approx::Expr as Word;
use crate::check::Checker;
use crate::fxmap::{HashMap, New};
use crate::syntax::*;

type R<T> = Result<T, String>;

/// One vertex: the 2-cell, the number of wires on its left, and its words.
#[derive(Clone, Debug, PartialEq)]
pub struct Layer {
    pub pos: usize,
    pub cell: TmId,
    pub ins: Vec<TmId>,
    pub outs: Vec<TmId>,
}

/// The source word at the object `at` (the word may be empty), and the
/// vertices, first to last.
#[derive(Clone, Debug, PartialEq)]
pub struct Layout {
    pub at: TmId,
    pub src: Vec<TmId>,
    pub layers: Vec<Layer>,
}

/// The wires of a layout as edges: number e is the map `edge[e]`.
pub struct Graph {
    pub edge: Vec<TmId>,
    pub ins: Vec<Vec<usize>>,
    pub outs: Vec<Vec<usize>>,
    /// the edges at each height: `rows[n]` before vertex n
    pub rows: Vec<Vec<usize>>,
}

/// The order by wires, and the sides of unrelated vertices.
pub struct Sides {
    pub below: Vec<Vec<bool>>,
    /// left[a][b]: a and b are unrelated and a is on the left
    pub left: Vec<Vec<bool>>,
}

/// Layouts over new variables, and what the variables stand for.
struct Generic {
    lays: Vec<Layout>,
    at: HashMap<VarId, TmId>,
}

impl Layout {
    /// The word before each vertex, and after the last.
    pub fn words(&self) -> Vec<Vec<TmId>> {
        let mut w = self.src.clone();
        let mut out = vec![w.clone()];
        for l in &self.layers {
            w.splice(l.pos..l.pos + l.ins.len(), l.outs.iter().copied());
            out.push(w.clone());
        }
        out
    }

    pub fn graph(&self) -> Graph {
        let mut g = Graph { edge: self.src.clone(), ins: vec![], outs: vec![], rows: vec![] };
        let mut row: Vec<usize> = (0..self.src.len()).collect();
        for l in &self.layers {
            g.rows.push(row.clone());
            let outs: Vec<usize> = (0..l.outs.len()).map(|i| g.edge.len() + i).collect();
            g.edge.extend(l.outs.iter().copied());
            let ins: Vec<usize> = row.splice(l.pos..l.pos + l.ins.len(), outs.iter().copied()).collect();
            g.ins.push(ins);
            g.outs.push(outs);
        }
        g.rows.push(row);
        g
    }

    /// A vertex with no input wire or no output wire.
    pub fn loose(&self) -> Option<&Layer> {
        self.layers.iter().find(|l| l.ins.is_empty() || l.outs.is_empty())
    }

    /// The vertices of this layout in another order, or None if a vertex
    /// would come before one that it is wired to.
    pub fn reorder(&self, order: &[usize]) -> Option<Layout> {
        let g = self.graph();
        let mut row = g.rows[0].clone();
        let mut layers = vec![];
        for &v in order {
            let n = g.ins[v].len();
            let pos = if n == 0 { return None } else { row.iter().position(|e| *e == g.ins[v][0])? };
            if row.get(pos..pos + n)? != &g.ins[v][..] {
                return None;
            }
            row.splice(pos..pos + n, g.outs[v].iter().copied());
            layers.push(Layer { pos, ..self.layers[v].clone() });
        }
        Some(Layout { at: self.at, src: self.src.clone(), layers })
    }

    /// Lemma 1 of the note: for a picture in which every vertex has inputs
    /// and outputs, the side is read off any path of wires through a.
    pub fn sides(&self) -> Sides {
        let n = self.layers.len();
        let g = self.graph();
        let mut below = vec![vec![false; n]; n];
        for b in 0..n {
            for a in 0..b {
                if g.outs[a].iter().any(|e| g.ins[b].contains(e)) {
                    below[a][b] = true;
                    for c in 0..a {
                        below[c][b] |= below[c][a];
                    }
                }
            }
        }
        let mut left = vec![vec![false; n]; n];
        for a in 0..n {
            // up from a along first outputs; the vertices after a are met in order
            let mut e = g.outs[a][0];
            for b in a + 1..n {
                if g.ins[b].contains(&e) {
                    e = g.outs[b][0];
                } else if !below[a][b] {
                    let at = g.rows[b].iter().position(|x| *x == e).unwrap();
                    let a_left = at < self.layers[b].pos;
                    left[a][b] = a_left;
                    left[b][a] = !a_left;
                }
            }
        }
        Sides { below, left }
    }

    /// The canonical layout ∂⁻: of the vertices whose inputs are all there,
    /// always the rightmost (Proposition 2 (3): every unrelated pair has its
    /// right vertex first). The order lists the vertices of `self`.
    pub fn first_order(&self) -> Vec<usize> {
        let s = self.sides();
        let n = self.layers.len();
        let mut left: Vec<usize> = (0..n).collect();
        let mut out = vec![];
        while !left.is_empty() {
            let ready: Vec<usize> = left.iter().copied().filter(|&v| !left.iter().any(|&u| s.below[u][v])).collect();
            let v = ready.iter().copied().find(|&v| ready.iter().all(|&u| u == v || s.left[u][v])).unwrap();
            left.retain(|&u| u != v);
            out.push(v);
        }
        out
    }
}

/// What `words of a term` can be: an object, a word of maps, a layout.
enum V {
    Ob(TmId),
    Maps(TmId, Vec<TmId>),
    Cell(Layout),
}

impl Checker {
    /// The maps that a map is composed of, and its source object.
    pub fn draw_word(&mut self, f: TmId) -> R<(TmId, Vec<TmId>)> {
        let ty = self.infer(f)?;
        match self.st.tyv(ty) {
            Ty::Arr(b, x, _) if b == self.st.star => Ok((x, self.path_of(f)?)),
            _ => Err(format!("{} is not a map between objects", self.pp(f))),
        }
    }

    /// Is this the type of 2-cells between maps?
    pub fn is_two_cell(&self, ty: TyId) -> bool {
        matches!(self.st.tyv(ty), Ty::Arr(b, _, _) if self.st.ty_dim(b) == 1 && matches!(self.st.tyv(b), Ty::Arr(..)))
    }

    /// A 2-cell read as a layout: composites and whiskers are taken apart,
    /// rebracketings are dropped, and everything else is a vertex.
    pub fn read_layout(&mut self, t: TmId) -> R<Layout> {
        let ty = self.infer(t)?;
        if !self.is_two_cell(ty) {
            return Err(format!("{} is not a 2-cell between maps", self.pp(t)));
        }
        match self.draw_read(t)? {
            V::Cell(l) => Ok(l),
            _ => Err("internal: a 2-cell read as something else".into()),
        }
    }

    fn draw_read(&mut self, t: TmId) -> R<V> {
        let ty = self.infer(t)?;
        let (s, u) = match self.st.tyv(ty) {
            Ty::Star => return Ok(V::Ob(t)),
            Ty::Arr(b, _, _) if b == self.st.star => {
                let (x, w) = self.draw_word(t)?;
                return Ok(V::Maps(x, w));
            }
            Ty::Arr(_, s, u) if self.is_two_cell(ty) => (s, u),
            _ => return Err(format!("{} is not a cell between maps", self.pp(t))),
        };
        if let Tm::Coh(h, args) = self.st.tmd(t).clone() {
            let hd = self.st.heads.get(h).clone();
            let dims: Vec<u32> = self.st.ctxs.get(hd.ctx).clone().iter().map(|e| self.st.ty_dim(e.ty)).collect();
            if dims.iter().copied().max().unwrap_or(0) < 2 {
                if self.ax_trivial(h) == Some(true) {
                    let (at, src) = self.draw_word(s)?;
                    return Ok(V::Cell(Layout { at, src, layers: vec![] }));
                }
            } else if let Some(e) = self.ax_linear(h, &dims) {
                return self.draw_eval(&e, &args);
            }
        }
        let (at, src) = self.draw_word(s)?;
        let (_, outs) = self.draw_word(u)?;
        Ok(V::Cell(Layout { at, src: src.clone(), layers: vec![Layer { pos: 0, cell: t, ins: src, outs }] }))
    }

    fn draw_eval(&mut self, e: &Word, args: &[TmId]) -> R<V> {
        let (a, b) = match e {
            Word::Pos(i) => return self.draw_read(args[*i]),
            Word::Comp(a, b) => (self.draw_eval(a, args)?, self.draw_eval(b, args)?),
        };
        Ok(match (a, b) {
            (V::Maps(x, mut f), V::Maps(_, g)) => {
                f.extend(g);
                V::Maps(x, f)
            }
            (V::Maps(x, f), V::Cell(mut l)) => {
                l.at = x;
                l.layers.iter_mut().for_each(|y| y.pos += f.len());
                l.src.splice(0..0, f);
                V::Cell(l)
            }
            (V::Cell(mut l), V::Maps(_, g)) => {
                l.src.extend(g);
                V::Cell(l)
            }
            (V::Cell(mut l), V::Cell(m)) => {
                l.layers.extend(m.layers);
                V::Cell(l)
            }
            (V::Ob(_), x) | (x, V::Ob(_)) => x,
        })
    }

    /// The composite of a word, bracketed to the left.
    pub fn draw_comp(&mut self, at: TmId, w: &[TmId]) -> R<TmId> {
        let Some((f, rest)) = w.split_first() else { return self.id(at) };
        let mut t = *f;
        for g in rest {
            t = self.comp(t, *g)?;
        }
        Ok(t)
    }

    /// The object after the first n wires of a word that starts at `at`.
    fn draw_obj(&mut self, at: TmId, w: &[TmId], n: usize) -> R<TmId> {
        if n == 0 {
            return Ok(at);
        }
        let ty = self.infer(w[n - 1])?;
        Ok(self.arr_parts(ty, "a wire")?.2)
    }

    /// The 2-cell c with the wires l on its left and r on its right.
    fn draw_beside(&mut self, at: TmId, l: &[TmId], c: TmId, r: &[TmId]) -> R<TmId> {
        let mut t = c;
        if !r.is_empty() {
            let ty = self.infer(r[0])?;
            let x = self.arr_parts(ty, "a wire")?.1;
            let f = self.draw_comp(x, r)?;
            t = self.whisk_r(t, f)?;
        }
        if !l.is_empty() {
            let f = self.draw_comp(at, l)?;
            t = self.whisk_l(f, t)?;
        }
        Ok(t)
    }

    /// The layout as a 2-cell. `from` and `to` are the wanted ends, composites
    /// of the source and target words in any bracketing. An end that is not
    /// given is bracketed to the left.
    pub fn draw_term(&mut self, lay: &Layout, from: Option<TmId>, to: Option<TmId>) -> R<TmId> {
        let from = match from {
            Some(f) => f,
            None => self.draw_comp(lay.at, &lay.src)?,
        };
        let to = match to {
            Some(f) => f,
            None => self.draw_comp(lay.at, lay.words().last().unwrap())?,
        };
        let (lay, from, to, at) = self.draw_generic_one(lay, from, to)?;
        let c = self.draw_chain(&lay, from, to)?;
        let t = self.draw_nest(&c.iter().flatten().copied().collect::<Vec<_>>(), from)?;
        Ok(self.st.subst_tm(t, &at, &mut HashMap::new()))
    }

    /// The cells that a layout is composed of: at 2n the rebracketing before
    /// vertex n (None if there is nothing to rebracket), at 2n + 1 vertex n
    /// with the wires beside it, and a rebracketing at the end.
    fn draw_chain(&mut self, lay: &Layout, from: TmId, to: TmId) -> R<Vec<Option<TmId>>> {
        let words = lay.words();
        let b = self.infer(from)?;
        let mut end = from;
        let mut out = vec![];
        for (l, w) in lay.layers.iter().zip(&words) {
            let c = self.draw_beside(lay.at, &w[..l.pos], l.cell, &w[l.pos + l.ins.len()..])?;
            let ty = self.infer(c)?;
            let (_, s, u) = self.arr_parts(ty, "a layer")?;
            out.push(if s == end { None } else { Some(self.gap_arrow(b, end, s)?) });
            out.push(Some(c));
            end = u;
        }
        out.push(if to == end { None } else { Some(self.gap_arrow(b, end, to)?) });
        Ok(out)
    }

    /// The composite of 2-cells, bracketed to the left; the identity of f if
    /// there are none.
    fn draw_nest(&mut self, cells: &[TmId], f: TmId) -> R<TmId> {
        let Some((c, rest)) = cells.split_first() else { return self.id(f) };
        let mut t = *c;
        for x in rest {
            t = self.comp(t, *x)?;
        }
        Ok(t)
    }

    /// The layouts with new variables for their regions, wires and vertices,
    /// so that equal wires at different places are told apart, and the terms
    /// that the variables stand for. In each layout after the first, the
    /// source word starts at a row of the first and stands `d` wires to the
    /// right there, and the target word ends at another row in the same way.
    /// Wires that are glued by this are one variable. A row of k wires has
    /// k + 1 regions, and a vertex leaves those at its two sides as they are.
    fn draw_generic(&mut self, lays: &[Layout], glue: &[(usize, usize, usize)]) -> R<Generic> {
        let gs: Vec<Graph> = lays.iter().map(|l| l.graph()).collect();
        // wire e of layout k is the number off[k] + e, and region i of its row
        // n is the number roff[k][n] + i
        let mut off = vec![];
        let mut roff: Vec<Vec<usize>> = vec![];
        let mut places: Vec<TmId> = vec![];
        let mut wires: Vec<TmId> = vec![];
        for g in &gs {
            off.push(wires.len());
            wires.extend(g.edge.iter().copied());
            let mut o = vec![];
            for _ in &g.rows {
                o.push(0);
            }
            roff.push(o);
        }
        for (k, l) in lays.iter().enumerate() {
            for (n, w) in l.words().iter().enumerate() {
                roff[k][n] = places.len();
                for i in 0..=w.len() {
                    places.push(self.draw_obj(l.at, w, i)?);
                }
            }
        }
        fn root(p: &[usize], mut x: usize) -> usize {
            while p[x] != x {
                x = p[x];
            }
            x
        }
        fn join(p: &mut [usize], a: usize, b: usize) {
            let (a, b) = (root(p, a), root(p, b));
            p[a.max(b)] = a.min(b);
        }
        let mut wp: Vec<usize> = (0..wires.len()).collect();
        let mut rp: Vec<usize> = (0..places.len()).collect();
        for (k, &(start, stop, d)) in glue.iter().enumerate() {
            let g = &gs[k + 1];
            for (n, at) in [(0, start), (g.rows.len() - 1, stop)] {
                let row = &g.rows[n];
                if d + row.len() > gs[0].rows[at].len() {
                    return Err("internal: a part of a drawing that does not fit".into());
                }
                for i in 0..=row.len() {
                    join(&mut rp, roff[k + 1][n] + i, roff[0][at] + d + i);
                }
                for (i, e) in row.iter().enumerate() {
                    let e0 = gs[0].rows[at][d + i];
                    join(&mut wp, off[k + 1] + e, e0);
                }
            }
        }
        for ((l, g), o) in lays.iter().zip(&gs).zip(&roff) {
            for (n, y) in l.layers.iter().enumerate() {
                for i in 0..=y.pos {
                    join(&mut rp, o[n] + i, o[n + 1] + i);
                }
                for i in y.pos + y.ins.len()..=g.rows[n].len() {
                    join(&mut rp, o[n] + i, o[n + 1] + i - y.ins.len() + y.outs.len());
                }
            }
        }
        // a wire of each class with a place in a row
        let mut spot: HashMap<usize, usize> = HashMap::new();
        for ((g, o), ro) in gs.iter().zip(&off).zip(&roff) {
            for (row, ro) in g.rows.iter().zip(ro) {
                for (i, e) in row.iter().enumerate() {
                    let w = root(&wp, o + e);
                    match spot.get(&w).copied() {
                        None => {
                            spot.insert(w, ro + i);
                        }
                        Some(x) => {
                            join(&mut rp, x, ro + i);
                            join(&mut rp, x + 1, ro + i + 1);
                        }
                    }
                }
            }
        }
        let mut at: HashMap<VarId, TmId> = HashMap::new();
        let mut region: HashMap<usize, TmId> = HashMap::new();
        let mut wire: HashMap<usize, TmId> = HashMap::new();
        for (n, o) in places.iter().enumerate() {
            if root(&rp, n) == n {
                let v = self.st.fresh_var("x", self.st.star);
                at.insert(v, *o);
                let t = self.st.var(v);
                region.insert(n, t);
            }
        }
        for (n, w) in wires.iter().enumerate() {
            if root(&wp, n) != n {
                continue;
            }
            let x = spot[&n];
            let ends = [region[&root(&rp, x)], region[&root(&rp, x + 1)]];
            let ty = self.map_ty(ends[0], ends[1]);
            let v = self.st.fresh_var("w", ty);
            at.insert(v, *w);
            let t = self.st.var(v);
            wire.insert(n, t);
        }
        let mut out = vec![];
        for (((l, g), o), ro) in lays.iter().zip(&gs).zip(&off).zip(&roff) {
            let get = |es: &[usize]| es.iter().map(|e| wire[&root(&wp, o + e)]).collect::<Vec<TmId>>();
            let src = get(&g.rows[0]);
            let x0 = region[&root(&rp, ro[0])];
            let mut layers = vec![];
            for (n, y) in l.layers.iter().enumerate() {
                let (ins, outs) = (get(&g.ins[n]), get(&g.outs[n]));
                let x = region[&root(&rp, ro[n] + y.pos)];
                let ty = self.infer(y.cell)?;
                let (_, f, h) = self.arr_parts(ty, "a vertex")?;
                let mut end = |t: TmId, own: &[TmId], new: &[TmId]| if own == [t] { Ok(new[0]) } else { self.draw_rebracket(t, x, new) };
                let (gf, gh) = (end(f, &y.ins, &ins)?, end(h, &y.outs, &outs)?);
                let hom = self.infer(gf)?;
                let ty = self.st.arr(hom, gf, gh);
                let v = self.st.fresh_var("v", ty);
                at.insert(v, y.cell);
                layers.push(Layer { pos: y.pos, cell: self.st.var(v), ins, outs });
            }
            out.push(Layout { at: x0, src, layers });
        }
        Ok(Generic { lays: out, at })
    }

    /// One layout and its two ends over new variables.
    fn draw_generic_one(&mut self, lay: &Layout, from: TmId, to: TmId) -> R<(Layout, TmId, TmId, HashMap<VarId, TmId>)> {
        let mut g = self.draw_generic(std::slice::from_ref(lay), &[])?;
        let l = g.lays.pop().unwrap();
        let last = l.words().pop().unwrap();
        let (from, to) = (self.draw_rebracket(from, l.at, &l.src)?, self.draw_rebracket(to, l.at, &last)?);
        Ok((l, from, to, g.at))
    }

    /// The composite t of maps with its wires replaced, in order, by `ws`.
    fn draw_rebracket(&mut self, t: TmId, x: TmId, ws: &[TmId]) -> R<TmId> {
        let mut k = 0;
        let r = self.draw_rebracket_at(t, x, ws, &mut k)?;
        if k != ws.len() {
            return Err("internal: a composite with another number of wires".into());
        }
        Ok(r)
    }

    fn draw_rebracket_at(&mut self, t: TmId, x: TmId, ws: &[TmId], k: &mut usize) -> R<TmId> {
        if let Tm::Coh(h, args) = self.st.tmd(t).clone() {
            if !self.is_mixed_head(h) {
                let es = self.st.ctxs.get(self.st.heads.get(h).ctx).clone();
                let mut maps = vec![];
                for (i, e) in es.iter().enumerate() {
                    if let Ty::Arr(_, a, b) = self.st.tyv(e.ty) {
                        let (Tm::Lvl(a), Tm::Lvl(b)) = (self.st.tmd(a).clone(), self.st.tmd(b).clone()) else {
                            return Err("a composite of maps over a context that is not a word".into());
                        };
                        maps.push((i, a as usize, b as usize));
                    }
                }
                let mut cur = (0..es.len()).find(|i| maps.iter().all(|m| m.0 != *i && m.2 != *i)).ok_or("internal: a word with no start")?;
                let mut out = vec![TmId::MAX; es.len()];
                out[cur] = self.draw_obj(x, ws, *k)?;
                for _ in 0..maps.len() {
                    let m = *maps.iter().find(|m| m.1 == cur).ok_or("a composite of maps over a context that is not a word")?;
                    out[m.0] = self.draw_rebracket_at(args[m.0], x, ws, k)?;
                    cur = m.2;
                    out[cur] = self.draw_obj(x, ws, *k)?;
                }
                return Ok(self.st.tm(Tm::Coh(h, out)));
            }
        }
        *k += 1;
        ws.get(*k - 1).copied().ok_or("internal: a composite with too many wires".into())
    }

    /// The interchanger (f ◃ β) · (α ▹ g′) → (α ▹ g) · (f′ ◃ β) at α : f → f′
    /// on the left and β : g → g′ on the right.
    fn draw_interchange(&mut self, a: TmId, b: TmId) -> R<TmId> {
        let l: Vec<TmId> = (0..9).map(|i| self.st.lvl(i)).collect();
        let s = self.st.star;
        let (wl, wr) = (self.canon["whiskL"], self.canon["whiskR"]);
        let (c0, c1) = (self.canon["comp0"], self.canon["comp1"]);
        let xy = self.st.arr(s, l[0], l[1]);
        let yz = self.st.arr(s, l[1], l[5]);
        let xz = self.st.arr(s, l[0], l[5]);
        let aty = self.st.arr(xy, l[2], l[3]);
        let bty = self.st.arr(yz, l[6], l[7]);
        let es: Vec<Entry> = [s, s, xy, xy, aty, s, yz, yz, bty].into_iter().map(|ty| Entry { ty }).collect();
        let mut fg = |f: TmId, g: TmId| self.st.tm(Tm::Coh(c0, vec![l[0], l[1], f, l[5], g]));
        let (f_g, f_h, k_g, k_h) = (fg(l[2], l[6]), fg(l[2], l[7]), fg(l[3], l[6]), fg(l[3], l[7]));
        let mut right = |f: TmId| self.st.tm(Tm::Coh(wl, vec![l[0], l[1], f, l[5], l[6], l[7], l[8]]));
        let (fb, kb) = (right(l[2]), right(l[3]));
        let mut left = |g: TmId| self.st.tm(Tm::Coh(wr, vec![l[0], l[1], l[2], l[3], l[4], l[5], g]));
        let (ag, ah) = (left(l[6]), left(l[7]));
        let u = self.st.tm(Tm::Coh(c1, vec![l[0], l[5], f_g, f_h, fb, k_h, ah]));
        let v = self.st.tm(Tm::Coh(c1, vec![l[0], l[5], f_g, k_g, ag, k_h, kb]));
        let ty = self.st.arr(xz, f_g, k_h);
        let ty = self.st.arr(ty, u, v);
        let h = self.mk_head(es, ty, "interchange");
        let (ta, tb) = (self.infer(a)?, self.infer(b)?);
        let (ba, f, f2) = self.arr_parts(ta, "a vertex")?;
        let (bb, g, g2) = self.arr_parts(tb, "a vertex")?;
        let (_, x, y) = self.arr_parts(ba, "a vertex")?;
        let (_, _, z) = self.arr_parts(bb, "a vertex")?;
        Ok(self.st.tm(Tm::Coh(h, vec![x, y, f, f2, a, z, g, g2, b])))
    }

    /// A coherence u → v between 2-cells of the hom b, with the given terms
    /// kept whole.
    fn draw_coh(&mut self, u: TmId, v: TmId, whole: &[TmId]) -> R<TmId> {
        let b = self.infer(u)?;
        if u == v {
            return self.id(u);
        }
        self.insert_head_coarse(b, u, v, whole.iter().copied().collect()).map_err(|e| format!("no coherence from {} to {}: {}", self.pp(u), self.pp(v), e))
    }

    /// The composite of 3-cells, without the identities.
    fn draw_then(&mut self, acc: Option<TmId>, t: TmId) -> R<Option<TmId>> {
        let ty = self.infer(t)?;
        let (_, s, u) = self.arr_parts(ty, "a step")?;
        Ok(match acc {
            _ if s == u => acc,
            None => Some(t),
            Some(a) => Some(self.comp(a, t)?),
        })
    }

    /// In the composite of `chain`, the cells i..j replaced by `new` along
    /// phi : nest(chain[i..j]) → nest(new). The 3-cell is composed to `acc`.
    fn draw_replace(&mut self, acc: Option<TmId>, chain: &mut Vec<TmId>, i: usize, j: usize, new: &[TmId], phi: TmId) -> R<Option<TmId>> {
        let f = {
            let ty = self.infer(chain[0])?;
            self.arr_parts(ty, "a layer")?.1
        };
        let hom = self.infer(f)?;
        let (pre, post) = (chain[..i].to_vec(), chain[j..].to_vec());
        let around = |me: &mut Checker, pre: &[TmId], mid: TmId, post: &[TmId], f: TmId| -> R<TmId> {
            let mut t = mid;
            if !pre.is_empty() {
                let p = me.draw_nest(pre, f)?;
                t = me.comp(p, t)?;
            }
            if !post.is_empty() {
                let q = me.draw_nest(post, f)?;
                t = me.comp(t, q)?;
            }
            Ok(t)
        };
        let mut next = pre.clone();
        next.extend(new);
        next.extend(&post);
        let mut acc = acc;
        for (from, to, cells) in [(true, false, chain.clone()), (false, false, vec![]), (false, true, next.clone())] {
            if (from || to) && cells.is_empty() {
                continue;
            }
            let t = if from || to {
                // the 2-cells and the maps between them are variables
                let (gen, g, at) = self.draw_line(&cells)?;
                let flat = self.draw_nest(&gen, g)?;
                let (l, r) = (i, gen.len() - post.len());
                let mid = if l == r && l > 0 { self.draw_ends(gen[l - 1])?.1 } else { g };
                let mid = self.draw_nest(&gen[l..r], mid)?;
                let split = around(self, &gen[..l], mid, &gen[r..], g)?;
                let t = if from { self.draw_coh(flat, split, &[])? } else { self.draw_coh(split, flat, &[])? };
                self.st.subst_tm(t, &at, &mut HashMap::new())
            } else {
                let mut t = phi;
                if !pre.is_empty() {
                    let p = self.draw_nest(&pre, f)?;
                    t = self.whisk_low(hom, p, t, true)?;
                }
                if !post.is_empty() {
                    let q = self.draw_nest(&post, f)?;
                    t = self.whisk_low(hom, q, t, false)?;
                }
                t
            };
            acc = self.draw_then(acc, t)?;
        }
        *chain = next;
        Ok(acc)
    }

    /// 2-cells that can be composed, as new variables, with the source of the
    /// first one: a line m₀ → m₁ → … between new maps x → y. So a coherence
    /// between their composites does not depend on what they are; an end can
    /// be an identity, or occur twice.
    fn draw_line(&mut self, cells: &[TmId]) -> R<(Vec<TmId>, TmId, HashMap<VarId, TmId>)> {
        let mut at: HashMap<VarId, TmId> = HashMap::new();
        let (s, _) = self.draw_ends(*cells.first().ok_or("internal: an empty line of 2-cells")?)?;
        let ty = self.infer(s)?;
        let (_, x, y) = self.arr_parts(ty, "a layer")?;
        let mut new = |me: &mut Checker, name: &str, ty: TyId, t: TmId| {
            let v = me.st.fresh_var(name, ty);
            at.insert(v, t);
            me.st.var(v)
        };
        let star = self.st.star;
        let (gx, gy) = (new(self, "x", star, x), new(self, "y", star, y));
        let hom = self.st.arr(star, gx, gy);
        let first = new(self, "f", hom, s);
        let mut m = first;
        let mut out = vec![];
        for c in cells {
            let u = self.draw_ends(*c)?.1;
            let n = new(self, "f", hom, u);
            let ty = self.st.arr(hom, m, n);
            out.push(new(self, "c", ty, *c));
            m = n;
        }
        Ok((out, first, at))
    }

    /// The wires on the left and on the right of the vertex v in a whiskering
    /// t of it.
    fn draw_peel(&mut self, t: TmId, v: TmId) -> R<(Vec<TmId>, Vec<TmId>)> {
        if t == v {
            return Ok((vec![], vec![]));
        }
        if let Tm::Coh(h, args) = self.st.tmd(t).clone() {
            if h == self.canon["whiskL"] {
                let (l, r) = self.draw_peel(args[6], v)?;
                let mut w = self.draw_word(args[2])?.1;
                w.extend(l);
                return Ok((w, r));
            }
            if h == self.canon["whiskR"] {
                let (l, mut r) = self.draw_peel(args[4], v)?;
                r.extend(self.draw_word(args[6])?.1);
                return Ok((l, r));
            }
        }
        Err("internal: a layer that is not a whiskering of its vertex".into())
    }

    /// The whiskering t of v with v replaced by v2 and the wires beside it by
    /// l, which starts at the object x, and r.
    fn draw_regen(&mut self, t: TmId, v: TmId, v2: TmId, x: TmId, l: &[TmId], r: &[TmId]) -> R<TmId> {
        if t == v {
            return Ok(v2);
        }
        let Tm::Coh(h, args) = self.st.tmd(t).clone() else { return Err("internal: a layer that is not a whiskering of its vertex".into()) };
        if h == self.canon["whiskL"] {
            let n = self.draw_word(args[2])?.1.len();
            let f = self.draw_rebracket(args[2], x, &l[..n])?;
            let y = self.draw_obj(x, l, n)?;
            let c = self.draw_regen(args[6], v, v2, y, &l[n..], r)?;
            return self.whisk_l(f, c);
        }
        let n = r.len() - self.draw_word(args[6])?.1.len();
        let c = self.draw_regen(args[4], v, v2, x, l, &r[..n])?;
        let s = self.draw_ends(c)?.0;
        let ty = self.infer(s)?;
        let y = self.arr_parts(ty, "a layer")?.2;
        let g = self.draw_rebracket(args[6], y, &r[n..])?;
        self.whisk_r(c, g)
    }

    /// l and x are the vertex v with the same wires beside it in two
    /// bracketings: rebracketings p and q, empty if there is nothing to do,
    /// and the coherence p · l · q → x (None if l is x). It is made for new
    /// wires at each place. An empty side of v is one new wire, for the
    /// identity.
    fn draw_reframe(&mut self, l: TmId, x: TmId, v: TmId) -> R<(Vec<TmId>, Vec<TmId>, Option<TmId>)> {
        if l == x {
            return Ok((vec![], vec![], None));
        }
        let (left, right) = self.draw_peel(l, v)?;
        let (s, u) = self.draw_ends(v)?;
        let (mut ins, mut outs) = (self.draw_word(s)?.1, self.draw_word(u)?.1);
        if ins.is_empty() {
            ins = vec![s];
        }
        if outs.is_empty() {
            outs = vec![u];
        }
        let sl = self.draw_ends(l)?.0;
        let ty = self.infer(sl)?;
        let at = self.arr_parts(ty, "a layer")?.1;
        let mut src = left.clone();
        src.extend(&ins);
        src.extend(&right);
        let lay = Layout { at, src, layers: vec![Layer { pos: left.len(), cell: v, ins, outs }] };
        let mut g = self.draw_generic(&[lay], &[])?;
        let n = g.lays.pop().unwrap();
        let (gl, gr) = (&n.src[..left.len()], &n.src[n.src.len() - right.len()..]);
        let c = n.layers[0].cell;
        let (l2, x2) = (self.draw_regen(l, v, c, n.at, gl, gr)?, self.draw_regen(x, v, c, n.at, gl, gr)?);
        let ((sl, tl), (sx, tx), (sv, tv)) = (self.draw_ends(l2)?, self.draw_ends(x2)?, self.draw_ends(c)?);
        let (p, q) = (self.draw_maps(sx, sl, &[sv])?, self.draw_maps(tl, tx, &[tv])?);
        let mut seg = p.clone();
        seg.push(l2);
        seg.extend(&q);
        let whole = self.draw_nest(&seg, sx)?;
        let phi = self.draw_coh(whole, x2, &[c, sv, tv])?;
        let mut back = |ts: Vec<TmId>| ts.into_iter().map(|t| self.st.subst_tm(t, &g.at, &mut HashMap::new())).collect::<Vec<_>>();
        Ok((back(p), back(q), Some(back(vec![phi])[0])))
    }

    /// The ends of a 2-cell.
    fn draw_ends(&mut self, c: TmId) -> R<(TmId, TmId)> {
        let ty = self.infer(c)?;
        let (_, s, u) = self.arr_parts(ty, "a layer")?;
        Ok((s, u))
    }

    /// A part of the chain, from `first`, written in another way. Both ways
    /// have the vertices `vs` in this order: `a[2i + 1]` and `b[2i + 1]` are
    /// one cell, vertex i with the same wires beside it in two bracketings,
    /// and the cells at even places rebracket maps.
    fn draw_convert(&mut self, acc: Option<TmId>, chain: &mut Vec<TmId>, first: usize, a: &[Vec<TmId>], b: &[Vec<TmId>], vs: &[TmId]) -> R<Option<TmId>> {
        let mut acc = acc;
        let mut sides = vec![];
        for (i, v) in vs.iter().enumerate() {
            sides.push(self.draw_reframe(a[2 * i + 1][0], b[2 * i + 1][0], *v)?);
        }
        let m = vs.len();
        let wide: Vec<Vec<TmId>> = (0..=m)
            .map(|i| {
                let mut w = if i > 0 { sides[i - 1].1.clone() } else { vec![] };
                w.extend(&b[2 * i]);
                if i < m {
                    w.extend(&sides[i].0);
                }
                w
            })
            .collect();
        for i in (0..=m).rev() {
            let at = first + (0..i).map(|t| a[2 * t].len() + 1).sum::<usize>();
            acc = self.draw_put(acc, chain, at, &a[2 * i], &wide[i])?;
        }
        for i in (0..m).rev() {
            let (p, q, Some(phi)) = &sides[i] else { continue };
            let x = b[2 * i + 1][0];
            let at = first + (0..i).map(|t| wide[t].len() + 1).sum::<usize>() + wide[i].len() - p.len();
            acc = self.draw_replace(acc, chain, at, at + p.len() + 1 + q.len(), &[x], *phi)?;
        }
        Ok(acc)
    }

    /// Maps rebracketed from p to q, as a list of at most one cell. The
    /// composites in `whole` are not taken apart.
    fn draw_maps(&mut self, p: TmId, q: TmId, whole: &[TmId]) -> R<Vec<TmId>> {
        if p == q {
            return Ok(vec![]);
        }
        let hom = self.infer(p)?;
        Ok(vec![self.insert_head_coarse(hom, p, q, whole.iter().copied().collect())?])
    }

    /// The part of a chain with the vertices n..n + m: its first place in the
    /// list of cells, the cells, and the maps at its ends.
    fn draw_part(&mut self, c: &[Option<TmId>], n: usize, m: usize, from: TmId) -> R<(usize, Vec<Vec<TmId>>, TmId, TmId)> {
        let first = c[..2 * n].iter().flatten().count();
        let part: Vec<Vec<TmId>> = c[2 * n..2 * (n + m) + 1].iter().map(|x| x.iter().copied().collect()).collect();
        let start = if n == 0 { from } else { self.draw_ends(c[2 * n - 1].unwrap())?.1 };
        let stop = match part.iter().flatten().last() {
            Some(l) => self.draw_ends(*l)?.1,
            None => start,
        };
        Ok((first, part, start, stop))
    }

    /// One drag in a layout with generic wires: vertex n is right of vertex
    /// n + 1, and is moved past it. The 3-cell from the composite of the
    /// layout to that of the new layout.
    fn draw_step(&mut self, lay: &Layout, n: usize, from: TmId, to: TmId) -> R<(TmId, Layout)> {
        let words = lay.words();
        let w = &words[n];
        let (b, a) = (lay.layers[n].clone(), lay.layers[n + 1].clone());
        let mid = a.pos + a.ins.len();
        if b.pos < mid {
            return Err("internal: a drag of vertices in the wrong order".into());
        }
        let mut next = lay.clone();
        next.layers[n] = a.clone();
        next.layers[n + 1] = Layer { pos: b.pos + a.outs.len() - a.ins.len(), ..b.clone() };
        // α and β, and the interchange X₁ · X₂ → Y₁ · Y₂
        let y = self.draw_obj(lay.at, w, mid)?;
        let ca = self.draw_beside(lay.at, &w[..a.pos], a.cell, &[])?;
        let cb = self.draw_beside(y, &w[mid..b.pos], b.cell, &w[b.pos + b.ins.len()..])?;
        let ich = self.draw_interchange(ca, cb)?;
        let (x12, y12) = self.draw_ends(ich)?;
        let two = |me: &Checker, t: TmId| match me.st.tmd(t) {
            Tm::Coh(_, args) => (args[4], args[6]),
            _ => unreachable!(),
        };
        let ((x1, x2), (y1, y2)) = (two(self, x12), two(self, y12));
        let (old, new) = (self.draw_chain(lay, from, to)?, self.draw_chain(&next, from, to)?);
        let (first, part, start, stop) = self.draw_part(&old, n, 2, from)?;
        let (_, part2, _, _) = self.draw_part(&new, n, 2, from)?;
        let (sx, tx) = (self.draw_ends(x1)?.0, self.draw_ends(x2)?.1);
        let (r0, r1) = (self.draw_maps(start, sx, &[])?, self.draw_maps(tx, stop, &[])?);
        let mut chain: Vec<TmId> = old.iter().flatten().copied().collect();
        let xs = [r0.clone(), vec![x1], vec![], vec![x2], r1.clone()];
        let ys = [r0.clone(), vec![y1], vec![], vec![y2], r1];
        let mut acc = self.draw_convert(None, &mut chain, first, &part, &xs, &[b.cell, a.cell])?;
        let at = first + r0.len();
        acc = self.draw_replace(acc, &mut chain, at, at + 2, &[y1, y2], ich)?;
        acc = self.draw_convert(acc, &mut chain, first, &ys, &part2, &[a.cell, b.cell])?;
        if chain != new.iter().flatten().copied().collect::<Vec<_>>() {
            return Err("internal: a drag does not end at the new layout".into());
        }
        Ok((acc.ok_or("internal: an empty drag")?, next))
    }

    /// Rebracketings of maps `old`, at `at` in the chain, replaced by `new`
    /// with the same ends. One of the two may be empty, for an identity.
    fn draw_put(&mut self, acc: Option<TmId>, chain: &mut Vec<TmId>, at: usize, old: &[TmId], new: &[TmId]) -> R<Option<TmId>> {
        if old == new {
            return Ok(acc);
        }
        if !old.is_empty() && !new.is_empty() {
            let f = self.draw_ends(old[0])?.0;
            let (p, q) = (self.draw_nest(old, f)?, self.draw_nest(new, f)?);
            let phi = self.draw_coh(p, q, &[])?;
            return self.draw_replace(acc, chain, at, at + old.len(), new, phi);
        }
        // the identity next to a neighbour; then
        // the identity and the rebracketings are cells between maps only
        let gone = new.is_empty();
        let len = old.len();
        if gone && len == chain.len() {
            // nothing else in the chain: its composite becomes the identity
            let f = self.draw_ends(old[0])?.0;
            let (p, q) = (self.draw_nest(old, f)?, self.id(f)?);
            let phi = self.draw_coh(p, q, &[])?;
            return self.draw_replace(acc, chain, at, at + len, new, phi);
        }
        let before = at + len == chain.len();
        let c = if before { chain[at - 1] } else { chain[at + len] };
        let (gen, _, vars) = self.draw_line(&[c])?;
        let mut two = |c: TmId| -> R<([TmId; 2], TmId)> {
            let (s, u) = self.draw_ends(c)?;
            let one = self.id(if before { u } else { s })?;
            let pair = if before { [c, one] } else { [one, c] };
            Ok((pair, self.draw_nest(&pair, s)?))
        };
        let (pair, both) = (two(c)?.0, two(gen[0])?.1);
        let one = if before { pair[1] } else { pair[0] };
        let phi = if gone { self.draw_coh(both, gen[0], &[])? } else { self.draw_coh(gen[0], both, &[])? };
        let phi = self.st.subst_tm(phi, &vars, &mut HashMap::new());
        let lo = if before { at - 1 } else { at };
        if gone {
            let acc = self.draw_put(acc, chain, at, old, &[one])?;
            self.draw_replace(acc, chain, lo, lo + 2, &[c], phi)
        } else {
            let acc = self.draw_replace(acc, chain, lo, lo + 1, &pair, phi)?;
            self.draw_put(acc, chain, at, &[one], new)
        }
    }

    /// The vertices of p as vertices of q, by following wires up from the
    /// source: Ok(m) with m[v] the vertex of q that is vertex v of p.
    pub fn same_picture(&mut self, p: &Layout, q: &Layout) -> R<Vec<usize>> {
        let (gp, gq) = (p.graph(), q.graph());
        if p.src.len() != q.src.len() || p.layers.len() != q.layers.len() {
            return Err("the two ends are layouts of different pictures: they do not have the same number of wires and vertices".into());
        }
        let mut wire: Vec<usize> = (0..p.src.len()).collect();
        let mut out = vec![];
        for v in 0..p.layers.len() {
            let ins: Vec<usize> = gp.ins[v].iter().map(|e| wire[*e]).collect();
            let (c, name) = (p.layers[v].cell, self.pp(p.layers[v].cell));
            let Some(k) = gq.ins.iter().position(|i| *i == ins) else {
                return Err(format!("the two ends are layouts of different pictures: no vertex of the second is on the wires of {}", name));
            };
            if !self.ax_eq(c, q.layers[k].cell)? || gp.outs[v].len() != gq.outs[k].len() {
                return Err(format!("the two ends are layouts of different pictures: {} in the first is {} in the second", name, self.pp(q.layers[k].cell)));
            }
            wire.extend(gq.outs[k].iter().copied());
            out.push(k);
        }
        Ok(out)
    }

    /// Why there is no drag from p to q, or None if there is one
    /// (Proposition 2 (2)); m from `same_picture`.
    pub fn drag_blocked(&self, p: &Layout, m: &[usize]) -> Option<String> {
        let s = p.sides();
        let n = p.layers.len();
        for l in 0..n {
            for r in 0..n {
                // the left one first now, the right one first in the goal
                if s.left[l][r] && l < r && m[r] < m[l] {
                    let (l, r) = (self.vertex_name(p, l), self.vertex_name(p, r));
                    return Some(format!("{} is left of {}. The first layout does {} first, and the second does {} first. An interchange goes only the other way, from right first to left first", l, r, l, r));
                }
            }
        }
        None
    }

    /// The coherence between an end that was written by hand and its layout
    /// as it is drawn here. One coherence is tried and no search: `layers`
    /// says the same 2-cell in the form that needs none.
    fn draw_written(&mut self, hom: TyId, u: TmId, v: TmId) -> R<TmId> {
        self.insert_head(hom, u, v).map_err(|_| {
            let l = self.read_layout(u).map(|l| self.layout_text(&l)).unwrap_or_default();
            format!("one end is not written as a drawing, and no single coherence takes it to one. Write it as {}", l)
        })
    }

    /// u → start → end → v: the 3-cell `acc` over new variables, from
    /// `start`, between the ends u and v as they were written.
    fn draw_between(&mut self, hom: TyId, u: TmId, start: TmId, acc: Option<TmId>, at: &HashMap<VarId, TmId>, v: TmId) -> R<TmId> {
        let mut t = None;
        if u != start {
            t = Some(self.draw_written(hom, u, start)?);
        }
        let mut end = start;
        if let Some(a) = acc {
            let a = self.st.subst_tm(a, at, &mut HashMap::new());
            let (s, e) = self.draw_ends(a)?;
            if s != start {
                return Err("internal: a cell of drawings does not start at the drawing".into());
            }
            end = e;
            t = Some(match t {
                Some(t) => self.comp(t, a)?,
                None => a,
            });
        }
        if end != v {
            let g = self.draw_written(hom, end, v)?;
            t = Some(match t {
                Some(t) => self.comp(t, g)?,
                None => g,
            });
        }
        match t {
            Some(t) => Ok(t),
            None => self.id(u),
        }
    }

    /// Do the two words have the same maps, up to rebracketing inside them?
    pub fn same_word(&mut self, a: &[TmId], b: &[TmId]) -> bool {
        a.len() == b.len() && a.iter().zip(b).all(|(x, y)| self.ax_eq(*x, *y).unwrap_or(false))
    }

    fn same_layout(&mut self, p: &Layout, q: &Layout) -> bool {
        self.same_word(&p.src, &q.src) && p.layers.len() == q.layers.len() && p.layers.iter().zip(&q.layers).all(|(a, b)| a.pos == b.pos && self.ax_eq(a.cell, b.cell).unwrap_or(false))
    }

    /// `rewrite(R)`: the 3-cell r between two drawings, inside the drawing at
    /// the source of the goal. The vertices of the source of r have to stand
    /// at consecutive heights. The others keep their heights. `row` is the row
    /// (from 1) of the first vertex that is rewritten: `rewrite(at(row; R))`.
    /// It is needed if r at two places gives the goal, since the two cells
    /// need not be equal.
    pub fn rewrite_cell(&mut self, want: TyId, r: TmId, row: Option<usize>) -> R<TmId> {
        let (hom, u, v) = match self.st.tyv(want) {
            Ty::Arr(h, u, v) if self.is_two_cell(h) => (h, u, v),
            _ => return Err(format!("rewrite gives a cell between two 2-cells, and the goal is {}", self.pp_ty(want))),
        };
        let tr = self.infer(r)?;
        let (rh, ru, rv) = match self.st.tyv(tr) {
            Ty::Arr(h, u, v) if self.is_two_cell(h) => (h, u, v),
            _ => return Err(format!("rewrite takes a cell between two 2-cells, and {} is none", self.pp(r))),
        };
        let (_, from, to) = self.arr_parts(hom, "rewrite")?;
        let (_, rfrom, rto) = self.arr_parts(rh, "rewrite")?;
        let (p, q) = (self.read_layout(u)?, self.read_layout(v)?);
        let (a, b) = (self.read_layout(ru)?, self.read_layout(rv)?);
        let m = a.layers.len();
        if m == 0 {
            return Err(format!("the source of {} has no 2-cell in it, so it does not say where to rewrite", self.pp(r)));
        }
        let words = p.words();
        let mut seen: Vec<Layout> = vec![];
        let mut fit = vec![];
        for n in 0..(p.layers.len() + 1).saturating_sub(m) {
            if row.is_some_and(|k| k != n + 1) {
                continue;
            }
            let Some(d) = p.layers[n].pos.checked_sub(a.layers[0].pos) else { continue };
            let there = words[n].get(d..d + a.src.len()).map(|w| w.to_vec());
            let Some(w) = there else { continue };
            if !self.same_word(&w, &a.src) || !(0..m).all(|i| p.layers[n + i].pos == d + a.layers[i].pos && self.ax_eq(p.layers[n + i].cell, a.layers[i].cell).unwrap_or(false)) {
                continue;
            }
            let mut p2 = p.clone();
            p2.layers.splice(n..n + m, b.layers.iter().map(|l| Layer { pos: l.pos + d, ..l.clone() }));
            if !self.same_layout(&p2, &q) {
                seen.push(p2);
                continue;
            }
            fit.push((n, d));
        }
        if let [(n, d)] = fit[..] {
            return self.draw_rewrite(hom, (u, v), (from, to), &p, n, d, (&a, &b), (r, rh, ru, rv), (rfrom, rto));
        }
        if fit.len() > 1 {
            let rows = fit.iter().map(|x| (x.0 + 1).to_string()).collect::<Vec<_>>().join(", ");
            let n = self.pp(r);
            return Err(format!("{} gives the goal at more than one place (rows {}), and these cells need not be equal. Write at({}; {}) for the one at row {}", n, rows, fit[0].0 + 1, n, fit[0].0 + 1));
        }
        let Some(p2) = seen.first() else {
            return Err(format!("the source of {} is {}, and it does not stand at consecutive heights in {}{}", self.pp(r), self.layout_text(&a), self.layout_text(&p), row.map(|k| format!(" from row {}", k)).unwrap_or_default()));
        };
        let p2 = p2.clone();
        let more = if p2.loose().is_some() || q.loose().is_some() {
            self.drag_search(&p2, &q).map(|_| None).map_err(|_| ())
        } else {
            self.same_picture(&p2, &q).map(|m| self.drag_blocked(&p2, &m)).map_err(|_| ())
        };
        let more = match more {
            Ok(None) => ". From there `drag` goes to the goal".to_string(),
            Ok(Some(why)) => format!(". That is another layout of the goal's picture, and there is no drag: {}", why),
            Err(()) => String::new(),
        };
        Err(format!("{} gives {}, and the goal is {}{}", self.pp(r), self.layout_text(&p2), self.layout_text(&q), more))
    }

    #[allow(clippy::too_many_arguments)]
    fn draw_rewrite(&mut self, hom: TyId, (u, v): (TmId, TmId), (from, to): (TmId, TmId), p: &Layout, n: usize, d: usize, (a, b): (&Layout, &Layout), (r, rh, ru, rv): (TmId, TyId, TmId, TmId), (rfrom, rto): (TmId, TmId)) -> R<TmId> {
        let m = a.layers.len();
        // r between the two drawings as they are written here
        let (da, db) = (self.draw_term(a, Some(rfrom), Some(rto))?, self.draw_term(b, Some(rfrom), Some(rto))?);
        let mut r = r;
        if da != ru {
            let g = self.draw_written(rh, ru, da).and_then(|_| self.insert_head(rh, da, ru))?;
            r = self.comp(g, r)?;
        }
        if db != rv {
            let g = self.draw_written(rh, rv, db)?;
            r = self.comp(r, g)?;
        }
        // everything over new variables, r too
        let mut g = self.draw_generic(&[p.clone(), b.clone()], &[(n, n + m, d)])?;
        let gb = g.lays.pop().unwrap();
        let gp = g.lays.pop().unwrap();
        let words = gp.words();
        let (w, w2) = (&words[n], &words[n + m]);
        let ga = Layout {
            at: gb.at,
            src: gb.src.clone(),
            layers: gp.layers[n..n + m].iter().map(|l| Layer { pos: l.pos - d, ..l.clone() }).collect(),
        };
        let (left, right) = (w[..d].to_vec(), w[d + a.src.len()..].to_vec());
        let (gfrom, gto) = (self.draw_rebracket(from, gp.at, &gp.src)?, self.draw_rebracket(to, gp.at, words.last().unwrap())?);
        let last = w2[d..w2.len() - right.len()].to_vec();
        let (f, t) = (self.draw_rebracket(rfrom, ga.at, &ga.src)?, self.draw_rebracket(rto, ga.at, &last)?);
        let list = |c: &[Option<TmId>]| c.iter().flatten().copied().collect::<Vec<_>>();
        let (ca, mut cb) = (self.draw_chain(&ga, f, t)?, self.draw_chain(&gb, f, t)?);
        let ta = self.draw_nest(&list(&ca), f)?;
        let tb = self.draw_nest(&list(&cb), f)?;
        if gb.layers.is_empty() {
            cb = vec![Some(tb)];
        }
        let ty = {
            let h = self.infer(ta)?;
            self.st.arr(h, ta, tb)
        };
        let rho = self.st.fresh_var("r", ty);
        g.at.insert(rho, r);
        let rho = self.st.var(rho);
        // the wires beside r
        let mut next = gp.clone();
        next.layers.splice(n..n + m, gb.layers.iter().map(|l| Layer { pos: l.pos + d, ..l.clone() }));
        let (old, new) = (self.draw_chain(&gp, gfrom, gto)?, self.draw_chain(&next, gfrom, gto)?);
        let (first, part, start, stop) = self.draw_part(&old, n, m, gfrom)?;
        let (_, part2, _, _) = self.draw_part(&new, n, gb.layers.len(), gfrom)?;
        let star = self.st.star;
        let mut phi = rho;
        if !right.is_empty() {
            let x = self.draw_obj(gp.at, w, d + a.src.len())?;
            let k = self.draw_comp(x, &right)?;
            phi = self.whisk_low(star, k, phi, false)?;
        }
        if !left.is_empty() {
            let k = self.draw_comp(gp.at, &left)?;
            phi = self.whisk_low(star, k, phi, true)?;
        }
        let (wa, wb) = self.draw_ends(phi)?;
        let (s, e) = self.draw_ends(wa)?;
        let (r0, r1) = (self.draw_maps(start, s, &[])?, self.draw_maps(e, stop, &[])?);
        // each cell of the two drawings with the wires beside it
        let mut beside = |c: &[Option<TmId>]| -> R<Vec<Vec<TmId>>> {
            let mut out = vec![];
            for x in c {
                out.push(match x {
                    Some(x) => vec![self.draw_beside(gp.at, &left, *x, &right)?],
                    None => vec![],
                });
            }
            Ok(out)
        };
        let (xa, xb) = (beside(&ca)?, beside(&cb)?);
        let framed = |x: &[Vec<TmId>]| {
            let mut x = x.to_vec();
            x[0].splice(0..0, r0.iter().copied());
            x.last_mut().unwrap().extend(&r1);
            x
        };
        let cells = |l: &Layout| l.layers.iter().map(|x| x.cell).collect::<Vec<_>>();
        let mut chain = list(&old);
        let mut acc = self.draw_convert(None, &mut chain, first, &part, &framed(&xa), &cells(&ga))?;
        let at = first + r0.len();
        // the wires beside a composite, and beside each of its cells; the
        // cells and the two words of wires are variables
        let whole = |me: &mut Checker, c: &[Option<TmId>], w: TmId, back: bool| -> R<(TmId, usize)> {
            let (gen, f, mut vars) = me.draw_line(&list(c))?;
            let ty = me.infer(f)?;
            let (_, x, y) = me.arr_parts(ty, "a layer")?;
            let mut sides = [None, None];
            for (k, own) in [&left, &right].into_iter().enumerate() {
                let Some(f) = own.first() else { continue };
                let ty = me.infer(*f)?;
                let o = me.arr_parts(ty, "a wire")?.1;
                let t = me.draw_comp(o, own)?;
                let end = if k == 0 { o } else { me.draw_obj(o, own, own.len())? };
                let v = me.st.fresh_var("x", star);
                vars.insert(v, end);
                let v = me.st.var(v);
                let ty = if k == 0 { me.map_ty(v, x) } else { me.map_ty(y, v) };
                let h = me.st.fresh_var("w", ty);
                vars.insert(h, t);
                sides[k] = Some(me.st.var(h));
            }
            let beside = |me: &mut Checker, mut t: TmId| -> R<TmId> {
                if let Some(h) = sides[1] {
                    t = me.whisk_r(t, h)?;
                }
                if let Some(h) = sides[0] {
                    t = me.whisk_l(h, t)?;
                }
                Ok(t)
            };
            let one = me.draw_nest(&gen, f)?;
            let one = beside(me, one)?;
            let each = gen.iter().map(|t| beside(me, *t)).collect::<R<Vec<_>>>()?;
            let s = me.draw_ends(each[0])?.0;
            let all = me.draw_nest(&each, s)?;
            let t = if back { me.draw_coh(one, all, &[])? } else { me.draw_coh(all, one, &[])? };
            if me.st.subst_tm(one, &vars, &mut HashMap::new()) != w {
                return Err("internal: a rewrite with other wires beside it".into());
            }
            Ok((me.st.subst_tm(t, &vars, &mut HashMap::new()), each.len()))
        };
        let (c1, len) = whole(self, &ca, wa, false)?;
        acc = self.draw_replace(acc, &mut chain, at, at + len, &[wa], c1)?;
        acc = self.draw_replace(acc, &mut chain, at, at + 1, &[wb], phi)?;
        let (c2, _) = whole(self, &cb, wb, true)?;
        acc = self.draw_replace(acc, &mut chain, at, at + 1, &xb.concat(), c2)?;
        acc = self.draw_convert(acc, &mut chain, first, &framed(&xb), &part2, &cells(&gb))?;
        if chain != list(&new) {
            return Err("internal: a rewrite does not end at the new drawing".into());
        }
        let start = self.draw_term(p, Some(from), Some(to))?;
        self.draw_between(hom, u, start, acc, &g.at, v)
    }

    /// The drags from p to q for a picture in which every vertex has inputs
    /// and outputs: vertex n is moved past vertex n + 1 for each n listed.
    fn drag_path(&mut self, p: &Layout, q: &Layout) -> R<Vec<usize>> {
        let mut m = self.same_picture(p, q)?;
        if let Some(why) = self.drag_blocked(p, &m) {
            return Err(format!("there is no drag: {}", why));
        }
        // m is a permutation; every descent of it is a drag that is wanted
        let mut out = vec![];
        while let Some(n) = (0..m.len().saturating_sub(1)).find(|&n| m[n] > m[n + 1]) {
            m.swap(n, n + 1);
            out.push(n);
        }
        Ok(out)
    }

    /// The same for any picture. A vertex without inputs or outputs has no
    /// fixed side (§5), so this tries all drags, shortest sequences first.
    fn drag_search(&mut self, p: &Layout, q: &Layout) -> R<Vec<usize>> {
        const MOST: usize = 20000;
        let n = p.layers.len();
        if !self.same_word(&p.src, &q.src) || n != q.layers.len() {
            return Err("the two ends are layouts of different pictures: they do not have the same wires at the source and the same number of vertices".into());
        }
        // which vertices of p are the vertex at each height of q
        let mut same = vec![vec![false; n]; n];
        for (i, l) in p.layers.iter().enumerate() {
            for (j, k) in q.layers.iter().enumerate() {
                same[i][j] = self.ax_eq(l.cell, k.cell)?;
            }
        }
        let mut free = vec![true; n];
        for i in 0..n {
            match (0..n).find(|&j| free[j] && same[i][j]) {
                Some(j) => free[j] = false,
                None => return Err(format!("the two ends are layouts of different pictures: they do not have {} equally often", self.pp(p.layers[i].cell))),
            }
        }
        // a layout: the vertices of p in order, with their places
        let start: Vec<(usize, usize)> = p.layers.iter().enumerate().map(|(i, l)| (i, l.pos)).collect();
        let mut seen: HashMap<Vec<(usize, usize)>, ()> = HashMap::new();
        seen.insert(start.clone(), ());
        let mut all = vec![(start, 0, 0)];
        let mut k = 0;
        while k < all.len() {
            let now = all[k].0.clone();
            if now.iter().enumerate().all(|(h, &(v, pos))| same[v][h] && pos == q.layers[h].pos) {
                let mut out = vec![];
                while k > 0 {
                    out.push(all[k].2);
                    k = all[k].1;
                }
                out.reverse();
                return Ok(out);
            }
            for h in 0..n.saturating_sub(1) {
                let ((b, bp), (a, ap)) = (now[h], now[h + 1]);
                let la = &p.layers[a];
                if ap + la.ins.len() <= bp {
                    let mut next = now.clone();
                    next[h] = (a, ap);
                    next[h + 1] = (b, bp + la.outs.len() - la.ins.len());
                    if seen.insert(next.clone(), ()).is_none() {
                        all.push((next, k, h));
                    }
                }
            }
            if all.len() > MOST {
                return Err(format!("no drag found: after {} layouts the second end was not reached", MOST));
            }
            k += 1;
        }
        Err(format!("there is no drag: from the first layout, moving the right one of two vertices past the left one reaches {} layouts, and the second is not one of them", all.len()))
    }

    /// The cell between two layouts of one picture: a composite of drags.
    pub fn drag_cell(&mut self, want: TyId) -> R<(TmId, usize)> {
        let (hom, u, v) = match self.st.tyv(want) {
            Ty::Arr(h, u, v) if self.is_two_cell(h) => (h, u, v),
            _ => return Err(format!("drag gives a cell between two 2-cells, and the goal is {}", self.pp_ty(want))),
        };
        let (_, from, to) = self.arr_parts(hom, "drag")?;
        let (p, q) = (self.read_layout(u)?, self.read_layout(v)?);
        let path = if p.loose().is_some() || q.loose().is_some() { self.drag_search(&p, &q)? } else { self.drag_path(&p, &q)? };
        let mut acc: Option<TmId> = None;
        let mut steps = 0;
        let (mut gp, gfrom, gto, at) = self.draw_generic_one(&p, from, to)?;
        for n in path {
            let (t, next) = self.draw_step(&gp, n, gfrom, gto)?;
            acc = self.draw_then(acc, t)?;
            gp = next;
            steps += 1;
        }
        let start = self.draw_term(&p, Some(from), Some(to))?;
        let t = self.draw_between(hom, u, start, acc, &at, v)?;
        Ok((t, steps))
    }

    // ---------------------------------------------------------------
    // Display.

    /// The name of a vertex, with its row if another one has the same name.
    fn vertex_name(&self, lay: &Layout, v: usize) -> String {
        let n = self.pp(lay.layers[v].cell);
        let twice = lay.layers.iter().enumerate().any(|(k, l)| k != v && self.pp(l.cell) == n);
        if twice { format!("{} (row {})", n, v + 1) } else { n }
    }

    /// The layout in the notation of `layers{ … }`, one vertex in a row.
    /// Wires that do not take part are written `_`, except in the first row.
    pub fn layout_text(&self, lay: &Layout) -> String {
        let words = lay.words();
        let mut rows = vec![];
        for (k, l) in lay.layers.iter().enumerate() {
            let name = |t: &TmId| if k == 0 { self.pp(*t) } else { "_".to_string() };
            let mut r: Vec<String> = words[k][..l.pos].iter().map(name).collect();
            r.push(self.pp(l.cell));
            r.extend(words[k][l.pos + l.ins.len()..].iter().map(name));
            rows.push(r.join(" "));
        }
        if rows.is_empty() {
            rows.push(lay.src.iter().map(|t| self.pp(*t)).collect::<Vec<_>>().join(" "));
        }
        format!("layers{{ {} }}", rows.join(" ; "))
    }

    /// The picture: the source word at the top, one line for each vertex, and
    /// the names of its new wires under it.
    pub fn layout_picture(&self, lay: &Layout) -> Vec<String> {
        let g = lay.graph();
        let (ne, nv) = (g.edge.len(), lay.layers.len());
        let ename: Vec<String> = g.edge.iter().map(|t| self.pp(*t)).collect();
        let vname: Vec<String> = lay.layers.iter().map(|l| self.pp(l.cell)).collect();
        let len = |s: &String| s.chars().count();
        // x[e] for a wire and x[ne + v] for a vertex: the least columns with
        // room for the names. A constraint is (a, b, d): x[b] ≥ x[a] + d
        let mut cs: Vec<(usize, usize, usize)> = vec![];
        for row in &g.rows {
            for p in row.windows(2) {
                cs.push((p[0], p[1], len(&ename[p[0]]) + 2));
            }
        }
        for v in 0..nv {
            let (pos, row) = (lay.layers[v].pos, &g.rows[v]);
            for e in g.ins[v].iter().chain(&g.outs[v]) {
                cs.push((ne + v, *e, 0));
            }
            if pos > 0 {
                cs.push((row[pos - 1], ne + v, 3));
            }
            if let Some(r) = row.get(pos + g.ins[v].len()) {
                cs.push((ne + v, *r, len(&vname[v]) + 2));
                for e in g.ins[v].last().into_iter().chain(g.outs[v].last()) {
                    cs.push((*e, *r, 3));
                }
            }
        }
        let mut x = vec![0usize; ne + nv];
        let mut settled = false;
        for _ in 0..=ne + nv {
            settled = true;
            for &(a, b, d) in &cs {
                if x[b] < x[a] + d {
                    x[b] = x[a] + d;
                    settled = false;
                }
            }
            if settled {
                break;
            }
        }
        if !settled {
            // closed parts can go around each other: no fixed columns
            return vec![self.layout_text(lay)];
        }
        let put = |line: &mut Vec<char>, at: usize, s: &str| {
            let cs: Vec<char> = s.chars().collect();
            if line.len() < at + cs.len() {
                line.resize(at + cs.len(), ' ');
            }
            line[at..at + cs.len()].copy_from_slice(&cs);
        };
        let done = |l: Vec<char>| l.into_iter().collect::<String>().trim_end().to_string();
        let mut out = vec![];
        let mut names: Vec<usize> = g.rows[0].clone();
        for v in 0..=nv {
            let mut line = vec![];
            for e in &g.rows[v] {
                put(&mut line, x[*e], if names.contains(e) { &ename[*e] } else { "│" });
            }
            out.push(done(line));
            if v == nv {
                break;
            }
            let mut line = vec![];
            for (k, e) in g.rows[v].iter().enumerate() {
                if k < lay.layers[v].pos || k >= lay.layers[v].pos + g.ins[v].len() {
                    put(&mut line, x[*e], "│");
                }
            }
            let last = g.ins[v].iter().chain(&g.outs[v]).map(|e| x[*e]).max().unwrap_or(0);
            let width = len(&vname[v]).max((last + 1).saturating_sub(x[ne + v]));
            let before = (width - len(&vname[v])) / 2;
            let bar = format!("{}{}{}", "─".repeat(before), vname[v], "─".repeat(width - before - len(&vname[v])));
            put(&mut line, x[ne + v], &bar);
            out.push(done(line));
            names = g.outs[v].clone();
        }
        out
    }

    /// Which reading of its picture a layout is.
    pub fn layout_status(&self, lay: &Layout) -> String {
        if lay.layers.len() < 2 {
            return "one layout only".into();
        }
        if let Some(x) = lay.loose() {
            return format!("{} has no wire on one side, so the heights are part of the meaning", self.pp(x.cell));
        }
        let ord = lay.first_order();
        let names = |o: &[usize]| o.iter().map(|&v| self.vertex_name(lay, v)).collect::<Vec<_>>().join(", ");
        let s = lay.sides();
        if !s.left.iter().flatten().any(|b| *b) {
            "the only layout of its picture".into()
        } else if ord.windows(2).all(|w| w[0] < w[1]) {
            "the canonical layout of its picture, what draw{ … } means".into()
        } else {
            format!("not the canonical layout of its picture, which is {}. That one drags to this one, and not back", names(&ord))
        }
    }

    /// The display of a 2-cell, or of the two ends of a cell between 2-cells.
    pub fn draw_report(&mut self, t: Option<TmId>, ty: TyId) -> Option<String> {
        let show = |me: &mut Checker, head: String, l: &Layout| {
            let mut s = format!("{}  ({})", head, me.layout_status(l));
            for x in me.layout_picture(l) {
                s.push_str("\n          ");
                s.push_str(&x);
            }
            s
        };
        if self.is_two_cell(ty) {
            let l = self.read_layout(t?).ok()?;
            let head = self.layout_text(&l);
            return Some(show(self, head, &l));
        }
        let Ty::Arr(hom, u, v) = self.st.tyv(ty) else { return None };
        if !self.is_two_cell(hom) {
            return None;
        }
        let (p, q) = (self.read_layout(u).ok()?, self.read_layout(v).ok()?);
        let (hp, hq) = (format!("from {}", self.layout_text(&p)), format!("to   {}", self.layout_text(&q)));
        let mut s = show(self, hp, &p);
        s.push_str("\n      ");
        s.push_str(&show(self, hq, &q));
        if p.loose().is_none() && q.loose().is_none() && p.layers.len() > 1 {
            if let Ok(m) = self.same_picture(&p, &q) {
                s.push_str("\n      ");
                s.push_str(&match self.drag_blocked(&p, &m) {
                    Some(why) => format!("one picture, and no drag: {}", why),
                    None if m.windows(2).all(|w| w[0] < w[1]) => "one layout".to_string(),
                    None => "one picture: `drag` gives a cell".to_string(),
                });
            }
        }
        Some(s)
    }
}
