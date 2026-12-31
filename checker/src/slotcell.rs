//! The planar case of (coh) with cells, by the one pasting rule
//! (notes/one-pasting-rule.md §1). A context is a planar tree: its edges
//! are object variables, and a vertex is a globular pasting context whose
//! lowest cells are multimaps, its other cells in one gap. The input word
//! lists the inputs left to right, each vertex with cells putting its shape
//! in its gap. The tree pastes to a cell exactly when the shapes stand
//! together, in the gap with that many objects before them. The condition
//! is then chapter 2's test on ΣΘ₁ ∨ … ∨ ΣΘ_m in the order of the word:
//! the checker reads the type through the value map V into that globular
//! chain and asks its own side condition there. Vertices with no cells
//! contribute no dimension; the lowest maps must be the same tree up to the
//! node chosen at each vertex with cells.
//!
//! A cell type between multimaps names its gap: `s ->[g] t` stands after
//! the first g inputs, `s -> t` in the last gap. Each vertex's cells are in
//! one gap g_v of its node type, and the vertex's shape stands in the word
//! after the subwords of its first g_v inputs; the total cell is in the gap
//! with as many objects before it as stand before the shapes.

use crate::check::{Checker, HeadInfo, STree};
use crate::gray::{Gray, One, TSet};
use crate::syntax::*;
use crate::fxmap::{HashMap, New};
use std::rc::Rc;

type R<T> = Result<T, String>;

struct Dev {
    /// node or cell generic → its place in the chain context
    lvl: HashMap<TmId, u32>,
    /// node generic → its vertex (representative node)
    rep: HashMap<TmId, TmId>,
    /// spine vertex (representative) → position in execution order
    pos: HashMap<TmId, usize>,
    /// term → its value
    val: HashMap<TmId, Rc<TSet>>,
}

impl Checker {
    pub(crate) fn has_cell_entries(&mut self, h: HeadId) -> bool {
        let hd = self.st.heads.get(h).clone();
        let es = self.st.ctxs.get(hd.ctx).clone();
        es.iter().any(|e| self.st.tyv(e.ty) != Ty::Star && self.op_parts(e.ty).is_none())
    }

    pub(crate) fn check_slot_cell_head(&mut self, h: HeadId) -> R<HeadInfo> {
        let hd = self.st.heads.get(h).clone();
        let es = self.st.ctxs.get(hd.ctx).clone();
        let gens = self.head_gens_pub(h);
        let n = es.len();
        let mut tys = vec![];
        for (i, e) in es.iter().enumerate() {
            tys.push(self.st.inst_ty(e.ty, &gens[..i]));
        }
        // kinds: 0 object, 1 node, 2 cell, 3 left out of the reading (below)
        let mut kind = vec![0u8; n];
        for i in 0..n {
            if tys[i] == self.st.star {
                continue;
            }
            if let Some((ins, out)) = self.op_parts(tys[i]) {
                for x in ins.iter().chain(std::iter::once(&out)) {
                    if !gens[..i].contains(x) || self.infer(*x)? != self.st.star {
                        return Err(format!("(planar): node {} must go between earlier object entries", i + 1));
                    }
                }
                kind[i] = 1;
            } else {
                kind[i] = 2;
            }
        }
        // vertices: union of nodes joined by cells (the lowest ends of a cell)
        let mut rep: HashMap<TmId, TmId> = HashMap::new();
        for i in 0..n {
            if kind[i] == 1 {
                rep.insert(gens[i], gens[i]);
            }
        }
        fn find(rep: &HashMap<TmId, TmId>, mut x: TmId) -> TmId {
            while rep[&x] != x {
                x = rep[&x];
            }
            x
        }
        let mut cell_node: HashMap<TmId, TmId> = HashMap::new();
        let mut cell_gap: HashMap<TmId, u32> = HashMap::new();
        for i in 0..n {
            if kind[i] != 2 {
                continue;
            }
            // walk to the lowest level: the ends there are nodes
            let mut a = tys[i];
            loop {
                let (b, s, u, gp) = match self.st.tyv(a) {
                    Ty::Arr(b, s, u) => (b, s, u, None),
                    Ty::Gap(g, b, s, u) => (b, s, u, Some(g)),
                    _ => return Err(format!("(planar): entry {} is not a cell between nodes", i + 1)),
                };
                if self.op_parts(b).is_some() {
                    let g = gp.unwrap_or_else(|| self.op_parts(b).unwrap().0.len() as u32);
                    cell_gap.insert(gens[i], g);
                    if !rep.contains_key(&s) || !rep.contains_key(&u) {
                        return Err(format!("(planar): the cell {} is not between two node variables (cells between composites are the rewriting form)", i + 1));
                    }
                    let (rs, ru) = (find(&rep, s), find(&rep, u));
                    if rs != ru {
                        rep.insert(ru, rs);
                    }
                    cell_node.insert(gens[i], s);
                    break;
                }
                // above the lowest level the ends are cells of the context too
                // (sheet §4: the entries left are a pasting context)
                if !gens[..i].contains(&s) || !gens[..i].contains(&u) {
                    return Err(format!("(planar): the cell {} is not between two cell variables (cells between composites are the rewriting form)", i + 1));
                }
                a = b;
            }
        }
        let reps: HashMap<TmId, TmId> = rep.keys().map(|&k| (k, find(&rep, k))).collect();
        let mut has_cells: crate::fxmap::HashSet<TmId> = crate::fxmap::HashSet::new();
        let mut vgap: HashMap<TmId, u32> = HashMap::new();
        let mut by_entry: Vec<_> = cell_node.iter().collect();
        by_entry.sort(); // so that a refusal names the same vertex in every run
        for (c, nd) in by_entry {
            has_cells.insert(reps[nd]);
            let g = cell_gap[c];
            if let Some(g0) = vgap.insert(reps[nd], g) {
                if g0 != g {
                    return Err(format!("(planar): the cells at the vertex of {} are in gaps {} and {}; a vertex's cells stand in one gap", self.pp(*nd), g0, g));
                }
            }
        }
        // the multigraph: vertices with their inputs and output, linear, one tree
        let mut vins: HashMap<TmId, Vec<TmId>> = HashMap::new();
        let mut vout: HashMap<TmId, TmId> = HashMap::new();
        for i in 0..n {
            if kind[i] == 1 {
                let r = reps[&gens[i]];
                let (ins, out) = self.op_parts(tys[i]).unwrap();
                vins.insert(r, ins);
                vout.insert(r, out);
            }
        }
        let verts: Vec<TmId> = {
            let mut v: Vec<TmId> = vins.keys().copied().collect();
            v.sort();
            v
        };
        let mut produced: HashMap<TmId, TmId> = HashMap::new();
        let mut consumed: HashMap<TmId, TmId> = HashMap::new();
        for &v in &verts {
            if produced.insert(vout[&v], v).is_some() {
                return Err("(planar): the multigraph is not linear: an object is the output of two vertices".into());
            }
            for &x in &vins[&v] {
                if consumed.insert(x, v).is_some() {
                    return Err("(planar): the multigraph is not linear: an object is an input of two vertices, or twice of one".into());
                }
            }
        }
        let roots: Vec<TmId> = verts.iter().copied().filter(|v| !consumed.contains_key(&vout[v])).collect();
        if roots.len() != 1 {
            return Err("(planar): with directed cells the multigraph must be one tree (several trees have no total composite; not in this slice)".into());
        }
        for i in 0..n {
            if kind[i] == 0 && !produced.contains_key(&gens[i]) && !consumed.contains_key(&gens[i]) {
                return Err(format!("(planar): the context is not one tree: the object {} is on no node", self.pp(gens[i])));
            }
        }
        // every vertex is reached from the root (no cycle beside the tree)
        let mut stack = vec![roots[0]];
        let mut reached = 0;
        while let Some(v) = stack.pop() {
            reached += 1;
            stack.extend(vins[&v].iter().filter_map(|x| produced.get(x)));
        }
        if reached != verts.len() {
            return Err("(planar): the context is not one tree: some nodes form a cycle off the root".into());
        }
        // dimension 1: the one map from the inputs to the output of the type
        if self.op_parts(hd.ty).is_some() {
            for &v in verts.iter().filter(|v| has_cells.contains(v)) {
                let own: Vec<usize> = (0..n).filter(|&i| match kind[i] { 1 => reps[&gens[i]] == v, 2 => reps[&cell_node[&gens[i]]] == v, _ => false }).collect();
                self.vertex_ps(&own, &gens, &tys, &kind)?;
            }
            let ty = self.st.inst_ty(hd.ty, &gens);
            self.check_ty(ty)?;
            self.slot_tree_img(&es, hd.ty, &gens).map_err(|e| format!("(planar) side condition fails: {}", e))?;
            self.cnt.heads_checked += 1;
            let info = HeadInfo { coh_case: false };
            self.heads.insert(h, info);
            self.slot_heads.insert(h);
            return Ok(info);
        }
        // The one cell of the side condition need not use every generator
        // (sheet §2). Let s and u be the lowest maps of the type. A vertex that
        // is not part of the composite s is left out, since no cell from s to u
        // uses it. If s and u have the same node at a vertex, no cell there is
        // used either, as Θ_v has no cell from a node to itself but identities.
        // So that vertex is read as this node, and its shape need not stand
        // with the others. The whole context is a tree by the checks above, and
        // the cells at each vertex are a pasting context: `vertex_ps` asks it
        // here for the vertices left out, and for the others `is_pasting` asks
        // it below of the chain of their shapes. So no entry stands beside the
        // tree (Δ ⊢ps, S172)
        let ty = self.st.inst_ty(hd.ty, &gens);
        self.check_ty(ty)?;
        self.slot_allowed_ty(ty, &mut crate::fxmap::HashSet::new())?;
        let (low, s0, u0) = self.lowest_maps(ty)?;
        let (fs, fu) = (self.slot_img(s0)?, self.slot_img(u0)?);
        let (mut ns, mut nu) = (crate::fxmap::HashSet::new(), crate::fxmap::HashSet::new());
        Self::forest_vars(&fs, &mut ns);
        Self::forest_vars(&fu, &mut nu);
        for &v in &verts {
            let own: Vec<usize> = (0..n).filter(|&i| match kind[i] { 1 => reps[&gens[i]] == v, 2 => reps[&cell_node[&gens[i]]] == v, _ => false }).collect();
            let at = |f: &crate::fxmap::HashSet<TmId>| own.iter().map(|&i| gens[i]).find(|g| f.contains(g));
            let (a, b) = (at(&ns), at(&nu));
            if a != b {
                continue;
            }
            if has_cells.remove(&v) {
                self.vertex_ps(&own, &gens, &tys, &kind)?;
                vgap.remove(&v);
            }
            for i in own {
                if Some(gens[i]) != a { kind[i] = 3; }
            }
            if a.is_none() {
                vins.remove(&v);
                vout.remove(&v);
            }
        }
        if has_cells.is_empty() {
            // no cell is left: s = u, and the one cell is an identity
            if fs != fu {
                return Err("(planar) side condition fails: the lowest maps of the type are different composites, and no cell goes between them".into());
            }
            self.cnt.heads_checked += 1;
            let info = HeadInfo { coh_case: true };
            self.heads.insert(h, info);
            self.slot_heads.insert(h);
            return Ok(info);
        }
        let verts: Vec<TmId> = verts.into_iter().filter(|v| vins.contains_key(v)).collect();
        for i in 0..n {
            if kind[i] == 0 && !verts.iter().any(|v| vout[v] == gens[i] || vins[v].contains(&gens[i])) {
                kind[i] = 3;
            }
        }
        produced.retain(|_, v| vins.contains_key(v));
        let consumed: crate::fxmap::HashSet<TmId> = verts.iter().flat_map(|v| vins[v].clone()).collect();
        let roots: Vec<TmId> = verts.iter().copied().filter(|v| !consumed.contains(&vout[v])).collect();
        if roots.len() != 1 {
            return Err("(planar) side condition fails: the nodes that the type mentions are not one tree".into());
        }
        // the input word: objects and the shapes of the vertices with cells,
        // left to right; a vertex's shape stands after the subwords of its
        // first g_v inputs
        enum W { Obj, Shape(TmId) }
        fn word(v: TmId, vins: &HashMap<TmId, Vec<TmId>>, produced: &HashMap<TmId, TmId>, vgap: &HashMap<TmId, u32>, out: &mut Vec<W>) {
            let g = vgap.get(&v).map(|g| *g as usize);
            for (k, &x) in vins[&v].iter().enumerate() {
                if g == Some(k) {
                    out.push(W::Shape(v));
                }
                match produced.get(&x) {
                    Some(&c) => word(c, vins, produced, vgap, out),
                    None => out.push(W::Obj),
                }
            }
            if g == Some(vins[&v].len()) {
                out.push(W::Shape(v));
            }
        }
        let mut w = vec![];
        word(roots[0], &vins, &produced, &vgap, &mut w);
        let shp: Vec<usize> = (0..w.len()).filter(|&i| matches!(w[i], W::Shape(_))).collect();
        if let (Some(&a0), Some(&a1)) = (shp.first(), shp.last()) {
            if a1 - a0 + 1 != shp.len() {
                return Err("(planar) side condition fails: the shapes do not stand together in the input word, so the tree pastes to no cell".into());
            }
        }
        // the gap of the total cell: the objects before the shapes
        let word_gap = shp.first().map(|&a0| a0 as u32);
        // the shapes in the order of the word: the chain ΣΘ₁ ∨ … ∨ ΣΘ_m
        let spine: Vec<TmId> = w.iter().filter_map(|x| if let W::Shape(v) = x { Some(*v) } else { None }).collect();
        // the chain context: p₀ … p_m, and each spine vertex's nodes and
        // cells in its hom, in the order of the context
        let star = self.st.star;
        let pos: HashMap<TmId, usize> = spine.iter().enumerate().map(|(j, v)| (*v, j)).collect();
        let mut dev = Dev { lvl: HashMap::new(), rep: reps.clone(), pos, val: HashMap::new() };
        let mut es0 = vec![Entry { ty: star }];
        let mut lmap: Vec<Option<usize>> = vec![None];
        let mut p = self.st.lvl(0);
        for v in &spine {
            let q = self.st.lvl(es0.len() as u32);
            es0.push(Entry { ty: star });
            lmap.push(None);
            let hom = self.st.arr(star, p, q);
            p = q;
            for i in 0..n {
                let belongs = match kind[i] {
                    1 => reps[&gens[i]] == *v,
                    2 => reps[&cell_node[&gens[i]]] == *v,
                    _ => false,
                };
                if !belongs {
                    continue;
                }
                let ty = if kind[i] == 1 { hom } else { self.dev_ty(&dev, tys[i], hom)? };
                dev.lvl.insert(gens[i], es0.len() as u32);
                es0.push(Entry { ty });
                lmap.push(Some(i));
            }
        }
        if let Some(wg) = word_gap {
            let tg = self.cell_gap(low)?;
            if tg != wg {
                return Err(format!("(planar) side condition fails: the shapes stand in gap {} of the composite ({} object(s) before them), but the type is a cell in gap {}", wg, wg, tg));
            }
        }
        // the lowest maps' forests up to the node at each spine vertex
        let shape = |f: &[STree]| -> Vec<STree> {
            fn go(t: &STree, r: &HashMap<TmId, TmId>) -> STree {
                match t {
                    STree::Leaf(x) => STree::Leaf(*x),
                    STree::Node(v, ch) => STree::Node(*r.get(v).unwrap_or(v), ch.iter().map(|c| go(c, r)).collect()),
                }
            }
            f.iter().map(|t| go(t, &reps)).collect()
        };
        let (ss, su) = (shape(&fs), shape(&fu));
        if ss != su {
            return Err(format!("(planar) side condition fails: {} and {} are not the same composite up to the cells at spine vertices", self.pp(s0), self.pp(u0)));
        }
        let mut used = crate::fxmap::HashSet::new();
        Self::forest_vars(&ss, &mut used);
        for &v in &verts {
            if !used.contains(&v) {
                return Err(format!("(planar) side condition fails: the composite does not use the vertex of {}", self.pp(v)));
            }
            used.extend(vins[&v].iter().copied());
            used.insert(vout[&v]);
        }
        for i in 0..n {
            if kind[i] == 0 && !used.contains(&gens[i]) {
                return Err(format!("(planar) side condition fails: the composite does not use the object {}", self.pp(gens[i])));
            }
        }
        // (coh!) over the chain: exactly one cell of 𝔉 between the values of
        // the ends, in the dimension of the type
        let (s1, u1) = match self.st.tyv(ty) {
            Ty::Arr(_, s, u) | Ty::Gap(_, _, s, u) | Ty::Eqv(_, s, u) => (s, u),
            _ => return Err("internal: (planar) reads cell types only".into()),
        };
        let x = self.dev_tm(&mut dev, s1)?;
        let y = self.dev_tm(&mut dev, u1)?;
        let dim = self.st.ty_dim(ty) - self.st.ty_dim(low) + 1;
        let c0 = self.st.ctxs.intern(es0);
        if let Err(e) = crate::pasting::is_pasting(&self.st, c0) {
            // say at which vertex, by the names of its entries
            for v in &spine {
                let own: Vec<usize> = (0..n).filter(|&i| match kind[i] { 1 => reps[&gens[i]] == *v, 2 => reps[&cell_node[&gens[i]]] == *v, _ => false }).collect();
                self.vertex_ps(&own, &gens, &tys, &kind)?;
            }
            return Err(format!("(planar), read over the chain of shapes: not a pasting context: {}", e));
        }
        let names: Vec<String> = {
            let nm = self.st.ctx_names.get(&hd.ctx).cloned().unwrap_or_default();
            lmap.iter().enumerate().map(|(k, m)| m.and_then(|i| nm.get(i).cloned()).unwrap_or(format!("p{}", k))).collect()
        };
        let ci = self.gray.info(&self.st, c0);
        let tys = self.pp_ty(ty).chars().take(160).collect::<String>();
        let bad = |why: String| Err(format!("(planar), read over the chain of shapes: side condition fails for the coherence of type {}: {}", tys, why));
        let w = match self.gray.cell_between(&ci, 0, ci.homs.len(), dim, &x, &y)? {
            One::One(w) => w,
            One::None => {
                let back = matches!(self.gray.cell_between(&ci, 0, ci.homs.len(), dim, &y, &x), Ok(One::One(_)));
                return bad(format!("𝔉(Δ) has no cell of this type.{}", if back { " The reversed type is accepted." } else { "" }));
            }
            One::Two(a, b) => return bad(format!("𝔉(Δ) has more than one cell of this type, e.g. {} and {}", Gray::show(&a, &names), Gray::show(&b, &names))),
            One::TooLarge => return Err("(coh!): the search for cells of this type is too large".into()),
        };
        // the value of h: each place of the chain as the entry of h there. h
        // is refused if a place has none: `dev_tm` reads a head of
        // `slot_heads` without a value as an identity
        let read = |w: &[Vec<u32>]| -> Option<Vec<Vec<usize>>> { w.iter().map(|t| t.iter().map(|&l| *lmap.get(l as usize)?).collect()).collect() };
        let info = HeadInfo { coh_case: w.is_empty() };
        let w = read(&w).ok_or("internal: (planar): the value of a coherence uses a place of the chain that is no entry of its context")?;
        self.cnt.heads_checked += 1;
        self.heads.insert(h, info);
        self.slot_heads.insert(h);
        self.slot_w.insert(h, Rc::new(w));
        // and those of the ends of its type, lowest first. They serve only
        // `value_after`, which builds nothing when they are not recorded
        let (mut f, mut a) = (vec![], ty);
        while let Ty::Arr(b, s, u) | Ty::Gap(_, b, s, u) | Ty::Eqv(b, s, u) = self.st.tyv(a) {
            let (Ok(s), Ok(u)) = (self.dev_tm(&mut dev, s), self.dev_tm(&mut dev, u)) else { return Ok(info) };
            let (Some(s), Some(u)) = (read(&s), read(&u)) else { return Ok(info) };
            f.push((s, u));
            if self.op_parts(b).is_some() {
                break;
            }
            a = b;
        }
        f.reverse();
        self.slot_f.insert(h, Rc::new(f));
        Ok(info)
    }

    /// a type of cells at its lowest level, and the two maps that it is between
    fn lowest_maps(&mut self, ty: TyId) -> R<(TyId, TmId, TmId)> {
        let mut a = ty;
        loop {
            match self.st.tyv(a) {
                Ty::Arr(b, s, u) | Ty::Gap(_, b, s, u) | Ty::Eqv(b, s, u) if b != self.st.star => {
                    if self.op_parts(b).is_some() { return Ok((a, s, u)); }
                    a = b;
                }
                _ => return Err("(SLOT-coh): the type must be a cell type of dimension ≥ 2".into()),
            }
        }
    }

    /// Θ_v is a globular pasting context: its nodes read as maps p → q
    fn vertex_ps(&mut self, own: &[usize], gens: &[TmId], tys: &[TyId], kind: &[u8]) -> R<()> {
        let star = self.st.star;
        let mut es: Vec<Entry> = vec![Entry { ty: star }; 2];
        let mut lv: HashMap<TmId, TmId> = HashMap::new();
        let (p, q) = (self.st.lvl(0), self.st.lvl(1));
        fn go(ck: &mut Checker, a: TyId, hom: TyId, lv: &HashMap<TmId, TmId>) -> R<TyId> {
            let (b, s, u) = match ck.st.tyv(a) {
                Ty::Arr(b, s, u) | Ty::Gap(_, b, s, u) => (b, s, u),
                _ => return Err("(planar): an entry is not a cell between nodes".into()),
            };
            let b = if ck.op_parts(b).is_some() { hom } else { go(ck, b, hom, lv)? };
            match (lv.get(&s), lv.get(&u)) {
                (Some(&s), Some(&u)) => Ok(ck.st.arr(b, s, u)),
                _ => Err("(planar): the ends of a cell are not entries of its vertex".into()),
            }
        }
        let hom = self.st.arr(star, p, q);
        for &i in own {
            let ty = if kind[i] == 1 { hom } else { go(self, tys[i], hom, &lv)? };
            let l = self.st.lvl(es.len() as u32);
            lv.insert(gens[i], l);
            es.push(Entry { ty });
        }
        let c = self.st.ctxs.intern(es);
        crate::pasting::is_pasting(&self.st, c).map_err(|_| {
            let names: Vec<String> = own.iter().map(|&i| self.pp(gens[i])).collect();
            format!("(planar): the maps and cells {} between the same objects are not a pasting context", names.join(", "))
        })
    }

    /// some argument is a cell in gap 0 of unary maps
    fn oplax_instance(&mut self, args: &[TmId]) -> R<bool> {
        for &x in args {
            let tx = self.infer(x)?;
            if self.ty_has_gap(tx) && self.cell_gap(tx)? == 0 {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// the type of an entry over the chain; its ends are entries
    fn dev_ty(&mut self, d: &Dev, a: TyId, hom: TyId) -> R<TyId> {
        let (b, s, u) = match self.st.tyv(a) {
            Ty::Arr(b, s, u) | Ty::Gap(_, b, s, u) => (b, s, u),
            _ => return Err("(planar): an entry is not a cell between nodes".into()),
        };
        let b = if self.op_parts(b).is_some() { hom } else { self.dev_ty(d, b, hom)? };
        let (Some(&s), Some(&u)) = (d.lvl.get(&s), d.lvl.get(&u)) else { return Err("(planar): the ends of a cell are not entries of its vertex".into()) };
        let (s, u) = (self.st.lvl(s), self.st.lvl(u));
        Ok(self.st.arr(b, s, u))
    }

    /// The value of a term: a cell of the free structure 𝔉 on the chain (the
    /// Gray tensor of the shapes in the order of the word), given by its top
    /// generators as in gray.rs. A generator is one entry for each shape that
    /// the term runs over. An identity has none. Units and composition are
    /// strict in 𝔉, so no bracketing and no unit shows in a value.
    /// - a map is its spine nodes, in the order of the word
    /// - a cell whiskered by maps gets the spine nodes around it
    /// - a coherence is the one cell of its type, carried along its arguments
    fn dev_tm(&mut self, d: &mut Dev, t: TmId) -> R<Rc<TSet>> {
        if let Some(v) = d.val.get(&t) {
            return Ok(v.clone());
        }
        let tt = self.infer(t)?;
        let r = if let Some(&l) = d.lvl.get(&t) {
            Rc::new(vec![vec![l]])
        } else if self.op_parts(tt).is_some() && tt != self.st.star {
            Rc::new(vec![self.dev_map(d, t)?])
        } else if let Ty::Eqv(..) = self.st.tyv(tt) {
            // a cell of type ≡ is an identity in 𝔉
            Rc::new(vec![])
        } else {
            // the argument that is a cell, when t whiskers a cell by maps
            let whiskered = match self.st.tmd(t).clone() {
                Tm::MM(Mm::Comp, a) => {
                    let tys: Vec<TyId> = a.iter().map(|&x| self.arg_ty(x)).collect::<R<_>>()?;
                    let p = (0..a.len()).find(|&i| self.op_parts(tys[i]).is_none()).ok_or("internal: a cell composite with no cell")?;
                    Some(a[p])
                }
                // whiskR and whiskL of maps X → Y in the first gap: the chain
                // lists the later map first, so they are read by the spine,
                // not as the same head over the chain
                Tm::Coh(h, args) if self.ty_has_gap(tt) => {
                    if self.canon.get("whiskR") == Some(&h) {
                        Some(args[4])
                    } else if self.canon.get("whiskL") == Some(&h) {
                        Some(args[6])
                    } else {
                        None
                    }
                }
                _ => None,
            };
            match (whiskered, self.st.tmd(t).clone()) {
                (Some(cell), _) => {
                    let inner = self.dev_tm(d, cell)?;
                    // the spine nodes of the whole and of the cell, at its source
                    let whole = self.low_src(t)?;
                    let part = self.low_src(cell)?;
                    let wn = self.spine_nodes(d, whole)?;
                    let pn = self.spine_nodes(d, part)?;
                    let at = |x: &TmId| d.pos[&d.rep[x]];
                    let (Some(lo), Some(hi)) = (pn.first().map(at), pn.last().map(at)) else {
                        return if inner.is_empty() { Ok(inner) } else { Err("(planar): a cell whose source has no spine node".into()) };
                    };
                    let pre: Vec<u32> = wn.iter().filter(|x| at(x) < lo).map(|x| d.lvl[x]).collect();
                    let suf: Vec<u32> = wn.iter().filter(|x| at(x) > hi).map(|x| d.lvl[x]).collect();
                    Rc::new(inner.iter().map(|c| [&pre[..], &c[..], &suf[..]].concat()).collect())
                }
                (_, Tm::Coh(h, args)) => {
                    let mixed = self.is_mixed_head(h);
                    if let Some(w) = self.slot_w.get(&h).cloned() {
                        self.dev_along(d, &w, &args)?
                    } else if self.slot_heads.contains(&h) && !mixed {
                        // no cell in its context: an identity
                        Rc::new(vec![])
                    } else if mixed && self.contract_head(h)?.h0 != h {
                        // (a head with no ≡ entry left, whose type only
                        // mentions mixed heads, is its own contraction: it is
                        // read as a pure head below)
                        let c = self.contract_head(h)?;
                        let s0: Vec<TmId> = c.keep.iter().map(|&i| args[i]).collect();
                        // a unary composite (mv(m, k₀, k₁) contracted) is m
                        let t0 = self.unary_or(c.h0, s0)?;
                        self.dev_tm(d, t0)?
                    } else if self.pure_head(h) {
                        // S127: across objects in gap 0 of unary maps the
                        // chain runs against execution; the value is the
                        // 1-dual's, at the reordered arguments
                        let (h, args) = if self.head_objects(h) >= 3 && self.oplax_instance(&args)? {
                            let (o, perm) = self.op_head(h)?;
                            (o, perm.iter().map(|&k| args[k]).collect::<Vec<TmId>>())
                        } else {
                            (h, args.to_vec())
                        };
                        let w = self.gray.side_one(&self.st, h)?.ok_or("a coherence inside a coherence's type is refused by the side condition")?;
                        let w = w.iter().map(|t| t.iter().map(|&l| l as usize).collect()).collect();
                        self.dev_along(d, &w, &args)?
                    } else {
                        return Err(format!("(planar): {} is not a term the planar case reads", self.pp(t)));
                    }
                }
                _ => return Err(format!("(planar): {} is not a term the planar case reads", self.pp(t))),
            }
        };
        d.val.insert(t, r.clone());
        Ok(r)
    }

    /// a cell w of 𝔉 on a context, carried along the arguments: the
    /// generator ⊗ᵢ vᵢ goes to ⊗ᵢ ⟦args(vᵢ)⟧
    fn dev_along(&mut self, d: &mut Dev, w: &Vec<Vec<usize>>, args: &[TmId]) -> R<Rc<TSet>> {
        let mut out: TSet = vec![];
        for g in w {
            let mut acc: TSet = vec![vec![]];
            for &v in g {
                let x = self.dev_tm(d, args[v])?;
                acc = acc.iter().flat_map(|a| x.iter().map(move |b| [&a[..], &b[..]].concat())).collect();
            }
            out.extend(acc);
        }
        out.sort();
        out.dedup();
        Ok(Rc::new(out))
    }

    fn low_src(&mut self, t: TmId) -> R<TmId> {
        let mut a = self.infer(t)?;
        let mut cur = t;
        loop {
            if self.op_parts(a).is_some() {
                return Ok(cur);
            }
            let (b, s, _) = self.cell_parts(a, "(planar)")?;
            cur = s;
            a = b;
        }
    }

    /// the nodes of a map at vertices with cells, in the order of the word
    fn spine_nodes(&mut self, d: &Dev, t: TmId) -> R<Vec<TmId>> {
        let f = self.slot_img(t)?;
        if f.len() != 1 {
            return Err("(planar): a map with several outputs".into());
        }
        fn go(t: &STree, d: &Dev, out: &mut Vec<TmId>) {
            if let STree::Node(v, ch) = t {
                for c in ch {
                    go(c, d, out);
                }
                if d.pos.contains_key(d.rep.get(v).unwrap_or(v)) {
                    out.push(*v);
                }
            }
        }
        let mut out = vec![];
        go(&f[0], d, &mut out);
        // in the order of the word (each shape after its vertex's first g_v
        // inputs; for the last gap this is the tree's post-order)
        out.sort_by_key(|v| d.pos[d.rep.get(v).unwrap_or(v)]);
        Ok(out)
    }

    /// the value of a map: its spine nodes
    fn dev_map(&mut self, d: &Dev, t: TmId) -> R<Vec<u32>> {
        let ns = self.spine_nodes(d, t)?;
        // consecutive positions
        for w in ns.windows(2) {
            if d.pos[&d.rep[&w[1]]] != d.pos[&d.rep[&w[0]]] + 1 {
                return Err("(planar): a map whose spine nodes are not consecutive".into());
            }
        }
        Ok(ns.iter().map(|x| d.lvl[x]).collect())
    }
}
