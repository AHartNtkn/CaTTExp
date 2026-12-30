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
use crate::syntax::*;
use crate::fxmap::{HashMap, New};

type R<T> = Result<T, String>;

struct Dev {
    /// node or cell generic → its value over the chain
    val: HashMap<TmId, TmId>,
    /// node generic → its vertex (representative node)
    rep: HashMap<TmId, TmId>,
    /// spine vertex (representative) → position in execution order
    pos: HashMap<TmId, usize>,
    /// chain objects p₀ … p_m
    pts: Vec<TmId>,
    /// spine object generics → chain position
    obj_pos: HashMap<TmId, usize>,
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
        // with the others. The whole context is a tree by the checks above and
        // `vertex_ps`: no entry stands beside it (Δ ⊢ps, S172)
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
        let m = spine.len();
        let star = self.st.star;
        let mut pv = vec![];
        for j in 0..=m {
            let v = self.st.fresh_var(&format!("p{}", j), star);
            pv.push(v);
        }
        let pts: Vec<TmId> = pv.iter().map(|&v| self.st.var(v)).collect();
        let obj_pos = HashMap::new();
        let pos: HashMap<TmId, usize> = spine.iter().enumerate().map(|(j, v)| (*v, j)).collect();
        let mut dev = Dev { val: HashMap::new(), rep: reps.clone(), pos, pts: pts.clone(), obj_pos };
        let mut lvars: Vec<VarId> = vec![pv[0]];
        let mut lmap: Vec<Option<usize>> = vec![None];
        for (j, v) in spine.iter().enumerate() {
            lvars.push(pv[j + 1]);
            lmap.push(None);
            for i in 0..n {
                let belongs = match kind[i] {
                    1 => reps[&gens[i]] == *v,
                    2 => reps[&cell_node[&gens[i]]] == *v,
                    _ => false,
                };
                if !belongs {
                    continue;
                }
                let lty = if kind[i] == 1 { self.st.arr(star, pts[j], pts[j + 1]) } else { self.dev_ty(&mut dev, tys[i])? };
                let nm = self.st.vars[match self.st.tmd(gens[i]) { Tm::Var(x) => *x as usize, _ => unreachable!() }].name.clone();
                let lv = self.st.fresh_var(&nm, lty);
                lvars.push(lv);
                lmap.push(Some(i));
                let lt = self.st.var(lv);
                dev.val.insert(gens[i], lt);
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
        // the type read in the chain, and L's side condition there
        let lty = self.dev_ty(&mut dev, ty)?;
        let mut lv: HashMap<VarId, TmId> = HashMap::new();
        let mut es0 = vec![];
        for (k, &v) in lvars.iter().enumerate() {
            let t = self.st.vars[v as usize].ty;
            let mut memo = HashMap::new();
            let t = self.st.subst_ty(t, &lv, &mut memo);
            es0.push(Entry { ty: t });
            let l = self.st.lvl(k as u32);
            lv.insert(v, l);
        }
        let mut memo = HashMap::new();
        let ty0 = self.st.subst_ty(lty, &lv, &mut memo);
        let c0 = self.st.ctxs.intern(es0);
        let names: Vec<String> = lvars.iter().map(|v| self.st.vars[*v as usize].name.clone()).collect();
        self.st.ctx_names.entry(c0).or_insert(names);
        let h0 = self.st.heads.intern(Head { ctx: c0, ty: ty0, disp: 0 });
        if let Some(nm) = self.st.head_names.get(&h).cloned() {
            self.st.head_names.entry(h0).or_insert(format!("{}ᴸ", nm));
        }
        self.plain_heads.insert(h0);
        let info = match self.check_head_internal(h0) {
            Ok(i) => i,
            Err(e) => {
                if std::env::var("KSLOT_DBG").is_ok() {
                    let es = self.st.ctxs.get(c0).clone();
                    let g = self.head_gens_pub(h0);
                    for (i, en) in es.iter().enumerate() { let ty = self.st.inst_ty(en.ty, &g[..i]); eprintln!("  chain {} {} : {}", i, self.pp(g[i]), self.pp_ty(ty).chars().take(160).collect::<String>()); }
                    let t0 = self.st.inst_ty(ty0, &g); eprintln!("  chain ⊢ {}", self.pp_ty(t0).chars().take(400).collect::<String>());
                }
                return Err(format!("(planar), read over the chain of shapes: {}", e));
            }
        };
        self.cnt.heads_checked += 1;
        self.heads.insert(h, info);
        self.slot_heads.insert(h);
        self.slot_l.insert(h, (h0, lmap));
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
        crate::pasting::is_pasting(&self.st, c).map_err(|e| format!("(planar): the cells at one vertex are not a pasting context: {}", e))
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

    fn dev_ty(&mut self, d: &mut Dev, a: TyId) -> R<TyId> {
        match self.st.tyv(a) {
            Ty::Arr(b, s, u) | Ty::Eqv(b, s, u) | Ty::Gap(_, b, s, u) => {
                if self.op_parts(b).is_some() && b != self.st.star {
                    // a cell between maps: over the chain's hom
                    let vs = self.dev_tm(d, s)?;
                    let vu = self.dev_tm(d, u)?;
                    let tvs = self.infer(vs)?;
                    return Ok(self.st.arr(tvs, vs, vu));
                }
                if self.op_parts(a).is_some() {
                    return Err("internal: (planar) reads cell types only".into());
                }
                let b2 = self.dev_ty(d, b)?;
                let vs = self.dev_tm(d, s)?;
                let vu = self.dev_tm(d, u)?;
                Ok(self.st.arr(b2, vs, vu))
            }
            _ => Err("internal: (planar) reads cell types only".into()),
        }
    }

    /// a (planar) head's reading h0 over its own chain, at the values of
    /// the head's arguments in this chain; its points from the boundaries
    fn dev_slot_l(&mut self, d: &mut Dev, h0: HeadId, lmap: &[Option<usize>], args: &[TmId]) -> R<TmId> {
        let hd = self.st.heads.get(h0).clone();
        let es = self.st.ctxs.get(hd.ctx).clone();
        let mut out: Vec<Option<TmId>> = vec![None; es.len()];
        for (k, m) in lmap.iter().enumerate() {
            if let Some(i) = m {
                out[k] = Some(self.dev_tm(d, args[*i])?);
            }
        }
        loop {
            let mut ch = false;
            for (i, e) in es.iter().enumerate() {
                if let Ty::Arr(b, x, y) = self.st.tyd(e.ty).clone() {
                    if b != self.st.star {
                        continue;
                    }
                    let (Tm::Lvl(xj), Tm::Lvl(yj)) = (self.st.tmd(x).clone(), self.st.tmd(y).clone()) else { continue };
                    if let Some(v) = out[i] {
                        let ti = self.infer(v)?;
                        let (_, px, py) = self.cell_parts(ti, "(planar)")?;
                        for (j, p) in [(xj as usize, px), (yj as usize, py)] {
                            if out[j].is_none() {
                                out[j] = Some(p);
                                ch = true;
                            }
                        }
                    }
                }
            }
            if !ch {
                break;
            }
        }
        let a2: Vec<TmId> = out.into_iter().map(|x| x.ok_or_else(|| "(planar): a nested shape with a point not on the chain".to_string())).collect::<R<_>>()?;
        let r = self.st.tm(Tm::Coh(h0, a2));
        self.infer(r).map_err(|e| format!("(planar): the value of a nested shape is not well typed: {}", e))?;
        Ok(r)
    }

    /// A (planar) coherence e : x ≡ y whose ends have different composites as
    /// values (vcomp(m(u ; u′, g), …) and the threefold composite, say): its
    /// own reading over the chain, from the one to the other, as for a
    /// coherence x → y. None if the values agree (e is then an identity) or e
    /// is no such coherence
    fn dev_eqv_l(&mut self, d: &mut Dev, e: TmId) -> R<Option<TmId>> {
        let te = self.infer(e)?;
        let (Tm::Coh(h, args), Ty::Eqv(b, x, y)) = (self.st.tmd(e).clone(), self.st.tyd(te).clone()) else { return Ok(None) };
        // a head of type ≡ is read as its contraction
        let (h, args) = if self.is_mixed_head(h) && !self.slot_l.contains_key(&h) {
            let c = self.contract_head(h)?;
            (c.h0, c.keep.iter().map(|&i| args[i]).collect::<Vec<TmId>>())
        } else {
            (h, args.to_vec())
        };
        let Some((h0, lmap)) = self.slot_l.get(&h).cloned() else { return Ok(None) };
        if b == self.st.star || self.op_parts(b).is_some() || self.dev_tm(d, x)? == self.dev_tm(d, y)? {
            return Ok(None);
        }
        self.dev_slot_l(d, h0, &lmap, &args).map(Some)
    }

    /// The value of a term in the chain: a map is the composite of its
    /// spine nodes in execution order; a cell is whiskered by the spine
    /// nodes around it; (SLOT-coh) heads and cells of type ≡ are identities.
    fn dev_tm(&mut self, d: &mut Dev, t: TmId) -> R<TmId> {
        if let Some(&v) = d.val.get(&t) {
            return Ok(v);
        }
        let tt = self.infer(t)?;
        let r = if self.op_parts(tt).is_some() && tt != self.st.star {
            self.dev_map(d, t)?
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
            match self.st.tmd(t).clone() {
                // a map whiskered with a coherence of type x → x (the
                // identity on x in the free structure) is the identity on
                // the whiskered map
                _ if whiskered.is_some() && self.same_end_coh(whiskered.unwrap()) => {
                    let (_, s0, _) = self.cell_parts(tt, "(planar)")?;
                    let vs = self.dev_tm(d, s0)?;
                    self.id(vs)?
                }
                _ if whiskered.is_some() => {
                    let cell = whiskered.unwrap();
                    let inner = self.dev_tm(d, cell)?;
                    // the spine nodes of the whole and of the cell, at its source
                    let whole = self.low_src(t)?;
                    let part = self.low_src(cell)?;
                    let wn = self.spine_nodes(d, whole)?;
                    let pn = self.spine_nodes(d, part)?;
                    let (lo, hi) = match (pn.first(), pn.last()) {
                        (Some(f), Some(l)) => (d.pos[&d.rep[f]], d.pos[&d.rep[l]] + 1),
                        _ => return Err("(planar): a cell whose source has no spine node".into()),
                    };
                    let pre: Vec<TmId> = wn.iter().copied().filter(|x| d.pos[&d.rep[x]] < lo).collect();
                    let suf: Vec<TmId> = wn.iter().copied().filter(|x| d.pos[&d.rep[x]] >= hi).collect();
                    let mut c = inner;
                    if !suf.is_empty() {
                        let s = self.chain(d, &suf, None)?;
                        c = self.whisk_low(self.st.star, s, c, false)?;
                    }
                    if !pre.is_empty() {
                        let p = self.chain(d, &pre, None)?;
                        c = self.whisk_low(self.st.star, p, c, true)?;
                    }
                    c
                }
                Tm::Coh(h, args) => {
                    // |e| for a coherence e : x ≡ y whose ends have different
                    // composites as values: as for e itself, below
                    let of_abs = (0..4).any(|k| self.canon.get(["abs0", "abs1", "abs2", "abs3"][k]) == Some(&h));
                    let e = if of_abs { args.last().copied() } else { None };
                    let e_val = match e {
                        Some(e) => self.dev_eqv_l(d, e)?,
                        None => None,
                    };
                    if let Some(r) = e_val {
                        r
                    } else if let Ty::Eqv(_, x, _) = self.st.tyd(tt).clone() {
                        match self.dev_eqv_l(d, t)? {
                            Some(r) => r,
                            None => {
                                let vx = self.dev_tm(d, x)?;
                                self.id(vx)?
                            }
                        }
                    } else if self.slot_heads.contains(&h) && !(self.is_mixed_head(h) && !self.slot_l.contains_key(&h)) {
                        // its two sides have the same image: an identity;
                        // when they are different composites of it (an
                        // interchanger of nested shapes, as in (arrow) at
                        // j ≥ 2), its own reading over the chain at the
                        // values of its arguments
                        let (_, s, u) = self.cell_parts(tt, "(planar)")?;
                        let vs = self.dev_tm(d, s)?;
                        let vu = self.dev_tm(d, u)?;
                        match self.slot_l.get(&h).cloned() {
                            Some((h0, lmap)) if vs != vu => self.dev_slot_l(d, h0, &lmap, &args)?,
                            _ => self.id(vs)?,
                        }
                    } else if let Some(x) = {
                        // a coherence of type x → x (the same end) is the
                        // identity on x in the free structure
                        if self.same_end_head(h) {
                            let hd = self.st.heads.get(h).clone();
                            match self.st.tyd(hd.ty).clone() {
                                Ty::Arr(_, x, _) => Some(self.st.inst_tm1(x, &args)),
                                _ => None,
                            }
                        } else {
                            None
                        }
                    } {
                        let vx = self.dev_tm(d, x)?;
                        self.id(vx)?
                    } else if self.is_mixed_head(h) && self.contract_head(h)?.h0 != h {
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
                            (h, args)
                        };
                        let hd = self.st.heads.get(h).clone();
                        let es = self.st.ctxs.get(hd.ctx).clone();
                        let mut out: Vec<Option<TmId>> = vec![None; es.len()];
                        // a map with no node at a vertex with cells is an
                        // identity on the chain, at the object next to it
                        let mut idmap = vec![false; es.len()];
                        for (i, e) in es.iter().enumerate() {
                            if e.ty == self.st.star {
                                continue;
                            }
                            let ai = self.infer(args[i])?;
                            if self.op_parts(ai).is_some() && ai != self.st.star && self.spine_nodes(d, args[i])?.is_empty() {
                                idmap[i] = true;
                                continue;
                            }
                            out[i] = Some(self.dev_tm(d, args[i])?);
                        }
                        // whiskering or composing by such a map is the other
                        // argument (strict units in the free structure)
                        if idmap.iter().any(|x| *x) {
                            let cn = |k: &str| self.canon.get(k).copied();
                            let other = if Some(h) == cn("whiskR") && idmap[6] { Some(4) }
                                else if Some(h) == cn("whiskL") && idmap[2] { Some(6) }
                                else if Some(h) == cn("comp0") && idmap[2] { Some(4) }
                                else if Some(h) == cn("comp0") && idmap[4] { Some(2) }
                                else { None };
                            if let Some(o) = other {
                                let r = self.dev_tm(d, args[o])?;
                                d.val.insert(t, r);
                                return Ok(r);
                            }
                        }
                        loop {
                            let mut ch = false;
                            for (i, e) in es.iter().enumerate() {
                                if let Ty::Arr(b, x, y) = self.st.tyd(e.ty).clone() {
                                    if b != self.st.star {
                                        continue;
                                    }
                                    let (Tm::Lvl(xj), Tm::Lvl(yj)) = (self.st.tmd(x).clone(), self.st.tmd(y).clone()) else { continue };
                                    let (xj, yj) = (xj as usize, yj as usize);
                                    if let Some(v) = out[i] {
                                        let ti = self.infer(v)?;
                                        let (_, px, py) = self.cell_parts(ti, "(planar)")?;
                                        for (j, p) in [(xj, px), (yj, py)] {
                                            if out[j].is_none() {
                                                out[j] = Some(p);
                                                ch = true;
                                            }
                                        }
                                    } else if idmap[i] {
                                        let known = out[xj].or(out[yj]);
                                        if let Some(p) = known {
                                            for j in [xj, yj] {
                                                if out[j].is_none() {
                                                    out[j] = Some(p);
                                                }
                                            }
                                            out[i] = Some(self.id(p)?);
                                            ch = true;
                                        }
                                    }
                                }
                            }
                            if !ch {
                                break;
                            }
                        }
                        let a2: Vec<TmId> = out.into_iter().map(|x| x.ok_or_else(|| "(planar): a coherence with an object not on the chain".to_string())).collect::<R<_>>()?;
                        // a contracted head whose type still mentions mixed
                        // heads at refl (mv(m, refl, refl)): in the free
                        // structure that is m, so its value is the head with
                        // those instances read through their contraction
                        let h = if self.is_mixed_head(h) {
                            let hd = self.st.heads.get(h).clone();
                            let t2 = self.simp_refl_ty(hd.ty, &mut HashMap::new())?;
                            if t2 != hd.ty { self.st.heads.intern(Head { ctx: hd.ctx, ty: t2, disp: 0 }) } else { h }
                        } else {
                            h
                        };
                        // strict units in the free structure: a binary
                        // composite with an identity is the other factor
                        for k in 0..4u32 {
                            let ck = ["comp0", "comp1", "comp2", "comp3"][k as usize];
                            if self.canon.get(ck) == Some(&h) && a2.len() == 2 * k as usize + 5 {
                                let (f, g) = (a2[2 * k as usize + 2], a2[2 * k as usize + 4]);
                                if self.is_id_val(f) {
                                    d.val.insert(t, g);
                                    return Ok(g);
                                }
                                if self.is_id_val(g) {
                                    d.val.insert(t, f);
                                    return Ok(f);
                                }
                            }
                        }
                        // the same for a whiskering of a cell by a lower cell or
                        // a map (psn.rs) that is an identity
                        if let Some(&(z, w)) = self.wh_heads.get(&h) {
                            if self.is_id_val(a2[z]) {
                                d.val.insert(t, a2[w]);
                                return Ok(a2[w]);
                            }
                        }
                        // a coherence (context of lower dimension) at identity
                        // values whose two ends agree once composites with
                        // identities are read as the other factor (the strict
                        // units used above) is the identity on that end.
                        // Justification (reviews/checker-unit-nf-check-2026-12-28.md):
                        // ends equal in the free strict model on the chain (a
                        // loop-free Steiner complex) ⇒ the value is the identity.
                        // Judge any widening of this clause against that.
                        if a2.iter().any(|x| self.is_id_val(*x)) {
                            let hd = self.st.heads.get(h).clone();
                            let dt = self.st.ty_dim(hd.ty);
                            let low = self.st.ctxs.get(hd.ctx).iter().all(|e| self.st.ty_dim(e.ty) < dt);
                            if let (true, Ty::Arr(_, x, y)) = (low, self.st.tyd(hd.ty).clone()) {
                                let (xv, yv) = (self.st.inst_tm1(x, &a2), self.st.inst_tm1(y, &a2));
                                let (xn, yn) = (self.unit_nf(xv)?, self.unit_nf(yv)?);
                                if xn == yn {
                                    let r = self.id(xn)?;
                                    d.val.insert(t, r);
                                    return Ok(r);
                                }
                            }
                        }
                        let r = self.st.tm(Tm::Coh(h, a2));
                        self.infer(r).map_err(|e| format!("(planar): the value of {} is not well typed: {}", self.pp(t), e))?;
                        r
                    } else {
                        return Err(format!("(planar): {} is not a term the planar case reads", self.pp(t)));
                    }
                }
                _ => return Err(format!("(planar): {} is not a term the planar case reads", self.pp(t))),
            }
        };
        d.val.insert(t, r);
        Ok(r)
    }

    /// c is a coherence of type x → x, possibly once its mixed-head
    /// instances at refl are read through their contraction (|refl_x|)
    fn same_end_coh(&mut self, c: TmId) -> bool {
        // mv(m, k₀, k₁) contracted is m, as in dev_tm
        if let Tm::Coh(h, args) = self.st.tmd(c).clone() {
            if self.is_mixed_head(h) {
                if let Ok(ch) = self.contract_head(h) {
                    if ch.h0 != h {
                        let s0: Vec<TmId> = ch.keep.iter().map(|&i| args[i]).collect();
                        if let Ok(t0) = self.unary_or(ch.h0, s0) {
                            if t0 != c {
                                return self.same_end_coh(t0);
                            }
                        }
                    }
                }
            }
        }
        // the same for a head over arrows between maps, whose type has the
        // gap in it (id0 of a map x): S162, vignette 166. The ends compared
        // are the head's own, not the instance's: an accepted head s → s has
        // only the identity as value (SC), hence so has every instance
        if let Tm::Coh(h, _) = self.st.tmd(c).clone() {
            let hd = self.st.heads.get(h).clone();
            let dt = self.st.ty_dim(hd.ty);
            if self.slot_heads.contains(&h) && self.st.ctxs.get(hd.ctx).iter().all(|e| self.st.ty_dim(e.ty) < dt) {
                if let Ok((_, s, u)) = self.cell_parts(hd.ty, "(planar)") {
                    if s == u {
                        return true;
                    }
                }
            }
        }
        let c = self.simp_refl_tm(c, &mut HashMap::new()).unwrap_or(c);
        match self.st.tmd(c).clone() {
            Tm::Coh(h, _) => self.same_end_head(h),
            _ => false,
        }
    }

    /// a head of type x → x over a context of lower dimension (the
    /// coherence case, so its value is the identity on x)
    fn same_end_head(&self, h: HeadId) -> bool {
        let hd = self.st.heads.get(h).clone();
        let Ty::Arr(_, x, y) = self.st.tyd(hd.ty).clone() else { return false };
        if x != y {
            return false;
        }
        let dt = self.st.ty_dim(hd.ty);
        self.st.ctxs.get(hd.ctx).iter().all(|e| self.st.ty_dim(e.ty) < dt)
    }

    /// a value with its binary composites with identities read as the other
    /// factor (strict units), innermost first
    fn unit_nf(&mut self, t: TmId) -> R<TmId> {
        let Tm::Coh(h, args) = self.st.tmd(t).clone() else { return Ok(t) };
        for k in 0..4usize {
            let ck = ["comp0", "comp1", "comp2", "comp3"][k];
            if self.canon.get(ck) == Some(&h) && args.len() == 2 * k + 5 {
                let (f, g) = (args[2 * k + 2], args[2 * k + 4]);
                let (f2, g2) = (self.unit_nf(f)?, self.unit_nf(g)?);
                if self.is_id_val(f2) { return Ok(g2); }
                if self.is_id_val(g2) { return Ok(f2); }
                if f2 == f && g2 == g { return Ok(t); }
                return self.comp(f2, g2);
            }
        }
        Ok(t)
    }

    fn is_id_val(&self, v: TmId) -> bool {
        match self.st.tmd(v) {
            Tm::Coh(h, _) => ["id0", "id1", "id2", "id3"].iter().any(|k| self.canon.get(*k) == Some(h)),
            _ => false,
        }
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

    fn chain(&mut self, d: &mut Dev, nodes: &[TmId], at: Option<TmId>) -> R<TmId> {
        if nodes.is_empty() {
            let o = at.ok_or("(planar): an empty chain")?;
            let j = *d.obj_pos.get(&o).ok_or("(planar): an identity off the spine")?;
            let p = d.pts[j];
            return self.id(p);
        }
        let mut acc: Option<TmId> = None;
        for x in nodes {
            let v = *d.val.get(x).ok_or("(planar): a node off the spine in a chain")?;
            acc = Some(match acc {
                None => v,
                Some(a) => self.comp(a, v)?,
            });
        }
        Ok(acc.unwrap())
    }

    fn dev_map(&mut self, d: &mut Dev, t: TmId) -> R<TmId> {
        let ns = self.spine_nodes(d, t)?;
        if ns.is_empty() {
            let f = self.slot_img(t)?;
            let o = match &f[..] {
                [STree::Leaf(o)] => *o,
                _ => {
                    return Err(format!("(planar): a map with no node at a vertex with cells: {}", self.pp(t)));
                }
            };
            return self.chain(d, &[], Some(o));
        }
        // consecutive positions
        for w in ns.windows(2) {
            if d.pos[&d.rep[&w[1]]] != d.pos[&d.rep[&w[0]]] + 1 {
                return Err("(planar): a map whose spine nodes are not consecutive".into());
            }
        }
        self.chain(d, &ns, None)
    }
}
