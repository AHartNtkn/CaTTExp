//! Pseudo cells of every dimension (ps.rs has the 2-cells): Inv(y ⊗ x) for an
//! arrow y : f → g between maps W⃗ → B and x a cell of dimension k ≥ 3 between
//! maps B → C, from the two entries of Inv(□_x), □_x := ev₁ ⊗ x.
//!
//! **The Gray cell.** ∂(y ⊗ x) has the parts f ◃ x and y ⊗ x⁺ in its source
//! and y ⊗ x⁻ and g ◃ x in its target (`box_at`, by recursion on k). The first
//! is whiskered by the faces of y ⊗ x of lower dimension, `wh`.
//!
//! Several inputs W⃗ are read as the one list lst(W⃗), since nothing here looks
//! into them, so that every context below is one of maps with one input.
//!
//! **Moving a cell.** Two cells X, Y of a context whose contraction reads both
//! as one cell differ by coherences at each level of their boundary. So Y ≡
//! X whiskered by these, level by level (`sandwich`), and Inv goes along.
//!
//! **y of dimension 3** is the value at i of an arrow N between maps with one
//! more input, so Inv(y ⊗ x) comes from Inv(N ⊗ x) (`deep_inv`,
//! notes/checker-psn-higher-y.md). Not built: y of higher dimension (S94).

use crate::check::Checker;
use crate::fxmap::{HashMap, New};
use crate::grpd::{ArrowName, Gen};
use crate::syntax::*;

type R<T> = Result<T, String>;
type El = (TmId, TmId);
type Levels = Vec<(usize, Option<HeadId>, Option<HeadId>)>;

/// the coherences of a move, level by level from the ends up; then S
#[derive(Clone)]
pub(crate) struct Sandwich {
    levels: Levels,
    s: HeadId,
}

/// a coherence with the value y ⊗ t, over a cell y : (W⃗ ▸ B) and a pasting
/// context of maps and cells after it
#[derive(Clone)]
struct Shape {
    h: HeadId,
    /// where each entry of its context stands in the list W⃗, B, y with its
    /// ends, rest
    place: Vec<usize>,
    y: TmId,
    b: TmId,
    /// the entries after y
    rest: Vec<TmId>,
    /// t, over B and rest
    t: TmId,
}

impl Checker {
    /// the maps' type and the boundary pairs of a cell, lowest first
    pub(crate) fn sph(&mut self, x: TmId) -> R<(TyId, Vec<(TmId, TmId)>)> {
        let t = self.infer(x)?;
        self.hsphere(t).ok_or_else(|| "ps: a cell between maps expected".to_string())
    }

    /// a generic cell with d boundary levels over mt: its variables in order,
    /// pairs first
    pub(crate) fn globe(&mut self, g: &mut Gen, mt: TyId, d: usize, nm: &str) -> TmId {
        let mut ty = mt;
        for i in 0..d {
            let a = g.v(self, &format!("{}s{}", nm, i), ty);
            let b = g.v(self, &format!("{}t{}", nm, i), ty);
            ty = self.st.arr(ty, a, b);
        }
        g.v(self, nm, ty)
    }

    pub(crate) fn globe_args(&self, pairs: &[(TmId, TmId)], x: TmId) -> Vec<TmId> {
        let mut v: Vec<TmId> = pairs.iter().flat_map(|&(a, b)| [a, b]).collect();
        v.push(x);
        v
    }

    /// h ◃ x (left) or x ▹ h for a map h and a cell x of any dimension
    pub(crate) fn wmap(&mut self, x: TmId, h: TmId, left: bool) -> R<TmId> {
        let (mt, pairs) = self.sph(x)?;
        let d = pairs.len();
        if d <= 1 {
            return if left { self.after(x, h) } else { self.after(h, x) };
        }
        let th = self.infer(h)?;
        let ((mut xi, xo), (mut hi, ho)) = (self.io_eq(mt)?, self.io_eq(th)?);
        let key = format!("psn_wmap{}_{}", left, d);
        let hd = match self.cone_heads.get(&key) {
            Some(&h) => h,
            None => {
                let mut g = Gen { vs: vec![] };
                let star = self.st.star;
                let (w, r) = (g.v(self, "W", star), g.v(self, "R", star));
                let wr = self.st.multi(vec![w], r);
                let (xv, hv);
                if left {
                    hv = g.v(self, "h", wr);
                    let c = g.v(self, "C", star);
                    let rc = self.st.multi(vec![r], c);
                    xv = self.globe(&mut g, rc, d, "x");
                } else {
                    xv = self.globe(&mut g, wr, d, "x");
                    let c = g.v(self, "C", star);
                    let rc = self.st.multi(vec![r], c);
                    hv = g.v(self, "h", rc);
                }
                let (_, s, t) = self.cell_of(xv)?;
                let (l, r) = (self.wmap(s, hv, left)?, self.wmap(t, hv, left)?);
                let tl = self.infer(l)?;
                let ty = self.st.arr(tl, l, r);
                let hd = self.gen_head(&g, ty, "wmap")?;
                self.cone_heads.insert(key, hd);
                hd
            }
        };
        let ga = self.globe_args(&pairs, x);
        let args = if left {
            hi.extend([ho, h, xo]);
            hi.extend(ga);
            hi
        } else {
            xi.push(xo);
            xi.extend(ga);
            xi.extend([ho, h]);
            xi
        };
        self.coh_at(hd, args)
    }

    /// x ; y for cells of any one dimension
    fn comp_any(&mut self, x: TmId, y: TmId) -> R<TmId> {
        let (mt, px) = self.sph(x)?;
        let j = px.len() - 1;
        if j < 3 {
            return self.comp(x, y);
        }
        let (_, _, c) = self.cell_of(y)?;
        let key = format!("psn_comp{}", j);
        let hd = match self.cone_heads.get(&key) {
            Some(&h) => h,
            None => {
                let mut g = Gen { vs: vec![] };
                let (_, _, mut ty) = self.gmaps(&mut g, 1);
                for i in 0..j {
                    let (a, b) = (g.v(self, &format!("s{}", i), ty), g.v(self, &format!("t{}", i), ty));
                    ty = self.st.arr(ty, a, b);
                }
                let (a, b) = (g.v(self, "a", ty), g.v(self, "b", ty));
                let t = self.st.arr(ty, a, b);
                g.v(self, "x", t);
                let c = g.v(self, "c", ty);
                let t = self.st.arr(ty, b, c);
                g.v(self, "y", t);
                let t = self.st.arr(ty, a, c);
                let h = self.gen_head(&g, t, "comp")?;
                self.cone_heads.insert(key, h);
                h
            }
        };
        let (mut args, out) = self.io_eq(mt)?;
        args.push(out);
        args.extend(self.globe_args(&px, x));
        args.extend([c, y]);
        self.coh_at(hd, args)
    }

    /// z ; w (left) or w ; z along level j, z of boundary depth j + 1, w at
    /// least as deep: the cell z ends where w begins at that level
    fn wh(&mut self, w: TmId, z: TmId, j: usize, left: bool) -> R<TmId> {
        let (mt, pw) = self.sph(w)?;
        let (_, pz) = self.sph(z)?;
        if pz.len() != j + 1 || pw.len() < j + 1 || pw[..j] != pz[..j] {
            return Err("ps: a whiskering of cells that do not meet".into());
        }
        if (left && pz[j].1 != pw[j].0) || (!left && pw[j].1 != pz[j].0) {
            return Err("ps: a whiskering of cells with different ends".into());
        }
        if pw.len() == j + 1 {
            return if left { self.comp_any(z, w) } else { self.comp_any(w, z) };
        }
        let d = pw.len();
        let key = format!("psn_wh{}_{}_{}", left, j, d);
        let hd = match self.cone_heads.get(&key) {
            Some(&h) => h,
            None => {
                let mut g = Gen { vs: vec![] };
                let (_, _, mut ty) = self.gmaps(&mut g, 1);
                for i in 0..j {
                    let (a, b) = (g.v(self, &format!("s{}", i), ty), g.v(self, &format!("t{}", i), ty));
                    ty = self.st.arr(ty, a, b);
                }
                let mut a = g.v(self, "a", ty);
                let mut zv = None;
                if left {
                    let a2 = g.v(self, "b", ty);
                    let t = self.st.arr(ty, a, a2);
                    zv = Some(g.v(self, "z", t));
                    a = a2;
                }
                let b = g.v(self, "c", ty);
                let up = self.st.arr(ty, a, b);
                let wv = self.globe(&mut g, up, d - j - 1, "w");
                if !left {
                    let b2 = g.v(self, "d", ty);
                    let t = self.st.arr(ty, b, b2);
                    zv = Some(g.v(self, "z", t));
                }
                let zv = zv.ok_or("internal: ps")?;
                let (_, s, t) = self.cell_of(wv)?;
                let (l, r) = (self.wh(s, zv, j, left)?, self.wh(t, zv, j, left)?);
                let tl = self.infer(l)?;
                let ty = self.st.arr(tl, l, r);
                let hd = self.gen_head(&g, ty, "wh")?;
                self.cone_heads.insert(key, hd);
                hd
            }
        };
        let (mut args, out) = self.io_eq(mt)?;
        args.push(out);
        args.extend(pw[..j].iter().flat_map(|&(a, b)| [a, b]));
        if left {
            args.extend([pz[j].0, pz[j].1, z, pw[j].1]);
        } else {
            args.extend([pw[j].0, pw[j].1]);
        }
        args.extend(self.globe_args(&pw[j + 1..], w));
        if !left {
            args.extend([pz[j].1, z]);
        }
        self.coh_at(hd, args)
    }

    /// y ⊗ x for an arrow y between maps W⃗ → B and a cell x of dimension
    /// k ≥ 2 between maps B → C
    pub(crate) fn box_at(&mut self, y: TmId, x: TmId) -> R<TmId> {
        let (mt, px) = self.sph(x)?;
        if px.len() == 1 {
            return self.ich_at(y, x);
        }
        let (my, f, f2) = self.cell_of(y)?;
        let d = px.len();
        let key = format!("psn_box{}", d);
        let hd = match self.cone_heads.get(&key) {
            Some(&h) => h,
            None => {
                let mut g = Gen { vs: vec![] };
                let star = self.st.star;
                let (_, b, wb) = self.gmaps(&mut g, 1);
                let yv = self.globe(&mut g, wb, 1, "y");
                let c = g.v(self, "C", star);
                let bc = self.st.multi(vec![b], c);
                let xv = self.globe(&mut g, bc, d, "x");
                let (_, _, l, r) = self.box_ends(yv, xv)?;
                let tl = self.infer(l)?;
                let ty = self.st.arr(tl, l, r);
                let h = self.gen_head(&g, ty, "box")?;
                self.cone_heads.insert(key, h);
                h
            }
        };
        let (mut args, b) = self.io_eq(my)?;
        args.extend([b, f, f2, y, self.io(mt)?.1]);
        args.extend(self.globe_args(&px, x));
        self.coh_at(hd, args)
    }

    /// (f ◃ x and g ◃ x whiskered to the boundary of y ⊗ –, the source and the
    /// target of y ⊗ x)
    fn box_ends(&mut self, y: TmId, x: TmId) -> R<(TmId, TmId, TmId, TmId)> {
        let (_, f, g) = self.cell_of(y)?;
        let (_, px) = self.sph(x)?;
        let (mut l, mut r) = (self.wmap(x, f, true)?, self.wmap(x, g, true)?);
        // the faces of lower dimension: y ⊗ x⁺ after f ◃ –, y ⊗ x⁻ before g ◃ –
        for (j, &(xs, xt)) in px.iter().enumerate() {
            let (zt, zs) = if j == 0 { (self.after(xt, y)?, self.after(xs, y)?) } else { (self.box_at(y, xt)?, self.box_at(y, xs)?) };
            l = self.wh(l, zt, j, false)?;
            r = self.wh(r, zs, j, true)?;
        }
        Ok((l, r, l, r))
    }

    /// in the context g, for cells X, Y with one value: the coherences of the
    /// move from X to the type of Y, and S : X moved ≡ Y
    pub(crate) fn sandwich(&mut self, g: &Gen, x: TmId, y: TmId) -> R<Sandwich> {
        let (_, py) = self.sph(y)?;
        let (cur, levels) = self.to_ends(g, x, y, py.len())?;
        let ty = self.eqv_of(cur, y)?;
        let s = self.gen_head(g, ty, "ps_S")?;
        Ok(Sandwich { levels, s })
    }

    /// X moved so that its ends below level n are those of Y. Where the values
    /// of the ends differ, the move whiskers X by the cell between them
    fn to_ends(&mut self, g: &Gen, x: TmId, y: TmId, n: usize) -> R<(TmId, Levels)> {
        let args: Vec<TmId> = g.vs.iter().map(|&v| self.st.var(v)).collect();
        let (_, py) = self.sph(y)?;
        let mut cur = x;
        let mut levels = vec![];
        for j in 0..n {
            let (_, pc) = self.sph(cur)?;
            if pc.len() != py.len() {
                return Err("internal: ps: a move between cells of different dimension".into());
            }
            let mut two = [None, None];
            for (side, slot) in two.iter_mut().enumerate() {
                let (a, b) = if side == 0 { (py[j].0, pc[j].0) } else { (pc[j].1, py[j].1) };
                if a == b {
                    continue;
                }
                let (ta, tb) = (self.infer(a)?, self.infer(b)?);
                if ta != tb {
                    return Err("ps: a move between cells of different type".into());
                }
                let ty = self.st.arr(ta, a, b);
                let h = self.gen_head(g, ty, &format!("ps_e{}{}", j, side))?;
                let k = self.coh_at(h, args.clone())?;
                cur = self.wh(cur, k, j, side == 0)?;
                *slot = Some(h);
            }
            levels.push((j, two[0], two[1]));
        }
        Ok((cur, levels))
    }

    /// Inv(Y) from Inv(X), at an instance of the context of the move
    pub(crate) fn inv_sandwich(&mut self, m: &Sandwich, args: &[TmId], x: TmId, ix: El) -> R<El> {
        let mut cur = x;
        for &(j, l, r) in &m.levels {
            for (h, left) in [(l, true), (r, false)] {
                if let Some(h) = h {
                    let k = self.coh_at(h, args.to_vec())?;
                    cur = self.wh(cur, k, j, left)?;
                }
            }
        }
        let i = if cur == x { ix } else { self.inv_with(cur, x, ix)? };
        let s = self.coh_at(m.s, args.to_vec())?;
        self.sconj(i, s)
    }

    /// Inv(y ⊗ x) from Inv(□_x), for an arrow y between maps
    pub(crate) fn box_inv(&mut self, y: TmId, x: TmId) -> R<El> {
        let ib = self.ps_inv(x)?;
        let bx = self.ps_box(x)?;
        if self.box_at(y, x)? == bx {
            return Ok(ib);
        }
        let ArrowName { ws, c: b, ci, th, src, tgt, ev1, f, g: f2, ka, kb, d5 } = self.arrow_name(y)?;
        let (mt, px) = self.sph(x)?;
        let (_, c) = self.io(mt)?;
        let (n, d) = (ws.len(), px.len());
        let key = format!("{}_{}", n, d);
        let m = match self.psn_moves.get(&key) {
            Some(m) => m.clone(),
            None => {
                let mut g = Gen { vs: vec![] };
                let (h, b, m, y) = self.name_ctx(&mut g, n)?;
                let c = g.v(self, "C", self.st.star);
                let bc = self.st.multi(vec![b], c);
                let xv = self.globe(&mut g, bc, d, "x");
                let l = self.box_at(m, xv)?;
                let l = self.wmap(l, h, true)?;
                let r = self.box_at(y, xv)?;
                let s = self.sandwich(&g, l, r)?;
                self.psn_moves.insert(key, s.clone());
                s
            }
        };
        let mut args = ws;
        args.extend([ci, th, b, src, tgt, ev1, f, ka, f2, kb, y, d5, c]);
        args.extend(self.globe_args(&px, x));
        let l = self.wmap(bx, th, true)?;
        let il = self.inv_with(l, bx, ib)?;
        self.inv_sandwich(&m, &args, l, il)
    }

    /// Inv(□_t) for a composite t of dimension k ≥ 3, from its k-cells. t is
    /// v₁ ; … ; v_r, where v_i replaces the source of one k-cell x_i by its
    /// target. Inv(□_{v_i}) comes from Inv(y ⊗ x_i) by whiskering, and
    /// Inv(□_{u ; v}) from both parts
    pub(crate) fn psn_comp_inv(&mut self, t: TmId) -> R<El> {
        let not = format!("{} is not pseudo here: a cell of its composite has neither Inv(□) nor Inv entries", self.pp(t));
        let Tm::Coh(h, sig) = self.st.tmd(t).clone() else { return Err(not) };
        if !self.pure_head(h) {
            return Err(not);
        }
        let gens = self.head_gens_pub(h);
        let w = self.gray.side_one(&self.st, h)?.ok_or("internal: ps")?;
        let k = self.st.ty_dim(self.st.heads.get(h).ty);
        let dim = |me: &Self, l: u32| me.st.ty_dim(me.st.ctxs.get(me.st.heads.get(h).ctx)[l as usize].ty);
        if let [c] = &w[..] {
            let c: Vec<TmId> = c.iter().map(|&l| gens[l as usize]).collect();
            if let Some(e) = self.interchanger_inv(t, &gens, &sig, &c)? {
                return Ok(e);
            }
        }
        // the k-cells; a generator with more than one cell is an interchanger
        let mut xs = vec![];
        let mut mixed = false;
        for c in w.iter() {
            let up: Vec<u32> = c.iter().copied().filter(|&l| dim(self, l) > 1).collect();
            match up[..] {
                [l] if dim(self, l) == k => {
                    if !xs.contains(&gens[l as usize]) {
                        xs.push(gens[l as usize]);
                    }
                }
                [a, b] if k == 3 && dim(self, a) == 2 && dim(self, b) == 2 => mixed = true,
                _ => return Err(not),
            }
        }
        if xs.is_empty() && !mixed {
            return Err(not);
        }
        for &x in &xs {
            let xi = self.at_sig(x, &gens, &sig);
            self.infer(xi)?;
            self.ps_inv(xi)?;
        }
        let tg = self.st.tm(Tm::Coh(h, gens.clone()));
        let vs = if mixed { self.rows3(h, &gens, &w)? } else { self.rows(tg, xs, &gens)? };
        // Inv(□) of v₁ ; … ; v_r
        let mut acc: Option<(TmId, El)> = None;
        for (v, x) in vs {
            let vi = self.at_sig(v, &gens, &sig);
            self.infer(vi)?;
            let iv = match x {
                Some(x) => self.part_inv(v, x, &gens, &sig)?,
                None => self.ps_inv(vi)?,
            };
            acc = Some(match acc {
                None => (v, iv),
                Some((u, iu)) => {
                    let ui = self.at_sig(u, &gens, &sig);
                    self.infer(ui)?;
                    (self.comp_any(u, v)?, self.row_inv(ui, iu, vi, iv)?)
                }
            });
        }
        let (u, iu) = acc.unwrap();
        // and of t, which has the same value
        let (g, m) = self.before_ctx(&gens)?;
        let (l, r) = (self.box_at(m, u)?, self.box_at(m, tg)?);
        let mv = self.sandwich(&g, l, r)?;
        let args = self.ev_args(&gens, &sig)?;
        let ui = self.at_sig(u, &gens, &sig);
        self.infer(ui)?;
        let l = self.ps_box(ui)?;
        self.inv_sandwich(&mv, &args, l, iu)
    }

    /// Inv(□_t) for t with the value b ⊗ c, for 2-cells b and c, with maps
    /// around them, and b pseudo: y ⊗ (b ⊗ c) is (y ⊗ b) ⊗ c, and y ⊗ b is
    /// invertible. (With c pseudo, t itself is invertible)
    fn interchanger_inv(&mut self, t: TmId, gens: &[TmId], sig: &[TmId], c: &[TmId]) -> R<Option<El>> {
        let mut up = vec![];
        for (i, &x) in c.iter().enumerate() {
            match self.sph(x)?.1.len() {
                0 => {}
                1 => up.push(i),
                _ => return Ok(None),
            }
        }
        let [i, j] = up[..] else { return Ok(None) };
        let Tm::Coh(h, _) = self.st.tmd(t).clone() else { return Ok(None) };
        let (g, m) = self.before_ctx(gens)?;
        let (l, mid, r) = (self.chain_comp(&c[..i])?, self.chain_comp(&c[i + 1..j])?, self.chain_comp(&c[j + 1..])?);
        let y = self.whisk_both(None, m, l)?;
        let yb = self.ich_at(y, c[i])?;
        let ybm = match mid { Some(u) => self.wmap(yb, u, false)?, None => yb };
        let sh = self.three_two()?;
        let (mx, px) = self.sph(c[j])?;
        let mut xs = vec![self.io(mx)?.1];
        xs.extend(self.globe_args(&px, c[j]));
        let z = self.t_at(&sh, ybm, &xs)?;
        let z = match r { Some(r) => self.wmap(z, r, false)?, None => z };
        let tg = self.st.tm(Tm::Coh(h, gens.to_vec()));
        let tg = self.box_at(m, tg)?;
        let mv = self.sandwich(&g, z, tg)?;
        let args = self.ev_args(gens, sig)?;
        let all: Vec<TmId> = g.vs.iter().map(|&v| self.st.var(v)).collect();
        let [y, b, yb, z] = [y, c[i], yb, z].map(|u| self.at_sig(u, &all, &args));
        for u in [y, b, yb, z] {
            self.infer(u)?;
        }
        let iyb = self.box_inv(y, b)?;
        let iz = self.inv_with(z, yb, iyb)?;
        self.inv_sandwich(&mv, &args, z, iz).map(Some)
    }

    /// y ⊗ x for a 3-cell y : a → a′ between maps and a 2-cell x : p → q after
    /// it: from a ⊗ x, then y ▹ p, to y ▹ q, then a′ ⊗ x
    fn three_two(&mut self) -> R<Shape> {
        let mut g = Gen { vs: vec![] };
        let (_, b, mt) = self.gmaps(&mut g, 1);
        let y = self.globe(&mut g, mt, 2, "y");
        let x = self.gen_x(&mut g, b, 1);
        let gens: Vec<TmId> = g.vs.iter().map(|&v| self.st.var(v)).collect();
        let place = (0..gens.len()).collect();
        // W, B, y with its ends
        let rest = gens[7..].to_vec();
        let h = match self.cone_heads.get("psn_three_two") {
            Some(&h) => h,
            None => {
                let (ty, a, a2) = self.cell_of(y)?;
                let (_, f, f2) = self.cell_parts(ty, "ps")?;
                let (_, p, q) = self.cell_of(x)?;
                let (yp, yq) = (self.wmap(y, p, false)?, self.wmap(y, q, false)?);
                let (fx, f2x) = (self.after(x, f)?, self.after(x, f2)?);
                let (ax, a2x) = (self.ich_at(a, x)?, self.ich_at(a2, x)?);
                let (u, v) = (self.wh(yp, f2x, 0, false)?, self.wh(yq, fx, 0, true)?);
                let (l, r) = (self.comp_any(ax, u)?, self.comp_any(v, a2x)?);
                let tl = self.infer(l)?;
                let ty = self.st.arr(tl, l, r);
                let h = self.gen_head(&g, ty, "box32")?;
                self.cone_heads.insert("psn_three_two".into(), h);
                h
            }
        };
        Ok(Shape { h, place, y, b, rest, t: x })
    }

    /// t as a row of parts with one k-cell each, for the k-cells xs of t: the
    /// source of a k-cell is replaced by its target
    fn rows(&mut self, tg: TmId, mut xs: Vec<TmId>, gens: &[TmId]) -> R<Vec<(TmId, Option<TmId>)>> {
        let (ty, mut e, _) = self.cell_of(tg)?;
        let mut vs = vec![];
        while !xs.is_empty() {
            let mut used = vec![];
            self.au_vars(e, &mut used);
            let mut found = None;
            for (i, &x) in xs.iter().enumerate() {
                let (_, a, b) = self.cell_of(x)?;
                if let (Tm::Var(a), true) = (self.st.tmd(a).clone(), found.is_none()) {
                    if used.contains(&a) {
                        found = Some((i, a, b));
                    }
                }
            }
            let (i, a, b) = found.ok_or("ps: the cells of a composite are not in a row")?;
            let x = xs.remove(i);
            let e2 = self.st.subst_tm(e, &[(a, b)].into_iter().collect(), &mut HashMap::new());
            let v = self.row(ty, e, e2, x, gens)?;
            vs.push((v, Some(x)));
            e = e2;
        }
        Ok(vs)
    }

    /// The same for a 3-cell with interchangers b ⊗ c among its cells w. The
    /// 2-cells between the parts are written from their values: a path of
    /// 2-cells whiskered by maps. A part is a coherence between the 2-cells
    /// that it changes, whiskered by the path before and after them: over the
    /// whole context its type could have two cells. Between two parts stands
    /// a coherence that changes the bracketing
    fn rows3(&mut self, h: HeadId, gens: &[TmId], w: &[Vec<u32>]) -> R<Vec<(TmId, Option<TmId>)>> {
        let hd = self.st.heads.get(h).clone();
        let Ty::Arr(_, s, _) = self.st.tyv(hd.ty) else { return Err("internal: ps".into()) };
        let mut cur: Vec<Vec<TmId>> = self.gray.top_s(&self.st, s)?.iter().map(|c| c.iter().map(|&l| gens[l as usize]).collect()).collect();
        let mut left: Vec<Vec<TmId>> = w.iter().map(|c| c.iter().map(|&l| gens[l as usize]).collect()).collect();
        let mut vs: Vec<(TmId, Option<TmId>)> = vec![];
        while !left.is_empty() {
            let mut next = None;
            for (n, c) in left.iter().enumerate() {
                let mut up = vec![];
                for (i, &x) in c.iter().enumerate() {
                    if !self.sph(x)?.1.is_empty() {
                        up.push((i, x));
                    }
                }
                let put = |at: &[(usize, TmId)]| {
                    let mut c = c.clone();
                    for &(i, x) in at {
                        c[i] = x;
                    }
                    c
                };
                let (from, to) = match up[..] {
                    [(i, x)] => {
                        let (_, a, b) = self.cell_of(x)?;
                        (vec![put(&[(i, a)])], vec![put(&[(i, b)])])
                    }
                    // from b₀ ◃ c, then b ▹ c₁, to b ▹ c₀, then b₁ ◃ c
                    [(i, x), (j, y)] => {
                        let ((_, x0, x1), (_, y0, y1)) = (self.cell_of(x)?, self.cell_of(y)?);
                        (vec![put(&[(i, x0)]), put(&[(j, y1)])], vec![put(&[(j, y0)]), put(&[(i, x1)])])
                    }
                    _ => return Err("internal: ps".into()),
                };
                if from.iter().all(|f| cur.contains(f)) {
                    next = Some((n, from, to));
                    break;
                }
            }
            let (n, from, to) = next.ok_or("ps: the cells of a composite are not in a row")?;
            let c = left.remove(n);
            // the path before, between and after
            let path = self.in_row(&cur)?;
            let i = path.iter().position(|f| from.contains(f)).ok_or("internal: ps")?;
            let j = i + from.len();
            if path[i..j].iter().any(|f| !from.contains(f)) {
                return Err("ps: the cells of a composite are not in a row".into());
            }
            let (a, b) = (self.path2(&from)?, self.path2(&to)?);
            let ty = self.infer(a)?;
            let x = c.iter().copied().find(|&x| self.sph(x).map_or(false, |p| !p.1.is_empty())).ok_or("internal: ps")?;
            let mut v = self.row(ty, a, b, x, gens)?;
            if i > 0 {
                let u = self.path2(&path[..i])?;
                v = self.wh(v, u, 0, true)?;
            }
            if j < path.len() {
                let u = self.path2(&path[j..])?;
                v = self.wh(v, u, 0, false)?;
            }
            if let Some(&(u, _)) = vs.last() {
                let ((ty, _, e), (_, e2, _)) = (self.cell_of(u)?, self.cell_of(v)?);
                if e != e2 {
                    vs.push((self.row(ty, e, e2, e, gens)?, None));
                }
            }
            vs.push((v, None));
            cur.retain(|f| !from.contains(f));
            cur.extend(to);
        }
        Ok(vs)
    }

    /// a 2-cell x between maps, whiskered by maps: its place in the list c
    fn up_at(&mut self, c: &[TmId]) -> R<(usize, TmId, TmId)> {
        for (i, &x) in c.iter().enumerate() {
            if !self.sph(x)?.1.is_empty() {
                let (_, a, b) = self.cell_of(x)?;
                return Ok((i, a, b));
            }
        }
        Err("internal: ps".into())
    }

    /// 2-cells whiskered by maps, each as its entries from left to right, in
    /// the order in which they compose
    fn in_row(&mut self, set: &[Vec<TmId>]) -> R<Vec<Vec<TmId>>> {
        let mut cells = vec![];
        for c in set {
            let (i, a, b) = self.up_at(c)?;
            let (mut s, mut t) = (c.clone(), c.clone());
            (s[i], t[i]) = (a, b);
            cells.push((s, t));
        }
        let mut n = (0..cells.len()).find(|&i| cells.iter().all(|c| c.1 != cells[i].0)).ok_or("internal: ps")?;
        let mut out = vec![set[n].clone()];
        while out.len() < set.len() {
            n = (0..cells.len()).find(|&i| cells[i].0 == cells[n].1).ok_or("internal: ps")?;
            out.push(set[n].clone());
        }
        Ok(out)
    }

    /// their composite, with the maps bracketed to the left
    fn path2(&mut self, set: &[Vec<TmId>]) -> R<TmId> {
        let mut e = None;
        for c in self.in_row(set)? {
            let (i, _, _) = self.up_at(&c)?;
            let l = self.chain_comp(&c[..i])?;
            let mut u = self.whisk_both(l, c[i], None)?;
            for &m in &c[i + 1..] {
                u = self.after(m, u)?;
            }
            e = Some(match e { Some(e) => self.vc(e, u)?, None => u });
        }
        e.ok_or_else(|| "internal: ps".into())
    }

    /// the coherence e → e₂ over the entries that it and x use
    fn row(&mut self, ty: TyId, e: TmId, e2: TmId, x: TmId, gens: &[TmId]) -> R<TmId> {
        let vt = self.st.arr(ty, e, e2);
        let mut fv = vec![];
        self.au_vars_ty(vt, &mut fv);
        self.au_vars(x, &mut fv);
        let mut i = 0;
        while i < fv.len() {
            let t = self.st.vars[fv[i] as usize].ty;
            self.au_vars_ty(t, &mut fv);
            i += 1;
        }
        let g = Gen { vs: self.gen_of(gens).vs.into_iter().filter(|v| fv.contains(v)).collect() };
        let hv = self.gen_head(&g, vt, "part")?;
        let args = g.vs.iter().map(|&v| self.st.var(v)).collect();
        self.coh_at(hv, args)
    }

    /// R, a₀, m : s₀ → s₁ between maps R → a₀, and the other entries of a
    /// context that starts at the object a₀
    fn before_ctx(&mut self, gens: &[TmId]) -> R<(Gen, TmId)> {
        let a0 = gens[0];
        let mut g = Gen { vs: vec![] };
        let r = g.v(self, "R", self.st.star);
        g.vs.extend(self.gen_of(&[a0]).vs);
        let mt = self.st.multi(vec![r], a0);
        let m = self.globe(&mut g, mt, 1, "m");
        g.vs.extend(self.gen_of(&gens[1..]).vs);
        Ok((g, m))
    }

    /// its arguments at m := ev₁, for the arguments sig of gens
    fn ev_args(&mut self, gens: &[TmId], sig: &[TmId]) -> R<Vec<TmId>> {
        let ai = self.at_sig(gens[0], gens, sig);
        let (src, tgt, ev, _) = self.grpd1_parts(ai)?;
        let ts = self.infer(src)?;
        let mut args = self.io_eq(ts)?.0;
        args.extend([ai, src, tgt, ev]);
        args.extend(sig[1..].iter().copied());
        Ok(args)
    }

    /// Inv(□_v) for a composite v of one k-cell x with cells of lower
    /// dimension, over some of the entries gens
    fn part_inv(&mut self, v: TmId, x: TmId, gens: &[TmId], sig: &[TmId]) -> R<El> {
        let Tm::Coh(h, own) = self.st.tmd(v).clone() else { return Err("internal: ps".into()) };
        let sig: Vec<TmId> = own.iter().map(|&u| self.at_sig(u, gens, sig)).collect();
        let w = self.gray.side_one(&self.st, h)?.ok_or("internal: ps")?;
        let [c] = &w[..] else { return Err("ps: a part of a composite with more than one cell".into()) };
        let c: Vec<TmId> = c.iter().map(|&l| own[l as usize]).collect();
        let at = c.iter().position(|&u| u == x).ok_or("internal: ps")?;
        let (g, m) = self.before_ctx(&own)?;
        let l = self.chain_comp(&c[..at])?;
        let r = self.chain_comp(&c[at + 1..])?;
        // y ⊗ x, for the arrow y before x, then the maps after x
        let y = self.whisk_both(None, m, l)?;
        let b = self.box_at(y, x)?;
        let z = match r { Some(r) => self.wmap(b, r, false)?, None => b };
        let tg = self.box_at(m, v)?;
        let mv = self.sandwich(&g, z, tg)?;
        let args = self.ev_args(&own, &sig)?;
        let all: Vec<TmId> = g.vs.iter().map(|&v| self.st.var(v)).collect();
        let (yi, xi) = (self.at_sig(y, &all, &args), self.at_sig(x, &all, &args));
        let (bi, zi) = (self.at_sig(b, &all, &args), self.at_sig(z, &all, &args));
        for t in [yi, xi, bi, zi] {
            self.infer(t)?;
        }
        let ib = self.box_inv(yi, xi)?;
        let iz = if zi == bi { ib } else { self.inv_with(zi, bi, ib)? };
        self.inv_sandwich(&mv, &args, zi, iz)
    }

    /// Inv(□_{u ; v}) from Inv(□_u) and Inv(□_v): y ⊗ (u ; v) is y ⊗ v after
    /// f ◃ u, then y ⊗ u before g ◃ v
    fn row_inv(&mut self, u: TmId, iu: El, v: TmId, iv: El) -> R<El> {
        let (mu, pu) = self.sph(u)?;
        let (_, _, c) = self.cell_of(v)?;
        let d = pu.len();
        // B, C, u, the target of v, v
        let mut g = Gen { vs: vec![] };
        let (_, _, mt) = self.gmaps(&mut g, 1);
        let ug = self.globe(&mut g, mt, d, "u");
        let (ty, _, b) = self.cell_of(ug)?;
        let cg = g.v(self, "c", ty);
        let t = self.st.arr(ty, b, cg);
        let vg = g.v(self, "v", t);
        let gens: Vec<TmId> = g.vs.iter().map(|&v| self.st.var(v)).collect();
        let (g, m) = self.before_ctx(&gens)?;
        let all: Vec<TmId> = g.vs.iter().map(|&v| self.st.var(v)).collect();
        let uv = self.comp_any(ug, vg)?;
        let tg = self.box_at(m, uv)?;
        let (bu, bv) = (self.box_at(m, ug)?, self.box_at(m, vg)?);
        // both with the ends of y ⊗ (u ; v) below the top
        let (zv, _) = self.to_ends(&g, bv, tg, d)?;
        let (zu, _) = self.to_ends(&g, bu, tg, d)?;
        let (tv, su) = (self.cell_of(zv)?.2, self.cell_of(zu)?.1);
        let mut z = zv;
        if tv != su {
            let tt = self.infer(tv)?;
            let ty = self.st.arr(tt, tv, su);
            let hk = self.gen_head(&g, ty, "ps_br")?;
            let kap = self.coh_at(hk, all.clone())?;
            z = self.comp_any(z, kap)?;
        }
        let z = self.comp_any(z, zu)?;
        let mv = self.sandwich(&g, z, tg)?;
        let (ins, out) = self.io_eq(mu)?;
        let mut sig = ins;
        sig.push(out);
        sig.extend(self.globe_args(&pu, u));
        sig.extend([c, v]);
        let args = self.ev_args(&gens, &sig)?;
        let zi = self.at_sig(z, &all, &args);
        self.infer(zi)?;
        let (bu, bv) = (self.ps_box(u)?, self.ps_box(v)?);
        let saved = self.invcoh_memo.clone();
        self.invcoh_memo.insert(bu, iu);
        self.invcoh_memo.insert(bv, iv);
        let iz = self.inv_coh(zi);
        self.invcoh_memo = saved;
        self.inv_sandwich(&mv, &args, zi, iz?)
    }

    /// Z at an arrow e : p₀ → p₁ of J, for a cell Z between maps (W⃗, J ▸ C) in
    /// the last gap: the Gray cell e ⊗ Z, with the ends of `box_ends`
    pub(crate) fn cyl_last(&mut self, z: TmId, e: TmId) -> R<TmId> {
        let (mt, pz) = self.sph(z)?;
        let (ins, c) = self.io(mt)?;
        let ws = ins[..ins.len() - 1].to_vec();
        if pz.is_empty() {
            return self.plug(z, &ws, &[e]);
        }
        let (_, p0, p1) = self.cell_of(e)?;
        let (n, d) = (ws.len(), pz.len());
        let key = format!("psn_cyl{}_{}", n, d);
        let hd = match self.cone_heads.get(&key) {
            Some(&h) => h,
            None => {
                let mut g = Gen { vs: vec![] };
                let (ws, j, _, _, mj) = self.gmaps_j(&mut g, n);
                let (p0, p1, ev) = self.points(&mut g, j, "p");
                let zv = self.globe(&mut g, mj, d, "z");
                let (_, pv) = self.sph(zv)?;
                let (mut l, mut r) = (self.plug(zv, &ws, &[p0])?, self.plug(zv, &ws, &[p1])?);
                for (i, &(zs, zt)) in pv.iter().enumerate() {
                    let (a, b) = (self.cyl_last(zt, ev)?, self.cyl_last(zs, ev)?);
                    l = self.wh(l, a, i, false)?;
                    r = self.wh(r, b, i, true)?;
                }
                let tl = self.infer(l)?;
                let ty = self.st.arr(tl, l, r);
                let h = self.gen_head(&g, ty, "cyl")?;
                self.cone_heads.insert(key, h);
                h
            }
        };
        let mut args = ws;
        args.extend([ins[n], c, p0, p1, e]);
        args.extend(self.globe_args(&pz, z));
        self.coh_at(hd, args)
    }

    /// T at a cell y and the entries xs after it
    fn t_at(&mut self, t: &Shape, y: TmId, xs: &[TmId]) -> R<TmId> {
        let (my, py) = self.sph(y)?;
        let (mut v, b) = self.io_eq(my)?;
        v.push(b);
        v.extend(self.globe_args(&py, y));
        v.extend(xs.iter().copied());
        let args = t.place.iter().map(|&i| v[i]).collect();
        self.coh_at(t.h, args)
    }

    /// t at the object b and the entries xs
    fn part_at(&mut self, t: &Shape, b: TmId, xs: &[TmId]) -> R<TmId> {
        let gens: Vec<TmId> = std::iter::once(t.b).chain(t.rest.iter().copied()).collect();
        let at: Vec<TmId> = std::iter::once(b).chain(xs.iter().copied()).collect();
        let r = self.at_sig(t.t, &gens, &at);
        self.infer(r)?;
        Ok(r)
    }

    /// Inv(T(y, xs)) for y : a → b a 3-cell between maps, a, b : f → g, from
    /// Inv(□_x), x := t at xs. y is R[i], up to moves, for R := [P, Q; p′, q′, r′], the value
    /// at i of M := [P, Q, R] : (W⃗, I, I ▸ B). For N := M[–, i], an arrow between
    /// maps (W⃗, I ▸ B), N ⊗ x has Inv by `box_inv`, so its value at i has it by
    /// (coh), and T(y, xs) is that value, up to moves
    fn deep_inv(&mut self, t: &Shape, y: TmId, xs: &[TmId]) -> R<El> {
        let nm = self.sphere_name(y)?;
        let x = self.part_at(t, nm.b, xs)?;
        let n = nm.ws.len();
        let (iu, i) = (nm.i[0], nm.i[3]);
        let slot = self.slot(iu)?;
        // N ⊗ x, and its value at i
        let nn = self.plug(nm.m, &nm.ws, &[slot, i])?;
        let ix = self.box_inv(nn, x)?;
        let bx = self.box_at(nn, x)?;
        let z = self.cyl_last(bx, i)?;
        let mut inv = self.inv_with(z, bx, ix)?;
        let mut cur = z;
        let key = |k: u8| format!("deep{}_{}_{}", k, t.h, n);
        // to T(r′, x)
        let mv = match self.psn_moves.get(&key(1)) {
            Some(m) => m.clone(),
            None => {
                let mut g = Gen { vs: vec![] };
                let (z, r) = self.deep_ctx(&mut g, n)?;
                let (ty, _) = self.sph(r)?;
                let b = self.io(ty)?.1;
                let xv = self.gen_rest(&mut g, t, b);
                let tv = self.part_at(t, b, &xv)?;
                let l = self.box_at(z.0, tv)?;
                let l = self.cyl_last(l, z.1)?;
                let r = self.t_at(t, r, &xv)?;
                let m = self.sandwich(&g, l, r)?;
                self.psn_moves.insert(key(1), m.clone());
                m
            }
        };
        let mut args = nm.ws.clone();
        args.extend([iu, iu, nm.b, nm.m, nm.i[1], nm.i[2], i, nm.i[1], nm.i[2], i]);
        args.extend(nm.data.iter().copied());
        args.extend(xs);
        inv = self.inv_sandwich(&mv, &args, cur, inv)?;
        // r′ is λ ; y ; ρ moved: to T(λ ; y ; ρ, x)
        cur = self.t_at(t, nm.rr, xs)?;
        let mv = match self.psn_moves.get(&key(2)) {
            Some(m) => m.clone(),
            None => {
                let mut g = Gen { vs: vec![] };
                let v = self.mv2_ctx(&mut g, n)?;
                let (ty, _) = self.sph(v[4])?;
                let b = self.io(ty)?.1;
                let xv = self.gen_rest(&mut g, t, b);
                let l = self.mv2_at(v[0], v[1], v[2], v[3], v[4])?;
                let l = self.t_at(t, l, &xv)?;
                let r = self.t_at(t, v[4], &xv)?;
                let m = self.sandwich(&g, l, r)?;
                self.psn_moves.insert(key(2), m.clone());
                m
            }
        };
        let [a, b, ks, kt, u] = nm.moved;
        let mut args = self.mv2_args(a, b, ks, kt, u)?;
        args.extend(xs);
        inv = self.inv_sandwich(&mv, &args, cur, inv)?;
        // and without the units
        cur = self.t_at(t, u, xs)?;
        let mv = match self.psn_moves.get(&key(3)) {
            Some(m) => m.clone(),
            None => {
                let mut g = Gen { vs: vec![] };
                let (_, b, mt) = self.gmaps(&mut g, n);
                let yv = self.globe(&mut g, mt, 2, "y");
                let (_, s, r) = self.cell_of(yv)?;
                let xv = self.gen_rest(&mut g, t, b);
                let l = self.unit_x(s, r, yv)?;
                let l = self.t_at(t, l, &xv)?;
                let r = self.t_at(t, yv, &xv)?;
                let m = self.sandwich(&g, l, r)?;
                self.psn_moves.insert(key(3), m.clone());
                m
            }
        };
        let (_, py) = self.sph(y)?;
        let mut args = nm.ws.clone();
        args.push(nm.b);
        args.extend(self.globe_args(&py, y));
        args.extend(xs);
        self.inv_sandwich(&mv, &args, cur, inv)
    }

    /// the entries of T after y, over the object b, as new entries of g
    fn gen_rest(&mut self, g: &mut Gen, t: &Shape, b: TmId) -> Vec<TmId> {
        let mut m: HashMap<VarId, TmId> = HashMap::new();
        let mut out = vec![];
        for (k, &x) in std::iter::once(&t.b).chain(t.rest.iter()).enumerate() {
            let Tm::Var(v) = *self.st.tmd(x) else { continue };
            if k == 0 {
                m.insert(v, b);
                continue;
            }
            let (ty, nm) = (self.st.vars[v as usize].ty, self.st.vars[v as usize].name.clone());
            let ty = self.st.subst_ty(ty, &m, &mut HashMap::new());
            let n = g.v(self, &nm, ty);
            m.insert(v, n);
            out.push(n);
        }
        out
    }

    fn gen_x(&mut self, g: &mut Gen, b: TmId, d: usize) -> TmId {
        let c = g.v(self, "Z", self.st.star);
        let bc = self.st.multi(vec![b], c);
        self.globe(g, bc, d, "x")
    }

    /// the entries of M = [P, Q, R] and R = [P, Q; p, q, r] at points of J and
    /// K: ((M[–, e₂], e₁), r)
    fn deep_ctx(&mut self, g: &mut Gen, n: usize) -> R<((TmId, TmId), TmId)> {
        let star = self.st.star;
        let ws = self.objs_n(g, n, "W");
        let (j, k) = (g.v(self, "J", star), g.v(self, "K", star));
        let b = g.v(self, "B", star);
        let mut wjk = ws.clone();
        wjk.extend([j, k]);
        let mjk = self.st.multi(wjk, b);
        let m = g.v(self, "M", mjk);
        let (p0, p1, e1) = self.points(g, j, "p");
        let (q0, q1, e2) = self.points(g, k, "q");
        let mut wk = ws.clone();
        wk.push(k);
        let mk = self.st.multi(wk, b);
        let sk = self.slot(k)?;
        let mut side = vec![];
        for (nm, at) in [("P", p0), ("Q", p1)] {
            let p = g.v(self, nm, mk);
            let l = self.plug(m, &ws, &[at, sk])?;
            let t = self.st.ty(Ty::Eqv(mk, l, p));
            side.push((p, g.v(self, &format!("k{}", nm), t)));
        }
        let (p, q) = (side[0].0, side[1].0);
        let t = self.st.ty(Ty::Gap(n as u32, mk, p, q));
        let r = g.v(self, "R", t);
        let l = self.plug(m, &ws, &[e1, sk])?;
        let l = self.mv(l, side[0].1, side[1].1)?;
        let t = self.eqv_of(l, r)?;
        g.v(self, "kR", t);
        let mut ks = vec![];
        for (nm, at) in [("p", q0), ("q", q1)] {
            let l = self.plug(r, &ws, &[at])?;
            let t = self.infer(l)?;
            let c = g.v(self, nm, t);
            let t = self.eqv_of(l, c)?;
            ks.push(g.v(self, &format!("k{}", nm), t));
        }
        let l = self.gen_move_c(r, e2, ks[0], ks[1])?;
        let t = self.infer(l)?;
        let rr = g.v(self, "r", t);
        let t = self.eqv_of(l, rr)?;
        g.v(self, "kr", t);
        let sj = self.slot(j)?;
        let nn = self.plug(m, &ws, &[sj, e2])?;
        Ok(((nn, e1), rr))
    }

    /// Inv(t) for a coherence t whose value is y ⊗ x, over exactly a cell y of
    /// dimension 2 or 3 between maps W⃗ → B and a cell x between maps B → C.
    /// None for another form, and for the 2-cells of ps.rs
    pub(crate) fn psn_try(&mut self, t: TmId) -> R<Option<El>> {
        let Tm::Coh(h, sig) = self.st.tmd(t).clone() else { return Ok(None) };
        let hd = self.st.heads.get(h).clone();
        if self.ps_hyp.is_empty() || self.st.ty_dim(hd.ty) < 4 || !matches!(self.st.tyd(hd.ty), Ty::Arr(..)) {
            return Ok(None);
        }
        let gens = self.head_gens_pub(h);
        if self.check_head(h)?.coh_case {
            return Ok(None);
        }
        let Some(sh) = self.shape_of(h, &gens)? else { return Ok(None) };
        let (dy, dt) = (self.sph(sh.y)?.1.len(), self.sph(sh.t)?.1.len());
        // y of higher dimension is not built (S94, checker-psn-higher-y.md)
        if dy + dt + 1 != self.st.ty_dim(hd.ty) as usize || dy > 2 {
            return Ok(None);
        }
        let (yi, ti) = (self.at_sig(sh.y, &gens, &sig), self.at_sig(sh.t, &gens, &sig));
        self.infer(ti)?;
        self.infer(yi)?;
        if self.ps_box(ti).map_or(false, |b| b == t) {
            return self.ps_inv(ti).map(Some);
        }
        if dy == 2 {
            let xs: Vec<TmId> = sh.rest.iter().map(|&x| self.at_sig(x, &gens, &sig)).collect();
            return self.deep_inv(&sh, yi, &xs).map(Some);
        }
        let ii = self.box_inv(yi, ti)?;
        let bg = self.box_at(sh.y, sh.t)?;
        let tg = self.st.tm(Tm::Coh(h, gens.clone()));
        if bg == tg {
            return Ok(Some(ii));
        }
        let g = self.gen_of(&gens);
        let Ok(m) = self.sandwich(&g, bg, tg) else { return Ok(None) };
        let x0 = self.box_at(yi, ti)?;
        self.inv_sandwich(&m, &sig, x0, ii).map(Some)
    }

    /// the context of h as one cell y : (W⃗ ▸ B) and the entries after it, and
    /// the cell t with y ⊗ t the value of h. For one cell x after y, t is x.
    /// Else the end of h in the dimension of t has the part f ◃ t, which is
    /// all of it once y is an identity, so its ends are ends for t. None for
    /// another form
    fn shape_of(&mut self, h: HeadId, gens: &[TmId]) -> R<Option<Shape>> {
        let star = self.st.star;
        // y: the first map with its cells, all in one globe
        let mut found = None;
        for &y in gens {
            if self.infer(y)? == star {
                continue;
            }
            let Ok((mt, p)) = self.sph(y) else { return Ok(None) };
            let (ws, b) = self.io(mt)?;
            if p.is_empty() {
                continue;
            }
            let fam = self.globe_args(&p, y);
            let (mut rest, mut first) = (vec![], true);
            for &v in gens {
                if v == b || ws.contains(&v) || fam.contains(&v) {
                    continue;
                }
                rest.push(v);
                let mut used = vec![];
                let tv = self.infer(v)?;
                self.au_vars_ty(tv, &mut used);
                first &= !used.iter().any(|&u| {
                    let u = self.st.var(u);
                    ws.contains(&u) || fam.contains(&u)
                });
                if tv != star {
                    let Ok((mv, _)) = self.sph(v) else { return Ok(None) };
                    first &= !ws.contains(&self.io(mv)?.1);
                }
            }
            if first && !rest.is_empty() && fam.iter().chain(&ws).all(|x| gens.contains(x)) {
                found = Some((y, ws, b, fam, rest));
                break;
            }
        }
        let Some((y, ws, b, fam, rest)) = found else { return Ok(None) };
        let list: Vec<TmId> = ws.iter().copied().chain([b]).chain(fam.iter().copied()).chain(rest.iter().copied()).collect();
        let mut place = vec![];
        for g in gens {
            match list.iter().position(|z| z == g) {
                Some(i) => place.push(i),
                None => return Ok(None),
            }
        }
        // one cell x after y
        let last = *rest.last().unwrap();
        if self.infer(last)? != star {
            let (mt, p) = self.sph(last)?;
            let mut xs = vec![self.io(mt)?.1];
            xs.extend(self.globe_args(&p, last));
            if !p.is_empty() && xs.len() == rest.len() && xs.iter().all(|x| rest.contains(x)) {
                return Ok(Some(Shape { h, place, y, b, rest, t: last }));
            }
        }
        // y := 1, and with it its ends
        let [w] = ws[..] else { return Ok(None) };
        if !self.pure_head(h) {
            return Ok(None);
        }
        let tg = self.st.tm(Tm::Coh(h, gens.to_vec()));
        let (_, pt) = self.sph(tg)?;
        let dy = (fam.len() - 1) / 2;
        let Some(&(s, _)) = pt.len().checked_sub(dy).and_then(|i| pt.get(i)) else { return Ok(None) };
        let (mut from, mut to, mut i) = (vec![w], vec![b], b);
        for c in fam.chunks(2) {
            i = self.id(i)?;
            from.extend(c);
            to.extend(c.iter().map(|_| i));
        }
        let s1 = self.at_sig(s, &from, &to);
        let tt = self.infer(s1)?;
        let own: Vec<TmId> = std::iter::once(b).chain(rest.iter().copied()).collect();
        let g = self.gen_of(&own);
        // two transformations side by side have two composites with the same
        // ends; then t is the end itself
        let t = match self.gen_head(&g, tt, "after") {
            Ok(ht) => self.coh_at(ht, own)?,
            Err(_) => s1,
        };
        Ok(Some(Shape { h, place, y, b, rest, t }))
    }
}
