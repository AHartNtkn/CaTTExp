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
//! **y of dimension ℓ + 1 ≥ 3** is the value at (i, …, i) of an arrow N between
//! maps with ℓ − 1 more inputs I, so Inv(y ⊗ x) comes from Inv(N ⊗ x)
//! (`deep_inv`, notes/checker-psn-higher-y.md).

use crate::check::Checker;
use crate::fxmap::{HashMap, New};
use crate::grpd::{ArrowName, Gen};
use crate::grpd3::Move;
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

/// a coherence T with the value y ⊗ t, over a cell y : (W⃗ ▸ B) and a pasting
/// context of maps and cells after it
#[derive(Clone)]
struct Shape {
    tm: TmId,
    /// W⃗
    ws: Vec<TmId>,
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
    pub(crate) fn comp_any(&mut self, x: TmId, y: TmId) -> R<TmId> {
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
    pub(crate) fn wh(&mut self, w: TmId, z: TmId, j: usize, left: bool) -> R<TmId> {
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
        let (w, f) = self.value_of(h, &gens)?;
        // the cells of dimension above 1 in each generator of the value: one
        // k-cell, or more than one for an interchanger
        let mut xs = vec![];
        for c in &w {
            for &x in c {
                if !self.sph(x)?.1.is_empty() && !xs.contains(&x) {
                    xs.push(x);
                }
            }
        }
        if xs.is_empty() {
            return Err(not);
        }
        let tg = self.st.tm(Tm::Coh(h, gens.clone()));
        if let [c] = &w[..] {
            if let [x] = xs[..] {
                let xi = self.at_sig(x, &gens, &sig);
                self.infer(xi)?;
                self.ps_inv(xi)?;
                return self.part_inv(tg, x, &gens, &sig);
            }
            if self.frame_of(c)? == f {
                return self.interchanger_inv(tg, c, &gens, &sig);
            }
        }
        // each k-cell is asked first, before anything is built
        for c in &w {
            let mut up = vec![];
            for &x in c {
                if !self.sph(x)?.1.is_empty() {
                    up.push(x);
                }
            }
            if let [x] = up[..] {
                let xi = self.at_sig(x, &gens, &sig);
                self.infer(xi)?;
                self.ps_inv(xi)?;
            }
        }
        let vs = self.parts(&w, &f, &gens)?;
        // Inv(□) of v₁ ; … ; v_r
        let mut acc: Option<(TmId, El)> = None;
        for v in vs {
            let vi = self.at_sig(v, &gens, &sig);
            self.infer(vi)?;
            let iv = self.ps_inv(vi)?;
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

    /// Inv(□_t) for t with the value l ⊗ b ⊗ r, for maps l, a cell b of
    /// dimension above 1 and r a chain of cells of any dimension. y ⊗ (b ⊗ r)
    /// is (y ⊗ b) ⊗ r. For b pseudo y ⊗ b is invertible, and so is Y ⊗ r at
    /// Y := y ⊗ b. For r pseudo Y ⊗ r is invertible at every Y
    fn interchanger_inv(&mut self, tg: TmId, c: &[TmId], gens: &[TmId], sig: &[TmId]) -> R<El> {
        let mut i = 0;
        while self.sph(c[i])?.1.is_empty() {
            i += 1;
        }
        let (b, r) = (c[i], &c[i + 1..]);
        let (g, m) = self.before_ctx(gens)?;
        let l = self.chain_comp(&c[..i])?;
        let y = self.whisk_both(None, m, l)?;
        let yb = self.box_at(y, b)?;
        // Y ⊗ r for a cell Y between maps into the target of b
        let (mb, pb) = self.sph(b)?;
        let o = self.io(mb)?.1;
        let mut g2 = Gen { vs: vec![] };
        let w = g2.v(self, "W", self.st.star);
        g2.vs.extend(self.gen_of(&[o]).vs);
        let mt = self.st.multi(vec![w], o);
        let yv = self.globe(&mut g2, mt, pb.len() + 1, "y");
        let own = g2.vs.len();
        let mut used = vec![];
        for &x in r {
            self.au_vars(x, &mut used);
        }
        let mut k = 0;
        while k < used.len() {
            let t = self.st.vars[used[k] as usize].ty;
            self.au_vars_ty(t, &mut used);
            k += 1;
        }
        let vo = self.gen_of(gens).vs;
        let rest: Vec<VarId> = vo.into_iter().filter(|v| used.contains(v) && !g2.vs.contains(v)).collect();
        g2.vs.extend(rest);
        let all2: Vec<TmId> = g2.vs.iter().map(|&v| self.st.var(v)).collect();
        let mut chain = vec![yv];
        chain.extend(r);
        let z = self.atom(&chain, &all2)?;
        let (myb, pyb) = self.sph(yb)?;
        let (mut at, out) = self.io_eq(myb)?;
        at.push(out);
        at.extend(self.globe_args(&pyb, yb));
        at.extend(&all2[own..]);
        let z = self.at_sig(z, &all2, &at);
        self.infer(z)?;
        let tb = self.box_at(m, tg)?;
        let mv = self.sandwich(&g, z, tb)?;
        let args = self.ev_args(gens, sig)?;
        let all: Vec<TmId> = g.vs.iter().map(|&v| self.st.var(v)).collect();
        let [yi, bi, ybi, zi] = [y, b, yb, z].map(|u| self.at_sig(u, &all, &args));
        for u in [yi, bi, ybi, zi] {
            self.infer(u)?;
        }
        let iz = match self.box_inv(yi, bi) {
            Ok(iyb) => self.inv_with(zi, ybi, iyb)?,
            Err(_) => self.inv_coh(zi)?,
        };
        self.inv_sandwich(&mv, &args, zi, iz)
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
        let l = self.shape_list(t)?;
        let r = self.at_sig(t.tm, &l, &v);
        self.infer(r)?;
        Ok(r)
    }

    /// W⃗, B, y with its ends, rest
    fn shape_list(&mut self, t: &Shape) -> R<Vec<TmId>> {
        let (_, py) = self.sph(t.y)?;
        let mut v = t.ws.clone();
        v.push(t.b);
        v.extend(self.globe_args(&py, t.y));
        v.extend(t.rest.iter().copied());
        Ok(v)
    }

    /// T with one input in place of W⃗: the cell of the same value, for y
    /// between maps from one object. It can be used at a list of inputs
    fn one_input(&mut self, h: HeadId, gens: &[TmId], t: &Shape) -> R<Option<Shape>> {
        let Some((w, f)) = self.value_after(h, gens, t.b)? else { return Ok(None) };
        let (_, py) = self.sph(t.y)?;
        let mut g = Gen { vs: vec![] };
        let wv = g.v(self, "W", self.st.star);
        g.vs.extend(self.gen_of(&[t.b]).vs);
        let mt = self.st.multi(vec![wv], t.b);
        let y = self.globe(&mut g, mt, py.len(), "y");
        g.vs.extend(self.gen_of(&t.rest).vs);
        let (_, p1) = self.sph(y)?;
        let (from, to) = (self.globe_args(&py, t.y), self.globe_args(&p1, y));
        let re = |w: &Vec<Vec<TmId>>| -> Vec<Vec<TmId>> {
            let mut s: Vec<Vec<TmId>> = w.iter().map(|c| c.iter().map(|x| from.iter().position(|z| z == x).map_or(*x, |i| to[i])).collect()).collect();
            s.sort();
            s
        };
        let f: Vec<_> = f.iter().map(|(a, b)| (re(a), re(b))).collect();
        let all: Vec<TmId> = g.vs.iter().map(|&v| self.st.var(v)).collect();
        let tm = self.real(&re(&w), &f, &all)?;
        Ok(Some(Shape { tm, ws: vec![wv], y, b: t.b, rest: t.rest.clone(), t: t.t }))
    }

    /// t at the object b and the entries xs
    fn part_at(&mut self, t: &Shape, b: TmId, xs: &[TmId]) -> R<TmId> {
        let gens: Vec<TmId> = std::iter::once(t.b).chain(t.rest.iter().copied()).collect();
        let at: Vec<TmId> = std::iter::once(b).chain(xs.iter().copied()).collect();
        let r = self.at_sig(t.t, &gens, &at);
        self.infer(r)?;
        Ok(r)
    }

    /// Inv(T(y, xs)) for a cell y of dimension ℓ + 1 ≥ 3 between maps
    /// (W⃗ ▸ B), from Inv(□_x), x := t at xs. y is the value at (i, …, i) of the
    /// cube M := L^ℓ(y) : (W⃗, I, …, I ▸ B), up to moves (grpd3.rs). For N :=
    /// M[–, …, –, i], an arrow between maps, N ⊗ x has Inv by `box_inv`, so its
    /// value at i in the other copies of I has it by (coh). T(y, xs) is that
    /// value, up to the same moves, with the entries of T after y added to
    /// their contexts
    fn deep_inv(&mut self, t: &Shape, y: TmId, xs: &[TmId]) -> R<El> {
        let nm = self.cube_name(y)?;
        let x = self.part_at(t, nm.c, xs)?;
        let (n, l, i) = (nm.ws.len(), nm.lows.len(), nm.i[3]);
        // N ⊗ x, and its value at i in the other copies of I
        let nn = self.cube_z(nm.cells[l], &nm.ws, &vec![nm.i[0]; l], &vec![i; l])?[0];
        let mut inv = self.box_inv(nn, x)?;
        let mut cur = self.box_at(nn, x)?;
        for _ in 1..l {
            let z = self.cyl_last(cur, i)?;
            inv = self.inv_with(z, cur, inv)?;
            cur = z;
        }
        for (j, m) in self.cube_moves(&nm)?.into_iter().enumerate() {
            let Move { mut g, x, y, mut args, from } = m;
            let (ty, _) = self.sph(y)?;
            let b = self.io(ty)?.1;
            let all: Vec<TmId> = g.vs.iter().map(|&v| self.st.var(v)).collect();
            let key = format!("deep{}_{}_{}_{}", t.tm, n, l, j);
            let mv = match self.psn_moves.get(&key) {
                Some(m) => m.clone(),
                None => {
                    let xv = self.gen_rest(&mut g, t, b);
                    let l = match from {
                        None => self.t_at(t, x, &xv)?,
                        Some((nn, es)) => {
                            let tv = self.part_at(t, b, &xv)?;
                            let mut z = self.box_at(nn, tv)?;
                            for e in es {
                                z = self.cyl_last(z, e)?;
                            }
                            z
                        }
                    };
                    let r = self.t_at(t, y, &xv)?;
                    let m = self.sandwich(&g, l, r).map_err(|e| format!("move {} of the cube: {}", j, e))?;
                    self.psn_moves.insert(key, m.clone());
                    m
                }
            };
            let yi = self.at_sig(y, &all, &args);
            self.infer(yi)?;
            args.extend(xs);
            inv = self.inv_sandwich(&mv, &args, cur, inv)?;
            cur = self.t_at(t, yi, xs)?;
        }
        Ok(inv)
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

    /// Inv(t) for a coherence t whose value is y ⊗ x, over exactly a cell y of
    /// dimension 2 or more between maps W⃗ → B and a cell x between maps B → C.
    /// None for another form. 2-cells over a chain of maps with one input are
    /// for ps.rs, which is asked first
    pub(crate) fn psn_try(&mut self, t: TmId) -> R<Option<El>> {
        let Tm::Coh(h, sig) = self.st.tmd(t).clone() else { return Ok(None) };
        let hd = self.st.heads.get(h).clone();
        if self.ps_hyp.is_empty() || self.st.ty_dim(hd.ty) < 3 || !matches!(self.st.tyd(hd.ty), Ty::Arr(..)) {
            return Ok(None);
        }
        let gens = self.head_gens_pub(h);
        if self.check_head(h)?.coh_case {
            return Ok(None);
        }
        let Some(sh) = self.shape_of(h, &gens)? else { return Ok(None) };
        let (dy, dt) = (self.sph(sh.y)?.1.len(), self.sph(sh.t)?.1.len());
        if dy + dt + 1 != self.st.ty_dim(hd.ty) as usize {
            return Ok(None);
        }
        let (yi, ti) = (self.at_sig(sh.y, &gens, &sig), self.at_sig(sh.t, &gens, &sig));
        self.infer(ti)?;
        self.infer(yi)?;
        if self.ps_box(ti).map_or(false, |b| b == t) {
            return self.ps_inv(ti).map(Some);
        }
        if dy >= 2 {
            let xs: Vec<TmId> = sh.rest.iter().map(|&x| self.at_sig(x, &gens, &sig)).collect();
            if sh.ws.len() == 1 {
                return self.deep_inv(&sh, yi, &xs).map(Some);
            }
            let Some(one) = self.one_input(h, &gens, &sh)? else { return Ok(None) };
            let ii = self.deep_inv(&one, yi, &xs)?;
            let x = self.t_at(&one, sh.y, &sh.rest)?;
            let m = self.sandwich(&self.gen_of(&gens), x, sh.tm)?;
            let x0 = self.t_at(&one, yi, &xs)?;
            return self.inv_sandwich(&m, &sig, x0, ii).map(Some);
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
    /// Else t is written from the value: its generators are those that stand
    /// after y there. None for another form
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
        if gens.iter().any(|g| !list.contains(g)) {
            return Ok(None);
        }
        let tm = self.st.tm(Tm::Coh(h, gens.to_vec()));
        // one cell x after y
        let last = *rest.last().unwrap();
        if self.infer(last)? != star {
            let (mt, p) = self.sph(last)?;
            let mut xs = vec![self.io(mt)?.1];
            xs.extend(self.globe_args(&p, last));
            if !p.is_empty() && xs.len() == rest.len() && xs.iter().all(|x| rest.contains(x)) {
                return Ok(Some(Shape { tm, ws, y, b, rest, t: last }));
            }
        }
        // t from the value y ⊗ t: its generators stand after y there, and the
        // generators of its ends after the lowest ends of y
        let Some((w, f)) = self.value_after(h, gens, b)? else { return Ok(None) };
        let own: Vec<TmId> = std::iter::once(b).chain(rest.iter().copied()).collect();
        let at = |w: &Vec<Vec<TmId>>, u: TmId| -> Vec<Vec<TmId>> { w.iter().filter(|c| c[0] == u).map(|c| c[1..].to_vec()).collect() };
        let tw = at(&w, y);
        let k = f.len() + 1 - (fam.len() - 1) / 2;
        if tw.is_empty() || tw.len() != w.len() || k < 2 {
            return Ok(None);
        }
        let tf: Vec<_> = f[..k - 1].iter().map(|(s, u)| (at(s, fam[0]), at(u, fam[1]))).collect();
        let t = self.real(&tw, &tf, &own)?;
        Ok(Some(Shape { tm, ws, y, b, rest, t }))
    }
}
