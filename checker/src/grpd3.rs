//! use₁ at every level, through the cube (`notes/checker-use1-higher-levels.md`,
//! "One step, repeated").
//!
//! **The step** (`lower`). For a cell θ with d boundary pairs in the gap q of
//! (X⃗ ▸ C), L(θ) is a cell with d − 1 boundary pairs in the gap q of maps with
//! one more input I, which stands at q:
//!
//! ```text
//! d = 1   L(θ : f → g) := [f, g, θ]                                    (arrow, j = 0)
//! d = 2   L(θ : a → b) := [L(1_f), L(1_g); b, a, θ]     each moved     (arrow, j = 1)
//! d ≥ 3   L(θ : m → n) := [L(m), L(n); p, q, θ]         θ moved        (arrow, j = d − 1)
//!         p := |κ₀(L(m))| ; |κ₀(L(n))|⁻¹,    q := |κ₁(L(m))| ; |κ₁(L(n))|⁻¹
//! ```
//!
//! So L(θ)[i] is θ, up to moves: κᵢ : L(θ)[i] moved ≡ r, and r is θ moved
//! along ≡ cells at each level of its boundary (`mvd`).
//!
//! **The cube** (`cube_name`). For θ at level ℓ in the last gap of (W⃗ ▸ C),
//! M := L^ℓ(θ) : (W⃗, I, …, I ▸ C) has ℓ copies of I. N := M[–, …, –, i] is a
//! level-1 cell in the last gap, so Inv(N) is use₁ at level 1. The value of N at
//! i in the other copies of I has Inv by (coh), and it is θ, up to 2ℓ − 1 moves
//! (`cube_moves`), each one a `sandwich`.
//!
//! No step uses a datum but Inv(N). (img) and (fill) would be needed for a cell
//! in an inner gap (the note, last section), so such a cell is refused.

use crate::check::Checker;
use crate::grpd::Gen;
use crate::syntax::*;

type R<T> = Result<T, String>;
type Pair = (TmId, TmId);

/// L(θ), with what it is built from
#[derive(Clone)]
pub(crate) struct Low {
    /// L(θ) and its cells κ₀, κ₁, κᵢ
    pub(crate) l: TmId,
    k: [TmId; 3],
    /// the ends that L(θ)[x₀] and L(θ)[x₁] are moved to, and r
    p: TmId,
    q: TmId,
    pub(crate) r: TmId,
    /// r = mvd(levels; θ); none at d = 1, where r is θ
    levels: Vec<Pair>,
}

pub(crate) struct CubeName {
    pub(crate) ws: Vec<TmId>,
    pub(crate) c: TmId,
    /// I, x₀, x₁, i
    pub(crate) i: [TmId; 4],
    /// θ, L(θ), L²(θ), …
    pub(crate) cells: Vec<TmId>,
    pub(crate) lows: Vec<Low>,
}

/// one move of the way back to θ: X and Y have one value over the generic
/// context g, and args is the instance
pub(crate) struct Move {
    pub(crate) g: Gen,
    pub(crate) x: TmId,
    pub(crate) y: TmId,
    pub(crate) args: Vec<TmId>,
    /// for the first move: N, and the arrows at which X is its value, the
    /// first one first
    pub(crate) from: Option<(TmId, Vec<TmId>)>,
}

/// the inputs, the output, the gap and the boundary pairs of a cell
struct Shape {
    ins: Vec<TmId>,
    out: TmId,
    q: usize,
    pairs: Vec<Pair>,
}

impl Shape {
    fn objs(&self) -> Vec<TmId> {
        let mut v = self.ins.clone();
        v.push(self.out);
        v
    }
}

fn flat(pairs: &[Pair]) -> Vec<TmId> {
    pairs.iter().flat_map(|&(a, b)| [a, b]).collect()
}

impl Checker {
    fn shape3(&mut self, ty: TyId, q: Option<usize>) -> R<Shape> {
        let (base, pairs) = self.hsphere(ty).ok_or("use₁: a cell between maps expected")?;
        let (ins, out) = self.io(base)?;
        let q = match q {
            Some(q) => q,
            None if pairs.is_empty() => ins.len(),
            None => self.cell_gap(ty)? as usize,
        };
        Ok(Shape { ins, out, q, pairs })
    }

    fn cell_shape(&mut self, x: TmId) -> R<Shape> {
        let t = self.infer(x)?;
        self.shape3(t, None)
    }

    /// a → b over ty, in the gap q when ty is a type of maps
    fn cell_ty(&mut self, n: usize, q: usize, mt: TyId, ty: TyId, a: TmId, b: TmId) -> TyId {
        if ty == mt { self.gap_cell(n, q, mt, a, b) } else { self.st.arr(ty, a, b) }
    }

    /// d generic boundary pairs over mt in the gap q, and the type above them
    fn gpairs(&mut self, g: &mut Gen, mt: TyId, n: usize, q: usize, d: usize, nm: &str) -> (Vec<Pair>, TyId) {
        let (mut ty, mut ps) = (mt, vec![]);
        for i in 0..d {
            let a = g.v(self, &format!("{}s{}", nm, i), ty);
            let b = g.v(self, &format!("{}t{}", nm, i), ty);
            ps.push((a, b));
            ty = self.cell_ty(n, q, mt, ty, a, b);
        }
        (ps, ty)
    }

    fn eqv_ty(&mut self, ty: TyId, a: TmId, b: TmId) -> TyId {
        self.st.ty(Ty::Eqv(ty, a, b))
    }

    /// the head of this key, built once
    fn head_once(&mut self, key: String, f: impl FnOnce(&mut Checker) -> R<HeadId>) -> R<HeadId> {
        if let Some(&h) = self.cone_heads.get(&key) {
            return Ok(h);
        }
        let h = f(self).map_err(|e| format!("{}: {}", key, e))?;
        self.cone_heads.insert(key, h);
        Ok(h)
    }

    // ---------------------------------------------------------------
    // ≡ between cells in any gap: symmetry, transitivity, |–|, units

    /// 0: y ≡ x, 1: |k| : x → y, from k : x ≡ y
    fn eq_one(&mut self, k: TmId, abs: bool) -> R<TmId> {
        let (ty, x, y) = self.eq_ends(k)?;
        let s = self.shape3(ty, None)?;
        let (n, q, d) = (s.ins.len(), s.q, s.pairs.len());
        let h = self.head_once(format!("g3_eq{}_{}_{}_{}", abs, n, q, d), |ck| {
            let mut g = Gen { vs: vec![] };
            let (_, _, mt) = ck.gmaps(&mut g, n);
            let (_, ty) = ck.gpairs(&mut g, mt, n, q, d, "");
            let (x, y) = (g.v(ck, "x", ty), g.v(ck, "y", ty));
            let t = ck.eqv_ty(ty, x, y);
            g.v(ck, "k", t);
            let t = if abs { ck.cell_ty(n, q, mt, ty, x, y) } else { ck.eqv_ty(ty, y, x) };
            ck.gen_head(&g, t, if abs { "abs" } else { "esym" })
        })?;
        let mut a = s.objs();
        a.extend(flat(&s.pairs));
        a.extend([x, y, k]);
        self.coh_at(h, a)
    }

    fn esym_g(&mut self, k: TmId) -> R<TmId> {
        self.eq_one(k, false)
    }

    fn abs_g(&mut self, k: TmId) -> R<TmId> {
        self.eq_one(k, true)
    }

    pub(crate) fn etr_g(&mut self, k: TmId, l: TmId) -> R<TmId> {
        let (ty, x, y) = self.eq_ends(k)?;
        let (_, y2, z) = self.eq_ends(l)?;
        if y != y2 {
            return Err(format!("internal: use₁: ≡ cells that do not meet: {} and {}", self.pp(y), self.pp(y2)));
        }
        let s = self.shape3(ty, None)?;
        let (n, q, d) = (s.ins.len(), s.q, s.pairs.len());
        let h = self.head_once(format!("g3_etr{}_{}_{}", n, q, d), |ck| {
            let mut g = Gen { vs: vec![] };
            let (_, _, mt) = ck.gmaps(&mut g, n);
            let (_, ty) = ck.gpairs(&mut g, mt, n, q, d, "");
            let (x, y) = (g.v(ck, "x", ty), g.v(ck, "y", ty));
            let t = ck.eqv_ty(ty, x, y);
            g.v(ck, "k", t);
            let z = g.v(ck, "z", ty);
            let t = ck.eqv_ty(ty, y, z);
            g.v(ck, "l", t);
            let t = ck.eqv_ty(ty, x, z);
            ck.gen_head(&g, t, "etr")
        })?;
        let mut a = s.objs();
        a.extend(flat(&s.pairs));
        a.extend([x, y, k, z, l]);
        self.coh_at(h, a)
    }

    /// 1_f in the gap q, for a map f
    fn id_g(&mut self, f: TmId, q: usize) -> R<TmId> {
        let s = self.cell_shape(f)?;
        let n = s.ins.len();
        let h = self.head_once(format!("g3_id{}_{}", n, q), |ck| {
            let mut g = Gen { vs: vec![] };
            let (_, _, mt) = ck.gmaps(&mut g, n);
            let f = g.v(ck, "f", mt);
            let t = ck.gap_cell(n, q, mt, f, f);
            ck.gen_head(&g, t, "id")
        })?;
        let mut a = s.objs();
        a.push(f);
        self.coh_at(h, a)
    }

    // ---------------------------------------------------------------
    // a cell moved along ≡ cells at each level of its boundary

    /// the entries of the move of a cell with d boundary pairs: at each level
    /// s, s₂, ks : (s moved by the levels below) ≡ s₂, and t, t₂, kt; then m
    fn mvd_ctx(&mut self, g: &mut Gen, n: usize, q: usize, d: usize) -> R<(Vec<Pair>, TmId, Pair)> {
        let (_, _, mt) = self.gmaps(g, n);
        let (mut ty, mut ty2) = (mt, mt);
        let mut lv: Vec<Pair> = vec![];
        let mut ends2 = None;
        for j in 0..d {
            let mut old = vec![];
            let mut new = vec![];
            let mut ks = vec![];
            for nm in ["s", "t"] {
                let s = g.v(self, &format!("{}{}", nm, j), ty);
                let s2 = g.v(self, &format!("{}{}'", nm, j), ty2);
                let ms = if j == 0 { s } else { self.mvd(&lv, s)? };
                let t = self.eqv_of(ms, s2)?;
                ks.push(g.v(self, &format!("k{}{}", nm, j), t));
                old.push(s);
                new.push(s2);
            }
            ty = self.cell_ty(n, q, mt, ty, old[0], old[1]);
            ty2 = self.cell_ty(n, q, mt, ty2, new[0], new[1]);
            lv.push((ks[0], ks[1]));
            ends2 = Some((new[0], new[1]));
        }
        let m = g.v(self, "m", ty);
        Ok((lv, m, ends2.ok_or("internal: use₁: a move of a map")?))
    }

    fn mvd_args(&mut self, lv: &[Pair], m: TmId) -> R<Vec<TmId>> {
        let s = self.cell_shape(m)?;
        let mut a = s.objs();
        for (&(ks, kt), &(x, y)) in lv.iter().zip(&s.pairs) {
            let (x2, y2) = (self.eq_ends(ks)?.2, self.eq_ends(kt)?.2);
            a.extend([x, x2, ks, y, y2, kt]);
        }
        a.push(m);
        Ok(a)
    }

    pub(crate) fn mvd(&mut self, lv: &[Pair], m: TmId) -> R<TmId> {
        if let [(ka, kb)] = lv[..] {
            return self.mv(m, ka, kb);
        }
        let s = self.cell_shape(m)?;
        let (n, q, d) = (s.ins.len(), s.q, lv.len());
        if s.pairs.len() != d {
            return Err("internal: use₁: a move of a cell of another dimension".into());
        }
        let h = self.head_once(format!("g3_mv{}_{}_{}", n, q, d), |ck| {
            let mut g = Gen { vs: vec![] };
            let (_, _, (s2, t2)) = ck.mvd_ctx(&mut g, n, q, d)?;
            let ts = ck.infer(s2)?;
            let t = ck.st.arr(ts, s2, t2);
            ck.gen_head(&g, t, "mvd")
        })?;
        let a = self.mvd_args(lv, m)?;
        self.coh_at(h, a)
    }

    // ---------------------------------------------------------------
    // the step

    fn sg3(&mut self, k: SgK, a: Vec<TmId>) -> R<TmId> {
        let bi = self.interval()?;
        let t = self.st.tm(Tm::Sg(k, bi, a));
        self.infer(t)?;
        Ok(t)
    }

    pub(crate) fn ival(&mut self) -> R<[TmId; 4]> {
        let bi = self.interval()?;
        let iu = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        let u: Vec<TmId> = (1..=3).map(|x| self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]))).collect();
        Ok([iu, u[0], u[1], u[2]])
    }

    fn low_of(&mut self, fr: Vec<TmId>, p: TmId, q: TmId, r: TmId, levels: Vec<Pair>) -> R<Low> {
        let l = self.sg3(SgK::ArrL, fr.clone())?;
        let k0 = self.sg3(SgK::ArrK0, fr.clone())?;
        let k1 = self.sg3(SgK::ArrK1, fr.clone())?;
        let ki = self.sg3(SgK::ArrKi, fr)?;
        Ok(Low { l, k: [k0, k1, ki], p, q, r, levels })
    }

    pub(crate) fn lower(&mut self, th: TmId) -> R<Low> {
        let s = self.cell_shape(th)?;
        let (n, q, d) = (s.ins.len(), s.q, s.pairs.len());
        match d {
            0 => Err("internal: use₁: a cell between maps expected".into()),
            1 => {
                let (f, g) = s.pairs[0];
                self.low_of(vec![f, g, th], f, g, th, vec![])
            }
            2 => {
                let ((f, g), (a, b)) = (s.pairs[0], s.pairs[1]);
                let (idf, idg) = (self.id_g(f, q)?, self.id_g(g, q)?);
                let (lp, lq) = (self.lower(idf)?, self.lower(idg)?);
                let (p0, p1) = (self.esym_g(lp.k[0])?, self.esym_g(lp.k[1])?);
                let (q0, q1) = (self.esym_g(lq.k[0])?, self.esym_g(lq.k[1])?);
                let (p, qq) = (self.mv(b, p0, q0)?, self.mv(a, p1, q1)?);
                let ks = self.side2(&s, a, idf, &lp, &lq, true)?;
                let kt = self.side2(&s, b, idg, &lp, &lq, false)?;
                let levels = vec![(p0, q1), (ks, kt)];
                let r = self.mvd(&levels, th)?;
                self.low_of(vec![lp.l, lq.l, p, qq, r], p, qq, r, levels)
            }
            _ => {
                let (m, nn) = s.pairs[d - 1];
                let (lm, ln) = (self.lower(m)?, self.lower(nn)?);
                let mut ends = vec![];
                for j in 0..2 {
                    let e = self.esym_g(ln.k[j])?;
                    let (x, y) = (self.abs_g(lm.k[j])?, self.abs_g(e)?);
                    ends.push(self.hcomp(x, y)?);
                }
                // r stands between L(m)[i] and L(n)[i], whose ends are not yet
                // moved to those of the r of m and n: the level below the top
                let ks = self.adj(&lm, true)?;
                let kt = self.adj(&ln, false)?;
                let mut lv = lm.levels.clone();
                let old = lv.pop().ok_or("internal: use₁: levels")?;
                if ln.levels[..d - 2] != lv[..] || ln.levels[d - 2] != old {
                    return Err("internal: use₁: the ends of a cell have different moves".into());
                }
                lv.push((self.etr_g(old.0, ks)?, self.etr_g(old.1, kt)?));
                let s1 = self.adj_out(&lm.levels, ks, kt, m)?;
                let t1 = self.adj_out(&lm.levels, ks, kt, nn)?;
                let s2 = self.side_d(n, q, &lm, &ln, true)?;
                let t2 = self.side_d(n, q, &ln, &lm, false)?;
                lv.push((self.etr_g(s1, s2)?, self.etr_g(t1, t2)?));
                let r = self.mvd(&lv, th)?;
                self.low_of(vec![lm.l, ln.l, ends[0], ends[1], r], ends[0], ends[1], r, lv)
            }
        }
    }

    /// d = 2. src: a moved along κ₀(P)⁻¹, κ₁(Q)⁻¹ ≡ P[i] ; (a moved along
    /// κ₁(P)⁻¹, κ₁(Q)⁻¹), for P := L(1_f), Q := L(1_g). Else: b moved the same
    /// way ≡ (b moved along κ₀(P)⁻¹, κ₀(Q)⁻¹) ; Q[i]
    fn side2(&mut self, s: &Shape, a: TmId, one: TmId, lp: &Low, lq: &Low, src: bool) -> R<TmId> {
        let (n, q) = (s.ins.len(), s.q);
        let (f, g) = s.pairs[0];
        // a moved ≡ (1 ; a) moved, or (a ; 1) moved
        let h1 = self.head_once(format!("g3_un{}_{}_{}", src, n, q), |ck| {
            let mut c = Gen { vs: vec![] };
            let (_, _, mt) = ck.gmaps(&mut c, n);
            let f = c.v(ck, "f", mt);
            let f2 = c.v(ck, "f2", mt);
            let t = ck.eqv_ty(mt, f, f2);
            let kf = c.v(ck, "kf", t);
            let g = c.v(ck, "g", mt);
            let g2 = c.v(ck, "g2", mt);
            let t = ck.eqv_ty(mt, g, g2);
            let kg = c.v(ck, "kg", t);
            let t = ck.gap_cell(n, q, mt, f, g);
            let a = c.v(ck, "a", t);
            let u = ck.id_g(if src { f } else { g }, q)?;
            let ua = if src { ck.hcomp(u, a)? } else { ck.hcomp(a, u)? };
            let (l, r) = (ck.mv(a, kf, kg)?, ck.mv(ua, kf, kg)?);
            let t = ck.eqv_of(l, r)?;
            ck.gen_head(&c, t, "un")
        })?;
        // with u : f₀ → f₁ in place of 1_f, so that κ₀, κ₁, κᵢ contract
        let h2 = self.head_once(format!("g3_s2{}_{}_{}", src, n, q), |ck| {
            let mut c = Gen { vs: vec![] };
            let (_, _, mt) = ck.gmaps(&mut c, n);
            // the entries in the order of the composite: x₀, x₁, u, g, a, or
            // g, x₀, a, x₁, u
            let two = |ck: &mut Checker, c: &mut Gen, x: &str, f: &str| {
                let x = c.v(ck, x, mt);
                let f = c.v(ck, f, mt);
                let t = ck.eqv_ty(mt, x, f);
                (x, f, c.v(ck, "k", t))
            };
            let mut o = None;
            if !src {
                o = Some(two(ck, &mut c, "y", "g"));
            }
            let v0 = two(ck, &mut c, "x0", "f0");
            let mut a = None;
            if let Some(o) = o {
                let t = ck.gap_cell(n, q, mt, o.1, v0.1);
                a = Some(c.v(ck, "a", t));
            }
            let v1 = two(ck, &mut c, "x1", "f1");
            let t = ck.gap_cell(n, q, mt, v0.0, v1.0);
            let xe = c.v(ck, "xe", t);
            let t = ck.gap_cell(n, q, mt, v0.1, v1.1);
            let u = c.v(ck, "u", t);
            let l = ck.mv(xe, v0.2, v1.2)?;
            let t = ck.eqv_of(l, u)?;
            c.v(ck, "ki", t);
            let o = o.unwrap_or_else(|| two(ck, &mut c, "y", "g"));
            let a = a.unwrap_or_else(|| {
                let t = ck.gap_cell(n, q, mt, v1.1, o.1);
                c.v(ck, "a", t)
            });
            let (e0, e1, eg) = (ck.esym_g(v0.2)?, ck.esym_g(v1.2)?, ck.esym_g(o.2)?);
            let (l, r) = if src {
                let (ua, ma) = (ck.hcomp(u, a)?, ck.mv(a, e1, eg)?);
                (ck.mv(ua, e0, eg)?, ck.hcomp(xe, ma)?)
            } else {
                let (au, ma) = (ck.hcomp(a, u)?, ck.mv(a, eg, e0)?);
                (ck.mv(au, eg, e1)?, ck.hcomp(ma, xe)?)
            };
            let t = ck.eqv_of(l, r)?;
            ck.gen_head(&c, t, "side2")
        })?;
        // the cylinder at this side, and the other one, at its end o
        let (on, off, o) = if src { (lp, lq, 1) } else { (lq, lp, 0) };
        let (e0, e1) = (self.esym_g(lp.k[0])?, self.esym_g(lq.k[1])?);
        let mut a1 = s.objs();
        a1.extend([f, self.eq_ends(e0)?.2, e0, g, self.eq_ends(e1)?.2, e1, a]);
        let k1 = self.coh_at(h1, a1)?;
        let [_, x0, x1, i] = self.ival()?;
        let mut objs = s.ins.clone();
        objs.insert(q, self.ival()?[0]);
        objs.push(s.out);
        let xs: Vec<TmId> = [x0, x1, i].iter().map(|&x| self.at_slot(&objs, q as u32, on.l, x)).collect::<R<_>>()?;
        let of = [self.eq_ends(off.k[o])?.1, if o == 0 { off.p } else { off.q }, off.k[o]];
        let (e0, e1) = ([xs[0], on.p, on.k[0]], [xs[1], on.q, on.k[1], xs[2], one, on.k[2]]);
        let mut a2 = s.objs();
        if src {
            a2.extend(e0.into_iter().chain(e1).chain(of).chain([a]));
        } else {
            a2.extend(of.into_iter().chain(e0).chain([a]).chain(e1));
        }
        let k2 = self.coh_at(h2, a2)?;
        self.etr_g(k1, k2)
    }

    /// the generic frame of a cylinder: maps with J at q (n other inputs), e
    /// boundary pairs in the gap q, points a, b of J and an arrow between them
    fn cyl_ctx(&mut self, g: &mut Gen, n: usize, q: usize, e: usize) -> (Vec<TmId>, Vec<Pair>, TyId, Pair, TmId) {
        let (ws, c, mt) = self.gmaps(g, n + 1);
        let (ps, ty) = self.gpairs(g, mt, n + 1, q, e, "");
        let (a, b, ev) = self.points(g, ws[q], "p");
        let mut objs = ws;
        objs.push(c);
        (objs, ps, ty, (a, b), ev)
    }

    /// y ; x ≡ y ; x′ (left) or x ; y ≡ x′ ; y along the boundary of y, for
    /// k : x ≡ x′ between cells at least as deep as y
    fn ewh(&mut self, y: TmId, k: TmId, left: bool) -> R<TmId> {
        let (tx, x, x2) = self.eq_ends(k)?;
        let (sx, sy) = (self.shape3(tx, None)?, self.cell_shape(y)?);
        let (n, q, m, d) = (sx.ins.len(), sx.q, sy.pairs.len() - 1, sx.pairs.len());
        let h = self.head_once(format!("g3_ewh{}_{}_{}_{}_{}", left, n, q, m, d), |ck| {
            let mut g = Gen { vs: vec![] };
            let (_, _, mt) = ck.gmaps(&mut g, n);
            let (_, ty) = ck.gpairs(&mut g, mt, n, q, m, "");
            let mut yv = None;
            let mut a = g.v(ck, "a", ty);
            if left {
                let a2 = g.v(ck, "b", ty);
                let t = ck.cell_ty(n, q, mt, ty, a, a2);
                yv = Some(g.v(ck, "y", t));
                a = a2;
            }
            let b = g.v(ck, "c", ty);
            let mut t = ck.cell_ty(n, q, mt, ty, a, b);
            for i in m + 1..d {
                let (u, v) = (g.v(ck, &format!("u{}", i), t), g.v(ck, &format!("v{}", i), t));
                t = ck.st.arr(t, u, v);
            }
            let (x, x2) = (g.v(ck, "x", t), g.v(ck, "x'", t));
            let t = ck.eqv_ty(t, x, x2);
            g.v(ck, "k", t);
            let yv = match yv {
                Some(y) => y,
                None => {
                    let b2 = g.v(ck, "d", ty);
                    let t = ck.cell_ty(n, q, mt, ty, b, b2);
                    g.v(ck, "y", t)
                }
            };
            let (l, r) = (ck.along(yv, x, left)?, ck.along(yv, x2, left)?);
            let t = ck.eqv_of(l, r)?;
            ck.gen_head(&g, t, "ewh")
        })?;
        let mut a = sx.objs();
        a.extend(flat(&sx.pairs[..m]));
        let (y0, y1) = sy.pairs[m];
        if left {
            a.extend([y0, y1, y, sx.pairs[m].1]);
        } else {
            a.extend([sx.pairs[m].0, sx.pairs[m].1]);
        }
        a.extend(flat(&sx.pairs[m + 1..]));
        a.extend([x, x2, k]);
        if !left {
            a.extend([y1, y]);
        }
        self.coh_at(h, a)
    }

    /// y ; x or x ; y along the boundary of y, as `cyl_side` writes it
    fn along(&mut self, y: TmId, x: TmId, left: bool) -> R<TmId> {
        if self.sph(x)?.1.len() == self.sph(y)?.1.len() {
            return if left { self.hcomp(y, x) } else { self.hcomp(x, y) };
        }
        self.hwhisk(y, x, left)
    }

    /// `cyl_side` at the two ends of k : z ≡ z′
    #[allow(clippy::too_many_arguments)]
    fn side_eq(&mut self, objs: &[TmId], q: usize, ps: &[Pair], mut k: TmId, a: TmId, b: TmId, e: TmId, src: bool) -> R<TmId> {
        let d = ps.len();
        let zb = (d % 2 == 1) == src;
        for (m, &(s, t)) in ps[..d - 1].iter().enumerate() {
            let left = zb == (m % 2 == 0);
            let y = self.cyl(objs, q as u32, if left { s } else { t }, a, b, e)?;
            k = self.ewh(y, k, left)?;
        }
        let (s, t) = ps[d - 1];
        let y = self.cyl(objs, q as u32, if src { s } else { t }, a, b, e)?;
        self.ewh(y, k, src)
    }

    /// the source (src) or target of the r of a cell x, with its entry p or q
    /// put back to L(x)[x₀] or L(x)[x₁]: that source ≡ the source of L(x)[i]
    fn adj(&mut self, lx: &Low, src: bool) -> R<TmId> {
        let s = self.cell_shape(lx.l)?;
        let at_b = (s.pairs.len() % 2 == 1) == src;
        let [_, x0, x1, i] = self.ival()?;
        let k = self.esym_g(lx.k[at_b as usize])?;
        self.side_eq(&s.objs(), s.q, &s.pairs, k, x0, x1, i, src)
    }

    /// |ks|⁻¹ ; x ; |kt| for x : s → t
    fn between(&mut self, ks: TmId, x: TmId, kt: TmId) -> R<TmId> {
        let e = self.esym_g(ks)?;
        let (l, r) = (self.abs_g(e)?, self.abs_g(kt)?);
        let y = self.hcomp(l, x)?;
        self.hcomp(y, r)
    }

    /// m moved with ks : s₂ ≡ s₃ and kt : t₂ ≡ t₃ added at its top level ≡
    /// |ks|⁻¹ ; (m moved) ; |kt|
    fn adj_out(&mut self, lv: &[Pair], ks: TmId, kt: TmId, m: TmId) -> R<TmId> {
        let s = self.cell_shape(m)?;
        let (n, q, d) = (s.ins.len(), s.q, lv.len());
        let h = self.head_once(format!("g3_out{}_{}_{}", n, q, d), |ck| {
            let mut g = Gen { vs: vec![] };
            let (mut lv, m, (s2, t2)) = ck.mvd_ctx(&mut g, n, q, d)?;
            let ty = ck.infer(s2)?;
            let s3 = g.v(ck, "s3", ty);
            let t = ck.eqv_ty(ty, s2, s3);
            let ks = g.v(ck, "ls", t);
            let t3 = g.v(ck, "t3", ty);
            let t = ck.eqv_ty(ty, t2, t3);
            let kt = g.v(ck, "lt", t);
            let mm = ck.mvd(&lv, m)?;
            let r = ck.between(ks, mm, kt)?;
            let (x, y) = lv.pop().ok_or("internal: use₁: levels")?;
            lv.push((ck.etr_g(x, ks)?, ck.etr_g(y, kt)?));
            let l = ck.mvd(&lv, m)?;
            let t = ck.eqv_of(l, r)?;
            ck.gen_head(&g, t, "out")
        })?;
        let mut a = self.mvd_args(lv, m)?;
        a.extend([self.eq_ends(ks)?.2, ks, self.eq_ends(kt)?.2, kt]);
        self.coh_at(h, a)
    }

    /// The source (src) of the r of θ : m → n, from that of m: the r of m with
    /// its ends put back ≡ L(m)[i] and then p or q whiskered. Else the target,
    /// from n. lx is the cell at this side and lo the other one
    fn side_d(&mut self, n: usize, q: usize, lx: &Low, lo: &Low, src: bool) -> R<TmId> {
        let s = self.cell_shape(lx.l)?;
        let e = s.pairs.len();
        // the end of L(lo) that this side has: at x₁ or x₀
        let v_b = ((e + 1) % 2 == 1) == src;
        let h = self.head_once(format!("g3_sd{}_{}_{}_{}", src, n, q, e), |ck| {
            let mut g = Gen { vs: vec![] };
            let (objs, ps, ty, (a, b), ev) = ck.cyl_ctx(&mut g, n, q, e);
            let c = g.v(ck, "c", ty);
            let mut z = vec![];
            for (nm, pt) in [("p", a), ("q", b)] {
                let l = ck.at_slot(&objs, q as u32, c, pt)?;
                let t = ck.infer(l)?;
                let x = g.v(ck, nm, t);
                let t = ck.eqv_ty(t, l, x);
                z.push((x, g.v(ck, &format!("k{}", nm), t)));
            }
            let l = ck.gen_move_c(c, ev, z[0].1, z[1].1)?;
            let t = ck.infer(l)?;
            let r = g.v(ck, "r", t);
            let t = ck.eqv_ty(t, l, r);
            g.v(ck, "ki", t);
            let (w, kw) = z[v_b as usize];
            let t = ck.infer(w)?;
            let v = g.v(ck, "v", t);
            let t = ck.eqv_ty(t, v, w);
            let lv = g.v(ck, "l", t);
            // the two ends of r put back: one is this cell's, one is the other's
            let mut put = vec![];
            for side in [true, false] {
                let at_b = (e % 2 == 1) == side;
                // at the source of r stands m's end, at the target n's
                let k = if side == src { z[at_b as usize].1 } else { lv };
                let k = ck.esym_g(k)?;
                put.push(ck.side_eq(&objs, q, &ps, k, a, b, ev, side)?);
            }
            let l = ck.between(put[0], r, put[1])?;
            // the end p or q of θ, from m to n
            let (from, to) = if src { (kw, lv) } else { (lv, kw) };
            let e2 = ck.esym_g(to)?;
            let (x, y) = (ck.abs_g(from)?, ck.abs_g(e2)?);
            let pq = ck.hcomp(x, y)?;
            let mut up = ps.clone();
            up.push((c, c));
            let rr = ck.cyl_side(&objs, q as u32, &up, pq, a, b, ev, src)?;
            let t = ck.eqv_of(l, rr)?;
            ck.gen_head(&g, t, "side")
        })?;
        let [_, x0, x1, i] = self.ival()?;
        let mut a = s.objs();
        a.extend(flat(&s.pairs));
        a.extend([x0, x1, i, lx.l, lx.p, lx.k[0], lx.q, lx.k[1], lx.r, lx.k[2]]);
        let l = lo.k[v_b as usize];
        a.extend([self.eq_ends(l)?.1, l]);
        self.coh_at(h, a)
    }

    // ---------------------------------------------------------------
    // the cube and the way back

    /// θ, L(θ), …, L^ℓ(θ) for θ at level ℓ in the last gap of (W⃗ ▸ C)
    pub(crate) fn cube_name(&mut self, th: TmId) -> R<CubeName> {
        let s = self.cell_shape(th)?;
        if s.q != s.ins.len() {
            return Err("the cube of a cell: a cell in the last gap".into());
        }
        let i = self.ival()?;
        let (mut cells, mut lows) = (vec![th], vec![]);
        for _ in 0..s.pairs.len() {
            let l = self.lower(*cells.last().unwrap())?;
            cells.push(l.l);
            lows.push(l);
        }
        Ok(CubeName { ws: s.ins, c: s.out, i, cells, lows })
    }

    /// x at the arrows es of its inputs after the first n, first one first
    fn cyls(&mut self, mut x: TmId, n: usize, es: &[(TmId, TmId, TmId)]) -> R<TmId> {
        for &(a, b, e) in es {
            let t = self.infer(x)?;
            let (base, _) = self.hsphere(t).ok_or("internal: use₁: a cell between maps")?;
            let (mut objs, out) = self.io(base)?;
            objs.push(out);
            x = self.cyl(&objs, n as u32, x, a, b, e)?;
        }
        Ok(x)
    }

    /// M at the arrows es of its inputs after ws, the last one first: the arrow
    /// N := M[–, …, –, e], and N's value at the others
    pub(crate) fn cube_z(&mut self, m: TmId, ws: &[TmId], js: &[TmId], es: &[TmId]) -> R<Vec<TmId>> {
        let k = js.len();
        let mut at = vec![];
        for &j in &js[..k - 1] {
            at.push(self.slot(j)?);
        }
        at.push(es[k - 1]);
        let mut zs = vec![self.plug(m, ws, &at)?];
        for &e in es[..k - 1].iter().rev() {
            let z = self.cyl_last(*zs.last().unwrap(), e)?;
            zs.push(z);
        }
        Ok(zs)
    }

    /// The moves from the value of N at i to θ. For k = ℓ, …, 1: from
    /// L^k(θ)[i, …, i] to the r of L^k(θ), at i in the other copies of I, and
    /// from there to L^{k−1}(θ)[i, …, i]
    pub(crate) fn cube_moves(&mut self, nm: &CubeName) -> R<Vec<Move>> {
        let (n, l) = (nm.ws.len(), nm.lows.len());
        let [_, x0, x1, i] = nm.i;
        let mut out = vec![];
        for k in (1..=l).rev() {
            let low = nm.lows[k - 1].clone();
            // over (W⃗, J₁, …, J_k ▸ C) with an arrow of each J
            let mut g = Gen { vs: vec![] };
            let (ws, _, mt) = self.gmaps(&mut g, n + k);
            let (ps, ty) = self.gpairs(&mut g, mt, n + k, n, l - k, "");
            let m = g.v(self, "L", ty);
            let mut es = vec![];
            for j in 0..k {
                let (a, b, e) = self.points(&mut g, ws[n + j], &format!("p{}", j));
                es.push((a, b, e));
            }
            let t0 = self.infer(m)?;
            let (base, _) = self.hsphere(t0).ok_or("internal: use₁")?;
            let (mut objs, c) = self.io(base)?;
            objs.push(c);
            let mut kk = vec![];
            for (nm, pt) in [("p", es[0].0), ("q", es[0].1)] {
                let x = self.at_slot(&objs, n as u32, m, pt)?;
                let t = self.infer(x)?;
                let y = g.v(self, nm, t);
                let t = self.eqv_ty(t, x, y);
                kk.push(g.v(self, &format!("k{}", nm), t));
            }
            let mi = if ps.is_empty() {
                let e = self.at_slot(&objs, n as u32, m, es[0].2)?;
                self.mv(e, kk[0], kk[1])?
            } else {
                self.gen_move_c(m, es[0].2, kk[0], kk[1])?
            };
            let t = self.infer(mi)?;
            let r = g.v(self, "r", t);
            let t = self.eqv_ty(t, mi, r);
            g.v(self, "kr", t);
            let mut from = None;
            let x = if k == l {
                let ev: Vec<TmId> = es.iter().map(|e| e.2).collect();
                let zs = self.cube_z(m, &ws[..n], &ws[n..], &ev)?;
                from = Some((zs[0], ev[..k - 1].iter().rev().copied().collect()));
                *zs.last().unwrap()
            } else {
                self.cyls(m, n, &es)?
            };
            let y = self.cyls(r, n, &es[1..])?;
            let s = self.cell_shape(low.l)?;
            let mut args = s.objs();
            args.extend(flat(&s.pairs));
            args.push(low.l);
            for _ in 0..k {
                args.extend([x0, x1, i]);
            }
            args.extend([low.p, low.k[0], low.q, low.k[1], low.r, low.k[2]]);
            out.push(Move { g, x, y, args, from });
            if low.levels.is_empty() {
                continue;
            }
            // r is L^{k−1}(θ) moved
            let mut g = Gen { vs: vec![] };
            let (lv, m, _) = self.mvd_ctx(&mut g, n + k - 1, n, low.levels.len())?;
            let t = self.infer(m)?;
            let s = self.shape3(t, None)?;
            let mut es = vec![];
            for j in 0..k - 1 {
                es.push(self.points(&mut g, s.ins[n + j], &format!("p{}", j)));
            }
            let mm = self.mvd(&lv, m)?;
            let (x, y) = (self.cyls(mm, n, &es)?, self.cyls(m, n, &es)?);
            let mut args = self.mvd_args(&low.levels, nm.cells[k - 1])?;
            for _ in 0..k - 1 {
                args.extend([x0, x1, i]);
            }
            out.push(Move { g, x, y, args, from: None });
        }
        Ok(out)
    }

    /// Inv(θ) for θ at any level ℓ ≥ k in the last gap of (W⃗ ▸ C), C with the
    /// grpd_k datum: use_k at level ℓ, derived from use_k at level k
    pub(crate) fn cube_inv(&mut self, th: TmId, k: usize) -> R<Pair> {
        let nm = self.cube_name(th)?;
        let l = nm.lows.len();
        let js = vec![nm.i[0]; l];
        let zs = self.cube_z(nm.cells[l], &nm.ws, &js, &vec![nm.i[3]; l])?;
        // zs[k − 1] is a cell of level k in the last gap
        let mut inv = if k == 1 { self.inv_coh(zs[0])? } else { self.curried_inv(&nm, zs[k - 1], k)? };
        for w in zs[k - 1..].windows(2) {
            inv = self.inv_with(w[1], w[0], inv)?;
        }
        let mut cur = *zs.last().unwrap();
        for (j, m) in self.cube_moves(&nm)?.into_iter().enumerate() {
            let key = format!("cube{}_{}_{}", nm.ws.len(), l, j);
            let s = match self.psn_moves.get(&key) {
                Some(s) => s.clone(),
                None => {
                    let s = self.sandwich(&m.g, m.x, m.y).map_err(|e| format!("move {} of the cube: {}", j, e))?;
                    self.psn_moves.insert(key, s.clone());
                    s
                }
            };
            inv = self.inv_sandwich(&s, &m.args, cur, inv)?;
            let all: Vec<TmId> = m.g.vs.iter().map(|&v| self.st.var(v)).collect();
            cur = self.at_sig(m.y, &all, &m.args);
            self.infer(cur)?;
        }
        if cur != th {
            return Err("internal: use₁: the way back does not end at the cell".into());
        }
        let (tc, td, a) = (self.infer(inv.0)?, self.infer(inv.1)?, self.coh_abs(inv.0)?);
        let (ty, s, t) = self.cell_of(th)?;
        let tt = self.infer(th)?;
        if tc != self.eqv_ty(ty, s, t) || td != self.eqv_ty(tt, a, th) {
            return Err("internal: use₁: the entries of Inv have the wrong type".into());
        }
        Ok(inv)
    }
}
