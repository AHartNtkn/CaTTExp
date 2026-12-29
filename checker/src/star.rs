//! Terms for the entries over ⋆ (sheet §§6, 7): coherences written with
//! named variables, pullbacks and lax commas, Fib(X), the transport r ▹ El,
//! and the types of the parts of an entry.
//!
//! The rules of sheet §6 mention these terms, so another checker must get the
//! same ones. They follow `rocq/Kernel/Limits.v`, `Cones.v` and
//! `Structures.v`; the comments there say what each is for. A map of total
//! objects has one source, so every map here is unary.

use crate::check::{Checker, R};
use crate::syntax::*;

/// The variables of a coherence that is being written, and its arguments
#[derive(Default)]
pub(crate) struct Gen {
    vs: Vec<VarId>,
    pub args: Vec<TmId>,
}

/// A cell between families, or a value over a cell of X: a cell t of type
/// `t_ty` between maps of total objects, and s : S[t], which says what t lies
/// over. S is a type with BVar(0, 0) for t.
#[derive(Clone, Debug)]
pub(crate) struct Pair {
    pub t_ty: TyId,
    pub s_ty: TyId,
    pub t: TmId,
    pub s: TmId,
}

/// The types and terms of a cone's entry n at σ, over a morphism from σ:
/// (1 ; σ_n)⟨h⟩, and the cell (1 ; σ_n)⟨h⟩ ≡ σ_n if the entry is a map
pub(crate) struct ConePart {
    b: BrepId,
    s: Vec<TmId>,
    c: TyId,
    pt: TmId,
    /// (1 ; σ_n)⟨1⟩ ≡ 1 ; σ_n
    pub carried_one: TmId,
    drop: Option<(TyId, TmId, TmId)>,
}

impl ConePart {
    /// (1 ; σ_n)⟨h⟩ for h : σ → τ over the entries before n
    pub fn carried(&self, ck: &mut Checker, tau: &[TmId], h: &[TmId]) -> TmId {
        ck.nat_at(self.b, self.c, &self.s, tau, h, self.pt)
    }
    pub fn drop(&self, ck: &mut Checker, tau: &[TmId], h: &[TmId]) -> TmId {
        let (dc, dp, _) = self.drop.expect("a map entry");
        ck.nat_at(self.b, dc, &self.s, tau, h, dp)
    }
    pub fn drop_val(&self) -> TmId {
        self.drop.expect("a map entry").1
    }
    pub fn drop_one(&self) -> TmId {
        self.drop.expect("a map entry").2
    }
}

impl Checker {
    // ---------- coherences ----------

    /// a new variable of the coherence, and the argument for it
    pub(crate) fn gv(&mut self, g: &mut Gen, ty: TyId, arg: TmId) -> TmId {
        let v = self.st.fresh_var(&format!("x{}", g.vs.len()), ty, Marks::default());
        g.vs.push(v);
        g.args.push(arg);
        self.st.var(v)
    }

    /// The coherence with the variables of `g`, of type `ty`, at the
    /// arguments. The entries are put in the order of a pasting context: a
    /// cell comes right after its target, and a chain begins at its start. `key` names the shape: the head is
    /// built once for each.
    pub(crate) fn gen_coh(&mut self, name: &str, key: String, g: Gen, ty: TyId) -> R<TmId> {
        let n = g.vs.len();
        let pos: std::collections::HashMap<VarId, usize> = g.vs.iter().enumerate().map(|(i, &v)| (v, i)).collect();
        let mut order: Vec<usize> = vec![];
        fn place(ck: &mut Checker, i: usize, g: &Gen, pos: &std::collections::HashMap<VarId, usize>, order: &mut Vec<usize>, busy: &mut Vec<usize>) {
            if order.contains(&i) || busy.contains(&i) {
                return;
            }
            busy.push(i);
            let ty = ck.st.vars[g.vs[i] as usize].ty;
            let at = |ck: &Checker, t: TmId| if let Tm::Var(v) = ck.st.tmd(t) { pos.get(v).copied() } else { None };
            let target = |ck: &Checker, i: usize| match ck.st.tyd(ck.st.vars[g.vs[i] as usize].ty) {
                Ty::Arr(_, _, t) | Ty::Eqv(_, _, t) | Ty::Gap(_, _, _, t) => at(ck, *t),
                _ => None,
            };
            let to = target(ck, i);
            let mut ds = vec![];
            ck.st.vars_in_ty(ty, &mut ds);
            let mut ds: Vec<usize> = ds.iter().filter_map(|v| pos.get(v).copied()).filter(|d| Some(*d) != to).collect();
            ds.sort_by_key(|&d| (std::cmp::Reverse(ck.st.ty_dim(ck.st.vars[g.vs[d] as usize].ty)), d));
            ds.dedup();
            // an end of another one of them comes with it
            let mut below = vec![];
            for &d in ds.iter().chain(&to) {
                ck.st.vars_in_ty(ck.st.vars[g.vs[d] as usize].ty, &mut below);
            }
            ds.retain(|&d| !below.contains(&g.vs[d]));
            for d in ds {
                // a chain of cells from its start: first a cell into d
                for j in 0..g.vs.len() {
                    if target(ck, j) == Some(d) {
                        place(ck, j, g, pos, order, busy);
                    }
                }
                place(ck, d, g, pos, order, busy);
            }
            if let Some(t) = to {
                place(ck, t, g, pos, order, busy);
            }
            order.push(i);
        }
        let star = self.st.star;
        // the cells of the highest dimension first: they place their ends
        let mut cells: Vec<usize> = (0..n).filter(|&i| self.st.vars[g.vs[i] as usize].ty != star).collect();
        cells.sort_by_key(|&i| std::cmp::Reverse(self.st.ty_dim(self.st.vars[g.vs[i] as usize].ty)));
        for i in cells {
            place(self, i, &g, &pos, &mut order, &mut vec![]);
        }
        for i in 0..n {
            if !order.contains(&i) {
                order.push(i);
            }
        }
        let map: std::collections::HashMap<VarId, TmId> = order.iter().enumerate().map(|(k, &i)| (g.vs[i], self.st.lvl(k as u32))).collect();
        let mut memo = std::collections::HashMap::new();
        let mut es = vec![];
        for &i in &order {
            let t = self.st.vars[g.vs[i] as usize].ty;
            es.push(Entry { ty: self.st.subst_ty(t, &map, &mut memo), marks: Marks::default() });
        }
        let lty = self.st.subst_ty(ty, &map, &mut memo);
        let h = self.mk_head(es, lty, name);
        self.check_head(h).map_err(|e| format!("internal: the coherence {}: {}", key, e))?;
        self.star_heads.insert(key, (h, order.clone()));
        let args = order.iter().map(|&i| g.args[i]).collect();
        let t = self.st.tm(Tm::Coh(h, args));
        self.infer(t)?;
        Ok(t)
    }

    /// the coherence of the shape `key` at the arguments, if it is built
    pub(crate) fn known(&mut self, key: &str, args: &[TmId]) -> R<Option<TmId>> {
        let Some((h, order)) = self.star_heads.get(key).cloned() else { return Ok(None) };
        let a = order.iter().map(|&i| args[i]).collect();
        let t = self.st.tm(Tm::Coh(h, a));
        self.infer(t)?;
        Ok(Some(t))
    }

    /// A coherence whose variables are the arguments given with their types;
    /// `f` gives the type of the variable i over the earlier ones, and at the
    /// last index the type of the coherence.
    pub(crate) fn coh_with(&mut self, name: &str, key: String, args: &[TmId], f: &mut dyn FnMut(&mut Checker, &[TmId], usize) -> R<TyId>) -> R<TmId> {
        if let Some(t) = self.known(&key, args)? {
            return Ok(t);
        }
        let mut g = Gen::default();
        let mut ts = vec![];
        for (i, &a) in args.iter().enumerate() {
            let ty = f(self, &ts, i)?;
            ts.push(self.gv(&mut g, ty, a));
        }
        let ty = f(self, &ts, args.len())?;
        self.gen_coh(name, key, g, ty)
    }

    pub(crate) fn mapt(&mut self, x: TmId, y: TmId) -> TyId {
        let s = self.st.star;
        self.st.arr(s, x, y)
    }
    pub(crate) fn eqt(&mut self, a: TyId, x: TmId, y: TmId) -> TyId {
        self.st.ty(Ty::Eqv(a, x, y))
    }
    /// f ≡ g between maps
    pub(crate) fn eqm(&mut self, x: TmId, y: TmId, f: TmId, g: TmId) -> TyId {
        let a = self.mapt(x, y);
        self.eqt(a, f, g)
    }

    /// The shape of a type of cells between maps with one source: "m" for
    /// the maps, then a letter for each level
    pub(crate) fn shape(&self, t: TyId) -> R<String> {
        Ok(match self.st.tyd(t).clone() {
            Ty::Star => "o".into(),
            Ty::Arr(b, _, _) if b == self.st.star => "m".into(),
            Ty::Arr(b, _, _) => self.shape(b)? + "a",
            Ty::Eqv(b, _, _) => self.shape(b)? + "e",
            Ty::Gap(g, b, _, _) => format!("{}g{}", self.shape(b)?, g),
            Ty::Multi(..) => return Err("internal: a type of multimaps".into()),
        })
    }

    /// The generic type of the shape of t, over new variables. If `flat` is
    /// set all cells stand in the last gap. `ends`: the source and the
    /// target of its maps, if they are variables already.
    pub(crate) fn like(&mut self, g: &mut Gen, t: TyId, flat: bool, ends: Option<(TmId, TmId)>) -> R<TyId> {
        let star = self.st.star;
        Ok(match self.st.tyd(t).clone() {
            Ty::Star => star,
            Ty::Arr(b, x, y) if b == star => {
                let (x2, y2) = match ends {
                    Some(e) => e,
                    None => (self.gv(g, star, x), self.gv(g, star, y)),
                };
                self.mapt(x2, y2)
            }
            Ty::Arr(b, x, y) => {
                let b2 = self.like(g, b, flat, ends)?;
                let (x2, y2) = (self.gv(g, b2, x), self.gv(g, b2, y));
                self.st.arr(b2, x2, y2)
            }
            Ty::Gap(k, b, x, y) => {
                let b2 = self.like(g, b, flat, ends)?;
                let (x2, y2) = (self.gv(g, b2, x), self.gv(g, b2, y));
                if flat { self.st.arr(b2, x2, y2) } else { self.st.ty(Ty::Gap(k, b2, x2, y2)) }
            }
            Ty::Eqv(b, x, y) => {
                let b2 = self.like(g, b, flat, ends)?;
                let (x2, y2) = (self.gv(g, b2, x), self.gv(g, b2, y));
                self.eqt(b2, x2, y2)
            }
            Ty::Multi(..) => return Err("internal: a type of multimaps".into()),
        })
    }

    /// A composite of cells ≡ between points x₀, …, xₙ of one type: cs lists
    /// (i, j, c) with c : xᵢ ≡ xⱼ, and the result is xᵢ ≡ xⱼ for the last two
    pub(crate) fn glue(&mut self, t: TyId, xs: &[TmId], cs: &[(usize, usize, TmId)], i: usize, j: usize) -> R<TmId> {
        let flat = self.shape(t)?.replace("g0", "a");
        let key = format!("glue {} {} {:?} {} {}", flat, xs.len(), cs.iter().map(|c| (c.0, c.1)).collect::<Vec<_>>(), i, j);
        let mut g = Gen::default();
        let t2 = self.like(&mut g, t, true, None)?;
        let mut ps = vec![];
        for &x in xs {
            ps.push(self.gv(&mut g, t2, x));
        }
        for &(a, b, c) in cs {
            let ty = self.eqt(t2, ps[a], ps[b]);
            self.gv(&mut g, ty, c);
        }
        if let Some(r) = self.known(&key, &g.args)? {
            return Ok(r);
        }
        let ty = self.eqt(t2, ps[i], ps[j]);
        self.gen_coh("glue", key, g, ty)
    }

    /// x whiskered by a map f, on the left (f before x) or on the right, for
    /// x a map or a cell of any shape between maps with one source
    pub(crate) fn whisk1(&mut self, x: TmId, f: TmId, left: bool) -> R<TmId> {
        let star = self.st.star;
        let tx = self.infer(x)?;
        let sh = self.shape(tx)?;
        if sh == "m" {
            return if left { self.comp(f, x) } else { self.comp(x, f) };
        }
        if !sh.contains('e') {
            // the cells are written in the last gap, and take that of x
            let (b, u, v) = self.cell_parts(tx, "whiskering")?;
            if self.shape(b)? != "m" {
                return self.whisk_low(star, f, x, left);
            }
            let ((p, q), (y, z)) = (self.ends(u)?, self.ends(f)?);
            let (h, a) = if left { ("whiskL", vec![y, p, f, q, u, v, x]) } else { ("whiskR", vec![p, q, u, v, x, z, f]) };
            let r = self.st.tm(Tm::Coh(self.canon[h], a));
            self.infer(r)?;
            return Ok(r);
        }
        let key = format!("whisk≡ {} {}", sh, left);
        let tf = self.infer(f)?;
        let (_, a, b) = self.arr_parts(tf, "whiskering")?;
        let mut g = Gen::default();
        let mut base = tx;
        while let Ty::Arr(c, ..) | Ty::Eqv(c, ..) | Ty::Gap(_, c, ..) = self.st.tyd(base).clone() {
            if c == star {
                break;
            }
            base = c;
        }
        let (_, p, q) = self.arr_parts(base, "whiskering")?;
        let (x2, t2, f2);
        if left {
            let (w2, p2) = (self.gv(&mut g, star, a), self.gv(&mut g, star, p));
            let ft = self.mapt(w2, p2);
            f2 = self.gv(&mut g, ft, f);
            let q2 = self.gv(&mut g, star, q);
            t2 = self.like(&mut g, tx, false, Some((p2, q2)))?;
            x2 = self.gv(&mut g, t2, x);
        } else {
            let (p2, q2) = (self.gv(&mut g, star, p), self.gv(&mut g, star, q));
            t2 = self.like(&mut g, tx, false, Some((p2, q2)))?;
            x2 = self.gv(&mut g, t2, x);
            let z2 = self.gv(&mut g, star, b);
            let ft = self.mapt(q2, z2);
            f2 = self.gv(&mut g, ft, f);
        }
        let _ = x2;
        if let Some(r) = self.known(&key, &g.args)? {
            return Ok(r);
        }
        let ty = self.whisk1_ty(t2, f2, left)?;
        self.gen_coh("whisk≡", key, g, ty)
    }

    fn whisk1_ty(&mut self, t: TyId, f: TmId, left: bool) -> R<TyId> {
        let star = self.st.star;
        let (b, x, y) = match self.st.tyd(t).clone() {
            Ty::Arr(b, x, y) if b == star => {
                let tf = self.infer(f)?;
                let (_, a, c) = self.arr_parts(tf, "whiskering")?;
                return Ok(if left { self.mapt(a, y) } else { self.mapt(x, c) });
            }
            Ty::Arr(b, x, y) | Ty::Eqv(b, x, y) | Ty::Gap(_, b, x, y) => (b, x, y),
            _ => return Err("internal: whiskering".into()),
        };
        let b2 = self.whisk1_ty(b, f, left)?;
        let (x2, y2) = (self.whisk1(x, f, left)?, self.whisk1(y, f, left)?);
        Ok(match self.st.tyd(t).clone() {
            Ty::Eqv(..) => self.eqt(b2, x2, y2),
            Ty::Gap(g, ..) => self.st.ty(Ty::Gap(g, b2, x2, y2)),
            _ => self.st.arr(b2, x2, y2),
        })
    }

    /// 1 ; f ≡ f
    pub(crate) fn unit_l(&mut self, f: TmId) -> R<TmId> {
        let (x, z) = self.ends(f)?;
        self.coh_with("unitl≡", "unitl".into(), &[x, z, f], &mut |ck, v, i| {
            Ok(match i {
                0 | 1 => ck.st.star,
                2 => ck.mapt(v[0], v[1]),
                _ => {
                    let one = ck.id(v[0])?;
                    let l = ck.comp(one, v[2])?;
                    ck.eqm(v[0], v[1], l, v[2])
                }
            })
        })
    }

    /// f ; 1 ≡ f
    pub(crate) fn unit_r(&mut self, f: TmId) -> R<TmId> {
        let (x, z) = self.ends(f)?;
        self.coh_with("unitr≡", "unitr".into(), &[x, z, f], &mut |ck, v, i| {
            Ok(match i {
                0 | 1 => ck.st.star,
                2 => ck.mapt(v[0], v[1]),
                _ => {
                    let one = ck.id(v[1])?;
                    let l = ck.comp(v[2], one)?;
                    ck.eqm(v[0], v[1], l, v[2])
                }
            })
        })
    }

    /// the source and the target of a map
    pub(crate) fn ends(&mut self, f: TmId) -> R<(TmId, TmId)> {
        let t = self.infer(f)?;
        match self.st.tyd(t).clone() {
            Ty::Arr(s, x, y) if s == self.st.star => Ok((x, y)),
            _ => Err(format!("{} is not a map between objects", self.pp(f))),
        }
    }

    /// |c| in the gap of the side
    fn abs_side(&mut self, v: Vs, c: TmId) -> R<TmId> {
        if !v.before {
            return self.coh_abs(c);
        }
        let tc = self.infer(c)?;
        let Ty::Eqv(b, f, g) = self.st.tyd(tc).clone() else { return Err("internal: |c|".into()) };
        let (_, x, z) = self.arr_parts(b, "|c|")?;
        self.coh_with("abs", "abs before".into(), &[x, z, f, g, c], &mut |ck, w, i| {
            Ok(match i {
                0 | 1 => ck.st.star,
                2 | 3 => ck.mapt(w[0], w[1]),
                4 => ck.eqm(w[0], w[1], w[2], w[3]),
                _ => ck.cell_t(v, w[0], w[1], w[2], w[3]),
            })
        })
    }

    // ---------- contraction at (≡), and (con) at (mor) ----------

    /// (con) at (≡): C over (y, c : u ≡ y), or (y, c : y ≡ u) if `flip`
    pub(crate) fn con_pt(&mut self, flip: bool, u: TmId, c_ty: TyId, p: TmId, y: TmId, c: TmId) -> R<TmId> {
        let t = self.st.tm(Tm::Res(ResK::Pt(flip, c_ty), vec![u, p, y, c]));
        self.infer(t)?;
        Ok(t)
    }
    pub(crate) fn conb_pt(&mut self, flip: bool, u: TmId, c_ty: TyId, p: TmId) -> R<TmId> {
        let t = self.st.tm(Tm::Res(ResK::PtB(flip, c_ty), vec![u, p]));
        self.infer(t)?;
        Ok(t)
    }

    /// C, displayed over (y, c) as the telescope of (≡) has them
    pub(crate) fn over_pt(&mut self, flip: bool, u: TmId, f: &mut dyn FnMut(&mut Checker, TmId, TmId) -> R<TyId>) -> R<TyId> {
        let tu = self.infer(u)?;
        let y = self.st.fresh_var("y", tu, Marks::default());
        let yt = self.st.var(y);
        let tc = if flip { self.eqt(tu, yt, u) } else { self.eqt(tu, u, yt) };
        let c = self.st.fresh_var("c", tc, Marks::default());
        let ct = self.st.var(c);
        let r = f(self, yt, ct)?;
        Ok(self.st.close_ty(r, &[y, c]))
    }

    /// The rows of (con) and (con-β) at (≡), sheet §4
    pub(crate) fn infer_pt(&mut self, flip: bool, c_ty: TyId, a: &[TmId], beta: bool) -> R<TyId> {
        if a.len() != if beta { 2 } else { 4 } {
            return Err("(con) at (≡) takes u, p, y, c".into());
        }
        let (u, p) = (a[0], a[1]);
        self.infer(u)?;
        if !self.pt_ok.contains(&(flip, c_ty, u)) {
            let tu = self.infer(u)?;
            let y = self.st.fresh_var("y", tu, Marks::default());
            let yt = self.st.var(y);
            let tc = if flip { self.eqt(tu, yt, u) } else { self.eqt(tu, u, yt) };
            self.check_ty(tc)?;
            let c = self.st.fresh_var("c", tc, Marks::default());
            let ct = self.st.var(c);
            let g = self.st.open_ty(c_ty, &[yt, ct]);
            if g == self.st.star {
                return Err("(con) at (≡): C is a type of cells".into());
            }
            self.check_ty(g).map_err(|e| format!("(con) at (≡): C is not a type over (y, c): {}", e))?;
            self.pt_ok.insert((flip, c_ty, u));
        }
        let r = self.refl(u)?;
        let at = self.st.open_ty(c_ty, &[u, r]);
        let tp = self.infer(p)?;
        if tp != at {
            return Err(format!("(con) at (≡): p = {} has type {}, expected {}", self.pp(p), self.pp_ty(tp), self.pp_ty(at)));
        }
        if beta {
            let l = self.st.tm(Tm::Res(ResK::Pt(flip, c_ty), vec![u, p, u, r]));
            return Ok(self.eqt(at, l, p));
        }
        let (y, c) = (a[2], a[3]);
        let tu = self.infer(u)?;
        let want = if flip { self.eqt(tu, y, u) } else { self.eqt(tu, u, y) };
        let tc = self.infer(c)?;
        if tc != want || self.infer(y)? != tu {
            return Err(format!("(con) at (≡): c = {} has type {}, expected {}", self.pp(c), self.pp_ty(tc), self.pp_ty(want)));
        }
        Ok(self.st.open_ty(c_ty, &[y, c]))
    }

    pub(crate) fn nat_at(&mut self, b: BrepId, c: TyId, s: &[TmId], tau: &[TmId], h: &[TmId], p: TmId) -> TmId {
        let a = [s, tau, h, &[p]].concat();
        self.st.tm(Tm::Sg(SgK::Nat(c), b, a))
    }

    /// F[u] ≡ F[y] from c : u ≡ y, or from c : y ≡ u if `flip`
    pub(crate) fn cong1(&mut self, flip: bool, u: TmId, y: TmId, c: TmId, f: &mut dyn FnMut(&mut Checker, TmId) -> R<TmId>) -> R<TmId> {
        let fu = f(self, u)?;
        let ct = self.over_pt(flip, u, &mut |ck, y, _| {
            let fy = f(ck, y)?;
            let t = ck.infer(fu)?;
            Ok(ck.eqt(t, fu, fy))
        })?;
        let p = self.refl(fu)?;
        self.con_pt(flip, u, ct, p, y, c)
    }

    // ---------- last structures that §7 names ----------

    /// The last signature with an apex W and the entries that `f` gives; it is
    /// built once for each name and arguments
    fn cone_sig(&mut self, name: &'static str, vs: Option<Vs>, args: &[TmId], names: &[&str], f: &mut dyn FnMut(&mut Checker, &[TmId], usize) -> R<TyId>) -> R<BrepId> {
        let key = (name, vs, args.to_vec());
        if let Some(&b) = self.star_sigs.get(&key) {
            return Ok(b);
        }
        let (mut vars, mut ts, mut es): (Vec<VarId>, Vec<TmId>, Vec<Entry>) = (vec![], vec![], vec![]);
        for (i, n) in names.iter().enumerate() {
            let ty = if i == 0 { self.st.star } else { f(self, &ts, i)? };
            es.push(Entry { ty: self.st.close_ty(ty, &vars), marks: Marks::default() });
            let v = self.st.fresh_var(n, ty, Marks::default());
            vars.push(v);
            ts.push(self.st.var(v));
        }
        let b = self.sig_mk(true, es);
        self.st.brep_names.entry(b).or_insert(names.iter().map(|s| s.to_string()).collect());
        self.star_sigs.insert(key, b);
        Ok(b)
    }

    /// the part j of the universal structure of a last signature
    pub(crate) fn uni(&mut self, b: BrepId, j: u32) -> TmId {
        let k = if j == 0 { SgK::Car(0) } else { SgK::Up(j) };
        self.st.tm(Tm::Sg(k, b, vec![]))
    }
    pub(crate) fn lft(&mut self, b: BrepId, s: Vec<TmId>, j: u32) -> TmId {
        self.st.tm(Tm::Sg(SgK::Lift(j), b, s))
    }

    /// E ×_X S for p : E → X and f : S → X: the cone (W, W → E, W → S, a cell)
    pub(crate) fn pull_sg(&mut self, p: TmId, f: TmId) -> R<BrepId> {
        let ((e, x), (s, x2)) = (self.ends(p)?, self.ends(f)?);
        if x != x2 {
            return Err(format!("a pullback of {} along {}: they have different targets", self.pp(p), self.pp(f)));
        }
        self.cone_sig("pull", None, &[p, f], &["W", "e", "s", "i"], &mut |ck, v, i| {
            Ok(match i {
                1 => ck.mapt(v[0], e),
                2 => ck.mapt(v[0], s),
                _ => {
                    let (a, b) = (ck.comp(v[1], p)?, ck.comp(v[2], f)?);
                    ck.eqm(v[0], x, a, b)
                }
            })
        })
    }
    pub(crate) fn pull(&mut self, p: TmId, f: TmId) -> R<TmId> {
        let b = self.pull_sg(p, f)?;
        Ok(self.uni(b, 0))
    }

    /// t → u in the gap of the side
    pub(crate) fn cell_t(&mut self, v: Vs, w: TmId, z: TmId, t: TmId, u: TmId) -> TyId {
        let m = self.mapt(w, z);
        if v.before { self.st.ty(Ty::Gap(0, m, t, u)) } else { self.st.arr(m, t, u) }
    }
    /// t → u for cocartesian families and u → t for cartesian ones
    pub(crate) fn arrv(&mut self, v: Vs, w: TmId, z: TmId, t: TmId, u: TmId) -> TyId {
        if v.cart { self.cell_t(v, w, z, u, t) } else { self.cell_t(v, w, z, t, u) }
    }
    /// the composite of two such cells
    fn thenv(&mut self, v: Vs, a: TmId, b: TmId) -> R<TmId> {
        if v.cart { self.hcomp(b, a) } else { self.hcomp(a, b) }
    }

    /// The lax comma T E: a point e with an arrow p(e) → x, or x → p(e)
    pub(crate) fn comma_sg(&mut self, v: Vs, p: TmId) -> R<BrepId> {
        let (e, x) = self.ends(p)?;
        self.cone_sig("comma", Some(v), &[p], &["W", "e", "x", "f"], &mut |ck, w, i| {
            Ok(match i {
                1 => ck.mapt(w[0], e),
                2 => ck.mapt(w[0], x),
                _ => {
                    let ep = ck.comp(w[1], p)?;
                    ck.arrv(v, w[0], x, ep, w[2])
                }
            })
        })
    }

    /// L(u′) of §7 for u′ : T → E: t, e and w : t ; u′ → e
    fn l_sg(&mut self, v: Vs, u: TmId) -> R<BrepId> {
        let (t, e) = self.ends(u)?;
        self.cone_sig("L", Some(v), &[u], &["W", "t", "e", "w"], &mut |ck, w, i| {
            Ok(match i {
                1 => ck.mapt(w[0], t),
                2 => ck.mapt(w[0], e),
                _ => {
                    let tu = ck.comp(w[1], u)?;
                    ck.arrv(v, w[0], e, tu, w[2])
                }
            })
        })
    }

    /// R(a) of §7 for a : u → u′ (u′ → u for cartesian families)
    fn r_sg(&mut self, v: Vs, p: TmId, u: TmId, u2: TmId, a: TmId) -> R<BrepId> {
        let ((t, e), (_, x)) = (self.ends(u)?, self.ends(p)?);
        self.cone_sig("R", Some(v), &[p, u, u2, a], &["W", "t", "e", "m", "k", "r"], &mut |ck, w, i| {
            Ok(match i {
                1 => ck.mapt(w[0], t),
                2 => ck.mapt(w[0], e),
                3 => {
                    let tu = ck.comp(w[1], u)?;
                    ck.arrv(v, w[0], e, tu, w[2])
                }
                4 => {
                    let tu = ck.comp(w[1], u2)?;
                    let (l, r) = (ck.comp(tu, p)?, ck.comp(w[2], p)?);
                    ck.arrv(v, w[0], x, l, r)
                }
                _ => {
                    let ta = ck.whisk1(a, w[1], true)?;
                    let (mp, tap) = (ck.whisk1(w[3], p, false)?, ck.whisk1(ta, p, false)?);
                    let c = ck.thenv(v, tap, w[4])?;
                    let t = ck.infer(mp)?;
                    ck.eqt(t, mp, c)
                }
            })
        })
    }

    /// (x ; y) ▹ p ≡ (x ▹ p) ; (y ▹ p) for x : g₀ → g₁ and y : g₁ → g₂
    #[allow(clippy::too_many_arguments)]
    fn distr(&mut self, v: Vs, g0: TmId, g1: TmId, x: TmId, g2: TmId, y: TmId, p: TmId) -> R<TmId> {
        let ((a, b), (_, z)) = (self.ends(g0)?, self.ends(p)?);
        self.coh_with("distr", format!("distr {:?}", v), &[a, b, g0, g1, x, g2, y, z, p], &mut |ck, w, i| {
            Ok(match i {
                0 | 1 | 7 => ck.st.star,
                2 | 3 | 5 => ck.mapt(w[0], w[1]),
                4 => ck.arrv(v, w[0], w[1], w[2], w[3]),
                6 => ck.arrv(v, w[0], w[1], w[3], w[5]),
                8 => ck.mapt(w[1], w[7]),
                _ => {
                    let xy = ck.thenv(v, w[4], w[6])?;
                    let l = ck.whisk1(xy, w[8], false)?;
                    let (xp, yp) = (ck.whisk1(w[4], w[8], false)?, ck.whisk1(w[6], w[8], false)?);
                    let r = ck.thenv(v, xp, yp)?;
                    let t = ck.infer(l)?;
                    ck.eqt(t, l, r)
                }
            })
        })
    }

    /// χ(a) : L(u′) → R(a), with L(u′) and R(a)
    pub(crate) fn chi(&mut self, v: Vs, p: TmId, u: TmId, u2: TmId, a: TmId) -> R<(TmId, TmId, TmId)> {
        let l = self.l_sg(v, u2)?;
        let r = self.r_sg(v, p, u, u2, a)?;
        let g: Vec<TmId> = (0..4).map(|i| self.uni(l, i)).collect();
        let (tu, tu2) = (self.comp(g[1], u)?, self.comp(g[1], u2)?);
        let ta = self.whisk1(a, g[1], true)?;
        let m = self.thenv(v, ta, g[3])?;
        let k = self.whisk1(g[3], p, false)?;
        let d = self.distr(v, tu, tu2, ta, g[2], g[3], p)?;
        let x = self.lft(r, vec![g[0], g[1], g[2], m, k, d], 0);
        self.infer(x)?;
        Ok((x, g[0], self.uni(r, 0)))
    }

    /// The two types of Inv(t) for a map t: c : X ≡ Y and |c| ≡ t
    pub(crate) fn inv1(&mut self, x: TmId, y: TmId) -> TyId {
        let s = self.st.star;
        self.eqt(s, x, y)
    }
    pub(crate) fn inv2(&mut self, x: TmId, y: TmId, t: TmId, c: TmId) -> R<TyId> {
        let tc = self.inv1(x, y);
        let a = self.coh_abs_at(c, tc)?;
        Ok(self.eqm(x, y, a, t))
    }

    /// The type of the part i of Fib(X) over the parts before it (§7)
    pub(crate) fn fib_ty(&mut self, v: Vs, x: TmId, g: &[TmId], i: usize) -> R<TyId> {
        if i == 0 {
            return Ok(self.st.star);
        }
        let e = g[0];
        if i == 1 {
            return Ok(self.mapt(e, x));
        }
        let p = g[1];
        let q = self.comma_sg(v, p)?;
        let (t, pr, cod, phi) = (self.uni(q, 0), self.uni(q, 1), self.uni(q, 2), self.uni(q, 3));
        Ok(match i {
            2 => self.mapt(t, e),
            3 => {
                let a = self.comp(g[2], p)?;
                self.eqm(t, x, a, cod)
            }
            4 => self.arrv(v, t, e, pr, g[2]),
            5 => {
                let l = self.whisk1(g[4], p, false)?;
                let o = self.abs_side(v, g[3])?;
                let (a, b) = if v.cart { (self.hcomp(o, phi)?, l) } else { (self.hcomp(l, o)?, phi) };
                let ty = self.infer(a)?;
                self.eqt(ty, a, b)
            }
            6 => {
                let (_, l, r) = self.chi(v, p, pr, g[2], g[4])?;
                self.inv1(l, r)
            }
            7 => {
                let (c, l, r) = self.chi(v, p, pr, g[2], g[4])?;
                self.inv2(l, r, c, g[6])?
            }
            _ => return Err("internal: Fib(X) has eight entries".into()),
        })
    }

    // ---------- cones: the cells of a lift as they are used ----------

    /// the entry n of a cone (every source is the apex) at σ
    pub(crate) fn cone_part(&mut self, b: BrepId, sg: &[TmId], n: usize) -> R<ConePart> {
        let (SgK::Nat(c), _) = self.sig_cty(b, sg, n)? else { return Err("internal: an entry of a cone at a type between families".into()) };
        let bn = self.sig_prefix(b, n)?;
        let one = self.id(sg[0])?;
        let pt = self.whisk1(sg[n], one, true)?;
        let s = sg[..n].to_vec();
        let conb = |ck: &mut Checker, c: TyId, p: TmId| -> R<TmId> {
            let t = ck.st.tm(Tm::Sg(SgK::NatB(c), bn, [&s[..], &[p]].concat()));
            ck.infer(t)?;
            Ok(t)
        };
        let carried_one = conb(self, c, pt)?;
        let tx = self.infer(sg[n])?;
        let mut part = ConePart { b: bn, s: s.clone(), c, pt, carried_one, drop: None };
        if self.op_parts(tx).is_some() {
            let (vs, tt) = self.sig_generic(b, sg, n)?;
            let ht: Vec<TmId> = vs[n..].iter().map(|&v| self.st.var(v)).collect();
            let g = part.carried(self, &tt, &ht);
            let dc = self.eqt(tx, g, sg[n]);
            let dc = self.st.close_ty(dc, &vs);
            let ones = self.sig_id_upto(b, sg, n)?;
            let q = part.carried(self, &s, &ones);
            let u = self.unit_l(sg[n])?;
            let dp = self.glue(tx, &[q, pt, sg[n]], &[(0, 1, carried_one), (1, 2, u)], 0, 2)?;
            let d1 = conb(self, dc, dp)?;
            part.drop = Some((dc, dp, d1));
        }
        Ok(part)
    }

    /// [σ] ; υ_n ≡ σ_n at a map entry n of a cone
    pub(crate) fn cone_beta1(&mut self, b: BrepId, sg: &[TmId], n: usize) -> R<TmId> {
        let part = self.cone_part(b, sg, n)?;
        let l: Vec<TmId> = (0..n as u32).map(|i| self.lft(b, sg.to_vec(), i)).collect();
        let u: Vec<TmId> = (0..n as u32).map(|i| self.uni(b, i)).collect();
        let c = part.carried(self, &u, &l);
        let un = self.uni(b, n as u32);
        let m = self.comp(l[0], un)?;
        let ln = self.lft(b, sg.to_vec(), n as u32);
        let d = part.drop(self, &u, &l);
        let t = self.infer(sg[n])?;
        self.glue(t, &[c, m, sg[n]], &[(0, 1, ln), (0, 2, d)], 1, 2)
    }

    // ---------- pairs, and the transport r ▹ El ----------

    /// s moved along o : t ≡ t′
    pub(crate) fn moved(&mut self, a: &Pair, t2: TmId, o: TmId) -> R<TmId> {
        self.con_pt(false, a.t, a.s_ty, a.s, t2, o)
    }
    pub(crate) fn eq_fst(&mut self, a: &Pair, b: &Pair) -> TyId {
        self.eqt(a.t_ty, a.t, b.t)
    }
    pub(crate) fn eq_snd(&mut self, a: &Pair, b: &Pair, o: TmId) -> R<TyId> {
        let m = self.moved(a, b.t, o)?;
        let t = self.st.open_ty(b.s_ty, &[b.t]);
        Ok(self.eqt(t, m, b.s))
    }
    /// the second type over the first part
    fn eq_snd_over(&mut self, a: &Pair, b: &Pair) -> R<TyId> {
        let t = self.eq_fst(a, b);
        let v = self.st.fresh_var("o", t, Marks::default());
        let vt = self.st.var(v);
        let r = self.eq_snd(a, b, vt)?;
        Ok(self.st.close_ty(r, &[v]))
    }

    /// The transport along r : u → w (or ≡) between maps S → X: the map
    /// S ×_u E → E to the end of the chosen arrow over r, over w. For a
    /// cartesian family r goes from w to u.
    fn comma_pair(&mut self, v: Vs, g: &[TmId], eq: bool, u: TmId, w: TmId, r: TmId) -> R<Pair> {
        let (e, p) = (g[0], g[1]);
        let ((s, x), _) = (self.ends(u)?, ());
        let b = self.pull_sg(p, u)?;
        let (pb, ep, sp, i) = (self.uni(b, 0), self.uni(b, 1), self.uni(b, 2), self.uni(b, 3));
        let epp = self.comp(ep, p)?;
        let phi = self.coh_with("over", format!("over {:?} {}", v, eq), &[pb, s, x, sp, epp, u, w, i, r], &mut |ck, l, i| {
            Ok(match i {
                0..=2 => ck.st.star,
                3 => ck.mapt(l[0], l[1]),
                4 => ck.mapt(l[0], l[2]),
                5 | 6 => ck.mapt(l[1], l[2]),
                7 => {
                    let su = ck.comp(l[3], l[5])?;
                    ck.eqm(l[0], l[2], l[4], su)
                }
                8 if eq && v.cart => ck.eqm(l[1], l[2], l[6], l[5]),
                8 if eq => ck.eqm(l[1], l[2], l[5], l[6]),
                8 => ck.arrv(v, l[1], l[2], l[5], l[6]),
                _ => {
                    let sw = ck.comp(l[3], l[6])?;
                    ck.arrv(v, l[0], l[2], l[4], sw)
                }
            })
        })?;
        let q = self.comma_sg(v, p)?;
        let f = self.comp(sp, w)?;
        let sg = vec![pb, ep, f, phi];
        let tau = self.lft(q, sg.clone(), 0);
        let t = self.comp(tau, g[2])?;
        let t_ty = self.mapt(pb, e);
        let y = self.st.fresh_var("y", t_ty, Marks::default());
        let yt = self.st.var(y);
        let yp = self.comp(yt, p)?;
        let s_ty = self.eqm(pb, x, yp, f);
        let s_ty = self.st.close_ty(s_ty, &[y]);
        let (q0, q2) = (self.uni(q, 0), self.uni(q, 2));
        let cb = self.cone_beta1(q, &sg, 2)?;
        let cell = self.coh_with("over'", "over'".into(), &[pb, q0, e, x, tau, g[2], p, q2, f, g[3], cb], &mut |ck, l, i| {
            Ok(match i {
                0..=3 => ck.st.star,
                4 => ck.mapt(l[0], l[1]),
                5 => ck.mapt(l[1], l[2]),
                6 => ck.mapt(l[2], l[3]),
                7 => ck.mapt(l[1], l[3]),
                8 => ck.mapt(l[0], l[3]),
                9 => {
                    let a = ck.comp(l[5], l[6])?;
                    ck.eqm(l[1], l[3], a, l[7])
                }
                10 => {
                    let a = ck.comp(l[4], l[7])?;
                    ck.eqm(l[0], l[3], a, l[8])
                }
                _ => {
                    let a = ck.comp(l[4], l[5])?;
                    let a = ck.comp(a, l[6])?;
                    ck.eqm(l[0], l[3], a, l[8])
                }
            })
        })?;
        Ok(Pair { t_ty, s_ty, t, s: cell })
    }

    /// r ▹ El for a cell r of any dimension between maps S → X
    pub(crate) fn transport(&mut self, v: Vs, g: &[TmId], r: TmId) -> R<Pair> {
        let tr = self.infer(r)?;
        self.transport_at(v, g, tr, r)
    }

    fn transport_at(&mut self, v: Vs, g: &[TmId], tr: TyId, r: TmId) -> R<Pair> {
        let (b, x, y, eq) = match self.st.tyd(tr).clone() {
            Ty::Eqv(b, x, y) => (b, x, y, true),
            Ty::Arr(b, x, y) | Ty::Gap(_, b, x, y) => (b, x, y, false),
            _ => return Err("the transport is along a cell between maps".into()),
        };
        if self.op_parts(b).is_some() {
            return if v.cart { self.comma_pair(v, g, eq, y, x, r) } else { self.comma_pair(v, g, eq, x, y, r) };
        }
        if !eq {
            return Err("a directed cell over ⋆ goes between maps; a cell between cells is a ≡".into());
        }
        let ta = self.transport_at(v, g, b, x)?;
        let tb = self.transport_at(v, g, b, y)?;
        let t = ta.t_ty;
        let rho = self.refl(ta.t)?;
        let t_ty = self.eq_fst(&ta, &tb);
        let s_ty = self.eq_snd_over(&ta, &tb)?;
        // over (y : A, c : x ≡ y)
        let c = self.over_pt(false, x, &mut |ck, y, _| {
            let ty = ck.transport_at(v, g, b, y)?;
            Ok(ck.eqt(t, ta.t, ty.t))
        })?;
        let first = self.con_pt(false, x, c, rho, y, r)?;
        let d = self.over_pt(false, x, &mut |ck, y, k| {
            let ty = ck.transport_at(v, g, b, y)?;
            let o = ck.con_pt(false, x, c, rho, y, k)?;
            ck.eq_snd(&ta, &ty, o)
        })?;
        // at the point the cell to move along is con(ρ)[x, refl], which is
        // ≡ ρ, and moving along ρ does nothing
        let rx = self.refl(x)?;
        let at = self.con_pt(false, x, c, rho, x, rx)?;
        let sa = self.st.open_ty(ta.s_ty, &[ta.t]);
        let e = self.over_pt(true, rho, &mut |ck, z, _| {
            let m = ck.moved(&ta, ta.t, z)?;
            Ok(ck.eqt(sa, m, ta.s))
        })?;
        let mb = self.conb_pt(false, ta.t, ta.s_ty, ta.s)?;
        let cb = self.conb_pt(false, x, c, rho)?;
        let p = self.con_pt(true, rho, e, mb, at, cb)?;
        let second = self.con_pt(false, x, d, p, y, r)?;
        Ok(Pair { t_ty, s_ty, t: first, s: second })
    }

    // ---------- terms of ⋆ ----------

    pub(crate) fn fam_parts(&mut self, f: &Fam) -> R<(TmId, TmId)> {
        match f {
            Fam::Fib(_, g) if g.len() == 8 => Ok((g[0], g[1])),
            Fam::Fib(..) => Err("a family is given by its eight entries".into()),
            Fam::Val(w) => Ok((self.val_total(w)?, self.val_map(w)?)),
        }
    }
    pub(crate) fn val_total(&mut self, w: &Val) -> R<TmId> {
        match w {
            Val::Pull { t, f, .. } => {
                let (_, p) = self.fam_parts(f)?;
                self.pull(p, *t)
            }
            Val::Itself { f, .. } => Ok(self.fam_parts(f)?.0),
            Val::Struct { b, .. } => Ok(self.uni(*b, 0)),
        }
    }
    pub(crate) fn val_map(&mut self, w: &Val) -> R<TmId> {
        match w {
            Val::Pull { t, f, .. } => {
                let (_, p) = self.fam_parts(f)?;
                let b = self.pull_sg(p, *t)?;
                Ok(self.uni(b, 2))
            }
            Val::Itself { f, .. } => Ok(self.fam_parts(f)?.1),
            Val::Struct { b, .. } => Ok(self.uni(*b, 1)),
        }
    }
    pub(crate) fn val_source(&self, w: &Val) -> TmId {
        match w {
            Val::Pull { s, .. } | Val::Struct { s, .. } => *s,
            Val::Itself { n, .. } => *n,
        }
    }
    /// The variance and the side. A term U(Ψ) has every one, since Core(Z)
    /// is a groupoid
    pub(crate) fn val_sign(&self, w: &Val) -> Option<Vs> {
        match w {
            Val::Pull { f, .. } | Val::Itself { f, .. } => match f {
                Fam::Fib(v, _) => Some(*v),
                Fam::Val(w) => self.val_sign(w),
            },
            Val::Struct { .. } => None,
        }
    }
    pub(crate) fn same_sign(&self, f: &Val, g: &Val) -> bool {
        match (self.val_sign(f), self.val_sign(g)) { (Some(a), Some(b)) => a == b, _ => true }
    }

    // ---------- the types of the parts of an entry ----------

    /// (total, map, source) of the ends of a cell F → G: it goes from the
    /// total object of F at ⋆⁺, and from that of G at ⋆⁻
    pub(crate) fn star_ends(&mut self, f: &Val, g: &Val) -> R<[(TmId, TmId); 2]> {
        let v = self.val_sign(f).or(self.val_sign(g));
        let a = (self.val_total(f)?, self.val_map(f)?);
        let b = (self.val_total(g)?, self.val_map(g)?);
        Ok(if v.map_or(false, |v| v.cart) { [b, a] } else { [a, b] })
    }

    /// The type of the part j of a cell between families, over the parts before
    fn star_cell_ty(&mut self, f: &Val, g: &Val, bs: &[(TmId, TmId)], ps: &[TmId], j: usize) -> R<TyId> {
        let [(w, q), (w2, q2)] = self.star_ends(f, g)?;
        match j {
            2 => return Ok(self.inv1(w, w2)),
            3 => return self.inv2(w, w2, ps[0], ps[2]),
            _ => {}
        }
        let s = self.val_source(f);
        let mut t_ty = self.mapt(w, w2);
        let y = self.st.fresh_var("m", t_ty, Marks::default());
        let yt = self.st.var(y);
        let yq = self.comp(yt, q2)?;
        let s_ty = self.eqm(w, s, yq, q);
        let mut s_ty = self.st.close_ty(s_ty, &[y]);
        for ab in bs.chunks(2) {
            let mk = |x: (TmId, TmId)| Pair { t_ty, s_ty, t: x.0, s: x.1 };
            let (a, b) = (mk(ab[0]), mk(ab[1]));
            (t_ty, s_ty) = (self.eq_fst(&a, &b), self.eq_snd_over(&a, &b)?);
        }
        Ok(if j == 0 { t_ty } else { self.st.open_ty(s_ty, &ps[..1]) })
    }

    /// The carrier before El: the part `v` before El is the carrier, or its
    /// map to Core(Z) in a signature over Core(Z)
    pub(crate) fn el_carrier(&mut self, v: TmId) -> R<TmId> {
        if self.infer(v)? == self.st.star { Ok(v) } else { Ok(self.ends(v)?.0) }
    }
    /// The declaration into the carrier x whose value starts at the part
    /// `at`. In a signature over Core(Z) its cell over Core(Z) stands between
    pub(crate) fn declared(&mut self, vals: &[TmId], at: usize, x: TmId) -> R<TmId> {
        for d in [1, 2] {
            if at >= d {
                let t = self.infer(vals[at - d])?;
                if matches!(self.sig_entry_parts(t), Ok((_, y)) if y == x) {
                    return Ok(vals[at - d]);
                }
            }
        }
        Err("internal: a value over ⋆ without its entry".into())
    }

    /// The type of the part j of an entry over ⋆. `vals` are the parts
    /// before it (all of them, from the start of the signature), and the
    /// entry `k` is given over them.
    pub(crate) fn star_part_ty(&mut self, at: usize, k: &StarK, el: Option<&(Vs, TmId, Vec<TmId>)>, vals: &[TmId], j: usize) -> R<TyId> {
        let ps = vals[at..].to_vec();
        match k {
            StarK::El(v) => {
                let x = self.el_carrier(vals[at - 1])?;
                self.fib_ty(*v, x, &ps, j)
            }
            StarK::Cell(_, f, g, bs) => self.star_cell_ty(f, g, bs, &ps, j),
            StarK::Cell1(f, g, bs) => {
                let [(w, _), (w2, _)] = self.star_ends(f, g)?;
                let mut t = self.mapt(w, w2);
                for &(a, b) in bs {
                    t = self.eqt(t, a, b);
                }
                Ok(t)
            }
            StarK::OverV(w) | StarK::OverV1(w) => {
                let (_, x, g) = el.ok_or("internal: no family over the target")?;
                let d = self.declared(vals, at, *x)?;
                let (tot, f) = (self.val_total(w)?, self.val_map(w)?);
                let (e, p) = (g[0], g[1]);
                match j {
                    0 => Ok(self.mapt(tot, e)),
                    1 => {
                        let (a, b) = (self.comp(ps[0], p)?, self.comp(f, d)?);
                        Ok(self.eqm(tot, *x, a, b))
                    }
                    _ => {
                        let b = self.pull_sg(p, d)?;
                        let pb = self.uni(b, 0);
                        if j == 2 {
                            return Ok(self.inv1(tot, pb));
                        }
                        let m = self.lft(b, vec![tot, ps[0], f, ps[1]], 0);
                        self.inv2(tot, pb, m, ps[2])
                    }
                }
            }
            StarK::OverC(w, c, _) => {
                let (v, x, g) = el.ok_or("internal: no family over the target")?.clone();
                let r = self.declared(vals, at, x)?;
                let t = self.transport(v, &g, r)?;
                let b = Pair { t_ty: t.t_ty, s_ty: t.s_ty, t: *w, s: *c };
                if j == 0 {
                    return Ok(self.eq_fst(&t, &b));
                }
                self.eq_snd(&t, &b, ps[0])
            }
            StarK::OverC1(w) => {
                let (v, x, g) = el.ok_or("internal: no family over the target")?.clone();
                let r = self.declared(vals, at, x)?;
                let t = self.transport(v, &g, r)?;
                Ok(self.eqt(t.t_ty, t.t, *w))
            }
        }
    }

    /// The map S ×_u E → S ×_v E that the value (w, c) of a cell r : u ≡ v
    /// gives, with its ends (from S ×_v E at ⋆⁻)
    pub(crate) fn value_map(&mut self, v: Vs, g: &[TmId], r: TmId, w: TmId, c: TmId) -> R<(TmId, TmId, TmId)> {
        let tr = self.infer(r)?;
        let Ty::Eqv(_, x, y) = self.st.tyd(tr).clone() else { return Err("internal: value_map".into()) };
        let (a, b) = if v.cart { (y, x) } else { (x, y) };
        let (pa, pb) = (self.pull_sg(g[1], a)?, self.pull_sg(g[1], b)?);
        let (ta, sa, tb) = (self.uni(pa, 0), self.uni(pa, 2), self.uni(pb, 0));
        let m = self.lft(pb, vec![ta, w, sa, c], 0);
        Ok((ta, tb, m))
    }
}
