//! Naturality cylinders of 1-dimensional coherences (the filler family
//! K₁ of `CaTTExp.Naturality.DimOne`, used by Agda's INIT through
//! `CaTTExp.Binder.Cyl`).
//!
//! This is a term-for-term port, so that the cone rule at a cell variable
//! whose ends are composites builds exactly the type Agda's `cylTy` does.
//! The filler is computed once over the generic cylinder context Q↑Y
//! (terms over levels, as in Agda's pure syntax), and then instantiated
//! by the lifted substitution (`liftS`).
//!
//! Correspondence (Agda → here):
//!   chainC, vtx, edge            → chain_ok, vtx, edge
//!   path, pathCh, lift, liftCh   → path, path_ch, lift, lift_ch
//!   wsub / wgo, tgtOf            → wsub (with tgt_of on Q↑Y)
//!   fill₁                        → fill1_coh
//!   Raw1.fill1 (cm, cp, U, V, aE, bE, H, stepH, ac, bc)
//!                                → k1raw
//!   rwT 0 0 = lwT 0 0 (up to argument order), rwT 1 0, rwT 0 1, lwT 0 1
//!                                → the canonical heads comp0, comp1,
//!                                  whiskR, whiskL (same contexts)
//!   Cyl.cyl, liftS, mask         → Checker::cyl_tm
//!
//! Debug aid: with KCYL_DEBUG set, each fill₁ head is named `cylf<id>` and
//! printed (`DECL name k type`), and error messages are not truncated, so
//! the expected structure cell can be written in a vignette (vignette 26).

use crate::check::{Checker, R};
use crate::syntax::*;
use std::collections::HashMap;

fn dbl(n: u32) -> u32 {
    2 * n
}
fn vtx(j: u32) -> u32 {
    if j == 0 { 0 } else { dbl(j - 1) + 1 }
}
fn edge(j: u32) -> u32 {
    dbl(j)
}

/// cnt of a selection prefix: 3 per selected entry, 1 per unselected.
fn cnt(y: &[bool]) -> u32 {
    y.iter().map(|b| if *b { 3 } else { 1 }).sum()
}

struct Gen {
    /// per entry of Q: the levels of t⁻, t⁺ and t↑ in Q↑Y
    mm: Vec<u32>,
    mp: Vec<u32>,
    th: Vec<u32>,
    sel: Vec<bool>,
    /// the targets of the 1-cell entries of Q↑Y (for tgtOf)
    tgt: HashMap<u32, u32>,
}

impl Checker {
    fn lv(&mut self, i: u32) -> TmId {
        self.st.lvl(i)
    }
    fn hc(&mut self, name: &str, args: Vec<TmId>) -> TmId {
        let h = self.canon[name];
        self.st.tm(Tm::Coh(h, args))
    }

    /// Q is chainC m (levels), returns m.
    fn chain_len(&mut self, ctx: CtxId) -> Option<u32> {
        let es = self.st.ctxs.get(ctx).clone();
        if es.is_empty() || es.len() % 2 == 0 {
            return None;
        }
        let m = ((es.len() - 1) / 2) as u32;
        for (i, e) in es.iter().enumerate() {
            if !e.marks.is_empty() {
                return None;
            }
            let i = i as u32;
            let want = if i == 0 || i % 2 == 1 {
                self.st.star
            } else {
                let j = i / 2; // edge j = dbl j: x_{j-1} → x_j
                let a = self.lv(vtx(j - 1));
                let b = self.lv(vtx(j));
                let s = self.st.star;
                self.st.arr(s, a, b)
            };
            if e.ty != want {
                return None;
            }
        }
        Some(m)
    }

    fn path(&mut self, t: TmId) -> R<Vec<u32>> {
        match self.st.tmd(t).clone() {
            Tm::Lvl(i) => Ok(vec![i]),
            Tm::Coh(_, args) => self.path_ch(&args),
            _ => Err("internal: path of a non-pure term".into()),
        }
    }
    fn path_ch(&mut self, args: &[TmId]) -> R<Vec<u32>> {
        let mut p = vec![];
        let mut i = 2;
        while i < args.len() {
            p.extend(self.path(args[i])?);
            i += 2;
        }
        Ok(p)
    }
    fn lift(&mut self, t: TmId, o: u32) -> R<TmId> {
        match self.st.tmd(t).clone() {
            Tm::Lvl(_) => Ok(self.lv(edge(o + 1))),
            Tm::Coh(h, args) => {
                let a = self.lift_ch(&args, o)?;
                Ok(self.st.tm(Tm::Coh(h, a)))
            }
            _ => Err("internal: lift of a non-pure term".into()),
        }
    }
    fn lift_ch(&mut self, args: &[TmId], o: u32) -> R<Vec<TmId>> {
        if args.is_empty() {
            return Ok(vec![]);
        }
        let mut out = vec![self.lv(vtx(o))];
        let mut pc = 0u32; // |pathCh τ| of the prefix
        let mut i = 2;
        while i < args.len() {
            let pe = self.path(args[i])?.len() as u32;
            out.push(self.lv(vtx(pe + pc + o)));
            out.push(self.lift(args[i], pc + o)?);
            pc += pe;
            i += 2;
        }
        Ok(out)
    }

    /// fill₁ Γ u v (arr ⋆ (var a) _) over Q↑Y.
    fn fill1_coh(&mut self, g: &Gen, u: TmId, v: TmId, a: TmId) -> R<TmId> {
        let a = match self.st.tmd(a).clone() {
            Tm::Lvl(i) => i,
            _ => return Err("internal: fill₁ at a non-variable source".into()),
        };
        let p = self.path(u)?;
        let k = p.len() as u32;
        // chainC k
        let s = self.st.star;
        let mut es = vec![Entry { ty: s, marks: Marks::default() }];
        for j in 0..k {
            es.push(Entry { ty: s, marks: Marks::default() });
            let x = self.lv(vtx(j));
            let y = self.lv(vtx(j + 1));
            let t = self.st.arr(s, x, y);
            es.push(Entry { ty: t, marks: Marks::default() });
        }
        let x0 = self.lv(0);
        let xk = self.lv(vtx(k));
        let base = self.st.arr(s, x0, xk);
        let lu = self.lift(u, 0)?;
        let lvv = self.lift(v, 0)?;
        let ty = self.st.arr(base, lu, lvv);
        let h = self.mk_head(es, ty, "fill₁");
        if std::env::var("KCYL_DEBUG").is_ok() {
            let nm = format!("cylf{}", h);
            self.st.head_names.insert(h, nm.clone());
            eprintln!("DECL {} {} {}", nm, k, self.pp_ty(ty));
        }
        // wsub Γ a p
        let mut sub = vec![self.lv(a)];
        for e in p {
            let b = *g.tgt.get(&e).ok_or("internal: tgtOf at a non-1-cell")?;
            sub.push(self.lv(b));
            sub.push(self.lv(e));
        }
        Ok(self.st.tm(Tm::Coh(h, sub)))
    }

    /// K₁raw Q B Y = Raw1.fill1 (Q↑Y) (gen Y) m (coh Q B id), for Q = chainC m.
    fn k1raw(&mut self, ctx: CtxId, ty: TyId, m: u32, y: &[bool]) -> R<TmId> {
        let es = self.st.ctxs.get(ctx).clone();
        // the generic datum and the 1-cell targets of Q↑Y
        let mut g = Gen { mm: vec![], mp: vec![], th: vec![], sel: y.to_vec(), tgt: HashMap::new() };
        for i in 0..es.len() {
            let c = cnt(&y[..i]);
            g.mm.push(c);
            g.mp.push(if y[i] { c + 1 } else { c });
            g.th.push(c + 2);
        }
        for i in 0..es.len() {
            if i == 0 || i % 2 == 1 {
                if y[i] {
                    // x↑ : x⁻ → x⁺
                    g.tgt.insert(g.th[i], g.mp[i]);
                }
            } else {
                let j = (i / 2) as u32;
                let b = vtx(j) as usize;
                g.tgt.insert(g.mm[i], g.mm[b]);
                if y[i] {
                    g.tgt.insert(g.mp[i], g.mp[b]);
                }
            }
        }
        let s = self.st.star;
        let xm = |me: &mut Self, j: u32| me.lv(g.mm[vtx(j) as usize]);
        let xp = |me: &mut Self, j: u32| me.lv(g.mp[vtx(j) as usize]);
        let xt = |me: &mut Self, j: u32| me.lv(g.th[vtx(j) as usize]);
        let em = |me: &mut Self, j: u32| me.lv(g.mm[edge(j + 1) as usize]);
        let ep = |me: &mut Self, j: u32| me.lv(g.mp[edge(j + 1) as usize]);
        let et = |me: &mut Self, j: u32| me.lv(g.th[edge(j + 1) as usize]);
        let xs = |j: u32| g.sel[vtx(j) as usize];
        let es_ = |j: u32| g.sel[edge(j + 1) as usize];
        // c⁻_j, c⁺_j
        let mut cm = vec![];
        let mut cp = vec![];
        {
            let x0 = xm(self, 0);
            cm.push(self.hc("id0", vec![x0]));
            let x0p = xp(self, 0);
            cp.push(self.hc("id0", vec![x0p]));
            for j in 0..m {
                let (a, b, z, e) = (xm(self, 0), xm(self, j), xm(self, j + 1), em(self, j));
                let prev = cm[j as usize];
                cm.push(self.hc("comp0", vec![a, b, prev, z, e]));
                let (a, b, z, e) = (xp(self, 0), xp(self, j), xp(self, j + 1), ep(self, j));
                let prev = cp[j as usize];
                cp.push(self.hc("comp0", vec![a, b, prev, z, e]));
            }
        }
        // rwI 0 1 c (arr ⋆ a b) z h sel = sel ? c ; h : c
        let rwi = |me: &mut Self, c: TmId, a: TmId, b: TmId, z: TmId, h: TmId, sel: bool| {
            if sel { me.hc("comp0", vec![a, b, c, z, h]) } else { c }
        };
        // lwI 0 1 h x c (arr ⋆ a b) sel = sel ? h ; c : c   (lwT 0 0 h x c C = coh BK00 (x, a, h, b, c))
        let lwi = |me: &mut Self, h: TmId, x: TmId, c: TmId, a: TmId, b: TmId, sel: bool| {
            if sel { me.hc("comp0", vec![x, a, h, b, c]) } else { c }
        };
        let mut uu = vec![];
        let mut vv = vec![];
        for j in 0..=m {
            let (a, b, z, h) = (xm(self, 0), xm(self, j), xp(self, j), xt(self, j));
            uu.push(rwi(self, cm[j as usize], a, b, z, h, xs(j)));
            let (h, x, a, b) = (xt(self, 0), xm(self, 0), xp(self, 0), xp(self, j));
            vv.push(lwi(self, h, x, cp[j as usize], a, b, xs(0)));
        }
        // vc j S T Z α β = rwT 1 0 α (arr (Aj j) S T) Z β, Aj j = arr ⋆ (xm 0) (xp j)
        let vc = |me: &mut Self, j: u32, sx: TmId, tx: TmId, zx: TmId, al: TmId, be: TmId| {
            let (a, b) = (xm(me, 0), xp(me, j));
            me.hc("comp1", vec![a, b, sx, tx, al, zx, be])
        };
        let fill_a = |me: &mut Self, g: &Gen, j: u32, u: TmId, v: TmId| -> R<TmId> {
            let a = xm(me, 0);
            let _ = j;
            me.fill1_coh(g, u, v, a)
        };
        // H_j
        let mut hh = fill_a(self, &g, 0, uu[0], vv[0])?;
        for j in 0..m {
            let ju = j as usize;
            let j1 = j + 1;
            // lq j w = lwT 0 0 (cm j) (xm 0) w (arr ⋆ (xm j) (xp (j+1))) = comp0 (xm0, xm j, cm j, xp(j+1), w)
            let lq = |me: &mut Self, w: TmId| {
                let (x0, a, b) = (xm(me, 0), xm(me, j), xp(me, j1));
                me.hc("comp0", vec![x0, a, cm[ju], b, w])
            };
            // rq j w = rwT 0 0 w (Aj j) (xp (j+1)) (ep j)
            let rq = |me: &mut Self, w: TmId| {
                let (a, b, z, e) = (xm(me, 0), xp(me, j), xp(me, j1), ep(me, j));
                me.hc("comp0", vec![a, b, w, z, e])
            };
            // RW j S T α = rwT 0 1 α (arr (Aj j) S T) (xp (j+1)) (ep j) = whiskR (a, b, S, T, α, z, e)
            let rw = |me: &mut Self, sx: TmId, tx: TmId, al: TmId| {
                let (a, b, z, e) = (xm(me, 0), xp(me, j), xp(me, j1), ep(me, j));
                me.hc("whiskR", vec![a, b, sx, tx, al, z, e])
            };
            let rqu = rq(self, uu[ju]);
            let rqv = rq(self, vv[ju]);
            let rwh = rw(self, uu[ju], vv[ju], hh);
            let f_last = fill_a(self, &g, j1, rqv, vv[ju + 1])?;
            let tail = vc(self, j1, rqu, rqv, vv[ju + 1], rwh, f_last);
            hh = if es_(j) {
                // aE j = rwI 0 1 (em j) (arr ⋆ (xm j) (xm (j+1))) (xp (j+1)) (xt (j+1)) (xs (j+1))
                let (e, a, b, z, h) = (em(self, j), xm(self, j), xm(self, j1), xp(self, j1), xt(self, j1));
                let ae = rwi(self, e, a, b, z, h, xs(j1));
                // bE j = lwI 0 1 (xt j) (xm j) (ep j) (arr ⋆ (xp j) (xp (j+1))) (xs j)
                let (h, x, e, a, b) = (xt(self, j), xm(self, j), ep(self, j), xp(self, j), xp(self, j1));
                let be = lwi(self, h, x, e, a, b, xs(j));
                let lqa = lq(self, ae);
                let lqb = lq(self, be);
                // Sq j = lwT 0 1 (cm j) (xm 0) (et j) (CE j), CE j = arr (arr ⋆ (xm j) (xp (j+1))) (aE j) (bE j)
                // = whiskL (x, y, f, z, g, h, α) with x = xm 0, y = xm j, f = cm j, z = xp(j+1), g = aE, h = bE, α = et j
                let (x0, yj, zj) = (xm(self, 0), xm(self, j), xp(self, j1));
                let etj = et(self, j);
                let sq = self.hc("whiskL", vec![x0, yj, cm[ju], zj, ae, be, etj]);
                let f2 = fill_a(self, &g, j1, lqb, rqu)?;
                let t3 = vc(self, j1, lqb, rqu, vv[ju + 1], f2, tail);
                let t2 = vc(self, j1, lqa, lqb, vv[ju + 1], sq, t3);
                let f1 = fill_a(self, &g, j1, uu[ju + 1], lqa)?;
                vc(self, j1, uu[ju + 1], lqa, vv[ju + 1], f1, t2)
            } else {
                let f1 = fill_a(self, &g, j1, uu[ju + 1], rqu)?;
                vc(self, j1, uu[ju + 1], rqu, vv[ju + 1], f1, tail)
            };
        }
        // c = coh Q B id; ac, bc
        let h = self.st.heads.intern(Head { ctx, ty, disp: 0 });
        let mut cmm = vec![];
        let mut cpp = vec![];
        for i in 0..es.len() {
            cmm.push(self.lv(g.mm[i]));
            cpp.push(self.lv(g.mp[i]));
        }
        let cminus = self.st.tm(Tm::Coh(h, cmm));
        let cplus = self.st.tm(Tm::Coh(h, cpp));
        let (a, b, z, t) = (xm(self, 0), xm(self, m), xp(self, m), xt(self, m));
        let ac = rwi(self, cminus, a, b, z, t, xs(m));
        let (t, x, a, b) = (xt(self, 0), xm(self, 0), xp(self, 0), xp(self, m));
        let bc = lwi(self, t, x, cplus, a, b, xs(0));
        let _ = s;
        let um = uu[m as usize];
        let vm = vv[m as usize];
        let f_end = fill_a(self, &g, m, vm, bc)?;
        let inner = vc(self, m, um, vm, bc, hh, f_end);
        let f_start = fill_a(self, &g, m, ac, um)?;
        let res = vc(self, m, ac, um, bc, f_start, inner);
        // clean: the term must only mention Q↑Y
        let n = cnt(y);
        if !self.lvls_below(res, n) {
            return Err("internal: K₁ filler is not scoped in its cylinder context".into());
        }
        Ok(res)
    }

    fn lvls_below(&mut self, t: TmId, n: u32) -> bool {
        match self.st.tmd(t).clone() {
            Tm::Lvl(i) => i < n,
            Tm::Coh(_, args) => args.iter().all(|a| self.lvls_below(*a, n)),
            _ => false,
        }
    }

    /// The naturality cylinder t↑ of a 1-cell t over Δ's generators (Agda's
    /// `Cyl.cyl` with INIT's datum): `th` gives the cylinder of each
    /// generator that has one (the sort: h; an operation: its structure
    /// cell), `sig`/`tau` the two models. Every generator is selected
    /// (Agda's `allSel`), so a subterm is touched iff it mentions one.
    pub(crate) fn cyl_tm(
        &mut self,
        gens: &[VarId],
        t: TmId,
        sig: &HashMap<VarId, TmId>,
        tau: &HashMap<VarId, TmId>,
        th: &dyn Fn(usize) -> R<TmId>,
    ) -> R<TmId> {
        if let Tm::Var(v) = self.st.tmd(t).clone() {
            if let Some(k) = gens.iter().position(|g| *g == v) {
                return th(k);
            }
        }
        match self.st.tmd(t).clone() {
            Tm::Coh(h, args) => {
                let hd = self.st.heads.get(h).clone();
                let m = self.chain_len(hd.ctx).ok_or_else(|| {
                    "the cylinder of a composite end is built for 1-dimensional coherences only (Agda's K₁)".to_string()
                })?;
                let mut y = vec![];
                for a in &args {
                    y.push(self.st.mentions_var(*a, gens));
                }
                let k = self.k1raw(hd.ctx, hd.ty, m, &y)?;
                let mut lifted = vec![];
                for (a, sel) in args.iter().zip(y.iter()) {
                    let am = self.st.subst_tm(*a, sig, &mut HashMap::new());
                    lifted.push(am);
                    if *sel {
                        let ap = self.st.subst_tm(*a, tau, &mut HashMap::new());
                        lifted.push(ap);
                        let c = self.cyl_tm(gens, *a, sig, tau, th)?;
                        lifted.push(c);
                    }
                }
                Ok(self.st.inst_tm1(k, &lifted))
            }
            _ => Err(format!(
                "the cylinder of {} is not built here: a composite end must be made of operations, the sort and 1-dimensional coherences",
                self.pp(t)
            )),
        }
    }
}
