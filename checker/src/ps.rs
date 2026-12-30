//! Inv of a Gray cell y ⊗ t from the two entries of Inv(□_t) (spec ch. 3
//! §3.4, sheet §6 "Notation for data"): t is pseudo.
//!
//! For a cell t : F → G between maps B → C, □_t := ev₁ ⊗ t is its
//! interchanger with the universal arrow ev₁ : src → tgt of B, over B/I.
//! `(e : Ps(t))` in a context stands for the two entries e.c, e.d of
//! Inv(□_t). It is notation, like `Grpd(C, 1)` for Inv(ev₁): no rule reads
//! it, and what follows is built from the entries and checked.
//!
//! **An arrow before t** (Prop. 3.4.1). An arrow y : f → g between maps W⃗ →
//! B is ev₁ after its name ŷ : W⃗ → B/I, up to the cells k_a, k_b, d5 of
//! grpd.rs (`arrow_name`; no datum is used there). So
//!
//! ```text
//! mv2(k₀, k₁, Ks, Kt; ŷ ◃ □_t)  ≡  y ⊗ t                    (h_moved)
//! ```
//!
//! where all but □_t are coherences whose ≡ entries contract. Inv goes
//! through ŷ ◃ – and mv2 by the rule for coherences, and along ≡ by (S-conj).
//!
//! **Any coherence whose value is y ⊗ t**, whiskered and bracketed in some
//! way: move y ⊗ t to its type by one more `h_moved`, over its own context.
//!
//! **A composite t** = L ◃ (x₁ ; … ; x_r) ▹ R: □_t is the composite of the
//! cells (ev₁ ▹ L) ⊗ x_k, whiskered, and each of them has Inv by the first
//! step. The earlier factor being pseudo gives nothing, as it should.
//!
//! **mix.** For m : (A, B ▸ Z), □_m is its square at the universal arrows of
//! A and B (`mixed` of core.ktt, so its entries are those of (prod)), and
//! `(e : Mix(m))` stands for the entries of Inv(□_m). The square of m at
//! arrows a, b is □_m at their names, as above, and □ of m ∘ (u, v) and of
//! m ; r are squares of m, restricted and composed with r.

use crate::check::Checker;
use crate::grpd::{ArrowName, Gen};
use crate::syntax::*;
use crate::fxmap::{HashMap, New};

type R<T> = Result<T, String>;
type El = (TmId, TmId);

/// the coherences that move a 3-cell X to the type of Y, and S : mv2(…; X) ≡ Y
#[derive(Clone, Copy)]
struct Moved([HeadId; 5]);

/// a globular chain of maps, read off a coherence's context: per slot the
/// maps in order and the 2-cells between them
struct Chain {
    objs: Vec<TmId>,
    slots: Vec<(Vec<TmId>, Vec<TmId>)>,
}

impl Checker {
    fn close(&mut self, g: &Gen, ty: TyId, name: &str) -> R<HeadId> {
        self.gen_head(g, ty, name)
    }

    /// in the context g, for 3-cells x : σ → τ and y : σ′ → τ′ that have one
    /// value: k₀, k₁ between the ends of σ, τ and of σ′, τ′, then Ks, Kt, S
    fn h_moved(&mut self, g: &Gen, x: TmId, y: TmId) -> R<Moved> {
        let args: Vec<TmId> = g.vs.iter().map(|&v| self.st.var(v)).collect();
        let (_, s, t) = self.cell_of(x)?;
        let (_, s2, t2) = self.cell_of(y)?;
        let (mt, a, b) = self.cell_of(s)?;
        let (mt2, a2, b2) = self.cell_of(s2)?;
        if mt != mt2 {
            return Err("ps: the two cells are between maps of different types".into());
        }
        let ty = self.st.ty(Ty::Eqv(mt, a, a2));
        let h0 = self.close(g, ty, "ps_k0")?;
        let ty = self.st.ty(Ty::Eqv(mt, b, b2));
        let h1 = self.close(g, ty, "ps_k1")?;
        let k0 = self.coh_at(h0, args.clone())?;
        let k1 = self.coh_at(h1, args.clone())?;
        let ms = self.mv(s, k0, k1)?;
        let ty = self.eqv_of(ms, s2)?;
        let hs = self.close(g, ty, "ps_Ks")?;
        let mt = self.mv(t, k0, k1)?;
        let ty = self.eqv_of(mt, t2)?;
        let ht = self.close(g, ty, "ps_Kt")?;
        let ks = self.coh_at(hs, args.clone())?;
        let kt = self.coh_at(ht, args)?;
        let l = self.mv2_at(k0, k1, ks, kt, x)?;
        let ty = self.eqv_of(l, y)?;
        let h = self.close(g, ty, "ps_S")?;
        Ok(Moved([h0, h1, hs, ht, h]))
    }

    /// Inv(Y) from Inv(X), at an instance of the context of `m`
    fn inv_moved(&mut self, m: Moved, args: &[TmId], x: TmId, ix: El) -> R<El> {
        let mut k = vec![];
        for h in m.0 {
            k.push(self.coh_at(h, args.to_vec())?);
        }
        let l = self.mv2_at(k[0], k[1], k[2], k[3], x)?;
        let il = self.inv_with(l, x, ix)?;
        self.sconj(il, k[4])
    }

    /// y ⊗ t : (f ◃ t) ; (y ▹ G) → (y ▹ F) ; (g ◃ t), for y : f → g between
    /// maps (W⃗ ▸ B) and t : F → G between maps B → C
    fn h_ich(&mut self) -> R<HeadId> {
        let key = "ps_ich".to_string();
        if let Some(&h) = self.cone_heads.get(&key) {
            return Ok(h);
        }
        let mut g = Gen { vs: vec![] };
        let ws = self.objs_n(&mut g, 1, "x");
        let star = self.st.star;
        let b = g.v(self, "y", star);
        let mt = self.st.multi(ws, b);
        let f = g.v(self, "f", mt);
        let f2 = g.v(self, "f'", mt);
        let at = self.st.arr(mt, f, f2);
        let a = g.v(self, "a", at);
        let c = g.v(self, "z", star);
        let mt = self.st.multi(vec![b], c);
        let p = g.v(self, "g", mt);
        let q = g.v(self, "g'", mt);
        let tt = self.st.arr(mt, p, q);
        let t = g.v(self, "b", tt);
        let (tf, aq) = (self.after(t, f)?, self.after(q, a)?);
        let (ap, tf2) = (self.after(p, a)?, self.after(t, f2)?);
        let l = self.vc(tf, aq)?;
        let r = self.vc(ap, tf2)?;
        let tl = self.infer(l)?;
        let ty = self.st.arr(tl, l, r);
        let h = self.close(&g, ty, "ich")?;
        self.cone_heads.insert(key, h);
        Ok(h)
    }

    pub(crate) fn ich_at(&mut self, y: TmId, t: TmId) -> R<TmId> {
        let (mt, f, f2) = self.cell_of(y)?;
        // several inputs are the one list of them, as where y ⊗ t is written
        let (ws, b) = self.io_eq(mt)?;
        let (mt2, p, q) = self.cell_of(t)?;
        let (b2, c) = self.io(mt2)?;
        if b2 != [b] {
            return Err("ps: y ⊗ t needs t between maps out of the object where y ends".into());
        }
        let h = self.h_ich()?;
        let mut a = ws;
        a.extend([b, f, f2, y, c, p, q, t]);
        self.coh_at(h, a)
    }

    /// □_t := ev₁ ⊗ t for a cell t, not a map, between maps B → C
    pub(crate) fn ps_box(&mut self, t: TmId) -> R<TmId> {
        let bad = "Ps(t): t is a cell of dimension 2 or more between maps B → C, in the last gap";
        let tt = self.infer(t)?;
        // no cell in an inner gap: □_t is for maps with one input
        let Some((mt, pairs)) = self.hsphere(tt) else { return Err(bad.into()) };
        if pairs.is_empty() || self.ty_has_gap(tt) {
            return Err(bad.into());
        }
        match self.op_parts(mt) {
            Some((ins, _)) if ins.len() == 1 && !matches!(self.st.tmd(ins[0]), Tm::MM(Mm::Lst, _)) => {
                let (_, _, ev, _) = self.grpd1_parts(ins[0])?;
                self.box_at(ev, t)
            }
            _ => Err(bad.into()),
        }
    }

    /// h ◃ x for a 3-cell x between maps R → C, as one coherence
    fn wl3(&mut self, h: TmId, x: TmId) -> R<TmId> {
        let th = self.infer(h)?;
        let (ws, r) = self.io(th)?;
        self.w3(ws, r, h, x, true)
    }

    /// x ▹ h for a 3-cell x between maps (W⃗ ▸ B) and h : B → C
    fn wr3(&mut self, x: TmId, h: TmId) -> R<TmId> {
        let th = self.infer(h)?;
        let (b, c) = self.io(th)?;
        self.w3(b, c, h, x, false)
    }

    fn w3(&mut self, ins: Vec<TmId>, out: TmId, h: TmId, x: TmId, left: bool) -> R<TmId> {
        let (ct, s, t) = self.cell_of(x)?;
        let (mt, a, b) = self.cell_parts(ct, "ps: a whiskered cell")?;
        // before the output nothing depends on the inputs one by one, so the
        // coherence is the unary one at the list of inputs, in x's own gap
        let (xi, xo) = if left { self.io(mt)? } else { self.io_eq(mt)? };
        let n = if left { ins.len() } else { xi.len() };
        let key = format!("ps_w3{}{}", left, n);
        let hd = match self.cone_heads.get(&key) {
            Some(&h) => h,
            None => {
                let mut g = Gen { vs: vec![] };
                let ws = self.objs_n(&mut g, n, "W");
                let star = self.st.star;
                let r = g.v(self, "R", star);
                // in the order of a pasting context: h stands where it is composed
                let wr = self.st.multi(ws, r);
                let mut hv = if left { Some(g.v(self, "h", wr)) } else { None };
                let mt = if left { let c = g.v(self, "C", star); self.st.multi(vec![r], c) } else { wr };
                let av = g.v(self, "a", mt);
                let bv = g.v(self, "b", mt);
                let ct = self.st.arr(mt, av, bv);
                let sv = g.v(self, "s", ct);
                let tv = g.v(self, "t", ct);
                let xt = self.st.arr(ct, sv, tv);
                g.v(self, "x", xt);
                if !left {
                    let c = g.v(self, "C", star);
                    let rc = self.st.multi(vec![r], c);
                    hv = Some(g.v(self, "h", rc));
                }
                let hv = hv.ok_or("internal: ps")?;
                let (l, r) = if left { (self.after(sv, hv)?, self.after(tv, hv)?) } else { (self.after(hv, sv)?, self.after(hv, tv)?) };
                let tl = self.infer(l)?;
                let ty = self.st.arr(tl, l, r);
                let hd = self.close(&g, ty, if left { "wl3" } else { "wr3" })?;
                self.cone_heads.insert(key, hd);
                hd
            }
        };
        let mut args = if left { ins } else { xi };
        if left {
            args.extend([xi_one(self, mt)?, h, xo, a, b, s, t, x]);
        } else {
            args.extend([xo, a, b, s, t, x, out, h]);
        }
        self.coh_at(hd, args)
    }

    /// The first step: Inv(y ⊗ t) from Inv(□_t), for an arrow y between maps
    fn ich_inv(&mut self, y: TmId, t: TmId) -> R<El> {
        let ib = self.ps_inv(t)?;
        let bx = self.ps_box(t)?;
        if self.ich_at(y, t)? == bx {
            return Ok(ib);
        }
        let ArrowName { ws, c: b, ci, th, src, tgt, ev1, f, g, ka, kb, d5 } = self.arrow_name(y)?;
        let (mt, p, q) = self.cell_of(t)?;
        let (_, c) = self.io(mt)?;
        let n = ws.len();
        let m = self.h_name_moved(n)?;
        let mut args = ws;
        args.extend([ci, th, b, src, tgt, ev1, f, ka, g, kb, y, d5, c, p, q, t]);
        let x = self.wl3(th, bx)?;
        let ix = self.inv_with(x, bx, ib)?;
        self.inv_moved(m, &args, x, ix)
    }

    /// (h, B, m, y) in a context with m : s₀ → s₁ between maps R → B,
    /// h : W⃗ → R and q : mv(h ◃ m; k_a, k_b) ≡ y: h is a name of y
    pub(crate) fn name_ctx(&mut self, g: &mut Gen, n: usize) -> R<(TmId, TmId, TmId, TmId)> {
        let ws = self.objs_n(g, n, "W");
        let star = self.st.star;
        let r = g.v(self, "R", star);
        let ht = self.st.multi(ws.clone(), r);
        let h = g.v(self, "h", ht);
        let b = g.v(self, "B", star);
        let rb = self.st.multi(vec![r], b);
        let s0 = g.v(self, "s0", rb);
        let s1 = g.v(self, "s1", rb);
        let ty = self.st.arr(rb, s0, s1);
        let m = g.v(self, "m", ty);
        let wb = self.st.multi(ws, b);
        let f = g.v(self, "f", wb);
        let l = self.after(s0, h)?;
        let ty = self.st.ty(Ty::Eqv(wb, l, f));
        let ka = g.v(self, "ka", ty);
        let f2 = g.v(self, "g", wb);
        let l = self.after(s1, h)?;
        let ty = self.st.ty(Ty::Eqv(wb, l, f2));
        let kb = g.v(self, "kb", ty);
        let ty = self.st.arr(wb, f, f2);
        let y = g.v(self, "y", ty);
        let hm = self.after(m, h)?;
        let l = self.mv(hm, ka, kb)?;
        let ty = self.eqv_of(l, y)?;
        g.v(self, "q", ty);
        Ok((h, b, m, y))
    }

    /// S : mv2(…; h ◃ (m ⊗ t)) ≡ y ⊗ t over a context with m : s₀ → s₁
    /// between maps R → B, h : W⃗ → R and q : mv(h ◃ m; k_a, k_b) ≡ y
    fn h_name_moved(&mut self, n: usize) -> R<Moved> {
        if let Some(&m) = self.ps_moved.get(&n) {
            return Ok(Moved(m));
        }
        let mut g = Gen { vs: vec![] };
        let (h, b, m, y) = self.name_ctx(&mut g, n)?;
        let star = self.st.star;
        let c = g.v(self, "C", star);
        let bc = self.st.multi(vec![b], c);
        let p = g.v(self, "F", bc);
        let q = g.v(self, "G", bc);
        let ty = self.st.arr(bc, p, q);
        let t = g.v(self, "t", ty);
        let x = self.ich_at(m, t)?;
        let x = self.wl3(h, x)?;
        let z = self.ich_at(y, t)?;
        let mv = self.h_moved(&g, x, z)?;
        self.ps_moved.insert(n, mv.0);
        Ok(mv)
    }

    /// the context of a coherence as a chain of maps with 2-cells
    fn chain_of(&mut self, h: HeadId) -> R<(Vec<TmId>, Chain)> {
        let no = || "ps: a coherence over another context than a chain of maps and 2-cells".to_string();
        let gens = self.head_gens_pub(h);
        let star = self.st.star;
        let (mut objs, mut maps, mut cells) = (vec![], vec![], vec![]);
        for &x in &gens {
            let t = self.infer(x)?;
            match self.st.tyd(t).clone() {
                Ty::Star => objs.push(x),
                Ty::Arr(b, s, u) if b == star => maps.push((x, s, u)),
                Ty::Arr(b, s, u) if matches!(self.st.tyd(b), Ty::Arr(b2, _, _) if *b2 == star) => cells.push((x, s, u)),
                _ => return Err(no()),
            }
        }
        let mut cur = *objs.iter().find(|o| !maps.iter().any(|m| m.2 == **o)).ok_or_else(no)?;
        let mut c = Chain { objs: vec![cur], slots: vec![] };
        while let Some(&(_, _, next)) = maps.iter().find(|m| m.1 == cur) {
            let here: Vec<TmId> = maps.iter().filter(|m| m.1 == cur).map(|m| m.0).collect();
            let mut at = *here.iter().find(|m| !cells.iter().any(|x| x.2 == **m)).ok_or_else(no)?;
            let (mut ones, mut twos) = (vec![at], vec![]);
            while let Some(&(x, _, u)) = cells.iter().find(|x| x.1 == at) {
                twos.push(x);
                ones.push(u);
                at = u;
            }
            c.slots.push((ones, twos));
            c.objs.push(next);
            cur = next;
        }
        Ok((gens, c))
    }

    /// the composite of maps, or of cells along a map; None if there is none
    pub(crate) fn chain_comp(&mut self, xs: &[TmId]) -> R<Option<TmId>> {
        let Some((&x, rest)) = xs.split_first() else { return Ok(None) };
        let mut r = x;
        for &y in rest {
            r = self.comp(r, y)?;
        }
        Ok(Some(r))
    }

    /// l ◃ x ▹ r for a 2-cell x, with either side left out
    pub(crate) fn whisk_both(&mut self, l: Option<TmId>, x: TmId, r: Option<TmId>) -> R<TmId> {
        let x = match r { Some(r) => self.after(r, x)?, None => x };
        match l { Some(l) => self.after(x, l), None => Ok(x) }
    }

    pub(crate) fn at_sig(&mut self, x: TmId, gens: &[TmId], sig: &[TmId]) -> TmId {
        let mut m: HashMap<VarId, TmId> = HashMap::new();
        for (&g, &s) in gens.iter().zip(sig) {
            if let Tm::Var(v) = self.st.tmd(g) {
                m.insert(*v, s);
            }
        }
        self.st.subst_tm(x, &m, &mut HashMap::new())
    }

    pub(crate) fn gen_of(&self, gens: &[TmId]) -> Gen {
        Gen { vs: gens.iter().filter_map(|&g| match self.st.tmd(g) { Tm::Var(v) => Some(*v), _ => None }).collect() }
    }

    /// Inv(t) for a coherence t of the operation case that is a Gray cell
    /// y ⊗ x, whiskered, with x pseudo. None if t is of another form
    pub(crate) fn ps_try(&mut self, t: TmId) -> R<Option<El>> {
        let Tm::Coh(h, sig) = self.st.tmd(t).clone() else { return Ok(None) };
        let hty = self.st.heads.get(h).ty;
        if self.st.ty_dim(hty) != 3 {
            return Ok(None);
        }
        let Ok((gens, ch)) = self.chain_of(h) else { return Ok(None) };
        let with: Vec<usize> = (0..ch.slots.len()).filter(|&i| !ch.slots[i].1.is_empty()).collect();
        let [p, q] = with[..] else { return Ok(None) };
        // y := the composite of the slots before q, x := that of slot q
        let one = |me: &mut Self, r: std::ops::Range<usize>| -> R<Option<TmId>> {
            let xs: Vec<TmId> = r.map(|i| ch.slots[i].0[0]).collect();
            me.chain_comp(&xs)
        };
        let (l, m, r) = (one(self, 0..p)?, one(self, p + 1..q)?, one(self, q + 1..ch.slots.len())?);
        let y = self.chain_comp(&ch.slots[p].1)?.ok_or("internal: ps")?;
        let y = self.whisk_both(l, y, m)?;
        let x = self.chain_comp(&ch.slots[q].1)?.ok_or("internal: ps")?;
        let (yi, xi) = (self.at_sig(y, &gens, &sig), self.at_sig(x, &gens, &sig));
        // an ordinary refusal, if x is not pseudo
        self.infer(xi)?;
        if self.ps_box(xi).map_or(false, |b| b == t) {
            return self.ps_inv(xi).map(Some);
        }
        let ii = self.ich_inv(yi, xi)?;
        let ig = self.ich_at(y, x)?;
        let i0 = self.at_sig(ig, &gens, &sig);
        let cg = self.st.tm(Tm::Coh(h, gens.clone()));
        if ig == cg {
            return Ok(Some(ii));
        }
        let xg = match r { Some(r) => self.wr3(ig, r)?, None => ig };
        let g = self.gen_of(&gens);
        let mv = self.h_moved(&g, xg, cg)?;
        let x0 = self.at_sig(xg, &gens, &sig);
        self.infer(x0)?;
        let ix = if x0 == i0 { ii } else { self.inv_with(x0, i0, ii)? };
        self.inv_moved(mv, &sig, x0, ix).map(Some)
    }

    /// Inv(□_t): the entries of a variable that has them, by the rule if t is
    /// invertible, and for a composite from its parts
    pub(crate) fn ps_inv(&mut self, t: TmId) -> R<El> {
        if let Tm::Var(v) = self.st.tmd(t).clone() {
            if let Some(&e) = self.ps_hyp.get(&v) {
                return Ok(e);
            }
        }
        if self.inv_coh(t).is_ok() {
            let bx = self.ps_box(t)?;
            return self.inv_coh_rule(bx);
        }
        if self.sph(t)?.1.len() > 1 {
            return self.psn_comp_inv(t);
        }
        let not = format!("{} is not pseudo here: a cell of its composite has neither Inv(□) nor Inv entries", self.pp(t));
        let Tm::Coh(h, sig) = self.st.tmd(t).clone() else { return Err(not) };
        let (gens, ch) = self.chain_of(h).map_err(|_| not.clone())?;
        let with: Vec<usize> = (0..ch.slots.len()).filter(|&i| !ch.slots[i].1.is_empty()).collect();
        let [j] = with[..] else { return Err(not) };
        // every cell of the composite is asked first, before anything is built
        let xs = ch.slots[j].1.clone();
        for &x in &xs {
            let xi = self.at_sig(x, &gens, &sig);
            self.ps_inv(xi)?;
        }
        // the generic context: R, a₀, m : s₀ → s₁ between maps R → a₀, then the
        // rest of t's own
        let a0 = ch.objs[0];
        let star = self.st.star;
        let mut g = Gen { vs: vec![] };
        let r = g.v(self, "R", star);
        g.vs.extend(self.gen_of(&[a0]).vs);
        let mt = self.st.multi(vec![r], a0);
        let s0 = g.v(self, "s0", mt);
        let s1 = g.v(self, "s1", mt);
        let ty = self.st.arr(mt, s0, s1);
        let m = g.v(self, "m", ty);
        let rest: Vec<TmId> = gens.iter().copied().filter(|&x| x != a0).collect();
        g.vs.extend(self.gen_of(&rest).vs);
        let maps = |i: usize| ch.slots[i].0[0];
        let ls: Vec<TmId> = (0..j).map(maps).collect();
        let rs: Vec<TmId> = (j + 1..ch.slots.len()).map(maps).collect();
        let (l, rr) = (self.chain_comp(&ls)?, self.chain_comp(&rs)?);
        let y = self.whisk_both(None, m, l)?;
        let (_, y0, y1) = self.cell_of(y)?;
        // from (y₀ ◃ x₁ … x_r) ; (y ▹ F_r) to (y ▹ F₀) ; (y₁ ◃ x₁ … x_r)
        let mut parts = vec![];
        let mut known = vec![];
        for k in (0..xs.len()).rev() {
            let i = self.ich_at(y, xs[k])?;
            known.push((y, xs[k], i));
            let mut c = match rr { Some(rr) => self.wr3(i, rr)?, None => i };
            for (cells, end, before) in [(&xs[..k], y0, true), (&xs[k + 1..], y1, false)] {
                if let Some(u) = self.chain_comp(cells)? {
                    let u = self.whisk_both(Some(end), u, None)?;
                    let u = match rr { Some(rr) => self.after(rr, u)?, None => u };
                    c = self.beside(u, c, before)?;
                }
            }
            parts.push(c);
        }
        // joined by coherences between the ways to bracket the ends
        let mut d = parts[0];
        for &c in &parts[1..] {
            let (_, _, e) = self.cell_of(d)?;
            let (_, s, _) = self.cell_of(c)?;
            let (te, ts) = (self.infer(e)?, self.infer(s)?);
            if te != ts {
                return Err("internal: ps: two parts of a composite with different ends".into());
            }
            let ty = self.st.arr(te, e, s);
            let hk = self.close(&g, ty, "ps_br")?;
            let args = g.vs.iter().map(|&v| self.st.var(v)).collect();
            let kap = self.coh_at(hk, args)?;
            d = self.vc(d, kap)?;
            d = self.vc(d, c)?;
        }
        let tg = self.st.tm(Tm::Coh(h, gens.clone()));
        let bg = self.ich_at(m, tg)?;
        let mv = self.h_moved(&g, d, bg)?;
        // at t: R := a₀/I and m := ev₁
        let ai = self.at_sig(a0, &gens, &sig);
        let (src, tgt, ev, _) = self.grpd1_parts(ai)?;
        let ts = self.infer(src)?;
        let (rin, _) = self.io(ts)?;
        let mut args = rin;
        args.extend([ai, src, tgt, ev]);
        args.extend(gens.iter().zip(&sig).filter(|x| *x.0 != a0).map(|x| *x.1));
        let all: Vec<TmId> = g.vs.iter().map(|&v| self.st.var(v)).collect();
        let saved = self.invcoh_memo.clone();
        let res = (|| -> R<El> {
            for (y, x, i) in known {
                let (yi, xi, ii) = (self.at_sig(y, &all, &args), self.at_sig(x, &all, &args), self.at_sig(i, &all, &args));
                let e = self.ich_inv(yi, xi)?;
                self.invcoh_memo.insert(ii, e);
            }
            let di = self.at_sig(d, &all, &args);
            self.infer(di)?;
            let id = self.inv_coh(di)?;
            self.inv_moved(mv, &args, di, id)
        })();
        self.invcoh_memo = saved;
        res
    }

    /// u ; x or x ; u for a 3-cell x and a 2-cell u beside it
    fn beside(&mut self, u: TmId, x: TmId, before: bool) -> R<TmId> {
        let (ct, s, t) = self.cell_of(x)?;
        let (mt, a, b) = self.cell_parts(ct, "ps")?;
        let (ins, out) = self.io(mt)?;
        let (_, u0, u1) = self.cell_of(u)?;
        let n = ins.len();
        let key = format!("ps_beside{}{}", before, n);
        let hd = match self.cone_heads.get(&key) {
            Some(&h) => h,
            None => {
                let mut g = Gen { vs: vec![] };
                let (_, _, mt) = self.gmaps(&mut g, n);
                let c0 = if before { Some(g.v(self, "c", mt)) } else { None };
                let av = g.v(self, "a", mt);
                let mut uv = match c0 {
                    Some(c) => { let ut = self.st.arr(mt, c, av); Some(g.v(self, "u", ut)) }
                    None => None,
                };
                let bv = g.v(self, "b", mt);
                let ct = self.st.arr(mt, av, bv);
                let sv = g.v(self, "s", ct);
                let tv = g.v(self, "t", ct);
                let xt = self.st.arr(ct, sv, tv);
                g.v(self, "x", xt);
                if !before {
                    let c = g.v(self, "c", mt);
                    let ut = self.st.arr(mt, bv, c);
                    uv = Some(g.v(self, "u", ut));
                }
                let uv = uv.ok_or("internal: ps")?;
                let (l, r) = if before { (self.vc(uv, sv)?, self.vc(uv, tv)?) } else { (self.vc(sv, uv)?, self.vc(tv, uv)?) };
                let tl = self.infer(l)?;
                let ty = self.st.arr(tl, l, r);
                let h = self.close(&g, ty, if before { "lw3" } else { "rw3" })?;
                self.cone_heads.insert(key, h);
                h
            }
        };
        let mut args = ins;
        if before {
            args.extend([out, u0, a, u, b, s, t, x]);
        } else {
            args.extend([out, a, b, s, t, x, u1, u]);
        }
        self.coh_at(hd, args)
    }
}

/// what `h_all_squares` is instantiated at, on one side: the name of an arrow
struct Side {
    ins: Vec<TmId>,
    obj: TmId,
    args: Vec<TmId>,
    name: TmId,
}

// Squares of a map with two inputs (spec ch. 8 §8.1): m : (A, B ▸ Z) has
// mix(A|B) if its square at the universal arrows of A and of B is invertible.
impl Checker {
    /// □_m : the square of m at the universal arrows, over (A/I, I\B ▸ Z).
    /// This is `mixed` of core.ktt, so the entries are those of (prod)
    pub(crate) fn mix_box(&mut self, m: TmId) -> R<TmId> {
        let (a, b, _) = self.two_inputs(m)?;
        let bi = self.interval()?;
        let iu = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        let i = self.st.tm(Tm::Sg(SgK::Up(3), bi, vec![]));
        let (e, e2) = (self.mm(Mm::EvR, vec![iu, a]), self.mm(Mm::EvL, vec![iu, b]));
        self.sq_at_evals(m, e, e2, i, i)
    }

    fn two_inputs(&mut self, m: TmId) -> R<(TmId, TmId, TmId)> {
        let bad = "Mix(m): m is a map (A, B |> Z) with two inputs (put other inputs into the target first)";
        let t = self.infer(m)?;
        match self.op_parts(t) {
            Some((ins, z)) if ins.len() == 2 => Ok((ins[0], ins[1], z)),
            _ => Err(bad.into()),
        }
    }

    /// m(e, e₂)[–, p, –, –] at q, for e : (R, J ▸ A), e₂ : (K, S ▸ B) and
    /// arrows p of J, q of K
    fn sq_at_evals(&mut self, m: TmId, e: TmId, e2: TmId, p: TmId, q: TmId) -> R<TmId> {
        let at = self.mm(Mm::Comp, vec![m, e, e2]);
        let t = self.infer(at)?;
        let (ins, _) = self.io(t)?;
        let (r, k, s) = (self.slot(ins[0])?, self.slot(ins[2])?, self.slot(ins[3])?);
        let x = self.mcomp_canon(vec![at, r, p, k, s])?;
        self.infer(x)?;
        self.gcyl(x, q)
    }

    /// x(p, –): p in the first slot
    fn first_at(&mut self, x: TmId, objs: &[TmId], p: TmId) -> R<TmId> {
        let mut a = vec![x, p];
        for &y in objs {
            a.push(self.slot(y)?);
        }
        let r = self.mcomp_canon(a)?;
        self.infer(r)?;
        Ok(r)
    }

    /// a ; b for 2-cells between maps, in any gap
    fn vg(&mut self, a: TmId, b: TmId) -> R<TmId> {
        let (mt, x, y) = self.cell_of(a)?;
        let (_, y2, z) = self.cell_of(b)?;
        if y != y2 {
            return Err("ps: cells that do not compose".into());
        }
        let h = self.canon["comp1"];
        let mut s = self.sphere_args(mt);
        s.extend([x, y, a, z, b]);
        self.coh_at(h, s)
    }

    /// v after y, for a 2-cell y between maps X → Y, in either gap, and
    /// v : Y → Z
    fn after_gap(&mut self, v: TmId, y: TmId) -> R<TmId> {
        let (mt, f, g) = self.cell_of(y)?;
        let ((ins, b), tv) = (self.io(mt)?, self.infer(v)?);
        let (_, c) = self.io(tv)?;
        let h = self.canon["whiskR"];
        self.coh_at(h, vec![ins[0], b, f, g, y, c, v])
    }

    /// the square of m at a, an arrow of A in the last gap of (Φ ▸ A), and b,
    /// an arrow of B in the first gap of (Ψ ▸ B):
    /// m(x, b) ; m(a, y′) → m(a, y) ; m(x′, b)
    fn sq_mix(&mut self, m: TmId, a: TmId, b: TmId) -> R<TmId> {
        let (oa, ob, z) = self.two_inputs(m)?;
        let (ma, x, x2) = self.cell_of(a)?;
        let (mb, y, y2) = self.cell_of(b)?;
        let ((phi, a2), (psi, b2)) = (self.io(ma)?, self.io(mb)?);
        if (oa, ob) != (a2, b2) {
            return Err("ps: a square of m needs arrows of its two inputs".into());
        }
        let h = self.h_sq_mix(phi.len(), psi.len())?;
        let mut s = phi;
        s.extend([oa, x, x2, a]);
        s.extend(psi);
        s.extend([ob, y, y2, b, z, m]);
        self.coh_at(h, s)
    }

    fn h_sq_mix(&mut self, n: usize, k: usize) -> R<HeadId> {
        let key = format!("ps_sq{}_{}", n, k);
        if let Some(&h) = self.cone_heads.get(&key) {
            return Ok(h);
        }
        let mut g = Gen { vs: vec![] };
        let star = self.st.star;
        let phi = self.objs_n(&mut g, n, "X");
        let a = g.v(self, "A", star);
        let ma = self.st.multi(phi, a);
        let (f, f2) = (g.v(self, "f", ma), g.v(self, "f'", ma));
        let t = self.st.arr(ma, f, f2);
        let u = g.v(self, "u", t);
        let psi = self.objs_n(&mut g, k, "Y");
        let b = g.v(self, "B", star);
        let mb = self.st.multi(psi, b);
        let (p, p2) = (g.v(self, "g", mb), g.v(self, "g'", mb));
        let t = self.gap_cell(k, 0, mb, p, p2);
        let v = g.v(self, "v", t);
        let z = g.v(self, "Z", star);
        let t = self.st.multi(vec![a, b], z);
        let m = g.v(self, "m", t);
        let at = |ck: &mut Self, x: TmId, y: TmId| -> R<TmId> {
            let r = ck.mm(Mm::Comp, vec![m, x, y]);
            ck.infer(r)?;
            Ok(r)
        };
        let (c1, c2) = (at(self, f, v)?, at(self, u, p2)?);
        let l = self.vg(c1, c2)?;
        let (c1, c2) = (at(self, u, p)?, at(self, f2, v)?);
        let r = self.vg(c1, c2)?;
        let tl = self.infer(l)?;
        let ty = self.st.arr(tl, l, r);
        let h = self.close(&g, ty, "sq")?;
        self.cone_heads.insert(key, h);
        Ok(h)
    }

    /// x(h, h₂) for a cell x between 2-cells in the middle gap of (R, S ▸ Z)
    fn w3_two(&mut self, x: TmId, h: TmId, h2: TmId) -> R<TmId> {
        let r = self.mm(Mm::Comp, vec![x, h, h2]);
        self.infer(r)?;
        Ok(r)
    }

    /// Inv of t = f ∘ (g₁, …, gₙ) with one argument x a cell, from Inv(x):
    /// the operation over (…, x, …) of the same type has it by (coh), and it
    /// is ≡ t by a coherence, since (planar) reads both as x between the maps
    pub(crate) fn mcomp_inv(&mut self, t: TmId, a: &[TmId]) -> R<El> {
        let star = self.st.star;
        let mut tys = vec![];
        for &x in a {
            tys.push(self.arg_ty(x)?);
        }
        let mut cells = (0..a.len()).filter(|&i| self.op_parts(tys[i]).is_none());
        let (Some(p), None) = (cells.next(), cells.next()) else { return Err("Inv of a composite of maps".into()) };
        self.inv_coh(a[p])?;
        let cg = self.cell_gap(tys[p])? as usize;
        let mut maps = vec![];
        for (i, &ty) in tys.iter().enumerate() {
            let (base, pairs) = self.hsphere(ty).ok_or("ps: a composite of maps")?;
            let (ins, out) = self.io(base)?;
            maps.push((ins, out, if i == p { pairs } else { vec![] }, matches!(self.st.tmd(a[i]), Tm::MM(Mm::Slot, _))));
        }
        // the arguments of the head, in the order of the entries below
        let mut sig = vec![];
        for i in (1..a.len()).chain([0]) {
            let (ins, out, pairs, slot) = &maps[i];
            if i > 0 && !slot {
                sig.extend(ins.iter().copied());
            }
            sig.push(*out);
            if !slot {
                sig.extend(pairs.iter().flat_map(|&(x, y)| [x, y]));
                sig.push(a[i]);
            }
        }
        let key = format!("ps_mcomp{}_{}_{:?}", p, cg, maps.iter().map(|m| (if m.3 { -1 } else { m.0.len() as i32 }, m.2.len())).collect::<Vec<_>>());
        let (h, hk) = match (self.cone_heads.get(&key), self.cone_heads.get(&(key.clone() + "k"))) {
            (Some(&h), Some(&k)) => (h, k),
            _ => {
                let mut g = Gen { vs: vec![] };
                let mut ga = vec![star; a.len()];
                let mut outs = vec![];
                for i in (1..a.len()).chain([0]) {
                    let (ins, _, pairs, slot) = &maps[i];
                    let ws = if i == 0 { outs.clone() } else if *slot { vec![] } else { self.objs_n(&mut g, ins.len(), "X") };
                    let o = g.v(self, "Y", star);
                    if i > 0 {
                        outs.push(o);
                    }
                    if *slot {
                        ga[i] = self.slot(o)?;
                        continue;
                    }
                    let mut ty = self.st.multi(ws, o);
                    for d in 0..pairs.len() {
                        let (x, y) = (g.v(self, "a", ty), g.v(self, "b", ty));
                        ty = if d == 0 { self.gap_cell(ins.len(), cg, ty, x, y) } else { self.st.arr(ty, x, y) };
                    }
                    ga[i] = g.v(self, "f", ty);
                }
                let gt = self.mm(Mm::Comp, ga);
                let ty = self.infer(gt)?;
                let h = self.close(&g, ty, "mcomp")?;
                let args: Vec<TmId> = g.vs.iter().map(|&v| self.st.var(v)).collect();
                let x = self.coh_at(h, args)?;
                let ty = self.st.ty(Ty::Eqv(ty, x, gt));
                let k = self.close(&g, ty, "mcomp_k")?;
                self.cone_heads.insert(key.clone(), h);
                self.cone_heads.insert(key + "k", k);
                (h, k)
            }
        };
        let x = self.coh_at(h, sig.clone())?;
        let ix = self.inv_coh(x)?;
        let k = self.coh_at(hk, sig)?;
        let (_, _, y) = self.eq_ends(k)?;
        if y != t {
            return Err("internal: ps: a composite in another spelling".into());
        }
        self.sconj(ix, k)
    }

    /// Inv(Y) from Inv(X) as `h_moved` and `inv_moved` do, in a context g with
    /// no ≡ entry: Y ≡ α ; X′ ; β for X′ the cell X moved along coherences κ₀, κ₁
    /// of type ≡ between the ends, and coherences α, β between the sides. `sig` is the instance of g, xi and
    /// ii are X and its Inv there
    fn inv_between(&mut self, g: &Gen, x: TmId, y: TmId, sig: &[TmId], xi: TmId, ii: El) -> R<El> {
        let args: Vec<TmId> = g.vs.iter().map(|&v| self.st.var(v)).collect();
        let (_, s, _) = self.cell_of(x)?;
        let (ct2, s2, t2) = self.cell_of(y)?;
        let ((mt, a, b), (mt2, a2, b2)) = (self.cell_of(s)?, self.cell_of(s2)?);
        if mt != mt2 {
            return Err("ps: the two cells are between maps of different types".into());
        }
        let (mut x1, mut heads) = (x, vec![]);
        let ends = (a, b) != (a2, b2);
        if ends {
            let ty = self.st.ty(Ty::Eqv(mt, a, a2));
            let h0 = self.close(g, ty, "ps_e0")?;
            let ty = self.st.ty(Ty::Eqv(mt, b, b2));
            let h1 = self.close(g, ty, "ps_e1")?;
            let (k0, k1) = (self.coh_at(h0, args.clone())?, self.coh_at(h1, args.clone())?);
            x1 = self.moved_ends(k0, x, k1)?;
            heads.extend([h0, h1]);
        }
        let (_, s1, t1) = self.cell_of(x1)?;
        let ty = self.st.arr(ct2, s2, s1);
        let ha = self.close(g, ty, "ps_a")?;
        let ty = self.st.arr(ct2, t1, t2);
        let hb = self.close(g, ty, "ps_b")?;
        let (al, be) = (self.coh_at(ha, args.clone())?, self.coh_at(hb, args)?);
        let l = self.comp(al, x1)?;
        let l = self.comp(l, be)?;
        let ty = self.eqv_of(l, y)?;
        let hs = self.close(g, ty, "ps_S")?;
        // the same at sig
        let mut xs = xi;
        if ends {
            let (k0, k1) = (self.coh_at(heads[0], sig.to_vec())?, self.coh_at(heads[1], sig.to_vec())?);
            xs = self.moved_ends(k0, xi, k1)?;
        }
        let (al, be) = (self.coh_at(ha, sig.to_vec())?, self.coh_at(hb, sig.to_vec())?);
        let l = self.comp(al, xs)?;
        let l = self.comp(l, be)?;
        let il = self.inv_with(l, xi, ii)?;
        let k = self.coh_at(hs, sig.to_vec())?;
        self.sconj(il, k)
    }

    /// the 3-cell x : s → t moved to mv(s; k₀, k₁) → mv(t; k₀, k₁)
    fn moved_ends(&mut self, k0: TmId, x: TmId, k1: TmId) -> R<TmId> {
        let (_, s, t) = self.cell_of(x)?;
        let (s2, t2) = (self.mv(s, k0, k1)?, self.mv(t, k0, k1)?);
        let (ks, kt) = (self.refl_any(s2)?, self.refl_any(t2)?);
        self.mv2_at(k0, k1, ks, kt, x)
    }

    /// The entries of one side in the context of `h_all_squares`: Φ, R, J, A,
    /// h : (Φ ▸ R), the evaluation e, p : p₀ → p₁ in J, L ≡ h ; e, and the
    /// arrow u : f → f′ with κ₀, κ₁, κᵢ (sheet §6, (arrow)). `first` puts J
    /// before the other input, and the arrow in the first gap
    fn side_ctx(&mut self, g: &mut Gen, n: usize, first: bool) -> R<(TmId, TmId, TmId, TmId, TmId)> {
        let star = self.st.star;
        let ws = self.objs_n(g, n, "W");
        let r = g.v(self, "R", star);
        let j = g.v(self, "J", star);
        let a = g.v(self, "A", star);
        let t = self.st.multi(ws.clone(), r);
        let h = g.v(self, "h", t);
        let t = self.st.multi(if first { vec![j, r] } else { vec![r, j] }, a);
        let e = g.v(self, "e", t);
        let (_, _, p) = self.points(g, j, "p");
        let (_, p0, p1) = self.cell_of(p)?;
        let mut lin = ws.clone();
        if first { lin.insert(0, j) } else { lin.push(j) }
        let lt = self.st.multi(lin, a);
        let l = g.v(self, "L", lt);
        let sj = self.slot(j)?;
        let he = self.mcomp_canon(if first { vec![e, sj, h] } else { vec![e, h, sj] })?;
        self.infer(he)?;
        let t = self.st.ty(Ty::Eqv(lt, he, l));
        g.v(self, "r", t);
        let mt = self.st.multi(ws.clone(), a);
        let at = |ck: &mut Self, p: TmId| if first { ck.first_at(l, &ws, p) } else { ck.last_at(l, &ws, p) };
        let (l0, l1, li) = (at(self, p0)?, at(self, p1)?, at(self, p)?);
        let f = g.v(self, "f", mt);
        let t = self.st.ty(Ty::Eqv(mt, l0, f));
        let k0 = g.v(self, "k0", t);
        let f2 = g.v(self, "f'", mt);
        let t = self.st.ty(Ty::Eqv(mt, l1, f2));
        let k1 = g.v(self, "k1", t);
        let t = self.gap_cell(n, if first { 0 } else { n }, mt, f, f2);
        let u = g.v(self, "u", t);
        let ml = self.mv(li, k0, k1)?;
        let t = self.eqv_of(ml, u)?;
        g.v(self, "ki", t);
        Ok((a, h, e, p, u))
    }

    /// the arguments for `side_ctx` at an arrow u, with J := I
    fn side_at(&mut self, u: TmId, first: bool) -> R<Side> {
        let (mt, f, f2) = self.cell_of(u)?;
        let tu = self.infer(u)?;
        let (ws, a) = self.io(mt)?;
        if self.cell_gap(tu)? as usize != if first { 0 } else { ws.len() } {
            return Err("ps: a square needs its two arrows in neighbouring gaps".into());
        }
        let ev = self.eval_args(a, first)?;
        let bi = self.interval()?;
        let row = if first { Row::L } else { Row::R };
        let mut arr = vec![];
        for k in [SgK::ArrL, SgK::ArrK0, SgK::ArrK1, SgK::ArrKi] {
            let x = self.st.tm(Tm::Sg(k, bi, vec![f, f2, u]));
            self.infer(x)?;
            arr.push(x);
        }
        let h = self.st.tm(Tm::MM(Mm::CutC(row), vec![arr[0]]));
        self.infer(h)?;
        let rho = self.st.tm(Tm::Res(ResK::Cell(row), vec![arr[0]]));
        self.infer(rho)?;
        let mut args = ws.clone();
        args.extend_from_slice(&ev[..3]);
        args.push(h);
        args.extend_from_slice(&ev[3..]);
        args.extend([arr[0], rho, f, arr[1], f2, arr[2], u, arr[3]]);
        Ok(Side { ins: ws, obj: a, args, name: h })
    }

    /// S : mv2(…; □(h, h₂)) ≡ the square of m at a and b
    fn h_all_squares(&mut self, n: usize, k: usize) -> R<Moved> {
        let key = 1000 + 100 * n + k;
        if let Some(&m) = self.ps_moved.get(&key) {
            return Ok(Moved(m));
        }
        let mut g = Gen { vs: vec![] };
        let (a, h, e, p, u) = self.side_ctx(&mut g, n, false)?;
        let (b, h2, e2, q, v) = self.side_ctx(&mut g, k, true)?;
        let z = g.v(self, "Z", self.st.star);
        let t = self.st.multi(vec![a, b], z);
        let m = g.v(self, "m", t);
        let x = self.sq_at_evals(m, e, e2, p, q)?;
        let x = self.w3_two(x, h, h2)?;
        let y = self.sq_mix(m, u, v)?;
        let r = self.h_moved(&g, x, y)?;
        self.ps_moved.insert(key, r.0);
        Ok(r)
    }

    /// Inv of the square of m at a and b, from Inv(□_m)
    fn sq_mix_inv(&mut self, m: TmId, a: TmId, b: TmId) -> R<El> {
        let ib = self.mix_inv(m)?;
        let bx = self.mix_box(m)?;
        let (s, s2) = (self.side_at(a, false)?, self.side_at(b, true)?);
        let (oa, ob, z) = self.two_inputs(m)?;
        if (oa, ob) != (s.obj, s2.obj) {
            return Err("ps: a square of m needs arrows of its two inputs".into());
        }
        let mv = self.h_all_squares(s.ins.len(), s2.ins.len())?;
        let x = self.w3_two(bx, s.name, s2.name)?;
        let ix = self.inv_with(x, bx, ib)?;
        let mut args = s.args;
        args.extend(s2.args);
        args.extend([z, m]);
        self.inv_moved(mv, &args, x, ix)
    }

    /// Inv(□_m): the entries of a variable, or for m(u, v) those of m
    pub(crate) fn mix_inv(&mut self, m: TmId) -> R<El> {
        let not = format!("{} has no mix here: neither entries of Inv(□) nor a composite of such a map", self.pp(m));
        match self.st.tmd(m).clone() {
            Tm::Var(v) => self.mix_hyp.get(&v).copied().ok_or(not),
            Tm::MM(Mm::Comp, a) if a.len() == 3 => {
                let (oa, ob, z) = self.two_inputs(m)?;
                self.mix_inv(a[0]).map_err(|_| not)?;
                let (ia, ib, _) = self.two_inputs(a[0])?;
                // over (A′, u : A′ → A, B′, v : B′ → B, Z, m) and one evaluation
                // on each side; for an empty slot A′ is A, and there is no u
                let gone = [self.is_slot(a[1]), self.is_slot(a[2])];
                let mut g = Gen { vs: vec![] };
                let star = self.st.star;
                let mut half = |ck: &mut Self, first: bool| -> R<(TmId, TmId, TmId, TmId, TmId)> {
                    let (r, j, a2) = (g.v(ck, "R", star), g.v(ck, "J", star), g.v(ck, "A'", star));
                    let a = if gone[first as usize] { a2 } else { g.v(ck, "A", star) };
                    let t = ck.st.multi(if first { vec![j, r] } else { vec![r, j] }, a2);
                    let e = g.v(ck, "e", t);
                    let (_, _, p) = ck.points(&mut g, j, "p");
                    let ep = if first { ck.first_at(e, &[r], p)? } else { ck.last_at(e, &[r], p)? };
                    if gone[first as usize] {
                        return Ok((a, e, p, ck.slot(a)?, ep));
                    }
                    let t = ck.st.multi(vec![a2], a);
                    let u = g.v(ck, "u", t);
                    Ok((a, e, p, u, ck.after_gap(u, ep)?))
                };
                let (ga, e, p, u, au) = half(self, false)?;
                let (gb, e2, q, v, bv) = half(self, true)?;
                let gz = g.v(self, "Z", star);
                let t = self.st.multi(vec![ga, gb], gz);
                let gm = g.v(self, "m", t);
                let x = self.sq_mix(gm, au, bv)?;
                let mm = self.mm(Mm::Comp, vec![gm, u, v]);
                self.infer(mm)?;
                let y = self.sq_at_evals(mm, e, e2, p, q)?;
                let mv = self.h_moved(&g, x, y)?;
                // at the two evaluations of A′ and B′
                let mut args = vec![];
                for (o, first, i, w) in [(oa, false, ia, a[1]), (ob, true, ib, a[2])] {
                    let v = self.eval_args(o, first)?;
                    args.extend_from_slice(&v[..3]);
                    if !gone[first as usize] {
                        args.push(i);
                    }
                    args.extend_from_slice(&v[3..]);
                    if !gone[first as usize] {
                        args.push(w);
                    }
                }
                args.extend([z, a[0]]);
                let all: Vec<TmId> = g.vs.iter().map(|&v| self.st.var(v)).collect();
                let (au, bv, x) = (self.at_sig(au, &all, &args), self.at_sig(bv, &all, &args), self.at_sig(x, &all, &args));
                self.infer(x)?;
                let ix = self.sq_mix_inv(a[0], au, bv)?;
                self.inv_moved(mv, &args, x, ix)
            }
            // m ; r: its square at the universal arrows is that of m, then r
            Tm::Coh(h, a) if h == self.canon["comp0"] => {
                let (m0, z2, r0) = (a[2], a[3], a[4]);
                self.mix_inv(m0).map_err(|_| not)?;
                let (oa, ob, z) = self.two_inputs(m0)?;
                let (ea, eb) = (self.eval_args(oa, false)?, self.eval_args(ob, true)?);
                let (u, v) = (self.last_at(ea[3], &[ea[0]], ea[6])?, self.first_at(eb[3], &[eb[0]], eb[6])?);
                let ix = self.sq_mix_inv(m0, u, v)?;
                let x0 = self.sq_mix(m0, u, v)?;
                // the plain square of m, then r, is that of m ; r
                let mut g = Gen { vs: vec![] };
                let star = self.st.star;
                let mut half = |ck: &mut Self, first: bool| -> R<(TmId, TmId)> {
                    let (x, a) = (g.v(ck, "X", star), g.v(ck, "A", star));
                    let t = ck.st.multi(vec![x], a);
                    let (f, f2) = (g.v(ck, "f", t), g.v(ck, "f'", t));
                    let t = ck.gap_cell(1, if first { 0 } else { 1 }, t, f, f2);
                    Ok((a, g.v(ck, "u", t)))
                };
                let (ga, gu) = half(self, false)?;
                let (gb, gv) = half(self, true)?;
                let gz = g.v(self, "Z", star);
                let t = self.st.multi(vec![ga, gb], gz);
                let gm = g.v(self, "m", t);
                let gz2 = g.v(self, "Z'", star);
                let t = self.st.multi(vec![gz], gz2);
                let gr = g.v(self, "r", t);
                let x = self.sq_mix(gm, gu, gv)?;
                let xg = self.after(gr, x)?;
                let mr = self.after(gr, gm)?;
                let y = self.sq_mix(mr, gu, gv)?;
                let ((_, u0, u1), (_, v0, v1)) = (self.cell_of(u)?, self.cell_of(v)?);
                let args = vec![ea[0], oa, u0, u1, u, eb[0], ob, v0, v1, v, z, m0, z2, r0];
                let x = self.after(r0, x0)?;
                let ix = self.inv_with(x, x0, ix)?;
                let iy = self.inv_between(&g, xg, y, &args, x, ix)?;
                // and the plain square at the universal arrows is the box
                let mut g = Gen { vs: vec![] };
                let mut half = |ck: &mut Self, first: bool| -> R<(TmId, TmId, TmId, TmId)> {
                    let (r, j, a) = (g.v(ck, "R", star), g.v(ck, "J", star), g.v(ck, "A", star));
                    let t = ck.st.multi(if first { vec![j, r] } else { vec![r, j] }, a);
                    let e = g.v(ck, "e", t);
                    let (_, _, p) = ck.points(&mut g, j, "p");
                    let ep = if first { ck.first_at(e, &[r], p)? } else { ck.last_at(e, &[r], p)? };
                    Ok((a, e, p, ep))
                };
                let (ga, e, p, ep) = half(self, false)?;
                let (gb, e2, q, eq) = half(self, true)?;
                let gz = g.v(self, "Z", star);
                let t = self.st.multi(vec![ga, gb], gz);
                let gm = g.v(self, "m", t);
                let x = self.sq_mix(gm, ep, eq)?;
                let y = self.sq_at_evals(gm, e, e2, p, q)?;
                let mv = self.h_moved(&g, x, y)?;
                let mut args = ea;
                args.extend(eb);
                args.extend([z2, m]);
                let x = self.sq_mix(m, u, v)?;
                self.inv_moved(mv, &args, x, iy)
            }
            _ => Err(not),
        }
    }

    /// the universal arrow of a: its residual, I, a, the evaluation, 0, 1, i
    fn eval_args(&mut self, a: TmId, first: bool) -> R<Vec<TmId>> {
        let bi = self.interval()?;
        let iu = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        let (r, e) = if first {
            (self.mm(Mm::LRes, vec![iu, a]), self.mm(Mm::EvL, vec![iu, a]))
        } else {
            (self.mm(Mm::RRes, vec![a, iu]), self.mm(Mm::EvR, vec![iu, a]))
        };
        let mut v = vec![r, iu, a, e];
        v.extend((1..=3).map(|x| self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]))));
        Ok(v)
    }

    /// Inv(t) for a coherence t that is the square of a map m with mix, in
    /// some bracketing. None if t is of another form
    pub(crate) fn mix_try(&mut self, t: TmId) -> R<Option<El>> {
        let Tm::Coh(h, sig) = self.st.tmd(t).clone() else { return Ok(None) };
        let hty = self.st.heads.get(h).ty;
        if self.mix_hyp.is_empty() || self.st.ty_dim(hty) != 3 || self.check_head(h)?.coh_case {
            return Ok(None);
        }
        // the generic m, and the chains of cells into its two inputs
        let gens = self.head_gens_pub(h);
        let star = self.st.star;
        let (mut maps, mut cells) = (vec![], vec![]);
        for &x in &gens {
            let tx = self.infer(x)?;
            match self.st.tyd(tx).clone() {
                Ty::Star => {}
                _ if self.op_parts(tx).is_some() => maps.push(x),
                Ty::Arr(b, s, u) | Ty::Gap(_, b, s, u) if b != star && self.op_parts(b).is_some() => cells.push((x, s, u)),
                _ => return Ok(None),
            }
        }
        let mut found = None;
        for &m in &maps {
            let Ok((a, b, _)) = self.two_inputs(m) else { continue };
            if cells.iter().any(|c| c.1 == m || c.2 == m) {
                continue;
            }
            let chain = |me: &mut Self, o: TmId| -> R<Option<TmId>> {
                let mut into = vec![];
                for c in &cells {
                    let tc = me.infer(c.1)?;
                    if me.io(tc)?.1 == o { into.push(*c); }
                }
                let Some(mut c) = into.iter().find(|c| !into.iter().any(|d| d.2 == c.1)).copied() else { return Ok(None) };
                let mut r = c.0;
                while let Some(&d) = into.iter().find(|d| d.1 == c.2) {
                    r = me.vg(r, d.0)?;
                    c = d;
                }
                Ok(Some(r))
            };
            if let (Some(u), Some(v)) = (chain(self, a)?, chain(self, b)?) {
                found = Some((m, u, v));
            }
        }
        let Some((m, u, v)) = found else { return Ok(None) };
        let (mi, ui, vi) = (self.at_sig(m, &gens, &sig), self.at_sig(u, &gens, &sig), self.at_sig(v, &gens, &sig));
        self.infer(ui)?;
        self.infer(vi)?;
        let ii = self.sq_mix_inv(mi, ui, vi)?;
        let y = self.st.tm(Tm::Coh(h, gens.clone()));
        let x = self.sq_mix(m, u, v)?;
        if x == y {
            return Ok(Some(ii));
        }
        let g = self.gen_of(&gens);
        let xi = self.at_sig(x, &gens, &sig);
        self.infer(xi)?;
        self.inv_between(&g, x, y, &sig, xi, ii).map(Some)
    }
}

/// the one source of a type of maps
fn xi_one(ck: &mut Checker, mt: TyId) -> R<TmId> {
    match ck.io(mt)?.0[..] {
        [r] => Ok(r),
        _ => Err("ps: a map with one input expected".into()),
    }
}
