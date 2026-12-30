//! (T-lim) at `grpd_k`, for a cone of legs L with legs π_j : L → A_j: Inv of a
//! cell θ of level ℓ ≥ 2 in the last gap of (W⃗ ▸ L), from the Inv of its legs.
//! At θ := ev_k it is the grpd_k datum of L from those of the A_j. One
//! construction for every ℓ (`notes/checker-grpd-k.md`, "A cone of legs").
//!
//! **The free ℓ-cell.** Let Σ be the first signature
//!
//! ```text
//! Σ := (C : ⋆, s₀, t₀ : W⃗ → C, …, s, t : s_{ℓ−2} → t_{ℓ−2}, m : s → t)
//! ```
//!
//! F its first structure and υ_e its entries. θ with its ends is a structure of
//! Σ on L, so there is f : F → L with υ_m ▹ f ≡ θ, up to moves. Let y_e := υ_e ▹ f.
//! Let f° : F → L be the lift of (L, y_{s₀}, …, y_s, y_s, |refl|), the same cells
//! with the last one an identity.
//!
//! **At a leg.** e : y_s ▹ π ≡ y_t ▹ π and d : |e| ≡ y_m ▹ π are the Inv of
//! y_m ▹ π. Over e and d, f ▹ π is a morphism from υ to τ° := (A, y_{s₀} ▹ π,
//! …, y_s ▹ π, y_s ▹ π, |refl| ▹ π), and f° ▹ π is one without them. By (unit)
//! each is ≡ [τ°], so f° ▹ π ≡ f ▹ π.
//!
//! **Back.** (unit) of L gives K : f° ≡ f. υ_m ▹ f° is |refl| up to moves, so
//! it has Inv by (coh). Along K, υ_m ▹ f has it, and then θ.
//!
//! No boundary has to be held fixed, since the legs are compared as maps out of
//! F. The entries are numbered as in grpdk.rs: 0 is the carrier C, 2j + 1 and
//! 2j + 2 are s_j and t_j, 2ℓ + 1 is m. A family n_e : mvd(n below e; x_e) ≡ z_e
//! is given for all entries e ≥ 1.

use crate::check::Checker;
use crate::grpd::Gen;
use crate::syntax::*;

type R<T> = Result<T, String>;
type Pair = (TmId, TmId);

/// the entries below the level of e
fn lo(e: usize) -> usize {
    2 * ((e - 1) / 2)
}

/// the two morphisms υ → τ° at a leg
#[derive(Clone, Copy, PartialEq)]
enum Side {
    /// f ▹ π, over e and d
    Given,
    /// f° ▹ π
    Refl,
}

impl Checker {
    /// Σ_ℓ(W⃗)
    fn free_globe(&mut self, ws: &[TmId], l: usize) -> R<StructureId> {
        let key = (self.st.tm(Tm::MM(Mm::Lst, ws.to_vec())), l + (1 << 16));
        if let Some(&b) = self.globe_cones.get(&key) {
            return Ok(b);
        }
        let star = self.st.star;
        let mut g = Gen { vs: vec![] };
        let c = g.v(self, "C", star);
        let mt = self.st.multi(ws.to_vec(), c);
        self.globe(&mut g, mt, l, "m");
        let mut es = vec![];
        for j in 0..g.vs.len() {
            let ty = self.st.vars[g.vs[j] as usize].ty;
            es.push(Entry { ty: self.st.close_ty(ty, &g.vs[..j]) });
        }
        let names = g.vs.iter().map(|&v| self.st.vars[v as usize].name.clone()).collect();
        let b = self.sig_mk(false, es);
        self.st.structure_names.entry(b).or_insert(names);
        self.check_structure(b)?;
        self.sig_table(b)?;
        self.globe_cones.insert(key, b);
        Ok(b)
    }

    /// x ▹ h, for a cell x of any dimension between maps with any inputs, over
    /// the list of its inputs
    fn post(&mut self, x: TmId, h: TmId) -> R<TmId> {
        let (mt, ps) = self.sph(x)?;
        let (ws, c) = self.io(mt)?;
        let (n, d) = (ws.len(), ps.len());
        if n == 1 || d <= 1 {
            return self.wmap(x, h, false);
        }
        let hd = self.head_kept(format!("gl_post{}_{}", n, d), |ck| {
            let mut g = Gen { vs: vec![] };
            let (_, c, mt) = ck.gmaps(&mut g, n);
            let x = ck.globe(&mut g, mt, d, "x");
            let star = ck.st.star;
            let a = g.v(ck, "A", star);
            let t = ck.st.arr(star, c, a);
            let h = g.v(ck, "h", t);
            let (_, s, t) = ck.cell_of(x)?;
            let (s, t) = (ck.post(s, h)?, ck.post(t, h)?);
            let ts = ck.infer(s)?;
            let ty = ck.st.arr(ts, s, t);
            ck.gen_head(&g, ty, "wmap")
        })?;
        let th = self.infer(h)?;
        let (_, _, a) = self.arr_parts(th, "a map")?;
        let mut args = ws;
        args.push(c);
        args.extend(self.globe_args(&ps, x));
        args.extend([a, h]);
        self.coh_at(hd, args)
    }

    /// z_e's type: mvd(n below e; x) ≡ z
    fn fam_ty(&mut self, ns: &[TmId], e: usize, x: TmId, z: TmId) -> R<TyId> {
        let l = self.kmv(&Self::below(ns, e), x)?;
        self.eqv_of(l, z)
    }

    /// a variable z_e with the type of x moved, and n_e
    fn fam_var(&mut self, g: &mut Gen, ns: &[TmId], e: usize, x: TmId, nm: &str) -> R<Pair> {
        let l = self.kmv(&Self::below(ns, e), x)?;
        let t = self.infer(l)?;
        let z = g.v(self, &format!("{}{}", nm, e), t);
        let t = self.eqv_of(l, z)?;
        Ok((z, g.v(self, &format!("n{}{}", nm, e), t)))
    }

    /// the variables of an entry e over the cells x given so far
    fn cell_var(&mut self, g: &mut Gen, mt: TyId, xs: &[TmId], e: usize, nm: &str) -> TmId {
        let mut ty = mt;
        for j in 0..lo(e) / 2 {
            ty = self.st.arr(ty, xs[2 * j], xs[2 * j + 1]);
        }
        g.v(self, &format!("{}{}", nm, e), ty)
    }

    // ---------------------------------------------------------------
    // a morphism's cells with explicit whiskerings

    /// σ_e⟨h⟩, the left side of h_e
    fn mor_lhs(&mut self, b: StructureId, sg: &[TmId], tau: &[TmId], h: &[TmId], e: usize) -> R<TmId> {
        let (nat, _) = self.sig_cty(b, sg, e)?;
        let bj = self.sig_prefix(b, e)?;
        let mut a = sg[..e].to_vec();
        a.extend_from_slice(&tau[..e]);
        a.extend_from_slice(&h[..e]);
        a.push(sg[e]);
        let t = self.st.tm(Tm::Sg(nat, bj, a));
        self.infer(t)?;
        Ok(t)
    }

    /// D_e(τ, h) : mvd(N below e; σ_e ▹ h_C) ≡ σ_e⟨h⟩, by (nat)
    fn mor_d(&mut self, b: StructureId, sg: &[TmId], tau: &[TmId], h: &[TmId], e: usize) -> R<TmId> {
        let (cc, bj, p) = self.mor_dc(b, sg, e)?;
        let mut a = sg[..e].to_vec();
        a.extend_from_slice(&tau[..e]);
        a.extend_from_slice(&h[..e]);
        a.push(p);
        let t = self.st.tm(Tm::Sg(SgK::Nat(cc), bj, a));
        self.infer(t)?;
        Ok(t)
    }

    /// N_e(τ, h) := D_e ; h_e : mvd(N below e; σ_e ▹ h_C) ≡ τ_e, for e = 1, …, n
    fn mor_ns(&mut self, b: StructureId, sg: &[TmId], tau: &[TmId], h: &[TmId], n: usize) -> R<Vec<TmId>> {
        let mut ns = vec![];
        for e in 1..=n {
            let d = self.mor_d(b, sg, tau, h, e)?;
            ns.push(self.etr_g(d, h[e])?);
        }
        Ok(ns)
    }

    /// the type of D_e, closed, the part of Σ it is over, and its value at 1_σ
    fn mor_dc(&mut self, b: StructureId, sg: &[TmId], e: usize) -> R<(TyId, StructureId, TmId)> {
        let bj = self.sig_prefix(b, e)?;
        let key = (bj, sg[..=e].to_vec());
        if let Some(&(cc, p)) = self.grpdk_names.get(&key) {
            return Ok((cc, bj, p));
        }
        let (blk, tt) = self.sig_generic(bj, &sg[..e], e)?;
        let ht: Vec<TmId> = blk[e..].iter().map(|&v| self.st.var(v)).collect();
        let ns = self.mor_ns(b, sg, &tt, &ht, lo(e))?;
        let x = self.post(sg[e], ht[0])?;
        let q = self.mor_lhs(b, sg, &tt, &ht, e)?;
        let ty = self.fam_ty(&ns, e, x, q)?;
        let cc = self.st.close_ty(ty, &blk);
        // at 1_σ
        let n = self.sph_ins(sg[1])?;
        let hd = self.mor_d1_head(n, e)?;
        let bi = self.sig_prefix(b, e + 1)?;
        let one = self.sig_id_upto(bi, &sg[..=e], e + 1)?;
        let mut a = self.sph_objs(sg[1])?;
        a.extend_from_slice(&sg[1..=lo(e)]);
        a.push(sg[e]);
        for i in 1..=lo(e) {
            let (ci, bi, pi) = self.mor_dc(b, sg, i)?;
            let mut n = sg[..i].to_vec();
            n.push(pi);
            let nb = self.st.tm(Tm::Sg(SgK::NatB(ci), bi, n));
            self.infer(nb)?;
            let q = self.mor_lhs(b, sg, sg, &one, i)?;
            let d = self.mor_d(b, sg, sg, &one, i)?;
            a.extend([q, one[i], d, nb]);
        }
        let q = self.mor_lhs(b, sg, sg, &one, e)?;
        a.extend([q, one[e]]);
        let p = self.coh_at(hd, a)?;
        self.grpdk_names.insert(key, (cc, p));
        Ok((cc, bj, p))
    }

    fn sph_objs(&mut self, x: TmId) -> R<Vec<TmId>> {
        let (mt, _) = self.sph(x)?;
        let (mut a, c) = self.io(mt)?;
        a.push(c);
        Ok(a)
    }

    fn sph_ins(&mut self, x: TmId) -> R<usize> {
        Ok(self.sph_objs(x)?.len() - 1)
    }

    /// D_e at 1_σ. Over a generic σ and, for each entry i below e, q_i := σ_i⟨1⟩,
    /// r_i := 1_i : q_i ≡ σ_i, D_i, and the cell of (nat-β) from D_i to its value
    fn mor_d1_head(&mut self, n: usize, e: usize) -> R<HeadId> {
        let j = (e - 1) / 2;
        self.head_kept(format!("gl_d{}_{}", n, j), |ck| {
            let mut g = Gen { vs: vec![] };
            let (ws, c, mt) = ck.gmaps(&mut g, n);
            ck.globe(&mut g, mt, j, "x");
            let xs: Vec<TmId> = g.vs[n + 1..].iter().map(|&v| ck.st.var(v)).collect();
            let one = ck.id(c)?;
            let mut base = ws.clone();
            base.push(c);
            let (mut ns, mut more) = (vec![], vec![]);
            for i in 1..=2 * j + 1 {
                let x0 = xs[i - 1];
                let tx = ck.infer(x0)?;
                let q = g.v(ck, &format!("q{}", i), tx);
                let t = ck.st.ty(Ty::Eqv(tx, q, x0));
                let r = g.v(ck, &format!("r{}", i), t);
                let w = ck.post(x0, one)?;
                let dt = ck.fam_ty(&ns, i, w, q)?;
                if i == 2 * j + 1 {
                    return ck.gen_head(&g, dt, "nat₁");
                }
                let d = g.v(ck, &format!("d{}", i), dt);
                let h = ck.mor_d1_head(n, i)?;
                let mut a = base.clone();
                a.extend_from_slice(&xs[..lo(i)]);
                a.push(x0);
                a.extend_from_slice(&more[..4 * lo(i)]);
                a.extend([q, r]);
                let p = ck.coh_at(h, a)?;
                let t = ck.st.ty(Ty::Eqv(dt, d, p));
                let bt = g.v(ck, &format!("b{}", i), t);
                more.extend([q, r, d, bt]);
                ns.push(ck.etr_g(d, r)?);
            }
            Err("internal: (T-lim) at grpd_k".into())
        })
    }

    // ---------------------------------------------------------------
    // families turned round, and associativity

    /// n′_e : mvd(n′ below e; z_e) ≡ x_e, from n_e : mvd(n below e; x_e) ≡ z_e
    fn fam_flip(&mut self, objs: &[TmId], xs: &[TmId], zs: &[TmId], ns: &[TmId]) -> R<Vec<TmId>> {
        let mut out = vec![];
        for e in 1..=xs.len() {
            let h = self.flip_head(objs.len() - 1, (e - 1) / 2)?;
            let mut a = objs.to_vec();
            for i in (1..=lo(e)).chain([e]) {
                a.extend([xs[i - 1], zs[i - 1], ns[i - 1]]);
            }
            out.push(self.coh_at(h, a)?);
        }
        Ok(out)
    }

    fn flip_head(&mut self, n: usize, j: usize) -> R<HeadId> {
        self.head_kept(format!("gl_flip{}_{}", n, j), |ck| {
            let mut g = Gen { vs: vec![] };
            let (ws, c, mt) = ck.gmaps(&mut g, n);
            let (xs, zs, ns) = ck.fam_ctx(&mut g, mt, 2 * j + 1)?;
            let objs = [ws, vec![c]].concat();
            let inv = ck.fam_flip(&objs, &xs[..2 * j], &zs[..2 * j], &ns[..2 * j])?;
            let t = ck.fam_ty(&inv, 2 * j + 1, zs[2 * j], xs[2 * j])?;
            ck.gen_head(&g, t, "flip")
        })
    }

    /// generic x_e, z_e and n_e for the entries 1, …, n
    fn fam_ctx(&mut self, g: &mut Gen, mt: TyId, n: usize) -> R<(Vec<TmId>, Vec<TmId>, Vec<TmId>)> {
        let (mut xs, mut zs, mut ns) = (vec![], vec![], vec![]);
        for e in 1..=n {
            let x = self.cell_var(g, mt, &xs, e, "x");
            let (z, k) = self.fam_var(g, &ns, e, x, "z")?;
            xs.push(x);
            zs.push(z);
            ns.push(k);
        }
        Ok((xs, zs, ns))
    }

    /// a_e : mvd(a below e; (u_e ▹ f) ▹ p) ≡ u_e ▹ (f ▹ p)
    fn fam_assoc(&mut self, us: &[TmId], f: TmId, p: TmId) -> R<Vec<TmId>> {
        if us.is_empty() {
            return Ok(vec![]);
        }
        let n = self.sph_ins(us[0])?;
        let base = self.sph_objs(us[0])?;
        let (tf, tp) = (self.infer(f)?, self.infer(p)?);
        let ((_, _, l), (_, _, a)) = (self.arr_parts(tf, "a map")?, self.arr_parts(tp, "a leg")?);
        let mut out = vec![];
        for e in 1..=us.len() {
            let h = self.assoc_head(n, (e - 1) / 2)?;
            let mut x = base.clone();
            x.extend_from_slice(&us[..lo(e)]);
            x.extend([us[e - 1], l, f, a, p]);
            out.push(self.coh_at(h, x)?);
        }
        Ok(out)
    }

    fn assoc_head(&mut self, n: usize, j: usize) -> R<HeadId> {
        self.head_kept(format!("gl_assoc{}_{}", n, j), |ck| {
            let mut g = Gen { vs: vec![] };
            let (_, fo, mt) = ck.gmaps(&mut g, n);
            ck.globe(&mut g, mt, j, "u");
            let us: Vec<TmId> = g.vs[n + 1..].iter().map(|&v| ck.st.var(v)).collect();
            let (_, f, _, p) = ck.two_maps(&mut g, fo);
            let low = ck.fam_assoc(&us[..2 * j], f, p)?;
            let u = us[2 * j];
            let x = ck.post(u, f)?;
            let x = ck.post(x, p)?;
            let fp = ck.comp(f, p)?;
            let y = ck.post(u, fp)?;
            let t = ck.fam_ty(&low, 2 * j + 1, x, y)?;
            ck.gen_head(&g, t, "assoc")
        })
    }

    fn two_maps(&mut self, g: &mut Gen, fo: TmId) -> (TmId, TmId, TmId, TmId) {
        let star = self.st.star;
        let l = g.v(self, "L", star);
        let t = self.st.arr(star, fo, l);
        let f = g.v(self, "f", t);
        let a = g.v(self, "A", star);
        let t = self.st.arr(star, l, a);
        let p = g.v(self, "p", t);
        (l, f, a, p)
    }

    // ---------------------------------------------------------------
    // the two morphisms υ → τ° at a leg

    /// x_e for the entries of an identity in place of the last cell: x_e up to
    /// s, then s again, and |refl_s|
    fn with_refl(&mut self, xs: &[TmId], l: usize) -> R<Vec<TmId>> {
        let s = xs[2 * l - 2];
        let mut v = xs[..2 * l - 1].to_vec();
        v.push(s);
        let r = self.refl_any(s)?;
        v.push(self.coh_abs(r)?);
        Ok(v)
    }

    /// the entries of the generic context of `mor_head` at e, and the target.
    /// `Given`: y_i, w_i with a_i : y_i moved ≡ w_i. `Refl`: v_i with β_i, and
    /// w_i with a_i : v_i ▹ p moved ≡ w_i. Then q_i and D_i : w_i moved ≡ q_i
    fn mor_head(&mut self, side: Side, n: usize, l: usize, e: usize) -> R<HeadId> {
        self.head_kept(format!("gl_mor{}_{}_{}_{}", side == Side::Given, n, l, e), |ck| {
            let mut g = Gen { vs: vec![] };
            let (ws, c, mt) = ck.gmaps(&mut g, n);
            let mut data = MorData { objs: [ws, vec![c]].concat(), ..MorData::default() };
            let at: Vec<usize> = MorData::upto(e, l);
            match side {
                Side::Given => {
                    for i in 1..=*at.last().unwrap() {
                        let y = if at.contains(&i) { ck.cell_var(&mut g, mt, &data.y, i, "y") } else { c };
                        data.y.push(y);
                    }
                    if e >= 2 * l {
                        let t = ck.eqv_of(data.y[2 * l - 2], data.y[2 * l - 1])?;
                        let k = g.v(ck, "e", t);
                        data.more.push(k);
                    }
                    if e == 2 * l + 1 {
                        let a = ck.coh_abs(data.more[0])?;
                        let t = ck.eqv_of(a, data.y[2 * l])?;
                        let d = g.v(ck, "d", t);
                        let r = ck.refl_any(data.y[2 * l - 2])?;
                        let r = ck.coh_abs(r)?;
                        let tr = ck.infer(r)?;
                        let c = g.v(ck, "c", tr);
                        let t = ck.eqv_of(r, c)?;
                        let z = g.v(ck, "z", t);
                        data.more.extend([d, c, z]);
                    }
                    data.x = data.y.clone();
                }
                Side::Refl => {
                    let top = e.min(2 * l - 1);
                    let mut sg = vec![];
                    for i in 1..=top {
                        let used = at.contains(&i) || i == 2 * l - 1;
                        sg.push(if used { ck.cell_var(&mut g, mt, &sg, i, "y") } else { c });
                    }
                    let star = ck.st.star;
                    let a = g.v(ck, "A", star);
                    let t = ck.st.arr(star, c, a);
                    let p = g.v(ck, "p", t);
                    data.more = vec![a, p];
                    let full = if top == 2 * l - 1 { ck.with_refl(&sg, l)? } else { sg.clone() };
                    data.y = sg;
                    let mut bs = vec![];
                    for i in 1..=e {
                        if !at.contains(&i) {
                            data.v.push(c);
                            bs.push(c);
                            data.x.push(c);
                            continue;
                        }
                        let (v, b) = ck.fam_var(&mut g, &bs, i, full[i - 1], "v")?;
                        data.v.push(v);
                        bs.push(b);
                        data.x.push(ck.post(v, p)?);
                    }
                    data.b = bs;
                }
            }
            for i in 1..=e {
                if !at.contains(&i) {
                    for x in [&mut data.w, &mut data.a, &mut data.q, &mut data.d, &mut data.h] {
                        x.push(c);
                    }
                    continue;
                }
                let (w, a) = ck.fam_var(&mut g, &data.a, i, data.x[i - 1], "w")?;
                data.w.push(w);
                data.a.push(a);
                let ns = ck.mor_low(&data, i)?;
                let (q, d) = ck.fam_var(&mut g, &ns, i, w, "q")?;
                data.q.push(q);
                data.d.push(d);
                if i < e {
                    let h = ck.mor_cell(side, n, l, i, &data)?;
                    data.h.push(h);
                }
            }
            let to = match side {
                Side::Given if e == 2 * l + 1 => data.more[2],
                Side::Given if e == 2 * l => data.y[2 * l - 2],
                Side::Given => data.y[e - 1],
                Side::Refl => {
                    let x = if e < 2 * l { data.y[e - 1] } else { ck.with_refl(&data.y, l)?[e - 1] };
                    ck.post(x, data.more[1])?
                }
            };
            let t = ck.eqv_of(data.q[e - 1], to)?;
            ck.gen_head(&g, t, "h_e")
        })
    }

    /// N_i := D_i ; h_i at the entries below e
    fn mor_low(&mut self, data: &MorData, e: usize) -> R<Vec<TmId>> {
        (0..lo(e)).map(|i| self.etr_g(data.d[i], data.h[i])).collect()
    }

    /// h_e : υ_e⟨h⟩ ≡ τ°_e, at the data of an instance
    fn mor_cell(&mut self, side: Side, n: usize, l: usize, e: usize, m: &MorData) -> R<TmId> {
        let hd = self.mor_head(side, n, l, e)?;
        let at = MorData::upto(e, l);
        let mut a = m.objs.clone();
        match side {
            Side::Given => {
                a.extend(at.iter().map(|&i| m.y[i - 1]));
                if e >= 2 * l {
                    a.push(m.more[0]);
                }
                if e == 2 * l + 1 {
                    a.extend_from_slice(&m.more[1..4]);
                }
            }
            Side::Refl => {
                a.extend(at.iter().filter(|&&i| i < 2 * l).map(|&i| m.y[i - 1]));
                a.extend_from_slice(&m.more);
                for &i in &at {
                    a.extend([m.v[i - 1], m.b[i - 1]]);
                }
            }
        }
        for &i in &at {
            a.extend([m.w[i - 1], m.a[i - 1], m.q[i - 1], m.d[i - 1]]);
        }
        self.coh_at(hd, a)
    }

    /// the cells h_e of the morphism h_C : υ → τ, one after the other
    fn mor_out(&mut self, side: Side, b: StructureId, l: usize, up: &[TmId], tau: &[TmId], hc: TmId, mut m: MorData) -> R<Vec<TmId>> {
        let n = m.objs.len() - 1;
        let mut h = vec![hc];
        for e in 1..=2 * l + 1 {
            m.w.push(self.post(up[e], hc)?);
            m.q.push(self.mor_lhs(b, up, tau, &h, e)?);
            m.d.push(self.mor_d(b, up, tau, &h, e)?);
            let c = self.mor_cell(side, n, l, e, &m)?;
            m.h.push(c);
            h.push(c);
        }
        Ok(h)
    }

    // ---------------------------------------------------------------

    /// Inv(θ) for θ of level l ≥ 2 in the last gap of (W⃗ ▸ L), L the cone of
    /// legs of bl, from the Inv of the legs of θ
    pub(crate) fn cone_grpdk_inv(&mut self, th: TmId, bl: StructureId) -> R<Pair> {
        let (mt, ps) = self.sph(th)?;
        let l = ps.len();
        let m = 2 * l + 1;
        let (ws, out) = self.io(mt)?;
        let legs = self.cone_legs(bl).ok_or("internal: a cone of legs expected")?;
        let b = self.free_globe(&ws, l)?;
        let up = self.sig_upsilon(b)?;
        let fo = up[0];
        let mut sg = vec![out];
        sg.extend(self.globe_args(&ps, th));
        let (f, ff) = self.lift_of(b, &sg)?;
        let us = up[1..].to_vec();
        let ys = us.iter().map(|&u| self.post(u, f)).collect::<R<Vec<_>>>()?;
        // f° and its cells β, turned round
        let mut sr = vec![out];
        sr.extend(self.with_refl(&ys, l)?);
        let (fr, frh) = self.lift_of(b, &sr)?;
        let nr = self.mor_ns(b, &up, &sr, &frh, m)?;
        let vs = us.iter().map(|&u| self.post(u, fr)).collect::<R<Vec<_>>>()?;
        let objs = [ws.clone(), vec![out]].concat();
        let br = self.fam_flip(&objs, &vs, &sr[1..], &nr)?;
        // the legs
        let (mut es, mut sl) = (vec![], vec![fo]);
        for (j, &aj) in legs.iter().enumerate() {
            let pi = self.st.tm(Tm::Sg(SgK::Up(j as u32 + 1), bl, vec![]));
            let mut tau = vec![aj];
            for &x in &sr[1..] {
                tau.push(self.post(x, pi)?);
            }
            let y = ys.iter().map(|&y| self.post(y, pi)).collect::<R<Vec<_>>>()?;
            // from the datum of A_j, and not by (coh), which would ask for Inv(υ_m ▹ f)
            let (e, d) = self.datum_inv_built(y[m - 1])?.ok_or_else(|| format!("a cell into a cone: no datum at its leg {}", j + 1))?;
            let z = self.refl_leg(ys[2 * l - 2], pi)?;
            let fp = self.comp(f, pi)?;
            let oa = [ws.clone(), vec![aj]].concat();
            let g = MorData { objs: oa, more: vec![e, d, tau[m], z], y, a: self.fam_assoc(&us, f, pi)?, ..MorData::default() };
            let h = self.mor_out(Side::Given, b, l, &up, &tau, fp, g)?;
            let k1 = self.mf_unit(b, &tau, &h)?;
            let frp = self.comp(fr, pi)?;
            let g = MorData {
                objs: objs.clone(),
                more: vec![aj, pi],
                y: ys[..2 * l - 1].to_vec(),
                v: vs.clone(),
                b: br.clone(),
                a: self.fam_assoc(&us, fr, pi)?,
                ..MorData::default()
            };
            let h = self.mor_out(Side::Refl, b, l, &up, &tau, frp, g)?;
            let k0 = self.mf_unit(b, &tau, &h)?;
            let k0 = self.esym1(k0)?;
            es.push(self.etr_any(k0, k1)?);
            sl.push(fp);
        }
        // K : f° ≡ f
        let k = self.cone_uniq(bl, &sl, fr, &es)?;
        let k = self.esym1(k)?;
        let eta = self.cone_eta_eq(bl, f)?;
        let k = self.etr_any(k, eta)?;
        // |refl| → υ_m ▹ f°
        let rf = sr[m];
        let ir = self.inv_coh(rf)?;
        let mv = self.lim_move(0, ws.len(), l)?;
        let mut a = objs.clone();
        a.extend_from_slice(&ys[..2 * l - 1]);
        for e in 0..m {
            a.extend([vs[e], br[e]]);
        }
        let i1 = self.inv_sandwich(&mv, &a, rf, ir)?;
        // → υ_m ▹ f
        let mv = self.lim_move(1, ws.len(), l)?;
        let mut a = [ws, vec![fo]].concat();
        a.extend_from_slice(&us);
        a.extend([out, fr, f, k]);
        let i2 = self.inv_sandwich(&mv, &a, vs[m - 1], i1)?;
        // → θ
        let ns = self.mor_ns(b, &up, &sg, &ff, m)?;
        let mv = self.lim_move(2, objs.len() - 1, l)?;
        let mut a = objs;
        for e in 0..m {
            a.extend([ys[e], sg[e + 1], ns[e]]);
        }
        let r = self.inv_sandwich(&mv, &a, ys[m - 1], i2)?;
        let (ty, s, t) = self.cell_of(th)?;
        let (tt, ac) = (self.infer(th)?, self.coh_abs(r.0)?);
        let want = (self.st.ty(Ty::Eqv(ty, s, t)), self.st.ty(Ty::Eqv(tt, ac, th)));
        if (self.infer(r.0)?, self.infer(r.1)?) != want {
            return Err("internal: (T-lim) at grpd_k: the entries of Inv have the wrong type".into());
        }
        Ok(r)
    }

    /// [σ] : F → L and all its components
    fn lift_of(&mut self, b: StructureId, sg: &[TmId]) -> R<(TmId, Vec<TmId>)> {
        let h: Vec<TmId> = (0..sg.len()).map(|j| self.st.tm(Tm::Sg(SgK::Lift(j as u32), b, sg.to_vec()))).collect();
        self.infer(h[0])?;
        Ok((h[0], h))
    }

    /// |refl_{y ▹ p}| ≡ |refl_y| ▹ p
    fn refl_leg(&mut self, y: TmId, p: TmId) -> R<TmId> {
        let (mt, ps) = self.sph(y)?;
        let (ws, l) = self.io(mt)?;
        let tp = self.infer(p)?;
        let (_, _, a) = self.arr_parts(tp, "a leg")?;
        let (n, d) = (ws.len(), ps.len());
        let h = self.head_kept(format!("gl_refl{}_{}", n, d), |ck| {
            let mut g = Gen { vs: vec![] };
            let (_, c, mt) = ck.gmaps(&mut g, n);
            let y = ck.globe(&mut g, mt, d, "y");
            let star = ck.st.star;
            let a = g.v(ck, "A", star);
            let t = ck.st.arr(star, c, a);
            let p = g.v(ck, "p", t);
            let yp = ck.post(y, p)?;
            let l = ck.refl_any(yp)?;
            let l = ck.coh_abs(l)?;
            let r = ck.refl_any(y)?;
            let r = ck.coh_abs(r)?;
            let r = ck.post(r, p)?;
            let t = ck.eqv_of(l, r)?;
            ck.gen_head(&g, t, "refl")
        })?;
        let mut args = ws;
        args.push(l);
        args.extend(self.globe_args(&ps, y));
        args.extend([a, p]);
        self.coh_at(h, args)
    }

    /// the three moves: 0 from |refl| to υ_m ▹ f°, 1 along K, 2 to θ
    fn lim_move(&mut self, which: u8, n: usize, l: usize) -> R<crate::psn::Sandwich> {
        let key = format!("gl_move{}_{}_{}", which, n, l);
        if let Some(s) = self.psn_moves.get(&key) {
            return Ok(s.clone());
        }
        let mut g = Gen { vs: vec![] };
        let (_, c, mt) = self.gmaps(&mut g, n);
        let (x, y) = match which {
            0 => {
                let mut sg = vec![];
                for e in 1..2 * l {
                    sg.push(self.cell_var(&mut g, mt, &sg, e, "y"));
                }
                let sr = self.with_refl(&sg, l)?;
                let (mut vs, mut bs) = (vec![], vec![]);
                for e in 1..=2 * l + 1 {
                    let (v, b) = self.fam_var(&mut g, &bs, e, sr[e - 1], "v")?;
                    vs.push(v);
                    bs.push(b);
                }
                (sr[2 * l], vs[2 * l])
            }
            1 => {
                let u = self.globe(&mut g, mt, l, "u");
                let star = self.st.star;
                let lv = g.v(self, "L", star);
                let t = self.st.arr(star, c, lv);
                let (f0, f1) = (g.v(self, "f0", t), g.v(self, "f", t));
                let t = self.eqv_of(f0, f1)?;
                g.v(self, "K", t);
                (self.post(u, f0)?, self.post(u, f1)?)
            }
            _ => {
                let (xs, zs, _) = self.fam_ctx(&mut g, mt, 2 * l + 1)?;
                (xs[2 * l], zs[2 * l])
            }
        };
        let s = self.sandwich(&g, x, y).map_err(|e| format!("(T-lim) at grpd_k, move {}: {}", which, e))?;
        self.psn_moves.insert(key, s.clone());
        Ok(s)
    }

    // ---------------------------------------------------------------

    /// the least k for which a grpd_k datum of c is in scope: its own, or those
    /// of the legs of a cone
    fn grpdk_of(&mut self, c: TmId) -> Option<u32> {
        // also from `Trunc(c, n)`, n ≤ 0, beside an entry at a higher k
        if self.grpd1_any(c).is_some() {
            return Some(1);
        }
        match self.st.tmd(c).clone() {
            Tm::Var(v) if self.grpd_datum.contains_key(&v) => Some(self.grpd_datum[&v].0),
            Tm::Sg(SgK::Car(0), b, a) if a.is_empty() => {
                let legs = self.cone_legs(b)?;
                let mut k = 1;
                for x in legs {
                    k = k.max(self.grpdk_of(x)?);
                }
                Some(k)
            }
            _ => None,
        }
    }

    /// the cone that a cell of level ℓ ≥ 2 in the last gap goes into, if its
    /// legs have data at k ≤ ℓ, and one of them at k ≥ 2
    pub(crate) fn cone_grpdk_at(&mut self, t: TmId) -> R<Option<StructureId>> {
        if self.grpd_datum.values().all(|d| d.0 == 1) {
            return Ok(None);
        }
        let tt = self.infer(t)?;
        if tt == self.st.star {
            return Ok(None);
        }
        let Some((mt, ps)) = self.hsphere(tt) else { return Ok(None) };
        if ps.len() < 2 || !self.last_gap(tt, mt) {
            return Ok(None);
        }
        let Some((ins, l)) = self.op_parts(mt) else { return Ok(None) };
        let Tm::Sg(SgK::Car(0), b, a) = self.st.tmd(l).clone() else { return Ok(None) };
        if ins.is_empty() || !a.is_empty() || self.cone_legs(b).is_none() {
            return Ok(None);
        }
        Ok(self.grpdk_of(l).filter(|&k| k >= 2 && k as usize <= ps.len()).map(|_| b))
    }

    pub(crate) fn cone_grpdk_try(&mut self, t: TmId) -> R<Option<Pair>> {
        let Some(b) = self.cone_grpdk_at(t)? else { return Ok(None) };
        let r = self.cone_grpdk_inv(t, b).map_err(|e| {
            if std::env::var("KINV_DBG").is_ok() {
                eprintln!("(T-lim) at grpd_k failed at {}: {}", self.pp(t), e);
            }
            e
        })?;
        self.cohinv_datum += 1;
        self.datum_entries(t, r).map(Some)
    }
}

/// what the coherences h_e of a morphism out of υ are over, by entry
#[derive(Clone, Default)]
struct MorData {
    /// W⃗ and the target of the cells y
    objs: Vec<TmId>,
    /// `Given`: e, d, c and z : |refl_{y_s}| ≡ c. `Refl`: A and p
    more: Vec<TmId>,
    y: Vec<TmId>,
    v: Vec<TmId>,
    b: Vec<TmId>,
    /// what a moves: y, or v ▹ p
    x: Vec<TmId>,
    w: Vec<TmId>,
    a: Vec<TmId>,
    q: Vec<TmId>,
    d: Vec<TmId>,
    h: Vec<TmId>,
}

impl MorData {
    /// the entries that h_e is over: those below e, and e; at t also s
    fn upto(e: usize, l: usize) -> Vec<usize> {
        let mut v: Vec<usize> = (1..=lo(e)).collect();
        if e == 2 * l {
            v.push(e - 1);
        }
        v.push(e);
        v
    }
}
