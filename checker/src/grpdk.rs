//! `grpd_k` as its datum (sheet §4, "Object data"), at every k ≥ 2, and use_k.
//!
//! [⟦Dᵏ⟧, C], the object of k-cells of C, is the limit of the cone
//!
//! ```text
//! Δ_k(C) := (W : ⋆, s₀, t₀ : W → C, s₁, t₁ : s₀ → t₀, …, m : s_{k−1} → t_{k−1})
//! ```
//!
//! and the universal k-cell ev_k : u_k → v_k is its entry υ_m : υ_{s_{k−1}} →
//! υ_{t_{k−1}}, a cell between maps out of ∀Δ_k(C). The datum is Inv(ev_k):
//! c : u_k ≡ v_k and d : |c| ≡ ev_k. (At k = 1, grpd.rs has it at the residual
//! C/⟦D¹⟧. Vignette 212 derives each of the two forms at k = 1 from the other.)
//!
//! **use_k.** A cell θ of level k in the last gap of (W⃗ ▸ C) is a structure σ
//! of Δ_k(C) on lst(W⃗). Let h := [σ] : σ → υ. For each entry e of Δ_k(C)
//! after W, (nat) gives the cell
//!
//! ```text
//! N_e(τ, h) : mvd(N_{e′}, e′ below e; σ_e) ≡ h_W ◃ τ_e          for h : σ → τ
//! ```
//!
//! where mvd moves σ_e along the N of its boundary. At h = 1_σ it is a
//! coherence, since each N_{e′}⟨1_σ⟩ contracts along (nat-β) to the one
//! before it. So N_m(υ, [σ]) : θ moved ≡ [σ]_W ◃ ev_k. The right side has Inv
//! by (coh), from the datum, and then θ has it: over a generic context in which
//! the right sides are variables, the N contract and both sides are θ
//! (`sandwich`). The construction is the same at every k, and no rule is added.

use crate::check::Checker;
use crate::grpd::Gen;
use crate::syntax::*;

type R<T> = Result<T, String>;
type Pair = (TmId, TmId);

impl Checker {
    fn head_kept(&mut self, key: String, f: impl FnOnce(&mut Checker) -> R<HeadId>) -> R<HeadId> {
        if let Some(&h) = self.cone_heads.get(&key) {
            return Ok(h);
        }
        let h = f(self).map_err(|e| format!("{}: {}", key, e))?;
        self.cone_heads.insert(key, h);
        Ok(h)
    }

    /// Δ_k(C)
    pub(crate) fn globe_cone(&mut self, c: TmId, k: usize) -> R<StructureId> {
        if let Some(&b) = self.globe_cones.get(&(c, k)) {
            return Ok(b);
        }
        let star = self.st.star;
        let mut g = Gen { vs: vec![] };
        let w = g.v(self, "W", star);
        let mt = self.st.multi(vec![w], c);
        self.globe(&mut g, mt, k, "m");
        let mut es = vec![];
        for j in 0..g.vs.len() {
            let ty = self.st.vars[g.vs[j] as usize].ty;
            es.push(Entry { ty: self.st.close_ty(ty, &g.vs[..j]) });
        }
        let names = g.vs.iter().map(|&v| self.st.vars[v as usize].name.clone()).collect();
        let b = self.sig_mk(true, es);
        self.st.structure_names.entry(b).or_insert(names);
        self.check_structure(b)?;
        self.sig_table(b)?;
        self.globe_cones.insert((c, k), b);
        Ok(b)
    }

    /// u_k, v_k and ev_k : u_k → v_k
    fn grpdk_parts(&mut self, c: TmId, k: u32) -> R<[TmId; 3]> {
        if k == 1 {
            let (s, t, e, _) = self.grpd1_parts(c)?;
            return Ok([s, t, e]);
        }
        let b = self.globe_cone(c, k as usize)?;
        Ok([2 * k - 1, 2 * k, 2 * k + 1].map(|j| self.st.tm(Tm::Sg(SgK::Up(j), b, vec![]))))
    }

    /// the types of the datum entries c : u_k ≡ v_k and, given c, d : |c| ≡ ev_k
    pub(crate) fn grpdk_datum_ty(&mut self, c: TmId, k: u32, cc: Option<TmId>) -> R<TyId> {
        let [u, v, e] = self.grpdk_parts(c, k)?;
        match cc {
            None => self.eqv_of(u, v),
            Some(cc) => {
                let a = self.coh_abs(cc)?;
                let te = self.infer(e)?;
                Ok(self.st.ty(Ty::Eqv(te, a, e)))
            }
        }
    }

    /// the grpd_k datum of an object at a use: the entries of a variable that
    /// carries it at this k, otherwise Inv(ev_k) by whatever route builds it
    /// (from a datum at a lower level, use at level k, since ev_k is a cell of
    /// level k into C)
    pub(crate) fn grpdk_datum_of(&mut self, c: TmId, k: u32) -> R<Pair> {
        if k == 1 {
            return self.grpd1_datum_of(c);
        }
        if let Tm::Var(v) = self.st.tmd(c) {
            if let Some(&(j, x, d)) = self.grpd_datum.get(v) {
                if j == k {
                    return Ok((x, d));
                }
            }
        }
        let [_, _, ev] = self.grpdk_parts(c, k)?;
        self.inv_coh(ev).map_err(|e| format!("{} has no grpd {} datum here, and Inv(ev_{}) is not reached: {}", self.pp(c), k, k, e))
    }

    /// k, if t is a cell of level k ≥ 2 in the last gap into a variable with
    /// the grpd_k datum
    pub(crate) fn grpdk_level(&mut self, t: TmId) -> R<Option<u32>> {
        if self.grpd_datum.values().all(|d| d.0 == 1) {
            return Ok(None);
        }
        let tt = self.infer(t)?;
        if tt == self.st.star {
            return Ok(None);
        }
        let Some((mt, ps)) = self.hsphere(tt) else { return Ok(None) };
        // in an inner gap the lowest type is a `Gap`
        if ps.is_empty() || !self.last_gap(tt, mt) {
            return Ok(None);
        }
        let Some((ins, c)) = self.op_parts(mt) else { return Ok(None) };
        let Tm::Var(v) = self.st.tmd(c) else { return Ok(None) };
        match self.grpd_datum.get(v) {
            Some(&(k, _, _)) if k >= 2 && k as usize == ps.len() && !ins.is_empty() => Ok(Some(k)),
            _ => Ok(None),
        }
    }

    fn last_gap(&self, mut ty: TyId, mt: TyId) -> bool {
        while ty != mt {
            match self.st.tyd(ty) {
                Ty::Arr(b, _, _) => ty = *b,
                _ => return false,
            }
        }
        true
    }

    pub(crate) fn grpdk_try(&mut self, t: TmId) -> R<Option<Pair>> {
        let Some(k) = self.grpdk_level(t)? else { return Ok(None) };
        let r = self.grpdk_inv(t, k).map_err(|e| {
            if std::env::var("KINV_DBG").is_ok() {
                eprintln!("use_{} failed at {}: {}", k, self.pp(t), e);
            }
            e
        })?;
        self.cohinv_datum += 1;
        self.datum_entries(t, r).map(Some)
    }

    // ---------------------------------------------------------------
    // a cell moved along ≡ cells at each level of its boundary, over W → C

    /// d levels s, s′, ks : (s moved along the levels below) ≡ s′, and t, t′,
    /// kt; then m. Returns the levels, m, and the last s′, t′
    fn kmv_ctx(&mut self, g: &mut Gen, d: usize) -> R<(Vec<Pair>, TmId, Pair)> {
        let (_, _, mt) = self.gmaps(g, 1);
        let (mut ty, mut ty2) = (mt, mt);
        let (mut lv, mut ends) = (vec![], None);
        for j in 0..d {
            let mut x = vec![];
            for nm in ["s", "t"] {
                let s = g.v(self, &format!("{}{}", nm, j), ty);
                let s2 = g.v(self, &format!("{}{}'", nm, j), ty2);
                let ms = self.kmv(&lv, s)?;
                let kt = self.eqv_of(ms, s2)?;
                x.push((s, s2, g.v(self, &format!("k{}{}", nm, j), kt)));
            }
            ty = self.st.arr(ty, x[0].0, x[1].0);
            ty2 = self.st.arr(ty2, x[0].1, x[1].1);
            lv.push((x[0].2, x[1].2));
            ends = Some((x[0].1, x[1].1));
        }
        let m = g.v(self, "m", ty);
        Ok((lv, m, ends.ok_or("internal: use_k: a move of a map")?))
    }

    fn kmv(&mut self, lv: &[Pair], m: TmId) -> R<TmId> {
        let d = lv.len();
        match lv {
            [] => return Ok(m),
            [(a, b)] => return self.mv(m, *a, *b),
            _ => {}
        }
        let h = self.head_kept(format!("gk_mv{}", d), |ck| {
            let mut g = Gen { vs: vec![] };
            let (_, _, (s, t)) = ck.kmv_ctx(&mut g, d)?;
            let ts = ck.infer(s)?;
            let ty = ck.st.arr(ts, s, t);
            ck.gen_head(&g, ty, "mvd")
        })?;
        let (mt, ps) = self.sph(m)?;
        let (mut a, c) = self.io_eq(mt)?;
        a.push(c);
        for (&(ks, kt), &(x, y)) in lv.iter().zip(&ps) {
            let (x2, y2) = (self.eq_ends(ks)?.2, self.eq_ends(kt)?.2);
            a.extend([x, x2, ks, y, y2, kt]);
        }
        a.push(m);
        self.coh_at(h, a)
    }

    // ---------------------------------------------------------------
    // N_e. Entries: 0 is W, 2j + 1 and 2j + 2 are s_j and t_j, 2k + 1 is m

    /// the levels below entry i, from the N of the entries before it
    fn below(ns: &[TmId], i: usize) -> Vec<Pair> {
        (0..(i - 1) / 2).map(|j| (ns[2 * j], ns[2 * j + 1])).collect()
    }

    /// the type of N_i, given the N of the entries 1, …, below it
    fn nm_ty(&mut self, ns: &[TmId], i: usize, x: TmId, h: TmId, tau: TmId) -> R<TyId> {
        let l = self.kmv(&Self::below(ns, i), x)?;
        let r = self.wmap(tau, h, true)?;
        self.eqv_of(l, r)
    }

    /// N_i(τ, h) and the head it is an instance of, with p
    fn nm(&mut self, b: StructureId, sg: &[TmId], tau: &[TmId], h: &[TmId], i: usize) -> R<TmId> {
        let (cc, bi, p) = self.nm_c(b, sg, i)?;
        let mut a = sg[..=i].to_vec();
        a.extend_from_slice(&tau[..=i]);
        a.extend_from_slice(&h[..=i]);
        a.push(p);
        let t = self.st.tm(Tm::Sg(SgK::Nat(cc), bi, a));
        self.infer(t)?;
        Ok(t)
    }

    /// (nat-β) at N_i : N_i(σ, 1_σ) ≡ p_i
    fn nm_beta(&mut self, b: StructureId, sg: &[TmId], i: usize) -> R<TmId> {
        let (cc, bi, p) = self.nm_c(b, sg, i)?;
        let mut a = sg[..=i].to_vec();
        a.push(p);
        let t = self.st.tm(Tm::Sg(SgK::NatB(cc), bi, a));
        self.infer(t)?;
        Ok(t)
    }

    /// the type C of N_i, closed, the initial part of Δ_k(C) it is over, and p_i
    fn nm_c(&mut self, b: StructureId, sg: &[TmId], i: usize) -> R<(TyId, StructureId, TmId)> {
        let bi = self.sig_prefix(b, i + 1)?;
        let key = (bi, sg[..=i].to_vec());
        if let Some(&(cc, p)) = self.grpdk_names.get(&key) {
            return Ok((cc, bi, p));
        }
        let (blk, tt) = self.sig_generic(bi, &sg[..=i], i + 1)?;
        let ht: Vec<TmId> = blk[i + 1..].iter().map(|&v| self.st.var(v)).collect();
        let lo = 2 * ((i - 1) / 2);
        let ns = (1..=lo).map(|e| self.nm(b, sg, &tt, &ht, e)).collect::<R<Vec<_>>>()?;
        let ty = self.nm_ty(&ns, i, sg[i], ht[0], tt[i])?;
        let cc = self.st.close_ty(ty, &blk);
        let p = self.nm_pt(b, sg, i)?;
        self.grpdk_names.insert(key, (cc, p));
        Ok((cc, bi, p))
    }

    /// p_i : the type of N_i at 1_σ. Over a generic σ, with the N below i as
    /// variables n_e and the cells n_e ≡ p_e of (nat-β), it is a coherence
    fn nm_pt(&mut self, b: StructureId, sg: &[TmId], i: usize) -> R<TmId> {
        let hd = self.nm_pt_head(i)?;
        let lo = 2 * ((i - 1) / 2);
        let bi = self.sig_prefix(b, i + 1)?;
        let one = self.sig_id_upto(bi, &sg[..=i], i + 1)?;
        let (mt, _) = self.sph(sg[1])?;
        let (_, c) = self.io_eq(mt)?;
        let mut a = vec![sg[0], c];
        a.extend_from_slice(&sg[1..=lo]);
        a.push(sg[i]);
        // the entry beside i at its own level is not used
        for e in 1..=lo {
            a.push(self.nm(b, sg, sg, &one, e)?);
            a.push(self.nm_beta(b, sg, e)?);
        }
        self.coh_at(hd, a)
    }

    fn nm_pt_head(&mut self, i: usize) -> R<HeadId> {
        // s_j and t_j have the same head
        let j = (i - 1) / 2;
        self.head_kept(format!("gk_pt{}", j), |ck| {
            let mut g = Gen { vs: vec![] };
            let (ws, c, mt) = ck.gmaps(&mut g, 1);
            let x = ck.globe(&mut g, mt, j, "x");
            let xs: Vec<TmId> = g.vs[2..].iter().map(|&v| ck.st.var(v)).collect();
            let one = ck.id(ws[0])?;
            let (mut ns, mut bs) = (vec![], vec![]);
            for e in 1..=2 * j {
                let x = xs[e - 1];
                let ty = ck.nm_ty(&ns, e, x, one, x)?;
                let n = g.v(ck, &format!("n{}", e), ty);
                let lo = 2 * ((e - 1) / 2);
                let h = ck.nm_pt_head(e)?;
                let mut a = vec![ws[0], c];
                a.extend_from_slice(&xs[..lo]);
                a.push(x);
                for q in 0..lo {
                    a.extend([ns[q], bs[q]]);
                }
                let p = ck.coh_at(h, a)?;
                let ty = ck.st.ty(Ty::Eqv(ty, n, p));
                bs.push(g.v(ck, &format!("b{}", e), ty));
                ns.push(n);
            }
            let ty = ck.nm_ty(&ns, 2 * j + 1, x, one, x)?;
            ck.gen_head(&g, ty, "nat₁")
        })
    }

    // ---------------------------------------------------------------

    /// the way back: over θ, and variables for the right sides of the N, from
    /// [σ]_W ◃ ev_k to θ
    fn back_move(&mut self, k: usize) -> R<crate::psn::Sandwich> {
        let key = format!("gk_back{}", k);
        if let Some(s) = self.psn_moves.get(&key) {
            return Ok(s.clone());
        }
        let mut g = Gen { vs: vec![] };
        let (_, _, mt) = self.gmaps(&mut g, 1);
        let x = self.globe(&mut g, mt, k, "x");
        let xs: Vec<TmId> = g.vs[2..].iter().map(|&v| self.st.var(v)).collect();
        let (mut ns, mut ty, mut z) = (vec![], mt, x);
        for e in 1..=2 * k + 1 {
            z = g.v(self, &format!("z{}", e), ty);
            let l = self.kmv(&Self::below(&ns, e), xs[e - 1])?;
            let t = self.eqv_of(l, z)?;
            ns.push(g.v(self, &format!("n{}", e), t));
            if e % 2 == 0 {
                let s = self.eq_ends(ns[e - 2])?.2;
                ty = self.st.arr(ty, s, z);
            }
        }
        let s = self.sandwich(&g, z, x)?;
        self.psn_moves.insert(key, s.clone());
        Ok(s)
    }

    /// Inv(θ) for θ of level k ≥ 2 in the last gap of (W⃗ ▸ C), from C's
    /// grpd_k datum
    pub(crate) fn grpdk_inv(&mut self, th: TmId, k: u32) -> R<Pair> {
        let (mt, ps) = self.sph(th)?;
        let (w, c) = self.io_eq(mt)?;
        let dat = self.grpdk_datum_of(c, k)?;
        let k = k as usize;
        if ps.len() != k {
            return Err("internal: use_k: the level".into());
        }
        let b = self.globe_cone(c, k)?;
        let mut sg = w.clone();
        sg.extend(self.globe_args(&ps, th));
        let up = self.sig_upsilon(b)?;
        let h: Vec<TmId> = (0..sg.len()).map(|j| self.st.tm(Tm::Sg(SgK::Lift(j as u32), b, sg.clone()))).collect();
        self.infer(h[0])?;
        let mut a = vec![w[0], c];
        a.extend_from_slice(&sg[1..]);
        for i in 1..sg.len() {
            let n = self.nm(b, &sg, &up, &h, i)?;
            a.extend([self.eq_ends(n)?.2, n]);
        }
        let ev = up[2 * k + 1];
        let x = self.wmap(ev, h[0], true)?;
        let ix = self.inv_with(x, ev, dat)?;
        let m = self.back_move(k)?;
        let r = self.inv_sandwich(&m, &a, x, ix)?;
        let (ty, s, t) = self.cell_of(th)?;
        let (tt, ac) = (self.infer(th)?, self.coh_abs(r.0)?);
        let want = (self.st.ty(Ty::Eqv(ty, s, t)), self.st.ty(Ty::Eqv(tt, ac, th)));
        if (self.infer(r.0)?, self.infer(r.1)?) != want {
            return Err("internal: use_k: the entries of Inv have the wrong type".into());
        }
        Ok(r)
    }
}
