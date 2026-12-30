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
//! of Δ_k(C) on W, if W⃗ is one object W. Let h := [σ] : σ → υ. For each entry e of Δ_k(C)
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
//!
//! That is `one_input_inv`, for level k and maps W → C. Several inputs and levels
//! above k go through the cube of θ (grpd3.rs): its cell of level k is curried k
//! times, to a map followed by a cell with one input (`curried_inv`).

use crate::check::Checker;
use crate::grpd::Gen;
use crate::syntax::*;

type R<T> = Result<T, String>;
type Pair = (TmId, TmId);

impl Checker {
    pub(crate) fn head_kept(&mut self, key: String, f: impl FnOnce(&mut Checker) -> R<HeadId>) -> R<HeadId> {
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

    /// k, if t is a cell of level ≥ k in the last gap into a variable with the
    /// grpd_k datum, k ≥ 2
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
            Some(&(k, _, _)) if k >= 2 && k as usize <= ps.len() && !ins.is_empty() => Ok(Some(k)),
            _ => Ok(None),
        }
    }

    pub(crate) fn last_gap(&self, mut ty: TyId, mt: TyId) -> bool {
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

    /// m moved along the levels lv (grpd3.rs), or m itself if there are none
    pub(crate) fn kmv(&mut self, lv: &[Pair], m: TmId) -> R<TmId> {
        if lv.is_empty() { Ok(m) } else { self.mvd(lv, m) }
    }

    // ---------------------------------------------------------------
    // N_e. Entries: 0 is W, 2j + 1 and 2j + 2 are s_j and t_j, 2k + 1 is m

    /// the levels below entry i, from the N of the entries before it
    pub(crate) fn below(ns: &[TmId], i: usize) -> Vec<Pair> {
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

    /// Inv(θ) for θ of level ≥ k in the last gap of (W⃗ ▸ C), from C's grpd_k
    /// datum, k ≥ 2
    pub(crate) fn grpdk_inv(&mut self, th: TmId, k: u32) -> R<Pair> {
        let (mt, ps) = self.sph(th)?;
        if ps.len() == k as usize && self.io(mt)?.0.len() == 1 {
            self.one_input_inv(th, k)
        } else {
            self.cube_inv(th, k as usize)
        }
    }

    /// Inv of the cell z = M[–, …, –, i, …, i] of level k in the last gap of
    /// (V⃗ ▸ C), where M : (V⃗, I, …, I ▸ C) is the cube of a cell. M is U : (R, I,
    /// …, I ▸ C) after its currying ĥ : (V⃗ ▸ R), R := C/I/…/I, so z is U[–, i, …,
    /// i] after ĥ, up to one move, and U[–, i, …, i] has one input
    pub(crate) fn curried_inv(&mut self, nm: &crate::grpd3::CubeName, z: TmId, k: usize) -> R<Pair> {
        let m = *nm.cells.last().ok_or("internal: use_k: a cube")?;
        let (mt, _) = self.sph(m)?;
        let (all, c) = self.io(mt)?;
        let n = all.len() - k;
        let [iu, x0, x1, i] = self.ival()?;
        let (mut cur, mut out, mut u, mut r) = (m, c, None, None);
        for j in (0..k).rev() {
            let h = self.st.tm(Tm::MM(Mm::CutC(Row::R), vec![cur]));
            self.infer(h)?;
            let rho = self.st.tm(Tm::Res(ResK::Cell(Row::R), vec![cur]));
            self.infer(rho)?;
            let ev = self.mm(Mm::EvR, vec![iu, out]);
            let res = self.mm(Mm::RRes, vec![out, iu]);
            if let (Some(u0), Some(r0)) = (u, r) {
                let hd = self.curry_head(n, j, k)?;
                let mut a = all.clone();
                a.extend([res, out, c, ev, u0, h, cur, rho, m, r0]);
                u = Some(self.first_after(u0, ev, &vec![iu; k - j - 1])?);
                r = Some(self.coh_at(hd, a)?);
            } else {
                (u, r) = (Some(ev), Some(rho));
            }
            (cur, out) = (h, res);
        }
        let (u, r) = (u.ok_or("internal: use_k: no input I")?, r.ok_or("internal: use_k: no input I")?);
        let zu = *self.cube_z(u, &[out], &vec![iu; k], &vec![i; k])?.last().ok_or("internal: use_k: a cube")?;
        let iz = self.one_input_inv(zu, k as u32)?;
        let x = self.wmap(zu, cur, true)?;
        let ix = self.inv_with(x, zu, iz)?;
        let key = format!("gk_curried{}_{}", n, k);
        let mv = match self.psn_moves.get(&key) {
            Some(s) => s.clone(),
            None => {
                let mut g = Gen { vs: vec![] };
                let star = self.st.star;
                let vs = self.objs_n(&mut g, n, "V");
                let js = self.objs_n(&mut g, k, "J");
                let (rv, cv) = (g.v(self, "R", star), g.v(self, "C", star));
                let t = self.st.multi(vs.clone(), rv);
                let h = g.v(self, "h", t);
                let t = self.st.multi([vec![rv], js.clone()].concat(), cv);
                let uv = g.v(self, "u", t);
                let t = self.st.multi([vs.clone(), js.clone()].concat(), cv);
                let mm = g.v(self, "M", t);
                let l = self.first_after(uv, h, &js)?;
                let t = self.eqv_of(l, mm)?;
                g.v(self, "r", t);
                let mut es = vec![];
                for (j, &o) in js.iter().enumerate() {
                    es.push(self.points(&mut g, o, &format!("p{}", j)).2);
                }
                let zu = *self.cube_z(uv, &[rv], &js, &es)?.last().unwrap();
                let x = self.wmap(zu, h, true)?;
                let y = *self.cube_z(mm, &vs, &js, &es)?.last().unwrap();
                let s = self.sandwich(&g, x, y).map_err(|e| format!("the move from the curried cube: {}", e))?;
                self.psn_moves.insert(key, s.clone());
                s
            }
        };
        let mut a = all;
        a.extend([out, c, cur, u, m, r]);
        for _ in 0..k {
            a.extend([x0, x1, i]);
        }
        let r = self.inv_sandwich(&mv, &a, x, ix)?;
        let (t, z0, z1) = self.cell_of(z)?;
        if self.infer(r.0)? != self.st.ty(Ty::Eqv(t, z0, z1)) {
            return Err("internal: use_k: the curried cube is another cell".into());
        }
        Ok(r)
    }

    /// x with y in its first slot, and identities at the inputs js after it
    fn first_after(&mut self, x: TmId, y: TmId, js: &[TmId]) -> R<TmId> {
        let mut a = vec![x, y];
        for &j in js {
            a.push(self.slot(j)?);
        }
        let r = self.mcomp_canon(a)?;
        self.infer(r)?;
        Ok(r)
    }

    /// u : (R, J_{j+1}, … ▸ C), v : (R′, J_j ▸ R), h : (V⃗, J_0, …, J_{j−1} ▸ R′), ρ :
    /// v after h ≡ q, r : u after q ≡ M  ⟹  (u after v) after h ≡ M
    fn curry_head(&mut self, n: usize, j: usize, k: usize) -> R<HeadId> {
        self.head_kept(format!("gk_curry{}_{}_{}", n, j, k), |ck| {
            let mut g = Gen { vs: vec![] };
            let star = ck.st.star;
            let vs = ck.objs_n(&mut g, n, "V");
            let js = ck.objs_n(&mut g, k, "J");
            let [r2, r1, c] = ["R'", "R", "C"].map(|x| g.v(ck, x, star));
            let t = ck.st.multi(vec![r2, js[j]], r1);
            let v = g.v(ck, "v", t);
            let t = ck.st.multi([vec![r1], js[j + 1..].to_vec()].concat(), c);
            let u = g.v(ck, "u", t);
            let t = ck.st.multi([vs.clone(), js[..j].to_vec()].concat(), r2);
            let h = g.v(ck, "h", t);
            let t = ck.st.multi([vs.clone(), js[..=j].to_vec()].concat(), r1);
            let q = g.v(ck, "q", t);
            let l = ck.first_after(v, h, &js[j..=j])?;
            let t = ck.eqv_of(l, q)?;
            g.v(ck, "rho", t);
            let t = ck.st.multi([vs, js.clone()].concat(), c);
            let m = g.v(ck, "M", t);
            let l = ck.first_after(u, q, &js[j + 1..])?;
            let t = ck.eqv_of(l, m)?;
            g.v(ck, "r", t);
            let uv = ck.first_after(u, v, &js[j + 1..])?;
            let l = ck.first_after(uv, h, &js[j..])?;
            let t = ck.eqv_of(l, m)?;
            ck.gen_head(&g, t, "curry")
        })
    }

    /// Inv(θ) for θ of level k ≥ 2 between maps W → C, from C's grpd_k datum
    fn one_input_inv(&mut self, th: TmId, k: u32) -> R<Pair> {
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
