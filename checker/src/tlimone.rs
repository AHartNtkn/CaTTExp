//! (T-lim) at n = 1: the datum (s, ε) of a limit L from those of its legs.
//!
//! L is any last structure with one carrier W, legs W → A and cells between
//! maps out of W. The lemmas are the lets `tl…` of vignette 225, registered
//! with `-- kcheck: trunc-lim tl`. They reduce ε to E ; k ≡ k for one map
//! k : PB(P₃(L)) → L and two maps E : PB(P₃(L)) → PB(P₃(L)). That depends on
//! the entries of L, so it is built here: σ is the data of k, and both sides
//! are [σ] by (unit) over the signature of L (`t1_uniq`).
//!
//! The (unit) term needs a cell h_j at each entry j, between σ_j moved along
//! the cells before it, Nat⟨h⟩(1 ◃ σ_j), and K ◃ υ_j:
//!
//! ```text
//! a leg            det and e_v : K ; υ_v ≡ σ_v
//! an arrow or an   det_j : Nat⟨h⟩(1 ◃ σ_j) ≡ cj(p, q, 1 ◃ σ_j), p and q made
//! equation x → y   of the h_v, and N_j : cj(g, g′, K ◃ υ_j) ≡ σ_j (tlU, tlN)
//! dimension 2, 3   parallel cells into a 1-truncated object are equal (tlP)
//! ```
//!
//! Nothing is taken on trust: every term is inferred, and the type of ε is
//! compared with the datum's.

use crate::check::{Checker, R};
use crate::fxmap::{HashMap, New};
use crate::syntax::*;

/// the lemmas, by their names without the prefix
pub(crate) const LIM1: [&str; 41] = [
    "K", "D", "E2", "E20", "E21", "E1", "E10", "E11", "Lc", "Lc0", "Lc1", "Lb", "Lb0", "Lb1", "W1", "W1e", "RR", "KK", "Cv", "KK1", "KKc", "KKR", "B1", "I0", "I1", "Ca", "Da",
    "Ua", "Na", "Ce", "De", "Ue", "Ne", "V", "Ve", "W", "We", "P2", "P2e", "P3", "P3e",
];
pub(crate) type Lim1 = HashMap<&'static str, (Vec<VarId>, TmId)>;

/// a map out of W: a leg, followed by maps
#[derive(Clone)]
pub(crate) struct End {
    pub(crate) leg: usize,
    pub(crate) th: Vec<TmId>,
}

/// an entry of the diagram's cone
#[derive(Clone)]
enum Ent {
    Leg,
    /// x → y, or x ≡ y
    One(bool, End, End),
    /// between cells x → y; the flag is that of the entry itself
    Two(bool, End, End),
    /// between 2-cells
    Three(bool),
}

/// the pieces at an end x of a map K : V → L: g : K ; x(υ) ≡ x(σ), and the
/// data that `N` needs for K = E ; k
#[derive(Clone)]
struct Leg {
    g: TmId,
    a: TmId,
    h: [TmId; 2],
}

struct Eps {
    e: TmId,
    b: [TmId; 2],
    beta: [TmId; 2],
}

impl Checker {
    fn t1(&mut self, n: &'static str, args: &[TmId]) -> R<TmId> {
        let Some((ps, body)) = self.trunc_lim1.get(n).cloned() else {
            return Err("(T-lim) at n = 1 is not registered: its lemmas are in vignette 225 (S74)".into());
        };
        if ps.len() != args.len() {
            return Err(format!("internal: tl{} has {} parameters, not {}", n, ps.len(), args.len()));
        }
        let m: HashMap<VarId, TmId> = ps.iter().copied().zip(args.iter().copied()).collect();
        let t = self.st.subst_tm(body, &m, &mut HashMap::new());
        self.infer(t).map_err(|e| format!("tl{}: {}", n, e))?;
        Ok(t)
    }

    /// t = leg ; θ₁ ; … ; θ_m, bracketed to the left
    pub(crate) fn t1_end(&mut self, ups: &[TmId], t: TmId) -> R<End> {
        if let Some(leg) = ups.iter().position(|&u| u == t) {
            return Ok(End { leg, th: vec![] });
        }
        if let Tm::Coh(_, a) = self.st.tmd(t).clone() {
            if a.len() == 5 && self.comp(a[2], a[4]).ok() == Some(t) {
                let mut e = self.t1_end(ups, a[2])?;
                e.th.push(a[4]);
                return Ok(e);
            }
        }
        Err(format!("(T-lim): the map {} in the diagram is not a leg followed by maps (S74)", self.pp(t)))
    }

    fn t1_ents(&mut self, b: StructureId) -> R<Vec<Ent>> {
        let (_, es) = self.sig_entries(b)?;
        let ups = self.sig_upsilon(b)?;
        let star = self.st.star;
        let mut out = vec![Ent::Leg];
        for e in es.iter().skip(1) {
            let mut t = self.st.open_ty(e.ty, &ups);
            let mut lv = vec![];
            while t != star {
                match self.st.tyd(t).clone() {
                    Ty::Arr(a, x, y) => {
                        lv.push((false, x, y));
                        t = a;
                    }
                    Ty::Eqv(a, x, y) => {
                        lv.push((true, x, y));
                        t = a;
                    }
                    _ => return Err("(T-lim) at n = 1: an entry with several inputs (S74)".into()),
                }
            }
            let k = lv.len();
            // the levels below the top one are arrows
            if lv[1..].iter().any(|l| l.0) {
                return Err("(T-lim) at n = 1: a cell between cells of type ≡ in the diagram (S74)".into());
            }
            out.push(match k {
                1 => Ent::Leg,
                2 | 3 => {
                    let (x, y) = (self.t1_end(&ups, lv[k - 2].1)?, self.t1_end(&ups, lv[k - 2].2)?);
                    if k == 2 {
                        Ent::One(lv[0].0, x, y)
                    } else {
                        Ent::Two(lv[0].0, x, y)
                    }
                }
                4 => Ent::Three(lv[0].0),
                _ => return Err("(T-lim) at n = 1: an entry of dimension 4 or more in the diagram (S74)".into()),
            });
        }
        Ok(out)
    }

    /// the datum of trunc 1 at an object
    fn t1_dat(&mut self, y: TmId) -> R<[TmId; 3]> {
        let (s, e) = self.trunc_datum_of(y, 1)?;
        Ok([y, s, e])
    }

    /// (f, g, h…) of the type of a cell f → g or f ≡ g
    fn t1_ty(&mut self, t: TmId) -> R<(TyId, TmId, TmId)> {
        let ty = self.infer(t)?;
        match self.st.tyd(ty).clone() {
            Ty::Arr(a, x, y) | Ty::Eqv(a, x, y) => Ok((a, x, y)),
            _ => Err("internal: (T-lim) at n = 1, a cell expected".into()),
        }
    }

    /// p : 1 ; x(σ) ≡ K ; x(τ) for a morphism h : σ → τ, K = h₀
    fn t1_kk(&mut self, b: StructureId, sg: &[TmId], tau: &[TmId], h: &[TmId], x: &End) -> R<TmId> {
        let mut p = self.ac_kprime(b, sg, tau, h, x.leg)?;
        let (mut u, mut c) = (tau[x.leg], sg[x.leg]);
        let (_, l) = self.ends3(h[0])?;
        for &t in &x.th {
            let ((_, xx), (_, y)) = (self.ends3(u)?, self.ends3(t)?);
            p = self.t1("KK", &[sg[0], l, h[0], xx, u, c, p, y, t])?;
            u = self.comp(u, t)?;
            c = self.comp(c, t)?;
        }
        Ok(p)
    }

    /// refl ≡ p at the morphism 1_σ
    fn t1_kk1(&mut self, b: StructureId, sg: &[TmId], one: &[TmId], x: &End) -> R<TmId> {
        let mut h = self.ac_g1(b, sg, one, x.leg)?;
        let mut c = sg[x.leg];
        for &t in &x.th {
            let ((_, xx), (_, y)) = (self.ends3(c)?, self.ends3(t)?);
            let p = self.eq_rhs_of(h)?;
            h = self.t1("KK1", &[sg[0], xx, c, p, h, y, t])?;
            c = self.comp(c, t)?;
        }
        Ok(h)
    }

    /// cj(p, q, a)
    fn t1_cj(&mut self, eq: bool, p: TmId, q: TmId, a: TmId) -> R<TmId> {
        let ((_, x, x2), (_, y, y2)) = (self.t1_ty(p)?, self.t1_ty(q)?);
        let (v, yy) = self.ends3(x)?;
        self.t1(if eq { "Ce" } else { "Ca" }, &[v, yy, x, y, x2, y2, p, q, a])
    }

    /// a ≡ cj(p, q, a) from refl ≡ p and refl ≡ q
    fn t1_dj(&mut self, eq: bool, hp: TmId, hq: TmId, a: TmId) -> R<TmId> {
        let (p, q) = (self.eq_rhs_of(hp)?, self.eq_rhs_of(hq)?);
        let ((_, f, _), (_, g, _)) = (self.t1_ty(p)?, self.t1_ty(q)?);
        let (v, y) = self.ends3(f)?;
        self.t1(if eq { "De" } else { "Da" }, &[v, y, f, g, p, hp, q, hq, a])
    }

    /// (nat) over the entries before j, at the morphism h : σ → τ: the family
    /// `fam` over (τ⃗, h⃗), from its value at 1_σ
    fn t1_nat(&mut self, b: StructureId, sg: &[TmId], tau: &[TmId], h: &[TmId], j: usize, base: TmId, fam: &mut dyn FnMut(&mut Checker, &[TmId], &[TmId]) -> R<TyId>) -> R<TmId> {
        let (_, es) = self.sig_entries(b)?;
        let star = self.st.star;
        let bj = self.sig_prefix(b, j)?;
        let (mut tv, mut tt): (Vec<VarId>, Vec<TmId>) = (vec![], vec![]);
        for q in 0..j {
            let ty = if es[q].ty == star { star } else { self.st.open_ty(es[q].ty, &tt) };
            let v = self.st.fresh_var(&format!("t{}", q), ty);
            tv.push(v);
            tt.push(self.st.var(v));
        }
        let (mut hv, mut ht): (Vec<VarId>, Vec<TmId>) = (vec![], vec![]);
        for q in 0..j {
            let ty = self.sig_mor_ty(b, sg, &tt, &ht, q)?;
            let v = self.st.fresh_var(&format!("k{}", q), ty);
            hv.push(v);
            ht.push(self.st.var(v));
        }
        let body = fam(self, &tt, &ht)?;
        tv.extend(hv);
        let c = self.st.close_ty(body, &tv);
        let mut a = sg[..j].to_vec();
        a.extend_from_slice(&tau[..j]);
        a.extend_from_slice(&h[..j]);
        a.push(base);
        let d = self.st.tm(Tm::Sg(SgK::Nat(c), bj, a));
        self.infer(d)?;
        Ok(d)
    }

    /// det at an entry j : x → y: Nat⟨h⟩(p) ≡ cj(…, p), p := 1 ◃ σ_j
    #[allow(clippy::too_many_arguments)]
    fn t1_det(&mut self, b: StructureId, sg: &[TmId], tau: &[TmId], h: &[TmId], j: usize, eq: bool, x: &End, y: &End) -> R<TmId> {
        let ty = self.sig_mor_ty(b, sg, tau, h, j)?;
        let Ty::Eqv(_, lhs, _) = self.st.tyd(ty).clone() else { return Err("internal: t1_det".into()) };
        let Tm::Sg(SgK::Nat(c), bj, a) = self.st.tmd(lhs).clone() else { return Err("internal: t1_det".into()) };
        let pj = *a.last().unwrap();
        let one = self.sig_id_upto(b, sg, j)?;
        let nb = self.st.tm(Tm::Sg(SgK::NatB(c), bj, [sg[..j].to_vec(), vec![pj]].concat()));
        let (hx, hy) = (self.t1_kk1(b, sg, &one, x)?, self.t1_kk1(b, sg, &one, y)?);
        let d = self.t1_dj(eq, hx, hy, pj)?;
        let base = self.mf_etr(nb, d)?;
        self.t1_nat(b, sg, tau, h, j, base, &mut |ck, tt, ht| {
            let mut a = sg[..j].to_vec();
            a.extend_from_slice(tt);
            a.extend_from_slice(ht);
            a.push(pj);
            let inner = ck.st.tm(Tm::Sg(SgK::Nat(c), bj, a));
            let (p, q) = (ck.t1_kk(b, sg, tt, ht, x)?, ck.t1_kk(b, sg, tt, ht, y)?);
            let r = ck.t1_cj(eq, p, q, pj)?;
            let t = ck.infer(r)?;
            Ok(ck.st.ty(Ty::Eqv(t, inner, r)))
        })
    }

    /// cj(…, 1 ◃ S(σ)) ≡ h₀ ◃ S(τ) for an end S : x → y of the 2-cell entry j,
    /// the source if `src`
    #[allow(clippy::too_many_arguments)]
    fn t1_detend(&mut self, b: StructureId, sg: &[TmId], tau: &[TmId], h: &[TmId], j: usize, src: bool, x: &End, y: &End) -> R<TmId> {
        let (_, es) = self.sig_entries(b)?;
        let end = |ck: &mut Checker, t: &[TmId]| -> R<TmId> {
            let ty = ck.st.open_ty(es[j].ty, &t[..j]);
            match ck.st.tyd(ty) {
                Ty::Arr(_, s, t) | Ty::Eqv(_, s, t) => Ok(if src { *s } else { *t }),
                _ => Err("internal: t1_detend".into()),
            }
        };
        let s = end(self, sg)?;
        let i = self.id(sg[0])?;
        let s1 = self.t1_w1(false, i, s)?;
        let one = self.sig_id_upto(b, sg, j)?;
        let (hx, hy) = (self.t1_kk1(b, sg, &one, x)?, self.t1_kk1(b, sg, &one, y)?);
        let d = self.t1_dj(false, hx, hy, s1)?;
        let base = self.mf_esym(d)?;
        self.t1_nat(b, sg, tau, h, j, base, &mut |ck, tt, ht| {
            let (p, q) = (ck.t1_kk(b, sg, tt, ht, x)?, ck.t1_kk(b, sg, tt, ht, y)?);
            let l = ck.t1_cj(false, p, q, s1)?;
            let st = end(ck, tt)?;
            let r = ck.t1_w1(false, ht[0], st)?;
            let t = ck.infer(r)?;
            Ok(ck.st.ty(Ty::Eqv(t, l, r)))
        })
    }

    /// k ◃ r for r : x → y or x ≡ y
    fn t1_w1(&mut self, eq: bool, k: TmId, r: TmId) -> R<TmId> {
        let (_, x, y) = self.t1_ty(r)?;
        let ((v, l), (_, yy)) = (self.ends3(k)?, self.ends3(x)?);
        self.t1(if eq { "W1e" } else { "W1" }, &[v, l, k, yy, x, y, r])
    }

    /// g : K ; x(υ) ≡ x(σ) along the maps of an end, from the one at its leg
    fn t1_g(&mut self, ups: &[TmId], k: TmId, x: &End, g: TmId) -> R<TmId> {
        let (v, l) = self.ends3(k)?;
        let (mut g, mut u) = (g, ups[x.leg]);
        for &t in &x.th {
            let ((_, xx), (_, y)) = (self.ends3(u)?, self.ends3(t)?);
            let c = self.eq_rhs_of(g)?;
            g = self.t1("Cv", &[v, l, k, xx, u, c, g, y, t])?;
            u = self.comp(u, t)?;
        }
        Ok(g)
    }

    /// p ≡ RR(g) at an end, for the p of `t1_kk` at h_v = det ; RR(e_v)
    fn t1_kkr(&mut self, b: StructureId, sg: &[TmId], ups: &[TmId], hm: &[TmId], x: &End, e: TmId) -> R<TmId> {
        let k = hm[0];
        let (v, l) = self.ends3(k)?;
        let (d, r) = self.etr_parts(hm[x.leg])?;
        let mut p = self.ac_kprime(b, sg, ups, hm, x.leg)?;
        let mut q = self.ac_cancel(d, r)?;
        let (mut g, mut u, mut c) = (e, ups[x.leg], sg[x.leg]);
        for &t in &x.th {
            let ((_, xx), (_, y)) = (self.ends3(u)?, self.ends3(t)?);
            let rr = self.eq_rhs_of(q)?;
            let q1 = self.t1("KKc", &[v, l, k, xx, u, c, p, rr, q, y, t])?;
            let q2 = self.t1("KKR", &[v, l, k, xx, u, c, g, y, t])?;
            q = self.mf_etr(q1, q2)?;
            p = self.t1("KK", &[v, l, k, xx, u, c, p, y, t])?;
            g = self.t1("Cv", &[v, l, k, xx, u, c, g, y, t])?;
            u = self.comp(u, t)?;
            c = self.comp(c, t)?;
        }
        Ok(q)
    }

    /// the cell h_j of (unit) at entry j of a map K = h₀ : V → L
    #[allow(clippy::too_many_arguments)]
    fn t1_hom(&mut self, b: StructureId, sg: &[TmId], ups: &[TmId], hm: &[TmId], en: &[Ent], e: &[Option<TmId>], j: usize, nj: Option<TmId>) -> R<TmId> {
        let k = hm[0];
        let (v, l) = self.ends3(k)?;
        match en[j].clone() {
            Ent::Leg => {
                let ev = e[j].ok_or("internal: t1_hom")?;
                let d = self.cone_det(b, sg, ups, hm, j)?;
                let (_, x) = self.ends3(ups[j])?;
                let r = self.t1("RR", &[v, l, k, x, ups[j], sg[j], ev])?;
                self.etr_any(d, r)
            }
            Ent::One(eq, x, y) => {
                let (ex, ey) = (e[x.leg].ok_or("internal: t1_hom")?, e[y.leg].ok_or("internal: t1_hom")?);
                let d = self.t1_det(b, sg, ups, hm, j, eq, &x, &y)?;
                let (g, h) = (self.t1_g(ups, k, &x, ex)?, self.t1_g(ups, k, &y, ey)?);
                let (pp, qq) = (self.t1_kkr(b, sg, ups, hm, &x, ex)?, self.t1_kkr(b, sg, ups, hm, &y, ey)?);
                let ((_, p, _), (_, q, _)) = (self.t1_ty(pp)?, self.t1_ty(qq)?);
                let (_, ux, uy) = self.t1_ty(ups[j])?;
                let (_, yy) = self.ends3(ux)?;
                let (cx, cy) = (self.eq_rhs_of(g)?, self.eq_rhs_of(h)?);
                let nj = nj.ok_or("internal: t1_hom")?;
                let u = self.t1(if eq { "Ue" } else { "Ua" }, &[v, l, k, yy, ux, uy, ups[j], cx, g, cy, h, sg[j], nj, p, pp, q, qq])?;
                self.mf_etr(d, u)
            }
            _ => {
                let ty = self.sig_mor_ty(b, sg, ups, hm, j)?;
                let Ty::Eqv(m, a, c) = self.st.tyd(ty).clone() else { return Err("internal: t1_hom".into()) };
                self.t1_par(m, a, c)
            }
        }
    }

    /// a ≡ c for parallel cells of dimension 2 or 3 into an object with a
    /// datum of trunc 1, both of type m
    pub(crate) fn t1_par(&mut self, m: TyId, a: TmId, c: TmId) -> R<TmId> {
        let star = self.st.star;
        let mut t = m;
        let mut eq = false;
        let mut lv = vec![];
        while t != star {
            match self.st.tyd(t).clone() {
                Ty::Arr(b, x, y) => {
                    lv.push([x, y]);
                    t = b;
                }
                Ty::Eqv(b, x, y) if lv.is_empty() => {
                    eq = true;
                    lv.push([x, y]);
                    t = b;
                }
                _ => return Err("internal: t1_par".into()),
            }
        }
        lv.reverse();
        let [v, y] = lv[0];
        let y = self.t1_dat(y)?;
        let mut args = vec![v];
        args.extend(y);
        args.extend(lv[1..].iter().flatten());
        args.extend([a, c]);
        match (lv.len(), eq) {
            (3, false) => self.t1("P2", &args),
            (3, true) => self.t1("P2e", &args),
            (4, false) => self.t1("P3", &args),
            (4, true) => self.t1("P3e", &args),
            _ => Err("(T-lim) at n = 1: an entry of dimension 4 or more in the diagram (S74)".into()),
        }
    }

    /// [σ] ≡ K, from the cells h⃗ at the entries (h₀ = K)
    pub(crate) fn t1_uniq(&mut self, b: StructureId, sg: &[TmId], hm: &[TmId]) -> R<TmId> {
        let lift0 = self.st.tm(Tm::Sg(SgK::Lift(0), b, sg.to_vec()));
        let ups = self.sig_upsilon(b)?;
        let (mut hv, mut ht) = (vec![], vec![]);
        for j in 0..hm.len() {
            let ty = self.sig_mor_ty(b, sg, &ups, &ht, j)?;
            let v = self.st.fresh_var(&format!("h{}", j), ty);
            hv.push(v);
            ht.push(self.st.var(v));
        }
        let lt = self.infer(lift0)?;
        let body = self.st.ty(Ty::Eqv(lt, lift0, ht[0]));
        let c = self.st.close_ty(body, &hv);
        let p = self.refl_any(lift0)?;
        let u = self.st.tm(Tm::Sg(SgK::Unit(c), b, [sg, hm, &[p]].concat()));
        self.infer(u)?;
        Ok(u)
    }

    /// (s, ε) of trunc 1 at the limit c
    pub(crate) fn t1_datum(&mut self, c: TmId) -> R<(TmId, TmId)> {
        let Tm::Sg(SgK::Car(0), b, _) = self.st.tmd(c).clone() else { return Err("internal: (T-lim) at n = 1".into()) };
        let en = self.t1_ents(b)?;
        let ups = self.sig_upsilon(b)?;
        let k = self.t1("K", &[c])?;
        let (w, _) = self.ends3(k)?;
        // σ, and the cells of k over it
        let (mut sg, mut hk, mut e) = (vec![w], vec![k], vec![None]);
        for j in 1..en.len() {
            let mut nj = None;
            e.push(None);
            let s = match en[j].clone() {
                Ent::Leg => {
                    let s = self.comp(k, ups[j])?;
                    e[j] = Some(self.refl_any(s)?);
                    s
                }
                Ent::One(eq, x, y) => {
                    let g = self.t1_g(&ups, k, &x, e[x.leg].unwrap())?;
                    let h = self.t1_g(&ups, k, &y, e[y.leg].unwrap())?;
                    let r = self.t1_w1(eq, k, ups[j])?;
                    let s = self.t1_cj(eq, g, h, r)?;
                    nj = Some(self.refl_any(s)?);
                    s
                }
                Ent::Two(eq, x, y) => {
                    let ds = self.t1_detend(b, &sg, &ups, &hk, j, true, &x, &y)?;
                    let dt = self.t1_detend(b, &sg, &ups, &hk, j, false, &x, &y)?;
                    let (_, es) = self.sig_entries(b)?;
                    let ty = self.st.open_ty(es[j].ty, &sg);
                    let (Ty::Arr(m, s, t) | Ty::Eqv(m, s, t)) = self.st.tyd(ty).clone() else { return Err("internal: t1_datum".into()) };
                    let (_, xs, ys) = self.arr_parts(m, "a 2-cell of the diagram")?;
                    let (v, yy) = self.ends3(xs)?;
                    let (p, q) = (self.t1_kk(b, &sg, &ups, &hk, &x)?, self.t1_kk(b, &sg, &ups, &hk, &y)?);
                    let (x2, y2) = (self.eq_rhs_of(p)?, self.eq_rhs_of(q)?);
                    let (s2, t2) = (self.eq_rhs_of(ds)?, self.eq_rhs_of(dt)?);
                    let (m1, su, tu) = self.t1_ty(ups[j])?;
                    let (_, xu, yu) = self.arr_parts(m1, "a 2-cell of the diagram")?;
                    let r = self.t1(if eq { "We" } else { "W" }, &[w, c, k, yy, xu, yu, su, tu, ups[j]])?;
                    self.t1(if eq { "Ve" } else { "V" }, &[v, yy, xs, ys, s, t, x2, y2, p, q, s2, t2, ds, dt, r])?
                }
                Ent::Three(eq) => {
                    let (_, es) = self.sig_entries(b)?;
                    let ty = self.st.open_ty(es[j].ty, &sg);
                    let (Ty::Arr(m, s, t) | Ty::Eqv(m, s, t)) = self.st.tyd(ty).clone() else { return Err("internal: t1_datum".into()) };
                    let p = self.t1_par(m, s, t)?;
                    if eq { p } else { self.coh_abs(p)? }
                }
            };
            sg.push(s);
            let h = self.t1_hom(b, &sg, &ups, &hk, &en, &e, j, nj)?;
            hk.push(h);
        }
        let uk = self.t1_uniq(b, &sg, &hk)?;
        let kc = self.t1_same(b, c, k, &sg, &en, uk, ["E2", "E20", "E21", "Lc", "Lc0", "Lc1"])?;
        let km = self.t1_same(b, c, k, &sg, &en, uk, ["E1", "E10", "E11", "Lb", "Lb0", "Lb1"])?;
        let eps = self.t1("D", &[c, kc, km])?;
        let t = self.infer(eps)?;
        // ε : s ; δ₁ ≡ 1
        let Ty::Eqv(_, l, _) = self.st.tyd(t).clone() else { return Err("internal: (T-lim) at n = 1".into()) };
        let Tm::Coh(_, a) = self.st.tmd(l).clone() else { return Err("internal: (T-lim) at n = 1".into()) };
        let s = a[a.len() - 3];
        if self.trunc_e_ty(c, 1, s)? != t {
            return Err("internal: (T-lim) at n = 1, the type of ε".into());
        }
        Ok((s, eps))
    }

    /// E ; k ≡ k, from uk : [σ] ≡ k
    #[allow(clippy::too_many_arguments)]
    fn t1_same(&mut self, b: StructureId, c: TmId, k: TmId, sg: &[TmId], en: &[Ent], uk: TmId, nm: [&'static str; 6]) -> R<TmId> {
        let ups = self.sig_upsilon(b)?;
        let v = self.trunc_p(c, 1)?;
        let e = self.t1(nm[0], &[v])?;
        let beta = [self.t1(nm[1], &[v])?, self.t1(nm[2], &[v])?];
        let ep = Eps { e, b: [self.eq_rhs_of(beta[0])?, self.eq_rhs_of(beta[1])?], beta };
        let ek = self.comp(e, k)?;
        let mut legs: Vec<Option<Leg>> = vec![None];
        let mut hm = vec![ek];
        for j in 1..en.len() {
            legs.push(None);
            let mut nj = None;
            match en[j].clone() {
                Ent::Leg => {
                    let (_, x) = self.ends3(ups[j])?;
                    let [x, s, eps] = self.t1_dat(x)?;
                    let h = sg[j];
                    let n = self.t1(nm[3], &[v, x, s, eps, h])?;
                    let hs = [self.t1(nm[4], &[v, x, s, eps, h])?, self.t1(nm[5], &[v, x, s, eps, h])?];
                    let g = self.t1("B1", &[sg[0], e, c, k, x, ups[j], n])?;
                    let a = self.refl_any(h)?;
                    let mut hh = vec![];
                    for i in 0..2 {
                        hh.push(self.t1("I0", &[v, sg[0], ep.b[i], e, ep.beta[i], c, k, x, ups[j], n, hs[i]])?);
                    }
                    legs[j] = Some(Leg { g, a, h: [hh[0], hh[1]] });
                }
                Ent::One(eq, x, y) => {
                    let lx = self.t1_along(&ups, c, k, v, &ep, &x, legs[x.leg].clone().unwrap())?;
                    let ly = self.t1_along(&ups, c, k, v, &ep, &y, legs[y.leg].clone().unwrap())?;
                    let (_, ux, uy) = self.t1_ty(ups[j])?;
                    let (_, yy) = self.ends3(ux)?;
                    let [yy, s, eps] = self.t1_dat(yy)?;
                    let (cx, cy) = (self.eq_rhs_of(lx.g)?, self.eq_rhs_of(ly.g)?);
                    let args = [v, e, beta[0], beta[1], c, k, yy, s, eps, ux, uy, ups[j], cx, cy, lx.g, lx.a, lx.h[0], lx.h[1], ly.g, ly.a, ly.h[0], ly.h[1]];
                    nj = Some(self.t1(if eq { "Ne" } else { "Na" }, &args)?);
                }
                _ => {}
            }
            let es: Vec<Option<TmId>> = legs.iter().map(|l| l.as_ref().map(|l| l.g)).collect();
            let h = self.t1_hom(b, sg, &ups, &hm, en, &es, j, nj)?;
            hm.push(h);
        }
        let ue = self.t1_uniq(b, sg, &hm)?;
        let ue = self.esym1(ue)?;
        self.etr_any(ue, uk)
    }

    /// the pieces at an end from those at its leg
    #[allow(clippy::too_many_arguments)]
    fn t1_along(&mut self, ups: &[TmId], c: TmId, k: TmId, v: TmId, ep: &Eps, x: &End, l: Leg) -> R<Leg> {
        let (d, _) = self.ends3(k)?;
        let ek = self.comp(ep.e, k)?;
        let (mut l, mut u) = (l, ups[x.leg]);
        for &t in &x.th {
            let ((_, xx), (_, y)) = (self.ends3(u)?, self.ends3(t)?);
            let r = self.eq_rhs_of(l.g)?;
            let mut h = l.h;
            for i in 0..2 {
                h[i] = self.t1("I1", &[v, d, ep.b[i], ep.e, ep.beta[i], c, k, xx, u, r, l.g, l.a, l.h[i], y, t])?;
            }
            let g = self.t1("Cv", &[d, c, ek, xx, u, r, l.g, y, t])?;
            let a = self.t1("Cv", &[d, c, k, xx, u, r, l.a, y, t])?;
            l = Leg { g, a, h };
            u = self.comp(u, t)?;
        }
        Ok(l)
    }
}
