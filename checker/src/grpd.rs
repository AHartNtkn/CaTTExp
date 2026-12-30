//! `grpd_1` as its datum (sheet §4, "Object
//! data"). For C : ⋆ the datum is Inv(ev₁): two entries
//!
//! ```text
//! c_C : src ≡ tgt,    d_C : |c_C| ≡ ev₁,
//! src := υ[x₀], tgt := υ[x₁], ev₁ := υ[i] : src → tgt   (υ : (C/I, I ▸ C) the evaluation)
//! ```
//!
//! and use₁ at level 1 is derived from it. For θ : f
//! → g in the last gap of (W⃗ ▸ C), let L := [f, g, θ] (arrow, j = 0), θ̂ :=
//! cutc(r; L) : (W⃗ ▸ C/I) and ρ := rescell(r; L) : θ̂ ; υ ≡ L. Then
//!
//! ```text
//! c_θ := emv(k_a, k_b; θ̂ ◃ c_C) : f ≡ g
//! k_a := etr(asc(θ̂, υ, x₀), etr(ρ[x₀], κ₀)) : θ̂ ; src ≡ f,   k_b likewise at x₁
//! d_θ := |c_θ| ≡ mv(|θ̂ ◃ c_C|; k_a, k_b) ≡ mv(θ̂ ◃ |c_C|; …) ≡ mv(θ̂ ◃ ev₁; …) ≡ θ
//! ```
//!
//! The only non-coherence steps are θ̂ ◃ c_C and θ̂ ◃ d_C. Every other step
//! is a coherence over a generic context in which each ≡ entry has a
//! variable end, so it contracts; each is built here over fresh variables
//! and checked by the rule like any head. The last step, d5, also contracts
//! κᵢ, κ₀, κ₁ and ρ. The same derivation is written in the surface in
//! vignette 72.

use crate::check::Checker;
use crate::syntax::*;
use crate::fxmap::{HashMap, New};

type R<T> = Result<T, String>;

/// a context under construction over fresh variables
pub(crate) struct Gen {
    pub(crate) vs: Vec<VarId>,
}

/// what `arrow_name` gives
pub(crate) struct ArrowName {
    pub(crate) ws: Vec<TmId>,
    pub(crate) c: TmId,
    pub(crate) ci: TmId,
    pub(crate) th: TmId,
    pub(crate) src: TmId,
    pub(crate) tgt: TmId,
    pub(crate) ev1: TmId,
    pub(crate) f: TmId,
    pub(crate) g: TmId,
    pub(crate) ka: TmId,
    pub(crate) kb: TmId,
    pub(crate) d5: TmId,
}

impl Gen {
    pub(crate) fn v(&mut self, ck: &mut Checker, nm: &str, ty: TyId) -> TmId {
        let v = ck.st.fresh_var(nm, ty);
        self.vs.push(v);
        ck.st.var(v)
    }
}

/// The data entries of a context, by the variable they are for: `Inv(x)`,
/// `Ps(x)` and `Mix(x)` with their two entries, `Trunc(C, n)` with n, t.s and
/// t.e, `Grpd(C, k)` with k and its two
#[derive(Clone, Default, PartialEq)]
pub struct ItemData {
    inv: HashMap<VarId, (TmId, TmId)>,
    ps: HashMap<VarId, (TmId, TmId)>,
    mix: HashMap<VarId, (TmId, TmId)>,
    trunc: HashMap<VarId, (i32, TmId, TmId)>,
    grpd: HashMap<VarId, (u32, TmId, TmId)>,
}

impl Checker {
    /// close a generic context and its type into a head, checked by the rule
    pub(crate) fn gen_head(&mut self, g: &Gen, ty: TyId, name: &str) -> R<HeadId> {
        let map: HashMap<VarId, TmId> = g.vs.iter().enumerate().map(|(i, &v)| (v, self.st.lvl(i as u32))).collect();
        let mut memo = HashMap::new();
        let mut es = vec![];
        for &v in &g.vs {
            let vt = self.st.vars[v as usize].ty;
            let lt = self.st.subst_ty(vt, &map, &mut memo);
            es.push(Entry { ty: lt });
        }
        let lty = self.st.subst_ty(ty, &map, &mut memo);
        let h = self.mk_head(es, lty, name);
        self.check_head(h).map_err(|e| format!("built Inv, head {}: {}", name, e))?;
        Ok(h)
    }

    pub(crate) fn coh_at(&mut self, h: HeadId, args: Vec<TmId>) -> R<TmId> {
        let t = self.st.tm(Tm::Coh(h, args));
        if let Err(e) = self.infer(t) {
            if std::env::var("KDEBUG_HEAD").is_ok() {
                return Err(format!("[{}] {}", self.st.head_names.get(&h).cloned().unwrap_or_default(), e));
            }
            return Err(e);
        }
        Ok(t)
    }

    /// x[p]: p in the last slot of x, identities elsewhere
    pub(crate) fn last_at(&mut self, x: TmId, objs: &[TmId], p: TmId) -> R<TmId> {
        let mut a = vec![x];
        for &y in objs {
            a.push(self.slot(y)?);
        }
        a.push(p);
        let r = self.mcomp_canon(a)?;
        self.infer(r)?;
        Ok(r)
    }

    /// x after h, for x : (R ▸ Z) and h : (W⃗ ▸ R)
    pub(crate) fn after(&mut self, x: TmId, h: TmId) -> R<TmId> {
        let r = self.mcomp_canon(vec![x, h])?;
        self.infer(r)?;
        Ok(r)
    }

    pub(crate) fn objs_n(&mut self, g: &mut Gen, n: usize, nm: &str) -> Vec<TmId> {
        let star = self.st.star;
        (0..n).map(|i| g.v(self, &format!("{}{}", nm, i), star)).collect()
    }

    /// etr over maps (X⃗ ▸ Y): k : a ≡ b, l : b ≡ c ⟹ a ≡ c
    fn h_etr(&mut self, n: usize) -> R<HeadId> {
        let mut g = Gen { vs: vec![] };
        let xs = self.objs_n(&mut g, n, "X");
        let star = self.st.star;
        let y = g.v(self, "Y", star);
        let m = self.st.multi(xs, y);
        let a = g.v(self, "a", m);
        let b = g.v(self, "b", m);
        let kt = self.st.ty(Ty::Eqv(m, a, b));
        g.v(self, "k", kt);
        let c = g.v(self, "c", m);
        let lt = self.st.ty(Ty::Eqv(m, b, c));
        g.v(self, "l", lt);
        let ty = self.st.ty(Ty::Eqv(m, a, c));
        self.gen_head(&g, ty, "etr")
    }

    fn etr(&mut self, k: TmId, l: TmId) -> R<TmId> {
        let tk = self.infer(k)?;
        let tl = self.infer(l)?;
        let (Ty::Eqv(m, a, b), Ty::Eqv(_, _, c)) = (self.st.tyd(tk).clone(), self.st.tyd(tl).clone()) else {
            return Err("internal: etr of non-≡ cells".into());
        };
        let (ins, out) = self.op_parts(m).ok_or("internal: etr over maps")?;
        let h = self.h_etr(ins.len())?;
        let mut args = ins;
        args.extend([out, a, b, k, c, l]);
        self.coh_at(h, args)
    }

    /// etr over cells between (X⃗ ▸ Y) in the last gap: k : m ≡ n, l : n ≡ o
    fn h_etr2(&mut self, n: usize) -> R<HeadId> {
        let mut g = Gen { vs: vec![] };
        let xs = self.objs_n(&mut g, n, "X");
        let star = self.st.star;
        let y = g.v(self, "Y", star);
        let mt = self.st.multi(xs, y);
        let a = g.v(self, "a", mt);
        let b = g.v(self, "b", mt);
        let ct = self.st.arr(mt, a, b);
        let m = g.v(self, "m", ct);
        let nn = g.v(self, "n", ct);
        let kt = self.st.ty(Ty::Eqv(ct, m, nn));
        g.v(self, "k", kt);
        let o = g.v(self, "o", ct);
        let lt = self.st.ty(Ty::Eqv(ct, nn, o));
        g.v(self, "l", lt);
        let ty = self.st.ty(Ty::Eqv(ct, m, o));
        self.gen_head(&g, ty, "etr2")
    }

    fn etr2(&mut self, k: TmId, l: TmId) -> R<TmId> {
        let tk = self.infer(k)?;
        let tl = self.infer(l)?;
        let (Ty::Eqv(ct, m, nn), Ty::Eqv(_, _, o)) = (self.st.tyd(tk).clone(), self.st.tyd(tl).clone()) else {
            return Err("internal: etr2 of non-≡ cells".into());
        };
        let (mt, a, b) = self.cell_parts(ct, "etr2")?;
        let (ins, out) = self.op_parts(mt).ok_or("internal: etr2 over maps")?;
        let h = self.h_etr2(ins.len())?;
        let mut args = ins;
        args.extend([out, a, b, m, nn, k, o, l]);
        self.coh_at(h, args)
    }

    /// ept: r : a ≡ b over (X⃗, J ▸ C) ⟹ a[p] ≡ b[p] for p : ( ▸ J)
    pub(crate) fn h_ept(&mut self, n: usize) -> R<HeadId> {
        let mut g = Gen { vs: vec![] };
        let xs = self.objs_n(&mut g, n, "X");
        let star = self.st.star;
        let j = g.v(self, "J", star);
        let c = g.v(self, "C", star);
        let mut i2 = xs.clone();
        i2.push(j);
        let mt = self.st.multi(i2, c);
        let a = g.v(self, "a", mt);
        let b = g.v(self, "b", mt);
        let rt = self.st.ty(Ty::Eqv(mt, a, b));
        g.v(self, "r", rt);
        let pt = self.st.multi(vec![], j);
        let p = g.v(self, "p", pt);
        let ap = self.last_at(a, &xs, p)?;
        let bp = self.last_at(b, &xs, p)?;
        let tb = self.infer(ap)?;
        let ty = self.st.ty(Ty::Eqv(tb, ap, bp));
        self.gen_head(&g, ty, "ept")
    }

    /// asc: (h ; e[p]) ≡ (h ; e)[p], for h : (W⃗ ▸ R), e : (R, J ▸ C), p : ( ▸ J)
    fn h_asc(&mut self, n: usize) -> R<HeadId> {
        let mut g = Gen { vs: vec![] };
        let ws = self.objs_n(&mut g, n, "W");
        let star = self.st.star;
        let r = g.v(self, "R", star);
        let j = g.v(self, "J", star);
        let c = g.v(self, "C", star);
        let ht = self.st.multi(ws.clone(), r);
        let h = g.v(self, "h", ht);
        let et = self.st.multi(vec![r, j], c);
        let e = g.v(self, "e", et);
        let pt = self.st.multi(vec![], j);
        let p = g.v(self, "p", pt);
        let (lhs, rhs) = self.asc_sides(&ws, r, j, h, e, p)?;
        let tb = self.infer(lhs)?;
        let ty = self.st.ty(Ty::Eqv(tb, lhs, rhs));
        self.gen_head(&g, ty, "asc")
    }

    fn asc_sides(&mut self, ws: &[TmId], r: TmId, j: TmId, h: TmId, e: TmId, p: TmId) -> R<(TmId, TmId)> {
        let ep = self.last_at(e, &[r], p)?;
        let lhs = self.after(ep, h)?;
        let he = self.he(h, e, j)?;
        let rhs = self.last_at(he, ws, p)?;
        Ok((lhs, rhs))
    }

    /// h ; e := e with h in its first slot, for e : (R, J ▸ C)
    fn he(&mut self, h: TmId, e: TmId, j: TmId) -> R<TmId> {
        let idj = self.slot(j)?;
        let r = self.mcomp_canon(vec![e, h, idj])?;
        self.infer(r)?;
        Ok(r)
    }

    /// ewl: h ◃ k for k : a ≡ b over (R ▸ Z), h : (W⃗ ▸ R)
    fn h_ewl(&mut self, n: usize, abs: bool) -> R<HeadId> {
        let mut g = Gen { vs: vec![] };
        let ws = self.objs_n(&mut g, n, "W");
        let star = self.st.star;
        let r = g.v(self, "R", star);
        let ht = self.st.multi(ws, r);
        let h = g.v(self, "h", ht);
        let z = g.v(self, "Z", star);
        let mt = self.st.multi(vec![r], z);
        let a = g.v(self, "a", mt);
        let b = g.v(self, "b", mt);
        let kt = self.st.ty(Ty::Eqv(mt, a, b));
        let k = g.v(self, "k", kt);
        let ha = self.after(a, h)?;
        let hb = self.after(b, h)?;
        let tb = self.infer(ha)?;
        let ty = if abs {
            // eaw: |h ◃ k| ≡ h ◃ |k|
            let hw = self.h_ewl(n, false)?;
            let args: Vec<TmId> = g.vs.iter().map(|&v| self.st.var(v)).collect();
            let w = self.coh_at(hw, args)?;
            let aw = self.coh_abs(w)?;
            let ak = self.coh_abs(k)?;
            let hk = self.after(ak, h)?;
            let ct = self.infer(aw)?;
            self.st.ty(Ty::Eqv(ct, aw, hk))
        } else {
            self.st.ty(Ty::Eqv(tb, ha, hb))
        };
        self.gen_head(&g, ty, if abs { "eaw" } else { "ewl" })
    }

    /// ewl2: h ◃ e for e : m ≡ n between cells a → b of (R ▸ Z)
    fn h_ewl2(&mut self, n: usize) -> R<HeadId> {
        let mut g = Gen { vs: vec![] };
        let ws = self.objs_n(&mut g, n, "W");
        let star = self.st.star;
        let r = g.v(self, "R", star);
        let ht = self.st.multi(ws, r);
        let h = g.v(self, "h", ht);
        let z = g.v(self, "Z", star);
        let mt = self.st.multi(vec![r], z);
        let a = g.v(self, "a", mt);
        let b = g.v(self, "b", mt);
        let ct = self.st.arr(mt, a, b);
        let m = g.v(self, "m", ct);
        let nn = g.v(self, "n", ct);
        let et = self.st.ty(Ty::Eqv(ct, m, nn));
        g.v(self, "e", et);
        let hm = self.after(m, h)?;
        let hn = self.after(nn, h)?;
        let tb = self.infer(hm)?;
        let ty = self.st.ty(Ty::Eqv(tb, hm, hn));
        self.gen_head(&g, ty, "ewl2")
    }

    /// emv: w : a ≡ b moved along ka : a ≡ a′, kb : b ≡ b′; with `abs`,
    /// dabs: |emv(ka, kb, w)| ≡ mv(|w|, ka, kb)
    fn h_emv(&mut self, n: usize, abs: bool) -> R<HeadId> {
        let mut g = Gen { vs: vec![] };
        let xs = self.objs_n(&mut g, n, "X");
        let star = self.st.star;
        let y = g.v(self, "Y", star);
        let m = self.st.multi(xs, y);
        let a = g.v(self, "a", m);
        let a2 = g.v(self, "a2", m);
        let kat = self.st.ty(Ty::Eqv(m, a, a2));
        let ka = g.v(self, "ka", kat);
        let b = g.v(self, "b", m);
        let b2 = g.v(self, "b2", m);
        let kbt = self.st.ty(Ty::Eqv(m, b, b2));
        let kb = g.v(self, "kb", kbt);
        let wt = self.st.ty(Ty::Eqv(m, a, b));
        let w = g.v(self, "w", wt);
        let ty = if abs {
            let he = self.h_emv(n, false)?;
            let args: Vec<TmId> = g.vs.iter().map(|&v| self.st.var(v)).collect();
            let e = self.coh_at(he, args)?;
            let ae = self.coh_abs(e)?;
            let aw = self.coh_abs(w)?;
            let mw = self.mv(aw, ka, kb)?;
            let ct = self.infer(ae)?;
            self.st.ty(Ty::Eqv(ct, ae, mw))
        } else {
            self.st.ty(Ty::Eqv(m, a2, b2))
        };
        self.gen_head(&g, ty, if abs { "dabs" } else { "emv" })
    }

    /// mvc: e : m ≡ n ⟹ mv(m, ka, kb) ≡ mv(n, ka, kb)
    fn h_mvc(&mut self, n: usize) -> R<HeadId> {
        let mut g = Gen { vs: vec![] };
        let xs = self.objs_n(&mut g, n, "X");
        let star = self.st.star;
        let y = g.v(self, "Y", star);
        let mt = self.st.multi(xs, y);
        let a = g.v(self, "a", mt);
        let b = g.v(self, "b", mt);
        let ct = self.st.arr(mt, a, b);
        let m = g.v(self, "m", ct);
        let nn = g.v(self, "n", ct);
        let et = self.st.ty(Ty::Eqv(ct, m, nn));
        g.v(self, "e", et);
        let a2 = g.v(self, "a2", mt);
        let kat = self.st.ty(Ty::Eqv(mt, a, a2));
        let ka = g.v(self, "ka", kat);
        let b2 = g.v(self, "b2", mt);
        let kbt = self.st.ty(Ty::Eqv(mt, b, b2));
        let kb = g.v(self, "kb", kbt);
        let l = self.mv(m, ka, kb)?;
        let r = self.mv(nn, ka, kb)?;
        let tl = self.infer(l)?;
        let ty = self.st.ty(Ty::Eqv(tl, l, r));
        self.gen_head(&g, ty, "mvc")
    }

    /// k_a := etr(asc(h, e, p), etr(ept(r, p), κ)) : (h ; e[p]) ≡ f
    pub(crate) fn ka_of(&mut self, ws: &[TmId], rr: TmId, j: TmId, c: TmId, h: TmId, e: TmId, p: TmId, l: TmId, r: TmId, kap: TmId) -> R<TmId> {
        let n = ws.len();
        let ha = self.h_asc(n)?;
        let mut aa = ws.to_vec();
        aa.extend([rr, j, c, h, e, p]);
        let asc = self.coh_at(ha, aa)?;
        let hp = self.h_ept(n)?;
        let he = self.he(h, e, j)?;
        let mut pa = ws.to_vec();
        pa.extend([j, c, he, l, r, p]);
        let ept = self.coh_at(hp, pa)?;
        let inner = self.etr(ept, kap)?;
        self.etr(asc, inner)
    }

    /// d5: mv(h ◃ e[i], k_a, k_b) ≡ t, over a context in which r, κ₀, κ₁
    /// and κᵢ contract
    pub(crate) fn h_d5(&mut self, n: usize) -> R<HeadId> {
        let mut g = Gen { vs: vec![] };
        let ws = self.objs_n(&mut g, n, "W");
        let star = self.st.star;
        let rr = g.v(self, "R", star);
        let j = g.v(self, "J", star);
        let c = g.v(self, "C", star);
        let ht = self.st.multi(ws.clone(), rr);
        let h = g.v(self, "h", ht);
        let et = self.st.multi(vec![rr, j], c);
        let e = g.v(self, "e", et);
        let pt = self.st.multi(vec![], j);
        let p0 = g.v(self, "p0", pt);
        let p1 = g.v(self, "p1", pt);
        let it = self.st.arr(pt, p0, p1);
        let i = g.v(self, "i", it);
        let mut wi = ws.clone();
        wi.push(j);
        let lt = self.st.multi(wi, c);
        let l = g.v(self, "L", lt);
        let he = self.he(h, e, j)?;
        let rt = self.st.ty(Ty::Eqv(lt, he, l));
        let r = g.v(self, "r", rt);
        let ft = self.st.multi(ws.clone(), c);
        let f = g.v(self, "f", ft);
        let l0 = self.last_at(l, &ws, p0)?;
        let k0t = self.st.ty(Ty::Eqv(ft, l0, f));
        let k0 = g.v(self, "k0", k0t);
        let gg = g.v(self, "g", ft);
        let l1 = self.last_at(l, &ws, p1)?;
        let k1t = self.st.ty(Ty::Eqv(ft, l1, gg));
        let k1 = g.v(self, "k1", k1t);
        let tt = self.st.arr(ft, f, gg);
        let t = g.v(self, "t", tt);
        let li = self.last_at(l, &ws, i)?;
        let mli = self.mv(li, k0, k1)?;
        let kit = self.st.ty(Ty::Eqv(tt, mli, t));
        g.v(self, "ki", kit);
        let ka = self.ka_of(&ws, rr, j, c, h, e, p0, l, r, k0)?;
        let kb = self.ka_of(&ws, rr, j, c, h, e, p1, l, r, k1)?;
        let ei = self.last_at(e, &[rr], i)?;
        let hei = self.after(ei, h)?;
        let lhs = self.mv(hei, ka, kb)?;
        let ty = self.st.ty(Ty::Eqv(tt, lhs, t));
        self.gen_head(&g, ty, "d5")
    }

    /// the data entries of the item that is read now
    pub(crate) fn item_data(&self) -> ItemData {
        ItemData {
            inv: self.inv_hyp2.clone(),
            ps: self.ps_hyp.clone(),
            mix: self.mix_hyp.clone(),
            trunc: self.trunc_datum.clone(),
            grpd: self.grpd_datum.clone(),
        }
    }

    /// Items share variables, so no data entry of one item may be left when
    /// the next is read, nor anything built from it: set the entries, and if
    /// they are others than before, forget what was built
    pub(crate) fn set_item_data(&mut self, d: ItemData) {
        if d == self.item_data() {
            return;
        }
        self.inv_hyp2 = d.inv;
        self.ps_hyp = d.ps;
        self.mix_hyp = d.mix;
        self.trunc_datum = d.trunc;
        self.grpd_datum = d.grpd;
        self.trunc_fill.clear();
        self.datum_named.clear();
        self.clear_inv_memos();
        // what is kept as checked may contain inv_l(m), c⟨m⟩, …, which are
        // well typed by a data entry. The memos of closed things (heads) are
        // kept, and those of built terms, which `infer` checks where they are
        // used
        self.ty_memo.clear();
        self.pt_ok.clear();
        self.nat_ok.clear();
        self.unit_ok.clear();
        self.fib_checked.clear();
        self.structure_ok.clear();
        self.sig_table_ok.clear();
        self.sig_any_ok.clear();
    }

    /// Inv memos may hold terms that use an item's data entries
    pub(crate) fn clear_inv_memos(&mut self) {
        self.inv_memo.clear();
        self.invcoh_memo.clear();
        self.invrule_fail.clear();
        self.renorm_memo.clear();
        self.trunc_grpd1_memo.clear();
    }

    /// src, tgt and ev₁ of C : ⋆, and the evaluation υ : (C/I, I ▸ C)
    pub(crate) fn grpd1_parts(&mut self, c: TmId) -> R<(TmId, TmId, TmId, TmId)> {
        let bi = self.interval()?;
        let iu = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        let ci = self.mm(Mm::RRes, vec![c, iu]);
        let ev = self.mm(Mm::EvR, vec![iu, c]);
        let mut out = vec![];
        for x in 1..=3 {
            let p = self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]));
            out.push(self.last_at(ev, &[ci], p)?);
        }
        Ok((out[0], out[1], out[2], ev))
    }

    /// the grpd₁ datum (c_C, d_C) of an object at a use: its entries when C
    /// is a variable of the context that carries them; from its `Trunc(C, n)`
    /// entries at n = −2, −1 (sheet §9, "C also has the grpd_{max(n+1,1)}
    /// datum"); otherwise Inv(ev₁) by whatever route builds it
    pub(crate) fn grpd1_datum_of(&mut self, c: TmId) -> R<(TmId, TmId)> {
        if let Some(x) = self.grpd1_any(c) {
            return Ok(x);
        }
        let (_, _, ev, _) = self.grpd1_parts(c)?;
        self.inv_coh(ev).map_err(|e| format!("{} has no grpd₁ datum here, and Inv(ev₁) is not reached: {}", self.pp(c), e))
    }

    /// the grpd₁ datum from the datum (s, ε) of `trunc n`, n = −2, −1: c_C :
    /// src ≡ tgt and d_C : |c_C| ≡ ev₁ by uniqueness at n = −1 (`tc_eq`,
    /// `tc_cell`), after raising the datum to n = −1 at n = −2 (`tc_up`)
    pub(crate) fn grpd1_from_trunc(&mut self, c: TmId, n: i32, s: TmId, e: TmId) -> R<(TmId, TmId)> {
        if n == 0 {
            return self.grpd1_from_trunc0(c, s, e);
        }
        let (s, e) = if n == -2 { self.tc_up(c, -2, s, e)? } else { (s, e) };
        let (src, tgt, ev, _) = self.grpd1_parts(c)?;
        let cc = self.tc_eq(c, s, e, src, tgt)?;
        let k = self.tc_cell(c, s, e, ev, cc)?;
        let dc = self.mf_esym(k)?;
        let want = self.grpd1_datum_tys(c, None)?;
        let want2 = self.grpd1_datum_tys(c, Some(cc))?;
        if self.infer(cc)? != want || self.infer(dc)? != want2 {
            return Err("internal: the grpd₁ datum from the Trunc entries has the wrong type".into());
        }
        Ok((cc, dc))
    }

    /// the grpd₁ datum from the datum (s, ε) of `trunc 0`: with R := ru(tgt) :
    /// tgt ; 1 ≡ tgt and φ := ev₁ ; |R⁻¹| : src → tgt ; 1, P₂(C) gives E :
    /// src ≡ tgt ; 1 and φ ≡ |E| (`tz_arrow_eq`), so Inv(φ) = (E, (φ ≡ |E|)⁻¹),
    /// Inv(φ ; |R|) by (coh), and Inv(ev₁) by moving along φ ; |R| ≡ ev₁, a
    /// coherence (`sandwich`)
    pub(crate) fn grpd1_from_trunc0(&mut self, c: TmId, s: TmId, e: TmId) -> R<(TmId, TmId)> {
        let (src, tgt, ev, _) = self.grpd1_parts(c)?;
        let (ci, _) = self.ends3(src)?;
        let r = self.mf_ru(tgt)?;
        let ri = self.mf_esym(r)?;
        let (ar, ari) = (self.coh_abs(r)?, self.coh_abs(ri)?);
        let phi = self.comp(ev, ari)?;
        let (big, h6) = self.tz_arrow_eq(c, s, e, ci, tgt, src, phi)?;
        let iphi = (big, self.mf_esym(h6)?);
        let x = self.comp(phi, ar)?;
        let ix = self.inv_with(x, phi, iphi)?;
        // the move φ ; |R| ≡ ev₁, over a generic context
        let mut g = Gen { vs: vec![] };
        let st = self.st.star;
        let wv = g.v(self, "W", st);
        let cv = g.v(self, "C", st);
        let mt = self.st.arr(st, wv, cv);
        let sv = g.v(self, "s", mt);
        let tv = g.v(self, "t", mt);
        let et = self.st.arr(mt, sv, tv);
        let evv = g.v(self, "e", et);
        let rg = self.mf_ru(tv)?;
        let rgi = self.mf_esym(rg)?;
        let (arg, argi) = (self.coh_abs(rg)?, self.coh_abs(rgi)?);
        let pg = self.comp(evv, argi)?;
        let xg = self.comp(pg, arg)?;
        let mv = self.sandwich(&g, xg, evv)?;
        let r = self.inv_sandwich(&mv, &[ci, c, src, tgt, ev], x, ix)?;
        let want = self.grpd1_datum_tys(c, None)?;
        if self.infer(r.0)? != want {
            return Err("internal: the grpd₁ datum from trunc 0 has the wrong type".into());
        }
        let want2 = self.grpd1_datum_tys(c, Some(r.0))?;
        if self.infer(r.1)? != want2 {
            return Err("internal: the grpd₁ datum from trunc 0 has the wrong type".into());
        }
        Ok(r)
    }

    /// the grpd₁ datum of an object, if it is built: a `Grpd(C, 1)` entry, that
    /// of a cone of legs from its legs' (`cone_grpd_try`), or
    /// derived from a datum of `trunc n`, n ≤ 0 (entries, registered, or
    /// raised by T-cum: `trunc_datum_of`), at the lowest n that has one
    /// (cached; a derivation that comes back here fails instead of looping)
    pub(crate) fn grpd1_any(&mut self, c: TmId) -> Option<(TmId, TmId)> {
        if let Tm::Var(v) = self.st.tmd(c).clone() {
            if let Some((1, x, d)) = self.grpd_datum.get(&v).copied() {
                return Some((x, d));
            }
        }
        if self.grpd_datum.is_empty() && self.trunc_datum.is_empty() && self.trunc_reg.is_empty() && self.trunc_schemes.is_empty() {
            return None;
        }
        if let Some(x) = self.trunc_grpd1_memo.get(&c) {
            return *x;
        }
        self.trunc_grpd1_memo.insert(c, None);
        let mut r = None;
        if let Tm::Sg(SgK::Car(0), b, a) = self.st.tmd(c).clone() {
            // (T-lim) at a cone of legs that all have the datum
            if a.is_empty() && self.cone_legs(b).is_some_and(|ls| ls.iter().all(|&l| self.grpd1_any(l).is_some())) {
                let ev = self.grpd1_parts(c).map(|x| x.2);
                r = ev.and_then(|ev| self.inv_coh(ev)).ok();
            }
        }
        for n in if r.is_some() { 1..=0 } else { -2..=0 } {
            let Ok((s, e)) = self.trunc_datum_of(c, n) else { continue };
            match self.grpd1_from_trunc(c, n, s, e) {
                Ok(x) => {
                    r = Some(x);
                    break;
                }
                Err(m) => {
                    if std::env::var("KC_INVDBG").is_ok() {
                        eprintln!("grpd₁ from a datum of trunc {}: {}", n, m);
                    }
                }
            }
        }
        // a failure is not kept: a datum registered later may build it
        if r.is_some() {
            self.trunc_grpd1_memo.insert(c, r);
        } else {
            self.trunc_grpd1_memo.remove(&c);
        }
        r
    }

    /// the types of the datum entries c_C : src ≡ tgt and, given c_C,
    /// d_C : |c_C| ≡ ev₁
    pub(crate) fn grpd1_datum_tys(&mut self, c: TmId, cc: Option<TmId>) -> R<TyId> {
        let (s, t, e, _) = self.grpd1_parts(c)?;
        match cc {
            None => {
                let ts = self.infer(s)?;
                Ok(self.st.ty(Ty::Eqv(ts, s, t)))
            }
            Some(cc) => {
                let a = self.coh_abs(cc)?;
                let te = self.infer(e)?;
                Ok(self.st.ty(Ty::Eqv(te, a, e)))
            }
        }
    }

    /// θ : f → g in the last gap of (W⃗ ▸ C), n ≥ 1, as ev₁ after a map:
    /// θ̂ : (W⃗ ▸ C/I) with k_a : θ̂ ; src ≡ f, k_b : θ̂ ; tgt ≡ g and
    /// d5 : mv(θ̂ ◃ ev₁; k_a, k_b) ≡ θ. No datum is used
    pub(crate) fn arrow_name(&mut self, theta: TmId) -> R<ArrowName> {
        let tt = self.infer(theta)?;
        let (base, f, g) = match self.st.tyd(tt).clone() {
            Ty::Arr(b, f, g) => (b, f, g),
            _ => return Err("the name of an arrow: a cell in the last gap".into()),
        };
        let (ws, c) = self.op_parts(base).filter(|(ins, _)| !ins.is_empty()).ok_or("the name of an arrow: a cell between maps or multimaps with an input")?;
        let n = ws.len();
        let bi = self.interval()?;
        let iu = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        let ci = self.mm(Mm::RRes, vec![c, iu]);
        let (src, tgt, ev1, ev) = self.grpd1_parts(c)?;
        let pts: Vec<TmId> = (1..=3).map(|x| self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![]))).collect();
        let fr = vec![f, g, theta];
        let l = self.st.tm(Tm::Sg(SgK::ArrL, bi, fr.clone()));
        let k0 = self.st.tm(Tm::Sg(SgK::ArrK0, bi, fr.clone()));
        let k1 = self.st.tm(Tm::Sg(SgK::ArrK1, bi, fr.clone()));
        let ki = self.st.tm(Tm::Sg(SgK::ArrKi, bi, fr));
        for x in [l, k0, k1, ki] {
            self.infer(x)?;
        }
        let th = self.st.tm(Tm::MM(Mm::CutC(Row::R), vec![l]));
        self.infer(th)?;
        let rho = self.st.tm(Tm::Res(ResK::Cell(Row::R), vec![l]));
        self.infer(rho)?;
        let ka = self.ka_of(&ws, ci, iu, c, th, ev, pts[0], l, rho, k0)?;
        let kb = self.ka_of(&ws, ci, iu, c, th, ev, pts[1], l, rho, k1)?;
        let h5 = self.h_d5(n)?;
        let mut a5 = ws.clone();
        a5.extend([ci, iu, c, th, ev, pts[0], pts[1], pts[2], l, rho, f, k0, g, k1, theta, ki]);
        let d5 = self.coh_at(h5, a5)?;
        Ok(ArrowName { ws, c, ci, th, src, tgt, ev1, f, g, ka, kb, d5 })
    }

    /// Inv(θ) for θ : f → g a cell in the last gap of (W⃗ ▸ C), n ≥ 1, from
    /// C's datum (c_C, d_C): use₁ at level 1, derived
    pub(crate) fn grpd1_inv(&mut self, theta: TmId, cc: TmId, dc: TmId) -> R<(TmId, TmId)> {
        let ArrowName { ws, c, ci, th, src, tgt, ev1: evi, ka, kb, d5, .. } = self.arrow_name(theta)?;
        let n = ws.len();
        // c_θ := emv(ka, kb; θ̂ ◃ c_C)
        let hw = self.h_ewl(n, false)?;
        let mut wa = ws.clone();
        wa.extend([ci, th, c, src, tgt, cc]);
        let w = self.coh_at(hw, wa.clone())?;
        let tw = self.infer(w)?;
        let Ty::Eqv(m, a, b) = self.st.tyd(tw).clone() else { return Err("internal: θ̂ ◃ c_C".into()) };
        let tka = self.infer(ka)?;
        let tkb = self.infer(kb)?;
        let (Ty::Eqv(_, _, a2), Ty::Eqv(_, _, b2)) = (self.st.tyd(tka).clone(), self.st.tyd(tkb).clone()) else { return Err("internal: k_a, k_b".into()) };
        let (mins, mout) = self.op_parts(m).unwrap();
        let mut ea = mins.clone();
        ea.push(mout);
        ea.extend([a, a2, ka, b, b2, kb, w]);
        let he = self.h_emv(n, false)?;
        let cth = self.coh_at(he, ea.clone())?;
        // d_θ
        let hd = self.h_emv(n, true)?;
        let d1 = self.coh_at(hd, ea)?;
        let haw = self.h_ewl(n, true)?;
        let d2a = self.coh_at(haw, wa)?;
        let acc = self.coh_abs(cc)?;
        let hw2 = self.h_ewl2(n)?;
        let mut w2 = ws.clone();
        w2.extend([ci, th, c, src, tgt, acc, evi, dc]);
        let d2b = self.coh_at(hw2, w2)?;
        let d2 = self.etr2(d2a, d2b)?;
        let td2 = self.infer(d2)?;
        let Ty::Eqv(ct2, m1, m2) = self.st.tyd(td2).clone() else { return Err("internal: d2".into()) };
        let (mt2, x2, y2) = self.cell_parts(ct2, "use₁")?;
        let (i2, o2) = self.op_parts(mt2).unwrap();
        let hmv = self.h_mvc(n)?;
        let mut ma = i2;
        ma.push(o2);
        ma.extend([x2, y2, m1, m2, d2, a2, ka, b2, kb]);
        let d3 = self.coh_at(hmv, ma)?;
        let d = self.etr2(d1, d3)?;
        let d = self.etr2(d, d5)?;
        Ok((cth, d))
    }
}
