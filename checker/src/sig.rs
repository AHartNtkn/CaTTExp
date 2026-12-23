//! Signatures of sheet §6 (rebuild item 4): a context of carriers X : ⋆,
//! operations d : (S₁, …, Sₙ ▸ T) and cells r : u → v or r : u ≡ v between
//! multimaps. Whether a signature has a first or a last structure is
//! decided by one table of places:
//!
//! ```text
//! first entry  (F₁, …, Fₙ ▸ X)               it ends in a carrier
//! last entry   (K⃗, X, K⃗′ ▸ F)               it starts from a carrier, the objects beside it fixed
//! ```
//!
//! A place K is fixed: an object over Γ that mentions no carrier. A place
//! F is open: here a fixed object or a carrier. A cell entry is first or
//! last as the multimap type it lies over is; its ends are any terms.
//! There is no entry S ≡ T between objects.
//!
//! This slice has (form): U at each carrier (`car(Δ; X)`) and υ at each
//! other entry (`ups(Δ; e)`). An open place may also be A\F, F/A (A fixed)
//! or F ⊗ G with carriers in F, G (`covariant`, `place_action`). Not yet
//! here: places that are nested signatures with carriers in them, carriers over
//! an object (X : ⋆ over B) and extended carriers X.N, `lim` targets as
//! notation, morphisms, (lift), (unit), (nat) and (arrow).

use crate::check::Checker;
use crate::syntax::*;

type R<T> = Result<T, String>;

/// the morphism a whiskering is over: σ⃗, and τ⃗ and h⃗ (None: h = 1_σ)
struct Mc {
    b: BrepId,
    sg: Vec<TmId>,
    mor: Option<(Vec<TmId>, Vec<TmId>)>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Place {
    Fixed,
    Carrier,
    /// an object with carriers in it, covariantly: A\F, F/A with A fixed,
    /// F ⊗ G (cases of ∀Δ′ and μΔ′ with carriers in their open places)
    Nested,
}

impl Checker {
    /// the table of places, for (form), (lift) and (unit)
    pub(crate) fn sig_table(&mut self, b: BrepId) -> R<()> {
        if self.sig_table_ok.contains(&b) {
            return Ok(());
        }
        let (last, es) = self.sig_entries(b)?;
        self.check_sig_at(b, last, &es, true)?;
        self.sig_table_ok.insert(b);
        Ok(())
    }

    pub(crate) fn check_sig(&mut self, b: BrepId, _last: bool, es: &[Entry]) -> R<()> {
        self.check_sig_at(b, _last, es, false)
    }

    fn check_sig_at(&mut self, b: BrepId, last: bool, es: &[Entry], table: bool) -> R<()> {
        let star = self.st.star;
        let names = self.st.brep_names.get(&b).cloned().unwrap_or_default();
        let nm = |j: usize| names.get(j).cloned().unwrap_or(format!("#{}", j + 1));
        if table && !es.iter().any(|e| e.ty == star) {
            return Err("a signature needs a carrier X : *".into());
        }
        let mut gens: Vec<VarId> = vec![];
        let mut gtm: Vec<TmId> = vec![];
        let mut carriers: Vec<VarId> = vec![];
        for (j, e) in es.iter().enumerate() {
            if !e.marks.is_empty() {
                return Err(format!("signature entry {}: entries carry no marks (labels are entries of type ≡)", nm(j)));
            }
            let ty = self.st.open_ty(e.ty, &gtm);
            if ty != star {
                self.check_ty(ty)?;
                let (ins, out) = self.sig_entry_parts(ty).map_err(|m| format!("signature entry {}: {}", nm(j), m))?;
                if !table {
                    let v = self.st.fresh_var(&nm(j), ty, Marks::default());
                    gens.push(v);
                    gtm.push(self.st.var(v));
                    continue;
                }
                let mut pl = vec![];
                for &x in ins.iter().chain(std::iter::once(&out)) {
                    pl.push(self.sig_place(x, &carriers).map_err(|m| format!("signature entry {}: {}", nm(j), m))?);
                }
                let (pin, pout) = (&pl[..ins.len()], pl[ins.len()]);
                if last && pin.contains(&Place::Nested) {
                    return Err(format!("signature entry {} is not last: the objects beside its carrier must be fixed", nm(j)));
                }
                if last {
                    let n_car = pin.iter().filter(|p| **p == Place::Carrier).count();
                    if n_car != 1 {
                        return Err(format!(
                            "signature entry {} is not last: a last entry starts from exactly one carrier, with fixed objects beside it ({} carrier inputs)",
                            nm(j),
                            n_car
                        ));
                    }
                } else if pout != Place::Carrier {
                    return Err(format!("signature entry {} is not first: a first entry ends in a carrier", nm(j)));
                }
            }
            let v = self.st.fresh_var(&nm(j), ty, Marks::default());
            gens.push(v);
            gtm.push(self.st.var(v));
            if ty == star {
                carriers.push(v);
            }
        }
        if !table {
            self.brep_gens.insert(b, gens);
        }
        Ok(())
    }

    /// The multimap type (inputs, output) an entry is, or lies over.
    fn sig_entry_parts(&self, ty: TyId) -> R<(Vec<TmId>, TmId)> {
        let star = self.st.star;
        if let Some(p) = self.op_parts(ty) {
            return Ok(p);
        }
        let mut a = ty;
        loop {
            match self.st.tyd(a).clone() {
                Ty::Arr(b, _, _) | Ty::Eqv(b, _, _) | Ty::Gap(_, b, _, _) => {
                    if b == star {
                        return Err("there is no entry S ≡ T between objects".into());
                    }
                    if let Some(p) = self.op_parts(b) {
                        return Ok(p);
                    }
                    a = b;
                }
                _ => return Err("an entry is a carrier, an operation, or a cell between multimaps".into()),
            }
        }
    }

    fn sig_place(&mut self, x: TmId, carriers: &[VarId]) -> R<Place> {
        if let Tm::Var(v) = self.st.tmd(x) {
            if carriers.contains(v) {
                return Ok(Place::Carrier);
            }
        }
        if !self.st.mentions_var(x, carriers) {
            return Ok(Place::Fixed);
        }
        if self.covariant(x, carriers, carriers) {
            return Ok(Place::Nested);
        }
        Err(format!(
            "the place {} has a carrier in a place that is not open (a carrier may stand in A\\F and F/A at F, with A fixed, and in F ⊗ G; nested signatures with carriers are not in this slice)",
            self.pp(x)
        ))
    }

    /// x is covariant in the carriers `car`: a carrier, an object that
    /// mentions none of `all`, A\F or F/A with A fixed and F covariant, or
    /// F ⊗ G with both covariant
    pub(crate) fn covariant(&mut self, x: TmId, car: &[VarId], all: &[VarId]) -> bool {
        if let Tm::Var(v) = self.st.tmd(x) {
            if car.contains(v) {
                return true;
            }
        }
        if !self.st.mentions_var(x, all) {
            return true;
        }
        match self.st.tmd(x).clone() {
            Tm::MM(Mm::LRes, v) => !self.st.mentions_var(v[0], all) && self.covariant(v[1], car, all),
            Tm::MM(Mm::RRes, v) => !self.st.mentions_var(v[1], all) && self.covariant(v[0], car, all),
            Tm::MM(Mm::Tensor, v) => self.covariant(v[0], car, all) && self.covariant(v[1], car, all),
            _ => false,
        }
    }

    /// 1_{x[σ]}⟨h⟩ : x[σ] → x[τ] at a covariant place x of entry j: (nat)
    /// at C = (x[σ] ▸ x[τ]) over the entries before j, from the identity
    fn place_nat(&mut self, x: TmId, j: usize, mc: &Mc) -> R<TmId> {
        let (b, sg) = (mc.b, mc.sg.clone());
        let (tau, h) = match &mc.mor {
            Some((t, h)) => (t.clone(), h.clone()),
            None => (sg.clone(), self.sig_id_upto(b, &sg, j)?),
        };
        // over the shortest initial part of Δ with every entry x mentions
        let star = self.st.star;
        let mk: Vec<VarId> = (0..j).map(|k| self.st.fresh_var(&format!("μ{}", k), star, Marks::default())).collect();
        let mt: Vec<TmId> = mk.iter().map(|&v| self.st.var(v)).collect();
        let xm = self.st.open_tm(x, &mt);
        let j = (0..j).rev().find(|&k| self.st.mentions_var(xm, &mk[k..k + 1])).map_or(0, |k| k + 1);
        let (blk, tt) = self.sig_generic(b, &sg, j)?;
        let xs = self.st.open_tm(x, &sg[..j]);
        let xt = self.st.open_tm(x, &tt);
        let c = self.st.multi(vec![xs], xt);
        let cc = self.st.close_ty(c, &blk);
        let bj = self.sig_prefix(b, j)?;
        let mut a = sg[..j].to_vec();
        a.extend_from_slice(&tau[..j]);
        a.extend_from_slice(&h[..j]);
        a.push(self.id(xs)?);
        let t = self.st.tm(Tm::Sg(SgK::Nat(cc), bj, a));
        self.infer(t)?;
        Ok(t)
    }

    /// generic τ⃗ and h⃗ : σ → τ over the first j entries: (τ⃗ ++ h⃗ variables, τ⃗ terms)
    fn sig_generic(&mut self, b: BrepId, sg: &[TmId], j: usize) -> R<(Vec<VarId>, Vec<TmId>)> {
        let (_, es) = self.sig_entries(b)?;
        let star = self.st.star;
        let mut tv: Vec<VarId> = vec![];
        let mut tt: Vec<TmId> = vec![];
        for k in 0..j {
            let ty = if es[k].ty == star { star } else { self.st.open_ty(es[k].ty, &tt) };
            let v = self.st.fresh_var(&format!("τ{}", k), ty, Marks::default());
            tv.push(v);
            tt.push(self.st.var(v));
        }
        let mut ht: Vec<TmId> = vec![];
        for k in 0..j {
            let ty = self.sig_mor_ty(b, sg, &tt, &ht, k)?;
            let v = self.st.fresh_var(&format!("h{}", k), ty, Marks::default());
            tv.push(v);
            ht.push(self.st.var(v));
        }
        Ok((tv, tt))
    }


    /// The value of entry j of the universal structure υ: U at a carrier,
    /// υ_j at another entry.
    fn sig_univ(&mut self, b: BrepId, es: &[Entry], j: usize) -> TmId {
        let k = if es[j].ty == self.st.star { SgK::Car(j as u32) } else { SgK::Up(j as u32) };
        self.st.tm(Tm::Sg(k, b, vec![]))
    }

    pub(crate) fn sig_entries(&mut self, b: BrepId) -> R<(bool, Vec<Entry>)> {
        self.check_brep(b)?;
        match self.st.breps.get(b).clone() {
            Brep::Sig(last, es) => Ok((last, es)),
            _ => Err("a former of sheet §6 on something that is not a signature".into()),
        }
    }

    /// Δ restricted to its first k entries (any signature: (nat) needs no
    /// first or last condition)
    pub(crate) fn sig_prefix(&mut self, b: BrepId, k: usize) -> R<BrepId> {
        let (last, es) = self.sig_entries(b)?;
        if k == es.len() {
            return Ok(b);
        }
        let p = self.st.breps.intern(Brep::Sig(last, es[..k].to_vec()));
        if let Some(ns) = self.st.brep_names.get(&b).cloned() {
            self.st.brep_names.entry(p).or_insert(ns[..k.min(ns.len())].to_vec());
        }
        Ok(p)
    }

    /// σ : Δ[A]: one term per entry, each of its entry's type over the earlier ones
    pub(crate) fn sig_structure(&mut self, b: BrepId, sg: &[TmId], what: &str) -> R<()> {
        let (_, es) = self.sig_entries(b)?;
        if sg.len() != es.len() {
            return Err(format!("{}: a structure has {} terms, the signature {} entries", what, sg.len(), es.len()));
        }
        for j in 0..es.len() {
            let exp = self.st.open_ty(es[j].ty, &sg[..j]);
            let got = self.infer(sg[j])?;
            if got != exp {
                return Err(format!("{}: at entry {}, {} has type {}, expected {}", what, j + 1, self.pp(sg[j]), self.pp_ty(got), self.pp_ty(exp)));
            }
        }
        Ok(())
    }

    /// S⃗(f) ; t for entry j: t a term of entry j's type over the structure
    /// `vals`, the maps `cm[k]` at the carrier inputs. A fixed input is left
    /// out (an identity in a slot of a multimap with other inputs).
    fn sig_whisk(&mut self, es: &[Entry], j: usize, t: TmId, cm: &[Option<TmId>], vals: &[TmId], mc: Mc) -> R<TmId> {
        let (ins, _) = self.sig_entry_parts(es[j].ty)?;
        let mut args = vec![];
        let mut any = false;
        for &x in &ins {
            match self.st.tmd(x).clone() {
                Tm::BVar(0, k) if es[k as usize].ty == self.st.star => {
                    args.push(cm[k as usize].ok_or("internal: no map at a carrier")?);
                    any = true;
                }
                _ => {
                    // a place with carriers in it: their maps act on it
                    let car: Vec<usize> = (0..j).filter(|&k| es[k].ty == self.st.star).collect();
                    let mk: Vec<VarId> = car.iter().map(|&k| self.st.fresh_var(&format!("κ{}", k), self.st.star, Marks::default())).collect();
                    let mut ov = vals[..j].to_vec();
                    for (i, &k) in car.iter().enumerate() {
                        ov[k] = self.st.var(mk[i]);
                    }
                    let xo = self.st.open_tm(x, &ov);
                    if self.st.mentions_var(xo, &mk) {
                        // S(h) := 1_{S(A)}⟨h⟩ at a covariant place (sheet §6)
                        args.push(self.place_nat(x, j, &mc)?);
                        any = true;
                    } else {
                        let o = self.st.open_tm(x, &vals[..j]);
                        args.push(self.id(o)?);
                    }
                }
            }
        }
        if !any {
            return Ok(t);
        }
        if args.len() == 1 {
            let tt = self.infer(t)?;
            if self.op_parts(tt).is_some() {
                return self.comp(args[0], t);
            }
            return self.whisk_low(self.st.star, args[0], t, true);
        }
        let mut a = vec![t];
        a.extend(args);
        let r = self.mm(Mm::Comp, a);
        self.infer(r)?;
        Ok(r)
    }

    /// C at entry j for σ: the type of S⃗(h) ; τ_j, closed over (τ⃗, h⃗) of
    /// the first j entries; at an operation (S⃗(A) ▸ T(B)), at a cell
    /// S⃗(h) ; u[τ] → S⃗(h) ; v[τ]
    fn sig_cty(&mut self, b: BrepId, sg: &[TmId], j: usize) -> R<TyId> {
        let key = (b, j as u32, sg[..j].to_vec());
        if let Some(&c) = self.sig_cty_memo.get(&key) {
            return Ok(c);
        }
        let (_, es) = self.sig_entries(b)?;
        let star = self.st.star;
        let mut tv: Vec<VarId> = vec![];
        let mut tt: Vec<TmId> = vec![];
        for k in 0..j {
            let ty = if es[k].ty == star { star } else { self.st.open_ty(es[k].ty, &tt) };
            let v = self.st.fresh_var(&format!("τ{}", k), ty, Marks::default());
            tv.push(v);
            tt.push(self.st.var(v));
        }
        let mut hv: Vec<VarId> = vec![];
        let mut ht: Vec<TmId> = vec![];
        for k in 0..j {
            let ty = self.sig_mor_ty(b, sg, &tt, &ht, k)?;
            let v = self.st.fresh_var(&format!("h{}", k), ty, Marks::default());
            hv.push(v);
            ht.push(self.st.var(v));
        }
        let tyj = self.st.open_ty(es[j].ty, &tt);
        let x = self.st.fresh_var("τj", tyj, Marks::default());
        let xt = self.st.var(x);
        let cm: Vec<Option<TmId>> = (0..j).map(|k| if es[k].ty == star { Some(ht[k]) } else { None }).collect();
        let mc = Mc { b, sg: sg.to_vec(), mor: Some((tt.clone(), ht.clone())) };
        let r = self.sig_whisk(&es, j, xt, &cm, &tt, mc)?;
        let c = self.infer(r)?;
        let mut blk = tv.clone();
        blk.extend(hv);
        let cc = self.st.close_ty(c, &blk);
        self.sig_cty_memo.insert(key, cc);
        Ok(cc)
    }

    /// the type of h_j for h : σ → τ (h given at the entries before j):
    /// h_X : A → B at a carrier, and h_e : (S⃗(1) ; σ_e)⟨h⟩ ≡ S⃗(h) ; τ_e
    pub(crate) fn sig_mor_ty(&mut self, b: BrepId, sg: &[TmId], tau: &[TmId], h: &[TmId], j: usize) -> R<TyId> {
        let (_, es) = self.sig_entries(b)?;
        let star = self.st.star;
        if es[j].ty == star {
            return Ok(self.st.arr(star, sg[j], tau[j]));
        }
        let c = self.sig_cty(b, sg, j)?;
        let bj = self.sig_prefix(b, j)?;
        let ones: Vec<Option<TmId>> = (0..j).map(|k| if es[k].ty == star { self.id(sg[k]).ok() } else { None }).collect();
        let pj = self.sig_whisk(&es, j, sg[j], &ones, sg, Mc { b, sg: sg.to_vec(), mor: None })?;
        let mut a = sg[..j].to_vec();
        a.extend_from_slice(&tau[..j]);
        a.extend_from_slice(&h[..j]);
        a.push(pj);
        let lhs = self.st.tm(Tm::Sg(SgK::Nat(c), bj, a));
        let cm: Vec<Option<TmId>> = (0..j).map(|k| if es[k].ty == star { Some(h[k]) } else { None }).collect();
        let rhs = self.sig_whisk(&es, j, tau[j], &cm, tau, Mc { b, sg: sg.to_vec(), mor: Some((tau.to_vec(), h.to_vec())) })?;
        let tr = self.infer(rhs)?;
        Ok(self.st.ty(Ty::Eqv(tr, lhs, rhs)))
    }

    pub(crate) fn sig_morphism(&mut self, b: BrepId, sg: &[TmId], tau: &[TmId], h: &[TmId], what: &str) -> R<()> {
        let (_, es) = self.sig_entries(b)?;
        if h.len() != es.len() {
            return Err(format!("{}: a morphism has {} terms, the signature {} entries", what, h.len(), es.len()));
        }
        for j in 0..es.len() {
            let exp = self.sig_mor_ty(b, sg, tau, h, j)?;
            let got = self.infer(h[j])?;
            if got != exp {
                return Err(format!("{}: at entry {}, {} has type {}, expected {}", what, j + 1, self.pp(h[j]), self.pp_ty(got), self.pp_ty(exp)));
            }
        }
        Ok(())
    }

    /// 1_σ: 1_A at the carriers, the cell of (nat-β) at the other entries
    pub(crate) fn sig_id(&mut self, b: BrepId, sg: &[TmId]) -> R<Vec<TmId>> {
        let n = self.sig_entries(b)?.1.len();
        self.sig_id_upto(b, sg, n)
    }

    /// 1_σ at the first m entries
    pub(crate) fn sig_id_upto(&mut self, b: BrepId, sg: &[TmId], m: usize) -> R<Vec<TmId>> {
        let (_, es) = self.sig_entries(b)?;
        let star = self.st.star;
        let mut out = vec![];
        for j in 0..m {
            if es[j].ty == star {
                out.push(self.id(sg[j])?);
                continue;
            }
            let c = self.sig_cty(b, sg, j)?;
            let bj = self.sig_prefix(b, j)?;
            let ones: Vec<Option<TmId>> = (0..j).map(|k| if es[k].ty == star { self.id(sg[k]).ok() } else { None }).collect();
            let pj = self.sig_whisk(&es, j, sg[j], &ones, sg, Mc { b, sg: sg.to_vec(), mor: Some((sg.to_vec(), out.clone())) })?;
            let mut a = sg[..j].to_vec();
            a.push(pj);
            out.push(self.st.tm(Tm::Sg(SgK::NatB(c), bj, a)));
        }
        Ok(out)
    }

    /// υ as a structure
    pub(crate) fn sig_upsilon(&mut self, b: BrepId) -> R<Vec<TmId>> {
        let (_, es) = self.sig_entries(b)?;
        Ok((0..es.len()).map(|j| self.sig_univ(b, &es, j)).collect())
    }

    /// (nat)'s condition on C: its sources are over Γ and its target is a
    /// carrier of B or an object over Γ (block positions: τ⃗ then h⃗)
    fn nat_condition(&mut self, c: TyId, es: &[Entry]) -> R<()> {
        let n = es.len();
        let star = self.st.star;
        let dv: Vec<VarId> = (0..2 * n).map(|i| self.st.fresh_var(&format!("δ{}", i), star, Marks::default())).collect();
        let dt: Vec<TmId> = dv.iter().map(|&v| self.st.var(v)).collect();
        let co = self.st.open_ty(c, &dt);
        let (ins, out) = self.sig_entry_parts(co).map_err(|_| "(nat): C is a type of multimaps or of cells between multimaps".to_string())?;
        for x in ins {
            if self.st.mentions_var(x, &dv) {
                return Err(format!("(nat): the source {} of C is not over Γ", self.pp(x)));
            }
        }
        let car: Vec<VarId> = (0..n).filter(|&i| es[i].ty == star).map(|i| dv[i]).collect();
        let ok = self.covariant(out, &car, &dv);
        if !ok {
            return Err(format!("(nat): the target {} of C is not covariant in the carriers B", self.pp(out)));
        }
        Ok(())
    }

    pub(crate) fn infer_sg(&mut self, k: SgK, b: BrepId, a: &[TmId]) -> R<TyId> {
        if matches!(k, SgK::ArrL | SgK::ArrK0 | SgK::ArrK1 | SgK::ArrKi | SgK::ArrU(_) | SgK::ArrUB(_)) {
            return self.infer_arrow(k, b, a);
        }
        let (last, es) = self.sig_entries(b)?;
        let n = es.len();
        let star = self.st.star;
        match k {
            SgK::Car(j) => {
                let j = j as usize;
                if j >= n || es[j].ty != star || !a.is_empty() {
                    return Err("car(Δ; X) takes a carrier of Δ".into());
                }
                self.sig_table(b)?;
                Ok(star)
            }
            SgK::Up(j) => {
                let j = j as usize;
                if j >= n || es[j].ty == star || !a.is_empty() {
                    return Err("ups(Δ; e) takes an entry of Δ that is not a carrier".into());
                }
                self.sig_table(b)?;
                let vals: Vec<TmId> = (0..j).map(|i| self.sig_univ(b, &es, i)).collect();
                Ok(self.st.open_ty(es[j].ty, &vals))
            }
            SgK::Lift(j) => {
                let j = j as usize;
                if j >= n {
                    return Err("lift: no such entry".into());
                }
                self.sig_table(b)?;
                self.sig_structure(b, a, "(lift)")?;
                let up = self.sig_upsilon(b)?;
                let lc: Vec<TmId> = (0..n).map(|i| self.st.tm(Tm::Sg(SgK::Lift(i as u32), b, a.to_vec()))).collect();
                if last {
                    self.sig_mor_ty(b, a, &up, &lc, j)
                } else {
                    self.sig_mor_ty(b, &up, a, &lc, j)
                }
            }
            SgK::Nat(c) | SgK::NatB(c) => {
                let nat = matches!(k, SgK::Nat(_));
                let want = if nat { 3 * n + 1 } else { n + 1 };
                if a.len() != want {
                    return Err(format!("(nat): {} arguments, expected {}", a.len(), want));
                }
                self.nat_condition(c, &es)?;
                let sg = &a[..n];
                self.sig_structure(b, sg, "(nat), σ")?;
                let one = self.sig_id(b, sg)?;
                let mut blk1 = sg.to_vec();
                blk1.extend(one.iter().copied());
                let exp = self.st.open_ty(c, &blk1);
                let p = a[a.len() - 1];
                let tp = self.infer(p)?;
                if tp != exp {
                    return Err(format!("(nat): p = {} has type {}, expected C[σ, 1_σ] = {}", self.pp(p), self.pp_ty(tp), self.pp_ty(exp)));
                }
                if nat {
                    let tau = &a[n..2 * n];
                    let h = &a[2 * n..3 * n];
                    self.sig_structure(b, tau, "(nat), τ")?;
                    self.sig_morphism(b, sg, tau, h, "(nat), h")?;
                    let mut blk = tau.to_vec();
                    blk.extend_from_slice(h);
                    Ok(self.st.open_ty(c, &blk))
                } else {
                    let mut na = sg.to_vec();
                    na.extend_from_slice(sg);
                    na.extend(one);
                    na.push(p);
                    let lhs = self.st.tm(Tm::Sg(SgK::Nat(c), b, na));
                    Ok(self.st.ty(Ty::Eqv(exp, lhs, p)))
                }
            }
            SgK::ArrL | SgK::ArrK0 | SgK::ArrK1 | SgK::ArrKi | SgK::ArrU(_) | SgK::ArrUB(_) => unreachable!(),
            SgK::Unit(c) | SgK::UnitB(c) => {
                let unit = matches!(k, SgK::Unit(_));
                let want = if unit { 2 * n + 1 } else { n + 1 };
                if a.len() != want {
                    return Err(format!("(unit): {} arguments, expected {}", a.len(), want));
                }
                self.sig_table(b)?;
                let tau = &a[..n];
                self.sig_structure(b, tau, "(unit), τ")?;
                let lc: Vec<TmId> = (0..n).map(|i| self.st.tm(Tm::Sg(SgK::Lift(i as u32), b, tau.to_vec()))).collect();
                let exp = self.st.open_ty(c, &lc);
                self.check_ty(exp)?;
                let p = a[a.len() - 1];
                let tp = self.infer(p)?;
                if tp != exp {
                    return Err(format!("(unit): p = {} has type {}, expected C[[τ]] = {}", self.pp(p), self.pp_ty(tp), self.pp_ty(exp)));
                }
                if unit {
                    let h = &a[n..2 * n];
                    let up = self.sig_upsilon(b)?;
                    if last {
                        self.sig_morphism(b, tau, &up, h, "(unit), h")?;
                    } else {
                        self.sig_morphism(b, &up, tau, h, "(unit), h")?;
                    }
                    Ok(self.st.open_ty(c, h))
                } else {
                    let mut na = tau.to_vec();
                    na.extend(lc);
                    na.push(p);
                    let lhs = self.st.tm(Tm::Sg(SgK::Unit(c), b, na));
                    Ok(self.st.ty(Ty::Eqv(exp, lhs, p)))
                }
            }
        }
    }
}
