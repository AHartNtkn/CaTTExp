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
//! other entry (`ups(Δ; e)`), with (lift), (unit), (nat) and morphisms
//! ((unit) and (nat) are the contraction rule (con) at (lift) and at (mor),
//! spec/kernel-summary.md §6, and the messages use those names). An
//! open place may also be A\F, F/A (A fixed), F ⊗ G, or a nested signature,
//! with carriers in its open places (`covariant`), and S(h) there is 1⟨h⟩
//! (`place_nat`). A last entry may start from X.N (`extended_carrier`).
//! Carriers over an object B are X : ⋆ followed by p : X → B, with the
//! cells o_d after the entries that end in X. Carriers over ⋆ are in
//! `starsig.rs`, and signatures over Core(Z) (the terms U(Ψ) of ⋆) in
//! `overcore.rs`. Not yet here: cells over X whose ends are composites, and
//! `lim` targets as notation.

use crate::check::Checker;
use crate::star::Gen;
use crate::starsig::{comps, star_at, whole, Comp, Places};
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
    /// X.N: a lax pullback N ↓ X or X ↓ N of a carrier (sheet §6)
    Extended,
}

/// W_u(h), if the source u is not over Γ, and W_v(h)
struct Square {
    wu: Option<TmId>,
    wv: TmId,
}
/// an end of a cell between families: its value in σ and in τ, and its component
type SqEnd = (TmId, TmId, TmId);

impl Checker {
    /// the table of places, for (form), (lift) and (unit)
    pub(crate) fn sig_table(&mut self, b: BrepId) -> R<()> {
        if self.sig_table_ok.contains(&b) {
            return Ok(());
        }
        let (last, es) = self.sig_entries(b)?;
        match self.two_bases(b, &es) {
            // with the base Core(Z) it is a signature over Core(Z) (sheet §8)
            Some(core) => self.check_over_core(b, &Places { core: Some(core), ..Places::default() })?,
            None => self.check_sig_at(b, last, &es, Some(&Places::default()))?,
        }
        self.sig_table_ok.insert(b);
        Ok(())
    }

    /// "Δ any signature", for (mor): the sources and the target of an entry are
    /// covariant expressions in the carriers before it, and no entry ends in
    /// the total object of a carrier over ⋆. An entry into such a carrier is
    /// followed by its value, unless it is the last entry of an initial part.
    /// For the entries over ⋆ see `check_star`
    pub(crate) fn sig_any(&mut self, b: BrepId) -> R<()> {
        if self.sig_table_ok.contains(&b) || self.sig_any_ok.contains(&b) {
            return Ok(());
        }
        let (_, es) = self.sig_entries(b)?;
        let gens = self.gens_tm(b)?;
        let st = self.sig_stars(b);
        let names = self.st.brep_names.get(&b).cloned().unwrap_or_default();
        let mut pl = Places::default();
        let mut totals = vec![];
        // the carriers over ⋆, with the part before El, and the entry that
        // ends in one and waits for its value
        let mut els: Vec<(TmId, TmId)> = vec![];
        let mut valued: Option<(usize, TmId)> = None;
        for (j, e) in es.iter().enumerate() {
            let Tm::Var(v) = *self.st.tmd(gens[j]) else { unreachable!() };
            let star = star_at(&st, j);
            let nm = |i: usize| names.get(i).cloned().unwrap_or(format!("#{}", i + 1));
            if let Some((d, p)) = valued {
                let value = star.map_or(false, |s| matches!(s.k, StarK::OverV(_) | StarK::OverV1(_) | StarK::OverC(..) | StarK::OverC1(_)));
                // in a signature over Core(Z) its cell over Core(Z) stands between
                let over = star.is_none() && j == d + 1 && e.ty != self.st.star && {
                    let ty = self.st.open_ty(e.ty, &gens[..j]);
                    let tp = self.infer(p)?;
                    match self.st.tyd(ty).clone() {
                        Ty::Eqv(_, l, _) if tp != self.st.star => self.whisk1(gens[d], p, false)? == l,
                        _ => false,
                    }
                };
                if value {
                    valued = None;
                } else if !over {
                    return Err(format!("(con) at (mor): signature entry {}: {} ends in a carrier over ⋆, so the next entry is its value", nm(j), nm(d)));
                }
            }
            if let Some(s) = star {
                if matches!(s.k, StarK::El(_)) && s.at as usize == j {
                    pl.places.push(v);
                    totals.push(v);
                    els.push((self.el_carrier(gens[j - 1])?, gens[j - 1]));
                }
            } else if e.ty == self.st.star {
                pl.places.push(v);
            } else {
                let ty = self.st.open_ty(e.ty, &gens[..j]);
                let (ins, out) = self.sig_entry_parts(ty)?;
                for &x in ins.iter().chain([&out]) {
                    if !self.covariant(x, &pl) || (x == out && matches!(self.st.tmd(x), Tm::Var(v) if totals.contains(v))) {
                        return Err(format!("(con) at (mor): signature entry {}: {} is not covariant in the carriers", nm(j), self.pp(x)));
                    }
                }
                if let Some(&(_, p)) = els.iter().find(|x| x.0 == out) {
                    valued = Some((j, p));
                }
            }
            pl.all.push(v);
        }
        self.sig_any_ok.insert(b);
        Ok(())
    }

    pub(crate) fn check_sig(&mut self, b: BrepId, _last: bool, es: &[Entry]) -> R<()> {
        self.check_sig_at(b, _last, es, None)?;
        self.check_sig_rec(b, es)
    }

    /// The record of a source as the elaborator writes it: the shortest
    /// initial part of Δ that the source x of entry j mentions, and whether
    /// it mentions a carrier
    fn sig_src_part(&mut self, es: &[Entry], j: usize, x: TmId) -> (u32, bool) {
        let star = self.st.star;
        let mk: Vec<VarId> = (0..j).map(|k| self.st.fresh_var(&format!("μ{}", k), star, Marks::default())).collect();
        let mt: Vec<TmId> = mk.iter().map(|&v| self.st.var(v)).collect();
        let xm = self.st.open_tm(x, &mt);
        let n = (0..j).rev().find(|&k| self.st.mentions_var(xm, &mk[k..k + 1])).map_or(0, |k| k + 1);
        let car: Vec<VarId> = (0..j).filter(|&k| es[k].ty == star).map(|k| mk[k]).collect();
        // over Γ: typed over no entry (sheet §6). A source over some entries
        // that mentions no carrier is not over Γ
        let _ = car;
        (n as u32, n > 0)
    }

    /// Each source's record, the shortest (sheet §6: the elaborator takes
    /// the shortest part), in whole entries. The parts of El and inverse
    /// data are no components, and record nothing
    pub(crate) fn sig_rec(&mut self, es: &[Entry], st: &[Star]) -> SigRec {
        let star = self.st.star;
        let cs = comps(st, es.len());
        let mut rec = vec![];
        for j in 0..es.len() {
            if es[j].ty == star || !cs.contains(&Comp::Part(j)) {
                rec.push(vec![]);
                continue;
            }
            let ins = match self.sig_entry_parts(es[j].ty) { Ok((ins, _)) => ins, Err(_) => vec![] };
            let r: Vec<(u32, bool)> = ins.iter().map(|&x| self.sig_src_part(es, j, x)).map(|(n, c)| (whole(st, n as usize) as u32, c)).collect();
            rec.push(r);
        }
        rec
    }

    /// A signature as the elaborator writes it, with the shortest records
    pub(crate) fn sig_mk(&mut self, last: bool, es: Vec<Entry>) -> BrepId {
        self.sig_mk_star(last, es, vec![])
    }
    pub(crate) fn sig_mk_star(&mut self, last: bool, es: Vec<Entry>, st: Vec<Star>) -> BrepId {
        let rec = self.sig_rec(&es, &st);
        self.st.breps.intern(Brep::Sig(last, es, rec, st))
    }

    /// The record of a signature: one per source, each at least the part
    /// that the source mentions (an unfolded definition may mention less)
    fn check_sig_rec(&mut self, b: BrepId, es: &[Entry]) -> R<()> {
        let Brep::Sig(_, _, rec, st) = self.st.breps.get(b).clone() else { return Ok(()) };
        let short = self.sig_rec(es, &st);
        if rec.len() != short.len() {
            return Err(format!("a signature of {} entries records the sources of {}", es.len(), rec.len()));
        }
        for j in 0..es.len() {
            if rec[j].len() != short[j].len() {
                return Err(format!("signature entry {}: {} sources and {} records", j + 1, short[j].len(), rec[j].len()));
            }
            for (i, (&(n, c), &(n0, c0))) in rec[j].iter().zip(short[j].iter()).enumerate() {
                if n as usize > j || n < n0 || (c0 && !c) || (c && n == 0) || whole(&st, n as usize) != n as usize {
                    return Err(format!("signature entry {}: source {} is recorded over the first {} entries{}, but it uses the first {}{}", j + 1, i + 1, n, if c { "" } else { " as over Γ" }, n0, if c0 { " and a carrier" } else { "" }));
                }
            }
        }
        Ok(())
    }

    /// The entries of a signature. With `around` also the table of places,
    /// for a signature that stands under these variables
    pub(crate) fn check_sig_at(&mut self, b: BrepId, last: bool, es: &[Entry], around: Option<&Places>) -> R<()> {
        let star = self.st.star;
        let table = around.is_some();
        // the variables of this signature and of those around it
        let mut pl = around.cloned().unwrap_or_default();
        let names = self.st.brep_names.get(&b).cloned().unwrap_or_default();
        let nm = |j: usize| names.get(j).cloned().unwrap_or(format!("#{}", j + 1));
        if table && !es.iter().any(|e| e.ty == star) {
            return Err("a signature needs a carrier X : *".into());
        }
        let mut gens: Vec<VarId> = vec![];
        let mut gtm: Vec<TmId> = vec![];
        // the carriers of this signature
        let mut own: Vec<VarId> = vec![];
        // carriers over an object B (sheet §6): X ↦ p : X → B, and the cells
        // o_d : d ; p ≡ w of the entries d that end in X
        let mut based: std::collections::HashMap<VarId, TmId> = std::collections::HashMap::new();
        let mut pending: Option<(usize, TmId, TmId, TyId)> = None;
        // carriers over ⋆ (starsig.rs): the total objects of their families,
        // and the entry that waits for its value
        let st = self.sig_stars(b);
        let mut totals: Vec<VarId> = vec![];
        let mut valued: Option<usize> = None;
        if st.iter().any(|s| s.first_part() && (table || s.at as usize + 1 != es.len())) {
            return Err("the first part of an entry over ⋆ stands alone only at the end of a signature at (mor)".into());
        }
        for (j, e) in es.iter().enumerate() {
            if let Some(s) = star_at(&st, j) {
                // all parts of the entry at once
                let at = s.at as usize;
                if at != j {
                    continue;
                }
                if at + s.size() > es.len() || pending.is_some() {
                    return Err(format!("signature entry {}: a part of an entry over ⋆ is missing", nm(j)));
                }
                if valued.is_some() != matches!(s.k, StarK::OverV(_) | StarK::OverV1(_) | StarK::OverC(..) | StarK::OverC1(_)) {
                    return Err(match valued {
                        Some(d) => format!("signature entry {}: {} ends in a carrier over ⋆, so the next entry is its value", nm(j), nm(d)),
                        None => format!("signature entry {}: a value over ⋆ comes right after its entry", nm(j)),
                    });
                }
                let k = self.st.open_star(&s.k, &gtm);
                for q in 0..s.size() {
                    if !es[at + q].marks.is_empty() {
                        return Err(format!("signature entry {}: entries carry no marks (labels are entries of type ≡)", nm(at + q)));
                    }
                    let ty = self.st.open_ty(es[at + q].ty, &gtm);
                    let v = self.st.fresh_var(&nm(at + q), ty, Marks::default());
                    gens.push(v);
                    gtm.push(self.st.var(v));
                }
                self.check_star(es, at, &k, &gtm, &own, &pl, table, last).map_err(|m| format!("signature entry {}: {}", nm(j), m))?;
                pl.all.extend(&gens[at..]);
                if matches!(k, StarK::El(_)) {
                    pl.places.push(gens[at]);
                    totals.push(gens[at]);
                    self.note_els(&st[..], &gtm, true);
                }
                valued = None;
                continue;
            }
            if let (Some(d), None, true) = (valued, pending, table) {
                return Err(format!("signature entry {}: {} ends in a carrier over ⋆, so the next entry is its value", nm(j), nm(d)));
            }
            if !e.marks.is_empty() {
                return Err(format!("signature entry {}: entries carry no marks (labels are entries of type ≡)", nm(j)));
            }
            let ty = self.st.open_ty(e.ty, &gtm);
            if table && !last {
                if let Some((d, dt, lhs, base)) = pending.take() {
                    let ok = match self.st.tyd(ty).clone() {
                        Ty::Eqv(t, l, w) if t == base && l == lhs => {
                            if self.st.mentions_var(w, &[match self.st.tmd(dt) { Tm::Var(v) => *v, _ => unreachable!() }]) {
                                return Err(format!("signature entry {}: the term {} that {} lies over is over the entries before {}", nm(j), self.pp(w), nm(d), nm(d)));
                            }
                            true
                        }
                        _ => false,
                    };
                    if !ok {
                        return Err(format!("signature entry {}: {} ends in a carrier over an object, so the next entry is o : {} ≡ w", nm(j), nm(d), self.pp(lhs)));
                    }
                    let v = self.st.fresh_var(&nm(j), ty, Marks::default());
                    gens.push(v);
                    pl.all.push(v);
                    gtm.push(self.st.var(v));
                    continue;
                }
                // p : X → B right after the carrier X, B over Γ
                if let Ty::Arr(s0, x, bb) = self.st.tyd(ty).clone() {
                    if s0 == star && j > 0 && es[j - 1].ty == star && gtm.last() == Some(&x) && self.fixed(bb, &pl) {
                        let v = self.st.fresh_var(&nm(j), ty, Marks::default());
                        gens.push(v);
                        pl.all.push(v);
                        let vt = self.st.var(v);
                        gtm.push(vt);
                        if let Tm::Var(xv) = self.st.tmd(x) {
                            based.insert(*xv, vt);
                        }
                        continue;
                    }
                }
            }
            if ty != star {
                self.check_ty(ty)?;
                let (ins, out) = self.sig_entry_parts(ty).map_err(|m| format!("signature entry {}: {}", nm(j), m))?;
                if matches!(self.st.tmd(out), Tm::Var(v) if totals.contains(v)) {
                    return Err(format!("signature entry {}: no entry ends in the total object {} of a family", nm(j), self.pp(out)));
                }
                if let Some((v, _)) = self.el_of.get(&out).cloned() {
                    if matches!(self.st.tmd(out), Tm::Var(v) if own.contains(v)) {
                        if ins.len() != 1 {
                            return Err(format!("signature entry {}: an entry over ⋆ has one source here (take the tensor of the sources)", nm(j)));
                        }
                        self.star_cell_type(ty, v).map_err(|m| format!("signature entry {}: {}", nm(j), m))?;
                        valued = Some(j);
                    }
                }
                if !table {
                    let v = self.st.fresh_var(&nm(j), ty, Marks::default());
                    gens.push(v);
                    pl.all.push(v);
                    gtm.push(self.st.var(v));
                    continue;
                }
                let mut at = vec![];
                for &x in ins.iter().chain(std::iter::once(&out)) {
                    at.push(self.sig_place(x, last, &own, &pl).map_err(|m| format!("signature entry {}: {}", nm(j), m))?);
                }
                let (pin, pout) = (&at[..ins.len()], at[ins.len()]);
                if last && pin.contains(&Place::Nested) {
                    return Err(format!("signature entry {} is not last: the objects beside its carrier must be fixed", nm(j)));
                }
                if last {
                    let n_car = pin.iter().filter(|p| matches!(**p, Place::Carrier | Place::Extended)).count();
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
            pl.all.push(v);
            let vt = self.st.var(v);
            gtm.push(vt);
            if ty == star {
                own.push(v);
                pl.places.push(v);
            } else if table && !last {
                let (_, out) = self.sig_entry_parts(ty)?;
                if let Tm::Var(xv) = self.st.tmd(out).clone() {
                    if let Some(&pp) = based.get(&xv) {
                        let lhs = self.over_lhs(vt, ty, pp).map_err(|m| format!("signature entry {}: {}", nm(j), m))?;
                        let base = self.infer(lhs)?;
                        pending = Some((j, vt, lhs, base));
                    }
                }
            }
        }
        if let (Some(d), true) = (valued, table) {
            return Err(format!("signature entry {} ends in a carrier over ⋆, so the next entry is its value", nm(d)));
        }
        if let Some((d, _, lhs, _)) = pending {
            return Err(format!("signature entry {} ends in a carrier over an object, so the next entry is o : {} ≡ w", nm(d), self.pp(lhs)));
        }
        if !table {
            self.brep_gens.insert(b, gens);
        }
        Ok(())
    }

    /// t : u ≡ v between multimaps (O⃗ ▸ Z), with maps f_i : S_i → O_i in its
    /// slots: (f⃗ ; u) ≡ (f⃗ ; v), one coherence over (O⃗, Z, S⃗, f⃗, u, v, t)
    pub(crate) fn eqv_whisk_pub(&mut self, t: TmId, args: &[TmId]) -> R<TmId> {
        self.eqv_whisk(t, args)
    }

    fn eqv_whisk(&mut self, t: TmId, args: &[TmId]) -> R<TmId> {
        let star = self.st.star;
        let m0 = Marks::default();
        let tt = self.infer(t)?;
        let Ty::Eqv(base, u, v) = self.st.tyd(tt).clone() else { return Err("internal: eqv_whisk".into()) };
        let (ins, out) = self.op_parts(base).ok_or("whiskering a cell of type ≡ between multimaps")?;
        if ins.len() != args.len() {
            return Err("internal: eqv_whisk arity".into());
        }
        let mut srcs = vec![];
        for &a in args {
            let ta = self.infer(a)?;
            let (_, x, _) = self.arr_parts(ta, "whisker")?;
            srcs.push(x);
        }
        let mut vs: Vec<VarId> = vec![];
        let nv = |ck: &mut Checker, nm: &str, ty: TyId, vs: &mut Vec<VarId>| -> TmId {
            let v = ck.st.fresh_var(nm, ty, m0);
            vs.push(v);
            ck.st.var(v)
        };
        let n = ins.len();
        // a pasting order: S_i, O_i, f_i for each slot, then Z, u, v, t
        let (mut os, mut fs) = (vec![], vec![]);
        for i in 0..n {
            let si = nv(self, &format!("S{}", i), star, &mut vs);
            let oi = nv(self, &format!("O{}", i), star, &mut vs);
            let fty = self.st.arr(star, si, oi);
            fs.push(nv(self, &format!("f{}", i), fty, &mut vs));
            os.push(oi);
        }
        let z = nv(self, "Z", star, &mut vs);
        let bty = self.st.multi(os.clone(), z);
        let uu = nv(self, "u", bty, &mut vs);
        let vv = nv(self, "v", bty, &mut vs);
        let ety = self.st.ty(Ty::Eqv(bty, uu, vv));
        nv(self, "t", ety, &mut vs);
        let mut a1 = vec![uu];
        a1.extend(fs.iter().copied());
        let mut a2 = vec![vv];
        a2.extend(fs.iter().copied());
        let l = self.mcomp_canon(a1)?;
        let r = self.mcomp_canon(a2)?;
        let tl = self.infer(l)?;
        let ty = self.st.ty(Ty::Eqv(tl, l, r));
        let map: std::collections::HashMap<VarId, TmId> = vs.iter().enumerate().map(|(i, &v)| (v, self.st.lvl(i as u32))).collect();
        let mut memo = std::collections::HashMap::new();
        let mut es = vec![];
        for &v in &vs {
            let vt = self.st.vars[v as usize].ty;
            es.push(Entry { ty: self.st.subst_ty(vt, &map, &mut memo), marks: m0 });
        }
        let lty = self.st.subst_ty(ty, &map, &mut memo);
        let h = self.mk_head(es, lty, "whisk≡");
        self.check_head(h)?;
        let mut sig = vec![];
        for i in 0..n {
            sig.extend([srcs[i], ins[i], args[i]]);
        }
        sig.extend([out, u, v, t]);
        let r = self.st.tm(Tm::Coh(h, sig));
        self.infer(r)?;
        Ok(r)
    }

    /// the left side of o_d: d ; p for an operation d, and r ▹ p for a cell
    /// r of any shape. Its type is what the term w of o_d has
    pub(crate) fn over_lhs(&mut self, d: TmId, ty: TyId, p: TmId) -> R<TmId> {
        if self.op_parts(ty).is_some() {
            return self.mcomp_canon(vec![p, d]);
        }
        // sheet §6 (S160 (iii)): ω : u ; p → v ; p and o_r : r ▹ p ≡ ω,
        // nothing moved (the cells o in u and v are not used here)
        let r = match self.sig_entry_parts(ty)?.0.len() {
            1 => self.whisk1(d, p, false)?,
            _ if self.tower_has_eqv(ty) => return Err("a cell of type ≡ between multimaps with several inputs, over an object: not built".into()),
            _ => self.mcomp_canon(vec![p, d])?,
        };
        self.infer(r)?;
        Ok(r)
    }

    /// The multimap type (inputs, output) an entry is, or lies over.
    pub(crate) fn sig_entry_parts(&self, ty: TyId) -> R<(Vec<TmId>, TmId)> {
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

    /// The place that x has in an entry of a signature with the carriers
    /// `own`, under the variables `pl`
    fn sig_place(&mut self, x: TmId, last: bool, own: &[VarId], pl: &Places) -> R<Place> {
        if matches!(self.st.tmd(x), Tm::Var(v) if own.contains(v)) {
            return Ok(Place::Carrier);
        }
        if self.fixed(x, pl) {
            return Ok(Place::Fixed);
        }
        if last && self.extended_carrier(x, own, pl)? {
            return Ok(Place::Extended);
        }
        if self.covariant(x, pl) {
            return Ok(Place::Nested);
        }
        Err(format!(
            "the place {} is not open: a carrier may stand in A\\F and F/A at F, with A fixed, in F ⊗ G, in the sources of a first signature, and in the targets of a last one",
            self.pp(x)
        ))
    }

    /// x is a covariant expression: a carrier or its total object, a fixed
    /// object, A\F or F/A with A fixed and F covariant, F ⊗ G with both
    /// covariant, or a carrier of a first or last signature Δ′ under `pl`
    pub(crate) fn covariant(&mut self, x: TmId, pl: &Places) -> bool {
        if matches!(self.st.tmd(x), Tm::Var(v) if pl.places.contains(v)) || self.fixed(x, pl) {
            return true;
        }
        match self.st.tmd(x).clone() {
            Tm::MM(Mm::LRes, v) => self.fixed(v[0], pl) && self.covariant(v[1], pl),
            Tm::MM(Mm::RRes, v) => self.fixed(v[1], pl) && self.covariant(v[0], pl),
            Tm::MM(Mm::Tensor, v) => self.covariant(v[0], pl) && self.covariant(v[1], pl),
            // the carrier of Δ′, not the total object of a family over it
            Tm::Sg(SgK::Car(j), b, a) if a.is_empty() && star_at(&self.sig_stars(b), j as usize).is_none() => {
                let Brep::Sig(last, es, ..) = self.st.breps.get(b).clone() else { return false };
                self.check_sig_at(b, last, &es, Some(pl)).is_ok()
            }
            _ => false,
        }
    }

    /// 1_{x[σ]}⟨h⟩ : x[σ] → x[τ] at a covariant place x of entry j: (nat)
    /// at C = (x[σ] ▸ x[τ]) over the entries before j, from the identity
    fn place_nat(&mut self, x: TmId, j: usize, part: usize, mc: &Mc) -> R<TmId> {
        let (b, sg) = (mc.b, mc.sg.clone());
        let (tau, h) = match &mc.mor {
            Some((t, h)) => (t.clone(), h.clone()),
            None => (sg.clone(), self.sig_id_upto(b, &sg, j)?),
        };
        // over the initial part of Δ recorded with x
        if part > j {
            return Err("internal: a source recorded over a later entry".into());
        }
        let j = part;
        let (blk, tt) = self.sig_generic(b, &sg, j)?;
        let xs = self.st.open_tm(x, &sg[..j]);
        let xt = self.st.open_tm(x, &tt);
        let c = self.st.multi(vec![xs], xt);
        let (k, _) = self.nat_heads(b, j, c, &blk);
        let bj = self.sig_prefix(b, j)?;
        let mut a = sg[..j].to_vec();
        a.extend_from_slice(&tau[..j]);
        a.extend_from_slice(&h[..self.sig_ncomps(b, j)]);
        a.push(self.id(xs)?);
        let t = self.st.tm(Tm::Sg(k, bj, a));
        self.infer(t)?;
        Ok(t)
    }

    /// W(h) for the total object W of a term w = U(Ψ) of ⋆ over S = Core(Z).
    /// W is not covariant, but w is preserved: κ : w[σ] ≡ S(h) ; w[τ] is (nat)
    /// at this type, and W(h) is |κ| followed by the projection
    fn struct_nat(&mut self, w: &Val, j: usize, part: usize, mc: &Mc) -> R<TmId> {
        Ok(self.struct_nat_at(w, j, part, mc, false)?.0)
    }
    /// the same, with the cell W(1_σ) ≡ 1 if `one_too`
    fn struct_nat_at(&mut self, w: &Val, j: usize, part: usize, mc: &Mc, one_too: bool) -> R<(TmId, Option<TmId>)> {
        let (b, sg) = (mc.b, mc.sg.clone());
        let (tau, h) = match &mc.mor {
            Some((t, h)) => (t.clone(), h.clone()),
            None => (sg.clone(), self.sig_id_upto(b, &sg, j)?),
        };
        let star = self.st.star;
        let s = self.val_source(w);
        let ws = self.st.open_val(w, &sg[..part]);
        let (tot, q, y) = (self.val_total(&ws)?, self.val_map(&ws)?, self.val_source(&ws));
        // the type of κ over a generic morphism
        let (blk, tt) = self.sig_generic(b, &sg, part)?;
        let ht: Vec<TmId> = blk[part..].iter().map(|&v| self.st.var(v)).collect();
        let sh = self.place_nat(s, j, part, &Mc { b, sg: sg.clone(), mor: Some((tt.clone(), ht)) })?;
        let wg = self.st.open_val(w, &tt);
        let qg = self.val_map(&wg)?;
        let pb = self.pull(qg, sh)?;
        let c = self.eqt(star, tot, pb);
        let (k, kbeta) = self.nat_heads(b, part, c, &blk);
        // at 1_σ it is W ≡ W ×_S S along 1, moved along S(1) ≡ 1
        let one = self.id(y)?;
        let at1 = self.place_nat(s, j, part, &Mc { b, sg: sg.clone(), mor: None })?;
        let xt = self.st.open_tm(s, &tt);
        let cs = self.st.multi(vec![y], xt);
        let (_, kb) = self.nat_heads(b, part, cs, &blk);
        let bj = self.sig_prefix(b, part)?;
        let mut a = sg[..part].to_vec();
        a.push(one);
        let beta = self.st.tm(Tm::Sg(kb, bj, a));
        self.infer(beta)?;
        let over = self.over_pt(true, one, &mut |ck, f, _| {
            let pb = ck.pull(q, f)?;
            Ok(ck.eqt(star, tot, pb))
        })?;
        let (id, id_lift) = self.self_pull(q)?;
        let p = self.con_pt(true, one, over, id, at1, beta)?;
        let mut a = sg[..part].to_vec();
        a.extend_from_slice(&tau[..part]);
        a.extend_from_slice(&h[..self.sig_ncomps(b, part)]);
        a.push(p);
        let kappa = self.st.tm(Tm::Sg(k, bj, a));
        self.infer(kappa)?;
        let sh = self.place_nat(s, j, part, mc)?;
        let wt = self.st.open_val(w, &tau[..part]);
        let qt = self.val_map(&wt)?;
        let pb = self.pull_sg(qt, sh)?;
        let (e, pr) = (self.coh_abs(kappa)?, self.uni(pb, 1));
        let r = self.comp(e, pr)?;
        if !one_too {
            return Ok((r, None));
        }
        // κ at 1_σ is p by (nat-β), and p is the inverse data `id` moved along
        // S(1) ≡ 1. So |κ| ; pr ≡ |id| ; pr ≡ ⟨1, q, _⟩ ; pr ≡ 1
        let t = self.mapt(tot, tot);
        let e1 = self.id(tot)?;
        let pr_at = |ck: &mut Checker, z: TmId, f: TmId| -> R<TmId> {
            let pb = ck.pull_sg(q, f)?;
            let (e, pr) = (ck.coh_abs(z)?, ck.uni(pb, 1));
            ck.comp(e, pr)
        };
        let r1 = self.refl(one)?;
        let id_moved = self.con_pt(true, one, over, id, one, r1)?;
        let c0 = self.conb_pt(true, one, over, id)?;
        let c0 = self.cong1(true, id, id_moved, c0, &mut |ck, z| pr_at(ck, z, one))?;
        let pb1 = self.pull_sg(q, one)?;
        let i0 = self.swap_one(q)?;
        let sg1 = vec![tot, e1, q, i0];
        let (m, pr1) = (self.lft(pb1, sg1.clone(), 0), self.uni(pb1, 1));
        let c1 = self.whisk1(id_lift, pr1, false)?;
        let c2 = self.cone_beta1(pb1, &sg1, 1)?;
        let xs = [pr_at(self, id_moved, one)?, pr_at(self, id, one)?, self.comp(m, pr1)?, e1];
        let p0 = self.glue(t, &xs, &[(1, 0, c0), (1, 2, c1), (2, 3, c2)], 0, 3)?;
        let d = self.over_pt(true, one, &mut |ck, f, c| {
            let z = ck.con_pt(true, one, over, id, f, c)?;
            let l = pr_at(ck, z, f)?;
            Ok(ck.eqt(t, l, e1))
        })?;
        let p1 = self.con_pt(true, one, d, p0, at1, beta)?;
        let mut a = sg[..part].to_vec();
        a.push(p);
        let kb = self.st.tm(Tm::Sg(kbeta, bj, a));
        self.infer(kb)?;
        let c3 = self.cong1(true, p, kappa, kb, &mut |ck, z| pr_at(ck, z, sh))?;
        let xs = [r, pr_at(self, p, sh)?, e1];
        let o = self.glue(t, &xs, &[(1, 0, c3), (1, 2, p1)], 0, 2)?;
        Ok((r, Some(o)))
    }

    /// The end of the cell between families that starts at the part j, for
    /// the first part of it: the term of ⋆ where the map ends, if its total
    /// object is not covariant. That is a U(Ψ) over Core(Z)
    fn fixed_end(&mut self, b: BrepId, j: usize) -> R<Option<(Val, usize, Vec<usize>)>> {
        let stars = self.sig_stars(b);
        let Some(s) = star_at(&stars, j).filter(|s| s.at as usize == j) else { return Ok(None) };
        // the maps of the boundary, the lowest pair first
        let (f, g, bs): (_, _, Vec<TmId>) = match &s.k {
            StarK::Cell(_, f, g, bs) => (f, g, bs.iter().map(|x| x.0).collect()),
            StarK::Cell1(f, g, bs) => (f, g, bs.iter().flat_map(|x| [x.0, x.1]).collect()),
            _ => return Ok(None),
        };
        let w = if self.star_source(b, j).as_ref() == Some(f) { g } else { f };
        if !matches!(w, Val::Struct { .. }) {
            return Ok(None);
        }
        let vars: Vec<VarId> = self.gens_tm(b)?[..j].iter().map(|&t| if let Tm::Var(v) = *self.st.tmd(t) { v } else { unreachable!() }).collect();
        let ts: Vec<TmId> = vars.iter().map(|&v| self.st.var(v)).collect();
        let (_, es) = self.sig_entries(b)?;
        self.note_els(&stars, &ts, true);
        let wg = self.st.open_val(w, &ts);
        let tot = self.val_total(&wg)?;
        let pl = self.mor_places(&es[..j], &vars);
        if self.covariant(tot, &pl) {
            return Ok(None);
        }
        // the ends of a cell ≡ are entries, whose components are used
        let mut ends = vec![];
        for m in bs {
            let Tm::BVar(0, k) = *self.st.tmd(m) else {
                return Err(format!("(con) at (mor): a cell ≡ between cells of families that are not entries, {}, into a term U(Ψ) that is not covariant", self.pp(m)));
            };
            ends.push(k as usize);
        }
        // the shortest initial part of Δ that v mentions, as at a source, so
        // that W_v(h) is one term at all cells that end in v
        let n = (0..j).rev().find(|&k| self.st.mentions_var(tot, &vars[k..k + 1])).map_or(0, |k| k + 1);
        Ok(Some((w.clone(), whole(&stars, n), ends)))
    }


    /// generic τ⃗ and h⃗ : σ → τ over the first j entries: (τ⃗ ++ h⃗ variables, τ⃗ terms).
    /// The same call gives the same variables, so that what is known of terms
    /// over them is used again. They are made after b and σ, so b and σ do not
    /// mention them. Another term that is put under them may: see `generic_for`.
    /// Rule for a caller that builds a C and closes it over these variables:
    /// before that, no term that mentions them from an outer call may stand in
    /// C. The callers here build C from b and σ opened with their own τ, and an
    /// inner call with the same key has closed its C before it is embedded
    pub(crate) fn sig_generic(&mut self, b: BrepId, sg: &[TmId], j: usize) -> R<(Vec<VarId>, Vec<TmId>)> {
        let key = (b, j as u32, sg.to_vec());
        if let Some((tv, tt)) = self.sig_generic_memo.get(&key).cloned() {
            let stars = self.sig_stars(b);
            self.note_els(&stars, &tt, true);
            self.note_els(&stars, &sg[..j], false);
            return Ok((tv, tt));
        }
        let r = self.sig_generic_new(b, sg, j)?;
        self.sig_generic_memo.insert(key, r.clone());
        Ok(r)
    }
    /// The same, for a type c (and terms of ⋆) that will be opened with these
    /// variables: new ones if c mentions one of them. That happens if a (nat)
    /// for b and σ stands inside the C of another one and mentions its τ or h
    pub(crate) fn generic_for(&mut self, b: BrepId, sg: &[TmId], j: usize, c: TyId, wit: Option<WitId>) -> R<(Vec<VarId>, Vec<TmId>)> {
        let g = self.sig_generic(b, sg, j)?;
        let mut used = self.st.mentions_var_ty(c, &g.0);
        if let Some(w) = wit {
            for (v, f) in self.st.wits.get(w).clone() {
                used |= self.st.val_mentions(&v, &g.0) || f.map_or(false, |f| self.st.mentions_var(f, &g.0));
            }
        }
        if used { self.sig_generic_new(b, sg, j) } else { Ok(g) }
    }
    fn sig_generic_new(&mut self, b: BrepId, sg: &[TmId], j: usize) -> R<(Vec<VarId>, Vec<TmId>)> {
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
        let stars = self.sig_stars(b);
        self.note_els(&stars, &tt, true);
        self.note_els(&stars, &sg[..j], false);
        let mut ht: Vec<TmId> = vec![];
        for k in 0..self.sig_ncomps(b, j) {
            let ty = self.sig_mor_ty(b, sg, &tt, &ht, k)?;
            let v = self.st.fresh_var(&format!("h{}", k), ty, Marks::default());
            tv.push(v);
            ht.push(self.st.var(v));
        }
        Ok((tv, tt))
    }

    /// (nat) and (nat-β) at the type c over the generic τ⃗ and h⃗ of the first
    /// j parts (`blk`): at a type of multimaps as it is, and at a type between
    /// terms of ⋆ with these terms
    fn nat_heads(&mut self, b: BrepId, j: usize, c: TyId, blk: &[VarId]) -> (SgK, SgK) {
        let cc = self.st.close_ty(c, blk);
        if let Some(w) = self.nat_wit(b, j, c, blk) {
            let w = w.iter().map(|(v, f)| (self.st.close_val(v, blk), f.map(|f| self.st.close_tm(f, blk)))).collect();
            let w = self.st.wits.intern(w);
            return (SgK::NatV(cc, w), SgK::NatVB(cc, w));
        }
        (SgK::Nat(cc), SgK::NatB(cc))
    }
    /// the same for the whole signature, with the elaborator's names
    pub(crate) fn nat_heads_of(&mut self, b: BrepId, c: TyId, tau: &[TmId], sg: &[TmId], blk: &[VarId]) -> (SgK, SgK) {
        let stars = self.sig_stars(b);
        self.note_els(&stars, tau, true);
        self.note_els(&stars, sg, false);
        self.nat_heads(b, tau.len(), c, blk)
    }
    fn nat_wit(&mut self, b: BrepId, j: usize, c: TyId, blk: &[VarId]) -> Option<crate::syntax::Wit> {
        let (_, es) = self.sig_entries(b).ok()?;
        if self.nat_maps(c, &es[..j], blk).is_ok() {
            return None;
        }
        let pl = self.mor_places(&es[..j], blk);
        self.find_wit(c, &pl)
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
            Brep::Sig(last, es, ..) => Ok((last, es)),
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
        let Brep::Sig(_, _, rec, st) = self.st.breps.get(b).clone() else { return Err("internal: not a signature".into()) };
        let mut st2: Vec<Star> = vec![];
        for s in st.iter().filter(|s| (s.at as usize) < k) {
            if s.at as usize + s.size() <= k {
                st2.push(s.clone());
            } else if s.at as usize + 1 == k && !matches!(s.k, StarK::El(_)) {
                // the first part of an entry, for the type of the second
                st2.push(Star { at: s.at, k: s.k.first() });
            } else {
                return Err("internal: a signature ends inside an entry over ⋆".into());
            }
        }
        let p = self.st.breps.intern(Brep::Sig(last, es[..k].to_vec(), rec[..k].to_vec(), st2));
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
            self.not_list(sg[j]).map_err(|e| format!("{}: at entry {}, {}", what, j + 1, e))?;
            let exp = self.st.open_ty(es[j].ty, &sg[..j]);
            let got = self.infer(sg[j])?;
            if got != exp {
                return Err(format!("{}: at entry {}, {} has type {}, expected {}", what, j + 1, self.pp(sg[j]), self.pp_ty(got), self.pp_ty(exp)));
            }
        }
        let stars = self.sig_stars(b);
        self.note_els(&stars, sg, false);
        Ok(())
    }

    /// S⃗(f) ; t for entry j: t a term of entry j's type over the structure
    /// `vals`, the maps `cm[k]` at the carrier inputs. A fixed input is left
    /// out (an identity in a slot of a multimap with other inputs).
    fn sig_whisk(&mut self, es: &[Entry], j: usize, t: TmId, cm: &[Option<TmId>], vals: &[TmId], mc: Mc) -> R<TmId> {
        let (ins, _) = self.sig_entry_parts(es[j].ty)?;
        let rec = match self.st.breps.get(mc.b).clone() {
            Brep::Sig(_, es2, r, _) if es2.len() == es.len() && r.get(j).map_or(false, |x| x.len() == ins.len()) => r[j].clone(),
            _ => return Err("internal: a whiskering over a signature without records".into()),
        };
        // a source that is the total object of a term U(Ψ), not covariant
        let fam = self.star_source(mc.b, j).filter(|w| matches!(w, Val::Struct { .. }));
        let mut args = vec![];
        let mut fixed = vec![];
        let mut any = false;
        for (si, &x) in ins.iter().enumerate() {
            match self.st.tmd(x).clone() {
                Tm::BVar(0, k) if es[k as usize].ty == self.st.star => {
                    args.push(cm[k as usize].ok_or("internal: no map at a carrier")?);
                    any = true;
                }
                _ => {
                    if rec[si].1 {
                        // S(h) := 1_{S(A)}⟨h⟩ at a covariant place (sheet §6),
                        // over the part recorded with it; left out if it is
                        // recorded as over Γ
                        let part = rec[si].0 as usize;
                        args.push(match &fam {
                            Some(w) => self.struct_nat(w, j, part, &mc)?,
                            None => self.place_nat(x, j, part, &mc)?,
                        });
                        any = true;
                    } else {
                        let o = self.st.open_tm(x, &vals[..j]);
                        args.push(self.id(o)?);
                        fixed.push(si);
                    }
                }
            }
        }
        if !any {
            return Ok(t);
        }
        let tt0 = self.infer(t)?;
        if let Ty::Eqv(base, ..) = *self.st.tyd(tt0) {
            // u ≡ v between multimaps, or a cell over it of any shape
            return if args.len() != 1 || self.op_parts(base).is_some() { self.eqv_whisk(t, &args) } else { self.whisk1(t, args[0], true) };
        }
        if args.len() == 1 {
            let tt = self.infer(t)?;
            if self.op_parts(tt).is_some() {
                return self.comp(args[0], t);
            }
            // a multimap h : (W⃗ ▸ S) is a map out of the list object (S1′):
            // whiskered by the unary whiskL at x := lst(W⃗)
            let ta = self.infer(args[0])?;
            if let Ty::Multi(ins, y) = self.st.tyv(ta) {
                // the cell may stand in any gap: infer reads the instance there
                let (b, g, h2) = self.cell_parts(tt, "whiskering")?;
                let (_, _, z) = self.arr_parts(b, "whiskering")?;
                let x = self.st.tm(Tm::MM(Mm::Lst, ins));
                let hd = self.canon["whiskL"];
                let r = self.st.tm(Tm::Coh(hd, vec![x, y, args[0], z, g, h2, t]));
                self.infer(r)?;
                return Ok(r);
            }
            return self.whisk_low(self.st.star, args[0], t, true);
        }
        let mut a = vec![t];
        a.extend(args);
        let r = self.mm(Mm::Comp, a);
        self.infer(r)?;
        // for the export: an identity at a source over Γ is no map there
        self.fixed_slots.insert(r, fixed);
        Ok(r)
    }

    /// (nat) and (nat-β) at the C of the part j for σ: C is the type of
    /// S⃗(h) ; τ_j, closed over (τ⃗, h⃗) of the parts before it; at an operation (S⃗(A) ▸ T(B)), at a cell
    /// S⃗(h) ; u[τ] → S⃗(h) ; v[τ]
    pub(crate) fn sig_cty(&mut self, b: BrepId, sg: &[TmId], j: usize) -> R<(SgK, SgK)> {
        let key = (b, j as u32, sg[..j].to_vec());
        if let Some(&c) = self.sig_cty_memo.get(&key) {
            return Ok(c);
        }
        let (_, es) = self.sig_entries(b)?;
        let (blk, tt) = self.sig_generic(b, sg, j)?;
        let ht: Vec<TmId> = blk[j..].iter().map(|&v| self.st.var(v)).collect();
        let tyj = self.st.open_ty(es[j].ty, &tt);
        let x = self.st.fresh_var("τj", tyj, Marks::default());
        let xt = self.st.var(x);
        let cm = self.sig_maps(b, &ht);
        let mc = Mc { b, sg: sg.to_vec(), mor: Some((tt.clone(), ht.clone())) };
        let r = self.sig_whisk(&es, j, xt, &cm, &tt, mc)?;
        let c = self.infer(r)?;
        let ks = self.nat_heads(b, j, c, &blk);
        self.sig_cty_memo.insert(key, ks);
        Ok(ks)
    }

    /// the type of the component i of h : σ → τ (h given at the components
    /// before it): h_X : A → B at a carrier, at El the square of families
    /// (starsig.rs), and h_e : (S⃗(1) ; σ_e)⟨h⟩ ≡ S⃗(h) ; τ_e at another part
    pub(crate) fn sig_mor_ty(&mut self, b: BrepId, sg: &[TmId], tau: &[TmId], h: &[TmId], i: usize) -> R<TyId> {
        let (_, es) = self.sig_entries(b)?;
        let star = self.st.star;
        let j = match self.sig_comps(b)[i] {
            Comp::El(at, k) => return self.el_comp_ty(b, sg, tau, h, at, k),
            Comp::Part(j) => j,
        };
        if es[j].ty == star {
            return Ok(self.st.arr(star, sg[j], tau[j]));
        }
        // a map m of total objects u → v: m_σ ; W_v(h) ≡ W_u(h) ; m_τ. If W_v is
        // covariant the left side is written with (nat), which is ≡ to it
        if let Some((w, part, ends)) = self.fixed_end(b, j)? {
            let mc = Mc { b, sg: sg.to_vec(), mor: Some((tau.to_vec(), h[..i].to_vec())) };
            let wv = self.struct_nat(&w, j, part, &mc)?;
            let wu = self.source_map(b, &es, j, &mc)?;
            let ends: Vec<SqEnd> = ends.iter().map(|&k| (sg[k], tau[k], h[self.sig_ncomps(b, k)])).collect();
            let sq = Square { wu, wv };
            let (l, r) = (self.sq_left(&sq, &ends, sg[j])?, self.sq_right(&sq, &ends, tau[j])?);
            let t = self.infer(r)?;
            return Ok(self.st.ty(Ty::Eqv(t, l, r)));
        }
        let (nat, _) = self.sig_cty(b, sg, j)?;
        let bj = self.sig_prefix(b, j)?;
        let pj = self.sig_one_whisk(b, &es, sg, j, None)?;
        let mut a = sg[..j].to_vec();
        a.extend_from_slice(&tau[..j]);
        a.extend_from_slice(&h[..i]);
        a.push(pj);
        let lhs = self.st.tm(Tm::Sg(nat, bj, a));
        let cm = self.sig_maps(b, &h[..i]);
        let rhs = self.sig_whisk(&es, j, tau[j], &cm, tau, Mc { b, sg: sg.to_vec(), mor: Some((tau.to_vec(), h[..i].to_vec())) })?;
        let tr = self.infer(rhs)?;
        Ok(self.st.ty(Ty::Eqv(tr, lhs, rhs)))
    }

    /// S⃗(1) ; σ_j at the part j
    fn sig_one_whisk(&mut self, b: BrepId, es: &[Entry], sg: &[TmId], j: usize, one: Option<Vec<TmId>>) -> R<TmId> {
        let star = self.st.star;
        let ones: Vec<Option<TmId>> = (0..j).map(|k| if es[k].ty == star { self.id(sg[k]).ok() } else { None }).collect();
        self.sig_whisk(es, j, sg[j], &ones, sg, Mc { b, sg: sg.to_vec(), mor: one.map(|o| (sg.to_vec(), o)) })
    }

    pub(crate) fn sig_morphism(&mut self, b: BrepId, sg: &[TmId], tau: &[TmId], h: &[TmId], what: &str) -> R<()> {
        self.sig_entries(b)?;
        let n = self.sig_comps(b).len();
        if h.len() != n {
            return Err(format!("{}: a morphism has {} terms here, not {}", what, n, h.len()));
        }
        for j in 0..n {
            let exp = self.sig_mor_ty(b, sg, tau, h, j)?;
            let got = self.infer(h[j])?;
            if got != exp {
                return Err(format!("{}: at entry {}, {} has type {}, expected {}", what, j + 1, self.pp(h[j]), self.pp_ty(got), self.pp_ty(exp)));
            }
        }
        Ok(())
    }

    /// 1_σ: 1_A at the carriers, the identity square at El, and the cell of
    /// (nat-β) at the other parts
    pub(crate) fn sig_id(&mut self, b: BrepId, sg: &[TmId]) -> R<Vec<TmId>> {
        let n = self.sig_entries(b)?.1.len();
        self.sig_id_upto(b, sg, n)
    }

    /// 1_σ at the first m parts
    pub(crate) fn sig_id_upto(&mut self, b: BrepId, sg: &[TmId], m: usize) -> R<Vec<TmId>> {
        let (_, es) = self.sig_entries(b)?;
        let star = self.st.star;
        let mut out: Vec<TmId> = vec![];
        for c in self.sig_comps(b).into_iter().take(self.sig_ncomps(b, m)) {
            let j = match c {
                Comp::El(at, 0) => {
                    out.extend(self.el_id(sg, at)?);
                    continue;
                }
                Comp::El(..) => continue,
                Comp::Part(j) => j,
            };
            if es[j].ty == star {
                out.push(self.id(sg[j])?);
                continue;
            }
            if let Some((w, part, ends)) = self.fixed_end(b, j)? {
                let c = self.fixed_end_one(b, &es, sg, j, (&w, part), &ends, &out)?;
                out.push(c);
                continue;
            }
            let (_, natb) = self.sig_cty(b, sg, j)?;
            let bj = self.sig_prefix(b, j)?;
            let pj = self.sig_one_whisk(b, &es, sg, j, Some(out.clone()))?;
            let mut a = sg[..j].to_vec();
            a.push(pj);
            out.push(self.st.tm(Tm::Sg(natb, bj, a)));
        }
        Ok(out)
    }

    /// W_u(h) for the source of the part j, a map or a cell of total objects;
    /// none if the source is over Γ
    fn source_map(&mut self, b: BrepId, es: &[Entry], j: usize, mc: &Mc) -> R<Option<TmId>> {
        let Brep::Sig(_, _, rec, _) = self.st.breps.get(b).clone() else { return Err("internal: not a signature".into()) };
        let (ins, _) = self.sig_entry_parts(es[j].ty)?;
        let (part, open) = rec[j][0];
        if let Tm::BVar(0, k) = *self.st.tmd(ins[0]) {
            if es[k as usize].ty == self.st.star {
                let Some((_, h)) = &mc.mor else { return Err("internal: a square without its morphism".into()) };
                return Ok(self.sig_maps(b, h)[k as usize]);
            }
        }
        if !open {
            return Ok(None);
        }
        Ok(Some(match self.star_source(b, j).filter(|w| matches!(w, Val::Struct { .. })) {
            Some(w) => self.struct_nat(&w, j, part as usize, mc)?,
            None => self.place_nat(ins[0], j, part as usize, mc)?,
        }))
    }

    /// x_σ ; W_v(h) for a map x_σ of total objects. For a cell x_σ : a ≡ a′
    /// the square of a′ comes after it (`ends`: the pairs a, a′, the lowest
    /// first, each with its value in τ and its component)
    fn sq_left(&mut self, sq: &Square, ends: &[SqEnd], x: TmId) -> R<TmId> {
        let Some((&a2, r)) = ends.split_last() else { return self.comp(x, sq.wv) };
        let (&a, low) = r.split_last().ok_or("internal: an end alone")?;
        let c = if low.is_empty() {
            self.whisk1(x, sq.wv, false)?
        } else {
            self.cong1(false, a.0, a2.0, x, &mut |ck, z| ck.sq_left(sq, low, z))?
        };
        let xs = [self.sq_left(sq, low, a.0)?, self.sq_left(sq, low, a2.0)?, self.sq_right(sq, low, a2.1)?];
        let t = self.infer(xs[0])?;
        self.glue(t, &xs, &[(0, 1, c), (1, 2, a2.2)], 0, 2)
    }
    /// W_u(h) ; y_τ, and for a cell y_τ : a ≡ a′ the square of a before it
    fn sq_right(&mut self, sq: &Square, ends: &[SqEnd], y: TmId) -> R<TmId> {
        let Some((&a2, r)) = ends.split_last() else {
            return match sq.wu { Some(f) => self.comp(f, y), None => Ok(y) };
        };
        let (&a, low) = r.split_last().ok_or("internal: an end alone")?;
        let c = match sq.wu {
            None => y,
            Some(f) if low.is_empty() => self.whisk1(y, f, true)?,
            _ => self.cong1(false, a.1, a2.1, y, &mut |ck, z| ck.sq_right(sq, low, z))?,
        };
        let xs = [self.sq_left(sq, low, a.0)?, self.sq_right(sq, low, a.1)?, self.sq_right(sq, low, a2.1)?];
        let t = self.infer(xs[0])?;
        self.glue(t, &xs, &[(0, 1, a.2), (1, 2, c)], 0, 2)
    }

    /// The component of 1_σ at the part j, with a target v that is not
    /// covariant
    fn fixed_end_one(&mut self, b: BrepId, es: &[Entry], sg: &[TmId], j: usize, (w, part): (&Val, usize), ends: &[usize], ones: &[TmId]) -> R<TmId> {
        let mc = Mc { b, sg: sg.to_vec(), mor: Some((sg.to_vec(), ones.to_vec())) };
        let (wv, o) = self.struct_nat_at(w, j, part, &mc, true)?;
        let o = o.ok_or("internal: W(1) ≡ 1")?;
        let wu = self.source_map(b, es, j, &mc)?;
        // W_u(1_σ) ≡ 1
        let f = match wu {
            None => None,
            Some(wu) => {
                let (u, _) = self.ends(wu)?;
                let one = self.id(u)?;
                let Brep::Sig(_, _, rec, _) = self.st.breps.get(b).clone() else { return Err("internal: not a signature".into()) };
                let (ins, _) = self.sig_entry_parts(es[j].ty)?;
                let part = rec[j][0].0 as usize;
                Some(if wu == one {
                    self.refl(one)?
                } else if let Some(w) = self.star_source(b, j).filter(|w| matches!(w, Val::Struct { .. })) {
                    self.struct_nat_at(&w, j, part, &mc, true)?.1.ok_or("internal: W(1) ≡ 1")?
                } else {
                    // (nat-β) at the identity
                    let (blk, tt) = self.sig_generic(b, sg, part)?;
                    let xt = self.st.open_tm(ins[0], &tt);
                    let c = self.st.multi(vec![u], xt);
                    let (_, kb) = self.nat_heads(b, part, c, &blk);
                    let bj = self.sig_prefix(b, part)?;
                    let mut a = sg[..part].to_vec();
                    a.push(one);
                    let c = self.st.tm(Tm::Sg(kb, bj, a));
                    self.infer(c)?;
                    c
                })
            }
        };
        let ends: Vec<SqEnd> = ends.iter().map(|&k| (sg[k], sg[k], ones[self.sig_ncomps(b, k)])).collect();
        self.sq_one(&Square { wu, wv }, f, o, &ends, sg[j])
    }

    /// L(x) ≡ R(x) if W_u ≡ 1 by f and W_v ≡ 1 by o. At a map x both are ≡ x.
    /// At a cell x : a ≡ a′ this is (con) at (≡), and at refl the units
    fn sq_one(&mut self, sq: &Square, f: Option<TmId>, o: TmId, ends: &[SqEnd], x: TmId) -> R<TmId> {
        let Some((&a2, r)) = ends.split_last() else {
            let t = self.infer(x)?;
            let (u, v) = self.ends(x)?;
            let one = self.id(v)?;
            let mut xs = vec![self.sq_left(sq, &[], x)?, self.comp(x, one)?, x];
            let mut cs = vec![(0, 1, self.whisk1(o, x, true)?), (1, 2, self.unit_r(x)?)];
            if let Some(f) = f {
                let one = self.id(u)?;
                xs.extend([self.comp(one, x)?, self.sq_right(sq, &[], x)?]);
                cs.extend([(3, 2, self.unit_l(x)?), (4, 3, self.whisk1(f, x, false)?)]);
            }
            let n = xs.len() - 1;
            return self.glue(t, &xs, &cs, 0, n);
        };
        let (&a, low) = r.split_last().ok_or("internal: an end alone")?;
        let u = a.0;
        let with = |y: TmId, hy: TmId| [low, &[a, (y, y, hy)]].concat();
        let ct = self.over_pt(false, u, &mut |ck, y, c| {
            let hy = ck.sq_one(sq, f, o, low, y)?;
            let (l, r) = (ck.sq_left(sq, &with(y, hy), c)?, ck.sq_right(sq, &with(y, hy), c)?);
            let t = ck.infer(l)?;
            Ok(ck.eqt(t, l, r))
        })?;
        // at y := u, c := refl
        let ru = self.refl(u)?;
        let (p, q) = (self.sq_left(sq, low, u)?, self.sq_right(sq, low, u)?);
        let t = self.infer(p)?;
        let unit = |ck: &mut Checker, left: bool| -> R<(TmId, TmId)> {
            let base = if left { p } else { q };
            let rb = ck.refl(base)?;
            if !left && sq.wu.is_none() {
                let r2 = ck.refl(ru)?;
                return Ok((ru, r2));
            }
            if low.is_empty() {
                // refl whiskered by a map
                let k = if left { ck.whisk1(ru, sq.wv, false)? } else { ck.whisk1(ru, sq.wu.unwrap_or(ru), true)? };
                let (g, x, z) = if left { (sq.wv, ck.ends(u)?.0, ck.ends(sq.wv)?.1) } else { (sq.wu.unwrap_or(ru), ck.ends(sq.wu.unwrap_or(ru))?.0, ck.ends(u)?.1) };
                let y = if left { ck.ends(u)?.1 } else { ck.ends(u)?.0 };
                let c = ck.coh_with("whisk refl", format!("sq whisk refl {}", left), &[x, y, z, u, g], &mut |ck, v, i| {
                    Ok(match i {
                        0..=2 => ck.st.star,
                        3 => if left { ck.mapt(v[0], v[1]) } else { ck.mapt(v[1], v[2]) },
                        4 => if left { ck.mapt(v[1], v[2]) } else { ck.mapt(v[0], v[1]) },
                        _ => {
                            let r = ck.refl(v[3])?;
                            let w = ck.whisk1(r, v[4], !left)?;
                            let m = if left { ck.comp(v[3], v[4])? } else { ck.comp(v[4], v[3])? };
                            let rm = ck.refl(m)?;
                            let t = ck.infer(w)?;
                            ck.eqt(t, w, rm)
                        }
                    })
                })?;
                return Ok((k, c));
            }
            let mut g = |ck: &mut Checker, z: TmId| if left { ck.sq_left(sq, low, z) } else { ck.sq_right(sq, low, z) };
            let k = ck.cong1(false, u, u, ru, &mut g)?;
            let ct = ck.over_pt(false, u, &mut |ck, y, _| {
                let gy = g(ck, y)?;
                let t = ck.infer(base)?;
                Ok(ck.eqt(t, base, gy))
            })?;
            Ok((k, ck.conb_pt(false, u, ct, rb)?))
        };
        let ((k1, b1), (k2, b2)) = (unit(self, true)?, unit(self, false)?);
        let hu = self.sq_one(sq, f, o, low, u)?;
        if hu != a.2 {
            return Err("internal: the identity at an end of a cell between families".into());
        }
        // k₁ ≡ refl, k₂ ≡ refl ⊢ k₁ · H ≡ H · k₂
        let p0 = {
            let flat = self.shape(t)?.replace("g0", "a");
            let key = format!("sq units {}", flat);
            let mut g = Gen::default();
            let t2 = self.like(&mut g, t, true, None)?;
            let (vp, vq) = (self.gv(&mut g, t2, p), self.gv(&mut g, t2, q));
            let mut loops = vec![];
            for (v, k, b) in [(vp, k1, b1), (vq, k2, b2)] {
                let tk = self.eqt(t2, v, v);
                let vk = self.gv(&mut g, tk, k);
                let rv = self.refl(v)?;
                let tb = self.eqt(tk, vk, rv);
                self.gv(&mut g, tb, b);
                loops.push(vk);
            }
            let th = self.eqt(t2, vp, vq);
            let vh = self.gv(&mut g, th, hu);
            match self.known(&key, &g.args)? {
                Some(r) => r,
                None => {
                    let l = self.glue(t2, &[vp, vp, vq], &[(0, 1, loops[0]), (1, 2, vh)], 0, 2)?;
                    let r = self.glue(t2, &[vp, vq, vq], &[(0, 1, vh), (1, 2, loops[1])], 0, 2)?;
                    let ty = self.eqt(th, l, r);
                    self.gen_coh("units", key, g, ty)?
                }
            }
        };
        self.con_pt(false, u, ct, p0, a2.0, x)
    }

    /// υ as a structure
    pub(crate) fn sig_upsilon(&mut self, b: BrepId) -> R<Vec<TmId>> {
        let (_, es) = self.sig_entries(b)?;
        Ok((0..es.len()).map(|j| self.sig_univ(b, &es, j)).collect())
    }

    /// what C at (nat) stands under: τ⃗ then h⃗ (`blk`), with the carriers of τ⃗
    fn mor_places(&self, es: &[Entry], blk: &[VarId]) -> Places {
        let places = (0..es.len().min(blk.len())).filter(|&i| es[i].ty == self.st.star).map(|i| blk[i]).collect();
        Places { all: blk.to_vec(), places, ..Places::default() }
    }

    /// (nat)'s condition on C, first form: its sources are over Γ and its
    /// target is covariant in the carriers of τ (`blk`: τ⃗ then h⃗)
    fn nat_maps(&mut self, co: TyId, es: &[Entry], blk: &[VarId]) -> R<()> {
        let (ins, out) = self.sig_entry_parts(co).map_err(|_| "(con) at (mor): C is a type of multimaps or of cells between multimaps".to_string())?;
        for x in ins {
            if self.st.mentions_var(x, blk) {
                return Err(format!("(con) at (mor): the source {} of C is not over Γ", self.pp(x)));
            }
        }
        let pl = self.mor_places(es, blk);
        if !self.covariant(out, &pl) {
            return Err(format!("(con) at (mor): the target {} of C is not covariant in the carriers B", self.pp(out)));
        }
        Ok(())
    }

    /// C is a type over σ's generic τ⃗ and h⃗, and it has one of the forms at
    /// which (mor) has naturality. The second form comes with terms of ⋆
    fn nat_condition(&mut self, b: BrepId, sg: &[TmId], c: TyId, wit: Option<WitId>) -> R<()> {
        let key = (b, sg.to_vec(), c, wit);
        if self.nat_ok.contains(&key) {
            return Ok(());
        }
        let (_, es) = self.sig_entries(b)?;
        self.sig_any(b)?;
        let (blk, _) = self.generic_for(b, sg, es.len(), c, wit)?;
        let bt: Vec<TmId> = blk.iter().map(|&v| self.st.var(v)).collect();
        let co = self.st.open_ty(c, &bt);
        match wit {
            None => self.nat_maps(co, &es, &blk)?,
            Some(w) => {
                let w = self.st.wits.get(w).clone();
                let w: Wit = w.iter().map(|(v, f)| (self.st.open_val(v, &bt), f.map(|f| self.st.open_tm(f, &bt)))).collect();
                let pl = self.mor_places(&es, &blk);
                self.nat_values(co, &w, &pl)?;
            }
        }
        self.check_ty(co)?;
        self.nat_ok.insert(key);
        Ok(())
    }

    /// C at (lift) is a type over the generic h : υ → τ, or τ → υ
    fn unit_condition(&mut self, b: BrepId, last: bool, tau: &[TmId], c: TyId) -> R<()> {
        let key = (b, tau.to_vec(), c, None);
        if self.unit_ok.contains(&key) {
            return Ok(());
        }
        let up = self.sig_upsilon(b)?;
        let (from, to) = if last { (tau, &up[..]) } else { (&up[..], tau) };
        let mut h: Vec<TmId> = vec![];
        for i in 0..self.sig_comps(b).len() {
            let ty = self.sig_mor_ty(b, from, to, &h, i)?;
            let v = self.st.fresh_var(&format!("h{}", i), ty, Marks::default());
            h.push(self.st.var(v));
        }
        let co = self.st.open_ty(c, &h);
        self.check_ty(co)?;
        self.unit_ok.insert(key);
        Ok(())
    }

    pub(crate) fn infer_sg(&mut self, k: SgK, b: BrepId, a: &[TmId]) -> R<TyId> {
        if matches!(k, SgK::ArrL | SgK::ArrK0 | SgK::ArrK1 | SgK::ArrKi | SgK::ArrU(_) | SgK::ArrUB(_)) {
            return self.infer_arrow(k, b, a);
        }
        let (last, es) = self.sig_entries(b)?;
        let n = es.len();
        let star = self.st.star;
        // the number of components of a morphism
        let m = self.sig_comps(b).len();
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
                if j >= m {
                    return Err("lift: no such component".into());
                }
                self.sig_table(b)?;
                self.sig_structure(b, a, "(lift)")?;
                let up = self.sig_upsilon(b)?;
                let lc: Vec<TmId> = (0..m).map(|i| self.st.tm(Tm::Sg(SgK::Lift(i as u32), b, a.to_vec()))).collect();
                if last {
                    self.sig_mor_ty(b, a, &up, &lc, j)
                } else {
                    self.sig_mor_ty(b, &up, a, &lc, j)
                }
            }
            SgK::Nat(c) | SgK::NatB(c) | SgK::NatV(c, _) | SgK::NatVB(c, _) => {
                let nat = matches!(k, SgK::Nat(_) | SgK::NatV(..));
                let wit = match k { SgK::NatV(_, w) | SgK::NatVB(_, w) => Some(w), _ => None };
                let want = if nat { 2 * n + m + 1 } else { n + 1 };
                if a.len() != want {
                    return Err(format!("(con) at (mor): {} arguments, expected {}", a.len(), want));
                }
                let sg = &a[..n];
                self.sig_structure(b, sg, "(con) at (mor), σ")?;
                self.nat_condition(b, sg, c, wit)?;
                let one = self.sig_id(b, sg)?;
                let mut blk1 = sg.to_vec();
                blk1.extend(one.iter().copied());
                let exp = self.st.open_ty(c, &blk1);
                let p = a[a.len() - 1];
                let tp = self.infer(p)?;
                if tp != exp {
                    return Err(format!("(con) at (mor): p = {} has type {}, expected C[σ, 1_σ] = {}", self.pp(p), self.pp_ty(tp), self.pp_ty(exp)));
                }
                if nat {
                    let tau = &a[n..2 * n];
                    let h = &a[2 * n..2 * n + m];
                    self.sig_structure(b, tau, "(con) at (mor), τ")?;
                    self.sig_morphism(b, sg, tau, h, "(con) at (mor), h")?;
                    let mut blk = tau.to_vec();
                    blk.extend_from_slice(h);
                    Ok(self.st.open_ty(c, &blk))
                } else {
                    let mut na = sg.to_vec();
                    na.extend_from_slice(sg);
                    na.extend(one);
                    na.push(p);
                    let head = match wit { None => SgK::Nat(c), Some(w) => SgK::NatV(c, w) };
                    let lhs = self.st.tm(Tm::Sg(head, b, na));
                    Ok(self.st.ty(Ty::Eqv(exp, lhs, p)))
                }
            }
            SgK::ArrL | SgK::ArrK0 | SgK::ArrK1 | SgK::ArrKi | SgK::ArrU(_) | SgK::ArrUB(_) => unreachable!(),
            SgK::Unit(c) | SgK::UnitB(c) => {
                let unit = matches!(k, SgK::Unit(_));
                let want = if unit { n + m + 1 } else { n + 1 };
                if a.len() != want {
                    return Err(format!("(con) at (lift): {} arguments, expected {}", a.len(), want));
                }
                self.sig_table(b)?;
                let tau = &a[..n];
                self.sig_structure(b, tau, "(con) at (lift), τ")?;
                let lc: Vec<TmId> = (0..m).map(|i| self.st.tm(Tm::Sg(SgK::Lift(i as u32), b, tau.to_vec()))).collect();
                self.unit_condition(b, last, tau, c)?;
                let exp = self.st.open_ty(c, &lc);
                let p = a[a.len() - 1];
                let tp = self.infer(p)?;
                if tp != exp {
                    return Err(format!("(con) at (lift): p = {} has type {}, expected C[[τ]] = {}", self.pp(p), self.pp_ty(tp), self.pp_ty(exp)));
                }
                if unit {
                    let h = &a[n..n + m];
                    let up = self.sig_upsilon(b)?;
                    if last {
                        self.sig_morphism(b, tau, &up, h, "(con) at (lift), h")?;
                    } else {
                        self.sig_morphism(b, &up, tau, h, "(con) at (lift), h")?;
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
