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
//! other entry (`ups(Δ; e)`). Not yet here: covariant places that are
//! themselves first or last structures with carriers in them, carriers over
//! an object (X : ⋆ over B) and extended carriers X.N, `lim` targets as
//! notation, morphisms, (lift), (unit), (nat) and (arrow).

use crate::check::Checker;
use crate::syntax::*;

type R<T> = Result<T, String>;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Place {
    Fixed,
    Carrier,
}

impl Checker {
    pub(crate) fn check_sig(&mut self, b: BrepId, last: bool, es: &[Entry]) -> R<()> {
        let star = self.st.star;
        let names = self.st.brep_names.get(&b).cloned().unwrap_or_default();
        let nm = |j: usize| names.get(j).cloned().unwrap_or(format!("#{}", j + 1));
        if !es.iter().any(|e| e.ty == star) {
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
                let mut pl = vec![];
                for &x in ins.iter().chain(std::iter::once(&out)) {
                    pl.push(self.sig_place(x, &carriers).map_err(|m| format!("signature entry {}: {}", nm(j), m))?);
                }
                let (pin, pout) = (&pl[..ins.len()], pl[ins.len()]);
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
        self.brep_gens.insert(b, gens);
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
        Err(format!(
            "the place {} mentions a carrier inside another object (covariant places that are first or last structures are not in this slice)",
            self.pp(x)
        ))
    }

    /// The value of entry j of the universal structure υ: U at a carrier,
    /// υ_j at another entry.
    fn sig_univ(&mut self, b: BrepId, es: &[Entry], j: usize) -> TmId {
        let k = if es[j].ty == self.st.star { SgK::Car(j as u32) } else { SgK::Up(j as u32) };
        self.st.tm(Tm::Sg(k, b, vec![]))
    }

    pub(crate) fn infer_sg(&mut self, k: SgK, b: BrepId, a: &[TmId]) -> R<TyId> {
        self.check_brep(b)?;
        let es = match self.st.breps.get(b).clone() {
            Brep::Sig(_, es) => es,
            _ => return Err("a former of sheet §6 on something that is not a signature".into()),
        };
        let star = self.st.star;
        match k {
            SgK::Car(j) => {
                let j = j as usize;
                if j >= es.len() || es[j].ty != star || !a.is_empty() {
                    return Err("car(Δ; X) takes a carrier of Δ".into());
                }
                Ok(star)
            }
            SgK::Up(j) => {
                let j = j as usize;
                if j >= es.len() || es[j].ty == star || !a.is_empty() {
                    return Err("ups(Δ; e) takes an entry of Δ that is not a carrier".into());
                }
                let vals: Vec<TmId> = (0..j).map(|i| self.sig_univ(b, &es, i)).collect();
                Ok(self.st.open_ty(es[j].ty, &vals))
            }
        }
    }
}
