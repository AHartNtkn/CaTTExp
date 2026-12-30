//! Indexes in normal form (spec/10-surface.md §10.2, Lemma N of
//! notes/surface-faithfulness.md §1.1): on the strict surface two signatures
//! with the same entries up to ≈ are one signature of the kernel. UNTRUSTED:
//! nothing here makes two kernel terms equal. The elaborator writes one
//! signature for both, before the kernel sees it, and closes the gaps to the
//! types that the user wrote with coherences (insert.rs, gap.rs).
//!
//! The entries are taken in order. The type u → v (or u ≡ v) of an entry gets
//! the ends L(u) → L(v), where L depends on the ≈-class only:
//! * a map is the word of its letters, bracketed to the left, without
//!   identities. Letters next to each other that are not entries of the
//!   signature are composed first, so Pb(p, f) with p and f in this form has
//!   it too;
//! * a cell of dimension 2 or more is first moved to the boundary L gives,
//!   and then the first cell met in its class stands for the class. This is
//!   the elaborator's one table. If the cell cannot be moved there, the index
//!   has no literal member that we find, and it is refused.

use crate::approx::Val;
use crate::check::Checker;
use crate::fxmap::{HashMap, HashSet};
use crate::syntax::*;

type R<T> = Result<T, String>;

#[derive(Default)]
pub struct IndexState {
    /// L on cells: the type in normal form and the value
    table: HashMap<(TyId, Val), TmId>,
    /// one variable for each entry over the entries before it, so that the
    /// values of two signatures are over the same letters
    generic: HashMap<(Vec<VarId>, TyId), VarId>,
    normal: HashMap<BrepId, bool>,
    clean: HashSet<TmId>,
}

impl Checker {
    /// the generic entry of type ty (in normal form) after the entries vs
    pub(crate) fn idx_entry(&mut self, vs: &[VarId], ty: TyId) -> VarId {
        let k = (vs.to_vec(), ty);
        if let Some(&v) = self.idx.generic.get(&k) {
            return v;
        }
        let v = self.st.fresh_var("entry", ty);
        self.idx.generic.insert(k, v);
        v
    }

    /// The type of an entry in normal form; `own` are the entries before it
    pub(crate) fn idx_ty(&mut self, ty: TyId, own: &[VarId]) -> R<TyId> {
        let star = self.st.star;
        let (b, s, u) = match self.st.tyd(ty).clone() {
            Ty::Arr(b, s, u) | Ty::Eqv(b, s, u) | Ty::Gap(_, b, s, u) if b != star => (b, s, u),
            _ => return Ok(ty),
        };
        let b2 = self.idx_ty(b, own)?;
        let (s2, u2) = (self.idx_cell(s, b2, own)?, self.idx_cell(u, b2, own)?);
        Ok(match self.st.tyd(ty).clone() {
            Ty::Eqv(..) => self.st.ty(Ty::Eqv(b2, s2, u2)),
            Ty::Gap(n, ..) => self.st.ty(Ty::Gap(n, b2, s2, u2)),
            _ => self.st.arr(b2, s2, u2),
        })
    }

    /// L(t), a cell of type b
    fn idx_cell(&mut self, t: TmId, b: TyId, own: &[VarId]) -> R<TmId> {
        if self.op_parts(b).is_some() {
            return self.idx_map(t, own);
        }
        let have = self.infer(t)?;
        let t2 = if have == b { t } else {
            self.coerce(t, have, b).map_err(|e| format!("the index is refused: no cell of the kernel was found for {} between the normal forms of its ends ({}). Write the index with other boundaries, or the comparison cell by hand", self.pp(t), e))?
        };
        let v = self.ax_nf(t2)?;
        Ok(*self.idx.table.entry((b, v)).or_insert(t2))
    }

    fn idx_letters(&mut self, t: TmId, out: &mut Vec<TmId>) -> R<()> {
        let Tm::Coh(_, a) = self.st.tmd(t).clone() else {
            // a name or a construction at ≈ arguments is one letter
            let ty = self.infer(t)?;
            let v = self.ax_nf(t)?;
            out.push(*self.idx.table.entry((ty, v)).or_insert(t));
            return Ok(());
        };
        for x in a {
            if self.infer(x)? != self.st.star {
                self.idx_letters(x, out)?;
            }
        }
        Ok(())
    }

    /// L of a map
    pub(crate) fn idx_map(&mut self, t: TmId, own: &[VarId]) -> R<TmId> {
        let ty = self.infer(t)?;
        let mut ls = vec![];
        self.idx_letters(t, &mut ls)?;
        // runs of letters that are not entries, each composed first
        let mut parts: Vec<(bool, TmId)> = vec![];
        for x in ls {
            let e = self.st.mentions_var(x, own);
            match parts.last().copied() {
                Some((false, y)) if !e => {
                    let c = self.comp(y, x)?;
                    *parts.last_mut().unwrap() = (false, c);
                }
                _ => parts.push((e, x)),
            }
        }
        let mut r = None;
        for (_, x) in parts {
            r = Some(match r {
                None => x,
                Some(y) => self.comp(y, x)?,
            });
        }
        let r = match r {
            Some(r) => r,
            None => {
                let Some((ins, _)) = self.op_parts(ty) else { return Ok(t) };
                self.id(ins[0])?
            }
        };
        // t is not a word that is read here (nothing in the class is moved)
        Ok(if self.infer(r)? == ty && self.ax_eq(r, t)? { r } else { t })
    }

    /// Is the signature in normal form? The parts of entries over ⋆ are
    /// computed by the kernel and are not looked at.
    pub(crate) fn idx_normal(&mut self, b: BrepId) -> R<bool> {
        if let Some(&r) = self.idx.normal.get(&b) {
            return Ok(r);
        }
        let Brep::Sig(_, es, _, st) = self.st.breps.get(b).clone();
        let mut vs: Vec<VarId> = vec![];
        let mut ok = true;
        for (j, e) in es.iter().enumerate() {
            let ts: Vec<TmId> = vs.iter().map(|v| self.st.var(*v)).collect();
            let ty = self.st.open_ty(e.ty, &ts);
            let part = st.iter().any(|s| (s.at as usize..s.at as usize + s.size()).contains(&j));
            if !self.idx_clean_ty(ty)? || (!part && self.idx_ty(ty, &vs)? != ty) {
                ok = false;
                break;
            }
            let v = self.idx_entry(&vs, ty);
            vs.push(v);
        }
        self.idx.normal.insert(b, ok);
        Ok(ok)
    }

    /// Is every signature in t in normal form?
    pub(crate) fn idx_clean(&mut self, t: TmId) -> R<bool> {
        if self.idx.clean.contains(&t) {
            return Ok(true);
        }
        // the table of a traversal that changes nothing has every subterm
        let mut memo = HashMap::default();
        self.st.map_tm(t, 0, &mut |_, _, _| None, &mut memo);
        for (x, d) in memo.into_keys() {
            if d & MEMO_TY != 0 {
                continue;
            }
            let Tm::Sg(_, b, _) = *self.st.tmd(x) else { continue };
            // one that mentions the entries of another signature is looked at
            // with that one (idx_normal). One that mentions the variables of a
            // displayed type is not looked at: an equality may then be missed
            let c = self.st.tm(Tm::Sg(SgK::Car(0), b, vec![]));
            if !self.st.has_dangling_bvar(c) && !self.idx_normal(b)? {
                return Ok(false);
            }
        }
        self.idx.clean.insert(t);
        Ok(true)
    }
    pub(crate) fn idx_clean_ty(&mut self, ty: TyId) -> R<bool> {
        match self.st.tyd(ty).clone() {
            Ty::Arr(b, s, u) | Ty::Eqv(b, s, u) | Ty::Gap(_, b, s, u) => Ok(self.idx_clean(s)? && self.idx_clean(u)? && self.idx_clean_ty(b)?),
            Ty::Multi(ins, out) => {
                for x in ins {
                    if !self.idx_clean(x)? {
                        return Ok(false);
                    }
                }
                self.idx_clean(out)
            }
            Ty::Star => Ok(true),
        }
    }
}
