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
//!   the elaborator's one table. If we find no way to move the cell there, the
//!   entry keeps the boundary that it was written with.
//!
//! Substitution can take a signature out of this form: Pb(p, g) at g := f ; h.
//! A let is then elaborated again at its arguments (elab.rs, `let_at`). The
//! type of an opaque name is fixed, and an entry can have kept its boundary, so
//! two signatures that are equal up to ≈ can still be two objects. There
//! `obj_map` makes the map between them: the lift of the universal structure of
//! one, with its entries moved to the types of the other. `coerce` puts it in.
//! A cell that joins the way there and back to the identity is not put in.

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
    normal: HashMap<StructureId, bool>,
    clean: HashSet<TmId>,
    /// the maps between objects with ≈ signatures, by source and target
    maps: HashMap<(TmId, TmId), Option<TmId>>,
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
        // no member found: the entry stays as it was written
        Ok(self.idx_ty_in(ty, own).unwrap_or(ty))
    }

    fn idx_ty_in(&mut self, ty: TyId, own: &[VarId]) -> R<TyId> {
        let star = self.st.star;
        let (b, s, u) = match self.st.tyd(ty).clone() {
            Ty::Arr(b, s, u) | Ty::Eqv(b, s, u) | Ty::Gap(_, b, s, u) if b != star => (b, s, u),
            _ => return Ok(ty),
        };
        let b2 = self.idx_ty_in(b, own)?;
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
        // moving t does not change its value. So whether a member is found
        // does not depend on how t is written, once one is known
        let v = self.ax_nf(t)?;
        if let Some(&r) = self.idx.table.get(&(b, v.clone())) {
            return Ok(r);
        }
        let have = self.infer(t)?;
        let t2 = if have == b { t } else {
            self.coerce(t, have, b)?
        };
        if self.ax_nf(t2)? != v {
            return Err("the moved cell has another value".into());
        }
        self.idx.table.insert((b, v), t2);
        Ok(t2)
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
        // a map that is made with cells (a value moved along ≡) is no word
        for &x in &ls {
            let tx = self.infer(x)?;
            if self.op_parts(tx).is_none() {
                return Ok(t);
            }
        }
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
    pub(crate) fn idx_normal(&mut self, b: StructureId) -> R<bool> {
        if let Some(&r) = self.idx.normal.get(&b) {
            return Ok(r);
        }
        let Structure::Sig(_, es, _, st) = self.st.structures.get(b).clone();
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

    /// The map x → y between two objects with a universal property whose
    /// signatures have the same entries up to ≈, or None. A None is kept too: the
    /// answer depends on the two terms only
    pub(crate) fn obj_map(&mut self, x: TmId, y: TmId) -> Option<TmId> {
        if let Some(&r) = self.idx.maps.get(&(x, y)) {
            return r;
        }
        let r = self.obj_map_in(x, y).ok();
        self.idx.maps.insert((x, y), r);
        r
    }

    fn obj_map_in(&mut self, x: TmId, y: TmId) -> R<TmId> {
        let no = || Err("the two objects do not have the same entries".to_string());
        let (Tm::Sg(SgK::Car(j), bx, _), Tm::Sg(SgK::Car(k), by, _)) = (self.st.tmd(x).clone(), self.st.tmd(y).clone()) else { return no() };
        let (Structure::Sig(lx, ex, _, sx), Structure::Sig(ly, ey, _, sy)) = (self.st.structures.get(bx).clone(), self.st.structures.get(by).clone()) else { return no() };
        // (the parts of an entry over ⋆ are not moved here)
        if j != k || lx != ly || ex.len() != ey.len() || !sx.is_empty() || !sy.is_empty() {
            return no();
        }
        // last: the structure of x, moved to y's entries, lifts to x → y.
        // first: the structure of y, moved to x's entries, lifts to x → y.
        let (from, to, es, fs) = if lx { (bx, by, ex, ey) } else { (by, bx, ey, ex) };
        let mut sg: Vec<TmId> = vec![];
        for i in 0..es.len() {
            let want = self.st.open_ty(fs[i].ty, &sg);
            let star = self.st.star;
            if (es[i].ty == star) != (want == star) {
                return no();
            }
            let k = if want == star { SgK::Car(i as u32) } else { SgK::Up(i as u32) };
            let u = self.st.tm(Tm::Sg(k, from, vec![]));
            let have = self.infer(u)?;
            let c = self.coerce(u, have, want)?;
            if self.infer(c)? != want {
                return no();
            }
            sg.push(c);
        }
        let e = self.lft(to, sg, j);
        let want = self.mapt(x, y);
        if self.infer(e)? != want { no() } else { Ok(e) }
    }

    /// t, a map or a cell between maps, taken to the objects of `want` where
    /// they differ from its own: t with the maps of `obj_map` before and after
    pub(crate) fn move_objects(&mut self, t: TmId, have: TyId, want: TyId) -> R<Option<TmId>> {
        let ends = |ck: &mut Checker, mut a: TyId| loop {
            if let Some(r) = ck.op_parts(a) {
                return Some(r);
            }
            match *ck.st.tyd(a) {
                Ty::Arr(b, ..) | Ty::Eqv(b, ..) | Ty::Gap(_, b, ..) => a = b,
                _ => return None,
            }
        };
        let (Some((i1, o1)), Some((i2, o2))) = (ends(self, have), ends(self, want)) else { return Ok(None) };
        if (i1 == i2 && o1 == o2) || i1.len() != i2.len() || (i1 != i2 && i1.len() != 1) {
            return Ok(None);
        }
        let map = self.op_parts(have).is_some();
        let mut r = t;
        if i1 != i2 {
            let Some(e) = self.obj_map(i2[0], i1[0]) else { return Ok(None) };
            r = if map { self.comp(e, r)? } else { self.whisk1(r, e, true)? };
        }
        if o1 != o2 {
            let Some(e) = self.obj_map(o1, o2) else { return Ok(None) };
            r = if map { self.comp(r, e)? } else { self.whisk1(r, e, false)? };
        }
        Ok(Some(r))
    }
}
