//! Export pure CaTT problems (context, type, term) to JSON, with sharing,
//! for `dag_export.py`, which writes DAG certificates checked by the
//! certified Agda checker at the two-tier side condition
//! (`CaTTExp.Dag.SoundWith` at `SupportG ∅ ccV`'s sideG, ledger S62(a)).
//!
//! A problem is exported only if it is pure CaTT: its context, type and
//! term contain variables and coherences only (no marks are read, no
//! (DES) or binder formers). Accepted heads are exported as the problem
//! "coh_{Γ,A} applied to the identity, in Γ".

use crate::check::Checker;
use crate::syntax::*;
use std::collections::HashMap;
use std::fmt::Write;

#[derive(Default)]
pub struct Json {
    tms: Vec<String>,
    tys: Vec<String>,
    ctxs: Vec<String>,
    tm_id: HashMap<TmId, usize>,
    ty_id: HashMap<TyId, usize>,
    ctx_id: HashMap<CtxId, usize>,
    items: Vec<String>,
}

impl Json {
    fn tm(&mut self, ck: &Checker, t: TmId) -> Option<usize> {
        if let Some(&i) = self.tm_id.get(&t) {
            return Some(i);
        }
        let s = match ck.st.tmd(t).clone() {
            Tm::Lvl(i) => format!("[\"v\",{}]", i),
            Tm::Coh(h, args) => {
                let hd = ck.st.heads.get(h).clone();
                let c = self.ctx(ck, hd.ctx)?;
                let a = self.ty(ck, hd.ty)?;
                let mut xs = vec![];
                for x in args {
                    xs.push(self.tm(ck, x)?.to_string());
                }
                format!("[\"c\",{},{},[{}]]", c, a, xs.join(","))
            }
            _ => return None,
        };
        let i = self.tms.len();
        self.tms.push(s);
        self.tm_id.insert(t, i);
        Some(i)
    }

    fn ty(&mut self, ck: &Checker, a: TyId) -> Option<usize> {
        if let Some(&i) = self.ty_id.get(&a) {
            return Some(i);
        }
        let s = match ck.st.tyd(a).clone() {
            Ty::Star => "[\"*\"]".to_string(),
            Ty::Arr(b, s, t) => {
                let b = self.ty(ck, b)?;
                let s = self.tm(ck, s)?;
                let t = self.tm(ck, t)?;
                format!("[\"->\",{},{},{}]", b, s, t)
            }
        };
        let i = self.tys.len();
        self.tys.push(s);
        self.ty_id.insert(a, i);
        Some(i)
    }

    fn ctx(&mut self, ck: &Checker, c: CtxId) -> Option<usize> {
        if let Some(&i) = self.ctx_id.get(&c) {
            return Some(i);
        }
        let es = ck.st.ctxs.get(c).clone();
        let mut xs = vec![];
        for e in es {
            xs.push(self.ty(ck, e.ty)?.to_string());
        }
        let i = self.ctxs.len();
        self.ctxs.push(format!("[{}]", xs.join(",")));
        self.ctx_id.insert(c, i);
        Some(i)
    }

    /// Add one problem; false if it is not pure CaTT.
    fn problem(&mut self, ck: &Checker, label: &str, c: CtxId, a: TyId, w: TmId) -> bool {
        let (g, a, w) = match (self.ctx(ck, c), self.ty(ck, a), self.tm(ck, w)) {
            (Some(g), Some(a), Some(w)) => (g, a, w),
            _ => return false,
        };
        self.items.push(format!("{{\"label\":{:?},\"G\":{},\"A\":{},\"w\":{}}}", label, g, a, w));
        true
    }

    /// Every accepted head of the checker.
    pub fn heads(&mut self, ck: &mut Checker, file: &str) -> usize {
        let mut n = 0;
        let mut hs: Vec<HeadId> = ck.heads.keys().copied().collect();
        hs.sort();
        for h in hs {
            let hd = ck.st.heads.get(h).clone();
            let len = ck.st.ctxs.get(hd.ctx).len() as u32;
            let lv: Vec<TmId> = (0..len).map(|i| ck.st.lvl(i)).collect();
            let w = ck.st.tm(Tm::Coh(h, lv));
            let name = ck.st.head_names.get(&h).cloned().unwrap_or(format!("h{}", h));
            if self.problem(ck, &format!("{}: coh {}", file, name), hd.ctx, hd.ty, w) {
                n += 1;
            }
        }
        n
    }

    /// An accepted check over the variables vs (in order), in level form.
    pub fn check(&mut self, ck: &mut Checker, label: &str, vs: &[VarId], a: TyId, w: TmId) -> bool {
        let mut map: HashMap<VarId, TmId> = HashMap::new();
        let mut es = vec![];
        for (i, v) in vs.iter().enumerate() {
            let vi = ck.st.vars[*v as usize].clone();
            let mut memo = HashMap::new();
            let ty = ck.st.subst_ty(vi.ty, &map, &mut memo);
            es.push(Entry { ty, marks: Marks::default() });
            let l = ck.st.lvl(i as u32);
            map.insert(*v, l);
        }
        let c = ck.st.ctxs.intern(es);
        let mut memo = HashMap::new();
        let a = ck.st.subst_ty(a, &map, &mut memo);
        let w = ck.st.subst_tm(w, &map, &mut memo);
        self.problem(ck, label, c, a, w)
    }

    pub fn render(&self) -> String {
        let mut s = String::new();
        writeln!(s, "{{\"tms\":[{}],", self.tms.join(",")).unwrap();
        writeln!(s, "\"tys\":[{}],", self.tys.join(",")).unwrap();
        writeln!(s, "\"ctxs\":[{}],", self.ctxs.join(",")).unwrap();
        writeln!(s, "\"items\":[{}]}}", self.items.join(",\n")).unwrap();
        s
    }

    pub fn len(&self) -> usize {
        self.items.len()
    }
}
