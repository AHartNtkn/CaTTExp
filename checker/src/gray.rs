//! The two-tier side condition, computed in the free Gray-enriched category
//! 𝔉(Γ) by Steiner supports. A line-by-line port of
//! `archive/agda/src/CaTTExp/Gray/Support.agda` (graySide's operation clause, `cells`,
//! `homs`, the tables of T, `down`, `sameDown`) and of the §2.2 coherence
//! clause `cohCaseV` of `archive/agda/src/CaTTExp/Gray/CohCaseVar.agda` (graySideV).
//!
//! Terms here are over a closed context (Lvl variables only); the term
//! formers allowed inside a coherence's type are variables and coherences.

use crate::syntax::*;
use std::collections::HashMap;
use std::rc::Rc;

pub type Tuple = Vec<u32>;
pub type TSet = Vec<Tuple>;

fn norm(mut s: TSet) -> TSet {
    s.sort();
    s.dedup();
    s
}

#[derive(Clone, Debug)]
pub struct El {
    pub lvl: u32,
    pub hom: u32,
    pub hdim: u32,
    pub src: u32,
    pub tgt: u32,
}

#[derive(Clone, Debug)]
pub struct HomT {
    pub hd: u32,
    pub hcs: Vec<El>,
}

/// Precomputed structure of one closed (pasting) context.
pub struct CtxInfo {
    pub len: u32,
    pub objs: Vec<u32>,
    pub cells: Vec<El>,
    pub homs: Vec<HomT>,
    pub dimk: u32,
    pub full: TSet,
    pub bdry_m: TSet,
    pub bdry_p: TSet,
    pub top: TSet,
}

pub struct Gray {
    pub ctx_info: HashMap<CtxId, Rc<CtxInfo>>,
    pub tops: HashMap<TmId, Rc<TSet>>,
    pub coh_case: HashMap<HeadId, bool>,
    pub calls: u64,
}

fn ends_ty(st: &Store, a: TyId) -> Option<(TmId, TmId)> {
    match st.tyd(a) {
        Ty::Multi(..) => None,
        Ty::Star => None,
        Ty::Arr(b, s, t) | Ty::Eqv(b, s, t) | Ty::Gap(_, b, s, t) => match st.tyd(*b) {
            Ty::Star => Some((*s, *t)),
            _ => ends_ty(st, *b),
        },
    }
}

fn lvl_of(st: &Store, t: TmId) -> Option<u32> {
    match st.tmd(t) {
        Tm::Lvl(i) => Some(*i),
        _ => None,
    }
}

fn odd(n: u32) -> bool {
    n % 2 == 1
}

fn piece(h: &HomT, i: u32, sg: bool) -> Vec<u32> {
    if i == h.hd {
        h.hcs.iter().filter(|c| c.hdim == i).map(|c| c.lvl).collect()
    } else if i < h.hd {
        h.hcs
            .iter()
            .filter(|c| {
                c.hdim == i
                    && !h.hcs.iter().any(|w| w.hdim == i + 1 && if sg { w.src == c.lvl } else { w.tgt == c.lvl })
            })
            .map(|c| c.lvl)
            .collect()
    } else {
        vec![]
    }
}

fn chain_t(sg: bool, k: u32, hs: &[HomT]) -> TSet {
    if hs.is_empty() {
        return if k == 0 { vec![vec![]] } else { vec![] };
    }
    let h = &hs[0];
    let mut out = vec![];
    for i in 0..=k {
        let p = piece(h, i, sg);
        if p.is_empty() {
            continue;
        }
        let rest = chain_t(if odd(i) { !sg } else { sg }, k - i, &hs[1..]);
        for x in &p {
            for r in &rest {
                let mut t = vec![*x];
                t.extend(r.iter().copied());
                out.push(t);
            }
        }
    }
    out
}

fn lower_t(m: u32, hs: &[HomT]) -> TSet {
    let mut out = vec![];
    for k in 0..m {
        out.extend(chain_t(false, k, hs));
        out.extend(chain_t(true, k, hs));
    }
    out
}

impl Gray {
    pub fn new() -> Gray {
        Gray { ctx_info: HashMap::new(), tops: HashMap::new(), coh_case: HashMap::new(), calls: 0 }
    }

    pub fn info(&mut self, st: &Store, c: CtxId) -> Rc<CtxInfo> {
        if let Some(i) = self.ctx_info.get(&c) {
            return i.clone();
        }
        let es = st.ctxs.get(c).clone();
        let objs: Vec<u32> =
            es.iter().enumerate().filter(|(_, e)| matches!(st.tyd(e.ty), Ty::Star)).map(|(i, _)| i as u32).collect();
        let mut cells = vec![];
        for (v, e) in es.iter().enumerate() {
            if let Some((_, b)) = ends_ty(st, e.ty) {
                if let Some(b2) = lvl_of(st, b) {
                    if let Some(k) = objs.iter().position(|&o| o == b2) {
                        let (s, t) = match st.tyd(e.ty) {
                            Ty::Arr(a, s, t) if !matches!(st.tyd(*a), Ty::Star) => {
                                (lvl_of(st, *s).unwrap_or(0), lvl_of(st, *t).unwrap_or(0))
                            }
                            _ => (0, 0),
                        };
                        cells.push(El { lvl: v as u32, hom: k as u32, hdim: st.ty_dim(e.ty) - 1, src: s, tgt: t });
                    }
                }
            }
        }
        let n = objs.len() as u32;
        let mut homs = vec![];
        for k in 1..n.max(1) {
            let cs: Vec<El> = cells.iter().filter(|c| c.hom == k).cloned().collect();
            let hd = cs.iter().map(|c| c.hdim).max().unwrap_or(0);
            homs.push(HomT { hd, hcs: cs });
        }
        let dimk: u32 = homs.iter().map(|h| h.hd).sum();
        let top = norm(chain_t(true, dimk, &homs));
        let mut full = lower_t(dimk, &homs);
        full.extend(top.iter().cloned());
        let mk_b = |sg: bool| {
            let d1 = dimk.saturating_sub(1);
            let mut b = lower_t(d1, &homs);
            b.extend(chain_t(sg, d1, &homs));
            norm(b)
        };
        let bdry_m = mk_b(false);
        let bdry_p = mk_b(true);
        let info = Rc::new(CtxInfo { len: es.len() as u32, objs, cells, homs, dimk, full: norm(full), bdry_m, bdry_p, top });
        self.ctx_info.insert(c, info.clone());
        info
    }

    // ---------- order and closures ----------

    fn find_el<'a>(ci: &'a CtxInfo, n: u32) -> Option<&'a El> {
        ci.cells.iter().find(|c| c.lvl == n)
    }
    fn bd_el(ci: &CtxInfo, w: u32) -> Vec<u32> {
        match Self::find_el(ci, w) {
            Some(c) if c.hdim > 0 => vec![c.src, c.tgt],
            _ => vec![],
        }
    }
    fn leq_l(ci: &CtxInfo, n: u32, a: u32, b: u32) -> bool {
        if a == b {
            return true;
        }
        if n == 0 {
            return false;
        }
        Self::bd_el(ci, b).into_iter().any(|c| Self::leq_l(ci, n - 1, a, c))
    }
    fn leq_t(ci: &CtxInfo, n: u32, x: &Tuple, y: &Tuple) -> bool {
        x.len() == y.len() && x.iter().zip(y.iter()).all(|(a, b)| Self::leq_l(ci, n, *a, *b))
    }
    fn covers(ci: &CtxInfo, s: &TSet, r: &TSet) -> bool {
        s.iter().all(|x| r.iter().any(|y| Self::leq_t(ci, ci.dimk, x, y)))
    }
    pub fn same_down(ci: &CtxInfo, s: &TSet, r: &TSet) -> bool {
        Self::covers(ci, s, r) && Self::covers(ci, r, s)
    }
    fn faces_t(ci: &CtxInfo, t: &Tuple) -> TSet {
        let mut out = vec![];
        for i in 0..t.len() {
            for b in Self::bd_el(ci, t[i]) {
                let mut u = t.clone();
                u[i] = b;
                out.push(u);
            }
        }
        out
    }
    pub fn down(ci: &CtxInfo, s: &TSet) -> TSet {
        let mut cur = norm(s.clone());
        for _ in 0..ci.dimk {
            let mut nxt = cur.clone();
            for t in &cur {
                nxt.extend(Self::faces_t(ci, t));
            }
            let nxt = norm(nxt);
            if nxt.len() == cur.len() {
                break;
            }
            cur = nxt;
        }
        cur
    }
    fn same_down_closure(ci: &CtxInfo, s: &TSet, r: &TSet) -> bool {
        Self::down(ci, s) == Self::down(ci, r)
    }

    // ---------- supports ----------

    /// topS of a term over a closed context. Errors on a former that may not
    /// occur inside a coherence's type.
    pub fn top_s(&mut self, st: &Store, t: TmId) -> Result<Rc<TSet>, String> {
        if let Some(r) = self.tops.get(&t) {
            return Ok(r.clone());
        }
        let r: TSet = match st.tmd(t).clone() {
            Tm::Lvl(v) => vec![vec![v]],
            // experimental (cohinv.rs): refl and a cell of type ≡ are
            // identities in 𝔉; a coherence over a mixed context has the
            // value of its contraction
            Tm::Coh(h, _) if matches!(st.tyd(st.heads.get(h).ty), Ty::Eqv(..)) => vec![],
            Tm::Coh(h, rho) if st.mixed.contains_key(&h) => {
                let (h0, keep) = st.mixed[&h].clone();
                let rho0: Vec<TmId> = keep.iter().map(|&i| rho[i]).collect();
                return self.top_coh(st, t, h0, rho0);
            }
            Tm::Coh(h, rho) => return self.top_coh(st, t, h, rho),
            _ => return Err("only variables and coherences may occur in a coherence's type".into()),
        };
        let r = Rc::new(r);
        self.tops.insert(t, r.clone());
        Ok(r)
    }

    fn top_coh(&mut self, st: &Store, t: TmId, h: HeadId, rho: Vec<TmId>) -> Result<Rc<TSet>, String> {
        let r: TSet = {
            {
                let hd = st.heads.get(h).clone();
                let (base, s, u) = match st.tyd(hd.ty) {
                    Ty::Arr(a, s, u) => (*a, *s, *u),
                    _ => return Err("coherence of type ⋆".into()),
                };
                let cc = self.coh_case_v(st, hd.ctx, base, s, u)?;
                self.coh_case.insert(h, cc);
                if cc {
                    vec![]
                } else {
                    let ci = self.info(st, hd.ctx);
                    let mut tops = vec![];
                    for &x in &rho {
                        tops.push(self.top_s(st, x)?);
                    }
                    let mut out = vec![];
                    for tup in ci.top.iter() {
                        let mut acc: TSet = vec![vec![]];
                        for &w in tup {
                            let tw = &tops[w as usize];
                            let mut nacc = Vec::with_capacity(acc.len() * tw.len());
                            for a in &acc {
                                for b in tw.iter() {
                                    let mut c = a.clone();
                                    c.extend(b.iter().copied());
                                    nacc.push(c);
                                }
                            }
                            acc = nacc;
                            if acc.is_empty() {
                                break;
                            }
                        }
                        out.extend(acc);
                    }
                    norm(out)
                }
            }
        };
        let r = Rc::new(r);
        self.tops.insert(t, r.clone());
        Ok(r)
    }

    fn supp_ty(&mut self, st: &Store, a: TyId) -> Result<TSet, String> {
        match st.tyv(a) {
            Ty::Multi(..) | Ty::Gap(..) => Err("multimap type in a pasting problem".into()),
            Ty::Eqv(b, x, y) => {
                let ar = Ty::Arr(b, x, y);
                let _ = ar;
                match st.tyd(b) {
                    Ty::Star => Ok(vec![]),
                    _ => {
                        let mut out = self.supp_ty(st, b)?;
                        out.extend(self.top_s(st, x)?.iter().cloned());
                        out.extend(self.top_s(st, y)?.iter().cloned());
                        Ok(norm(out))
                    }
                }
            }
            Ty::Star => Ok(vec![]),
            Ty::Arr(b, s, u) => match st.tyd(b) {
                Ty::Star => Ok(vec![]),
                _ => {
                    let mut out = self.supp_ty(st, b)?;
                    out.extend(self.top_s(st, s)?.iter().cloned());
                    out.extend(self.top_s(st, u)?.iter().cloned());
                    Ok(out)
                }
            },
        }
    }

    fn supp(&mut self, st: &Store, t: TmId, a: TyId) -> Result<TSet, String> {
        let mut out = self.top_s(st, t)?.as_ref().clone();
        out.extend(self.supp_ty(st, a)?);
        Ok(norm(out))
    }

    fn ends_ok(st: &Store, ci: &CtxInfo, a: TyId) -> bool {
        match ends_ty(st, a) {
            None => false,
            Some((s, t)) => {
                lvl_of(st, s) == ci.objs.first().copied() && lvl_of(st, t) == ci.objs.last().copied()
            }
        }
    }

    fn var_full(ci: &CtxInfo, s: &TSet) -> bool {
        let d = Self::down(ci, s);
        (0..ci.len).all(|i| ci.objs.contains(&i) || d.iter().any(|tup| tup.contains(&i)))
    }

    /// §2.2's coherence clause (graySideV's cohCaseV).
    pub fn coh_case_v(&mut self, st: &Store, c: CtxId, a: TyId, t: TmId, u: TmId) -> Result<bool, String> {
        self.calls += 1;
        if matches!(st.tyd(a), Ty::Star) {
            return Ok(false);
        }
        let ci = self.info(st, c);
        if !Self::ends_ok(st, &ci, a) {
            return Ok(false);
        }
        let st_ = self.supp(st, t, a)?;
        let su = self.supp(st, u, a)?;
        Ok(Self::same_down_closure(&ci, &st_, &su) && Self::var_full(&ci, &st_) && Self::var_full(&ci, &su))
    }

    pub fn op_case(&mut self, st: &Store, c: CtxId, a: TyId, t: TmId, u: TmId) -> Result<bool, String> {
        self.calls += 1;
        let ci = self.info(st, c);
        if matches!(st.tyd(a), Ty::Star) {
            return Ok(ci.dimk == 0
                && lvl_of(st, t) == ci.objs.first().copied()
                && lvl_of(st, u) == ci.objs.last().copied());
        }
        if !Self::ends_ok(st, &ci, a) || st.ty_dim(a) != ci.dimk {
            return Ok(false);
        }
        let st_ = self.supp(st, t, a)?;
        let su = self.supp(st, u, a)?;
        // closure form, as SupportG's opCaseC (review K-R1 (ii))
        Ok(Self::same_down_closure(&ci, &st_, &ci.bdry_m) && Self::same_down_closure(&ci, &su, &ci.bdry_p))
    }

    /// The side condition of `Gray/SupportG ∅ ccV` (`sideG`: the variable-form
    /// coherence case, with nested coherence-case cohs read as identities, and
    /// the operation case in closure form), with the case reported.
    pub fn side(&mut self, st: &Store, h: HeadId) -> Result<Option<bool>, String> {
        let hd = st.heads.get(h).clone();
        let (a, t, u) = match st.tyd(hd.ty) {
            Ty::Arr(a, t, u) => (*a, *t, *u),
            _ => return Err("a coherence's type must be an arrow type".into()),
        };
        if self.coh_case_v(st, hd.ctx, a, t, u)? {
            self.coh_case.insert(h, true);
            return Ok(Some(true));
        }
        self.coh_case.insert(h, false);
        if self.op_case(st, hd.ctx, a, t, u)? {
            return Ok(Some(false));
        }
        Ok(None)
    }

    // ---------- diagnosis (Q2.3 option B) ----------

    fn maximal(ci: &CtxInfo, s: &TSet) -> TSet {
        s.iter()
            .filter(|x| !s.iter().any(|y| y != *x && Self::leq_t(ci, ci.dimk, x, y)))
            .cloned()
            .collect()
    }

    fn show(s: &TSet, names: &[String]) -> String {
        let mut parts: Vec<String> = s
            .iter()
            .map(|t| {
                let v: Vec<&str> = t.iter().map(|&i| names.get(i as usize).map(|x| x.as_str()).unwrap_or("?")).collect();
                if v.len() == 1 { v[0].to_string() } else { format!("{}", v.join("⊗")) }
            })
            .collect();
        parts.sort();
        let more = parts.len() > 12;
        parts.truncate(12);
        format!("{{{}{}}}", parts.join(", "), if more { ", …" } else { "" })
    }

    /// Why the side condition fails, in terms of supports: each support is
    /// shown by its maximal cells (a cell of 𝔉 is a tensor of one cell per
    /// hom of the context, written c₁⊗c₂⊗…).
    pub fn diagnose(&mut self, st: &Store, h: HeadId, names: &[String]) -> Result<String, String> {
        let hd = st.heads.get(h).clone();
        let (a, t, u) = match st.tyd(hd.ty) {
            Ty::Arr(a, t, u) => (*a, *t, *u),
            _ => return Ok(String::new()),
        };
        let ci = self.info(st, hd.ctx);
        let mut out = String::new();
        if matches!(st.tyd(a), Ty::Star) || !Self::ends_ok(st, &ci, a) {
            out.push_str(" The type's 0-dimensional ends are not the context's first and last objects.");
            return Ok(out);
        }
        let ss = Self::down(&ci, &self.supp(st, t, a)?);
        let su = Self::down(&ci, &self.supp(st, u, a)?);
        let (ms, mu) = (Self::maximal(&ci, &ss), Self::maximal(&ci, &su));
        out.push_str(&format!(" Source support {}, target support {}.", Self::show(&ms, names), Self::show(&mu, names)));
        if ss != su {
            out.push_str(" Coherence clause: the supports differ.");
        } else {
            let unused: Vec<String> = (0..ci.len)
                .filter(|i| !ci.objs.contains(i) && !ss.iter().any(|tup| tup.contains(i)))
                .map(|i| names.get(i as usize).cloned().unwrap_or_default())
                .collect();
            out.push_str(&format!(" Coherence clause: variables {} are unused.", unused.join(", ")));
        }
        if st.ty_dim(a) != ci.dimk {
            out.push_str(&format!(
                " Operation clause: the type has dimension {}, the context {}.",
                st.ty_dim(a),
                ci.dimk
            ));
        } else {
            let (bm, bp) = (Self::maximal(&ci, &Self::down(&ci, &ci.bdry_m)), Self::maximal(&ci, &Self::down(&ci, &ci.bdry_p)));
            out.push_str(&format!(" Operation clause: needs source {} and target {}.", Self::show(&bm, names), Self::show(&bp, names)));
        }
        Ok(out)
    }
}
