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
    /// (coh!): the one cell of each accepted head's type (its top chain w)
    pub witness: HashMap<HeadId, Rc<TSet>>,
    /// (coh!): why a head was refused (no cell, or two cells shown)
    pub refusal: HashMap<HeadId, String>,
    /// the two cells found for a refused head
    pub two: HashMap<HeadId, (TSet, TSet)>,
    pub calls: u64,
    /// search nodes spent in (coh!)'s step 3, over the run
    pub search_nodes: u64,
    /// the comparison run: values as the old rule had them
    old_mode: bool,
    tops_old: HashMap<TmId, Rc<TSet>>,
}

/// A search for the 0/1 solutions of Σ cols[v]·x_v = target, with bounds
/// on each row, stopping at two solutions.
struct Search<'a> {
    cols: &'a [Vec<(usize, i64)>],
    target: &'a [i64],
    cur: Vec<i64>,
    pos: Vec<i64>,
    neg: Vec<i64>,
    x: Vec<bool>,
}

impl<'a> Search<'a> {
    fn new(cols: &'a [Vec<(usize, i64)>], target: &'a [i64]) -> Self {
        let r = target.len();
        let (mut pos, mut neg) = (vec![0i64; r], vec![0i64; r]);
        for c in cols {
            for &(k, v) in c {
                if v > 0 { pos[k] += v } else { neg[k] += v }
            }
        }
        Search { cols, target, cur: vec![0; r], pos, neg, x: vec![false; cols.len()] }
    }
    fn feasible(&self, k: usize) -> bool {
        self.cur[k] + self.neg[k] <= self.target[k] && self.target[k] <= self.cur[k] + self.pos[k]
    }
    /// false when the node budget runs out
    fn run(&mut self, sols: &mut Vec<Vec<bool>>, nodes: &mut u64, cap: u64) -> bool {
        if (0..self.target.len()).any(|k| !self.feasible(k)) {
            return true;
        }
        self.go(0, sols, nodes, cap)
    }
    fn go(&mut self, v: usize, sols: &mut Vec<Vec<bool>>, nodes: &mut u64, cap: u64) -> bool {
        *nodes += 1;
        if *nodes > cap {
            return false;
        }
        if sols.len() >= 2 {
            return true;
        }
        if v == self.cols.len() {
            if (0..self.target.len()).all(|k| self.cur[k] == self.target[k]) {
                sols.push(self.x.clone());
            }
            return true;
        }
        let col = self.cols[v].clone();
        for &(k, c) in &col {
            if c > 0 { self.pos[k] -= c } else { self.neg[k] -= c }
        }
        for val in [false, true] {
            if val {
                for &(k, c) in &col {
                    self.cur[k] += c;
                }
                self.x[v] = true;
            }
            if col.iter().all(|&(k, _)| self.feasible(k)) {
                if !self.go(v + 1, sols, nodes, cap) {
                    return false;
                }
            }
            if val {
                for &(k, c) in &col {
                    self.cur[k] -= c;
                }
                self.x[v] = false;
            }
        }
        for &(k, c) in &col {
            if c > 0 { self.pos[k] += c } else { self.neg[k] += c }
        }
        true
    }
}

/// The outcome of (coh!) on one type.
pub enum One {
    One(TSet),
    None,
    Two(TSet, TSet),
    TooLarge,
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
        Gray { ctx_info: HashMap::new(), tops: HashMap::new(), coh_case: HashMap::new(), witness: HashMap::new(), refusal: HashMap::new(), two: HashMap::new(), calls: 0, search_nodes: 0, old_mode: false, tops_old: HashMap::new() }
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
                if self.old_mode {
                    self.top_coh_old(st, h0, &rho0)?
                } else {
                    return self.top_coh(st, t, h0, rho0);
                }
            }
            Tm::Coh(h, rho) if self.old_mode => self.top_coh_old(st, h, &rho)?,
            Tm::Coh(h, rho) => return self.top_coh(st, t, h, rho),
            _ => return Err("only variables and coherences may occur in a coherence's type".into()),
        };
        let r = Rc::new(r);
        self.tops.insert(t, r.clone());
        Ok(r)
    }

    fn top_coh(&mut self, st: &Store, t: TmId, h: HeadId, rho: Vec<TmId>) -> Result<Rc<TSet>, String> {
        // the value of a coherence is the one cell of its type (coh!),
        // carried along ρ: each generator ⊗ᵢ vᵢ goes to ⊗ᵢ ⟦ρ(vᵢ)⟧
        let w = match self.side_one(st, h)? {
            Some(w) => w,
            None => return Err("a coherence inside a coherence's type is refused by the side condition".into()),
        };
        let mut tops = vec![];
        for &x in &rho {
            tops.push(self.top_s(st, x)?);
        }
        let mut out = vec![];
        for tup in w.iter() {
            let mut acc: TSet = vec![vec![]];
            for &v in tup {
                let tw = &tops[v as usize];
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
        let r = Rc::new(norm(out));
        self.tops.insert(t, r.clone());
        Ok(r)
    }

    /// The old value of a coherence (∅ in the coherence case, the total
    /// chain otherwise), for the comparison run only.
    fn top_coh_old(&mut self, st: &Store, h: HeadId, rho: &[TmId]) -> Result<TSet, String> {
        let hd = st.heads.get(h).clone();
        let (base, s, u) = match st.tyd(hd.ty) {
            Ty::Arr(a, s, u) => (*a, *s, *u),
            _ => return Err("coherence of type ⋆".into()),
        };
        if self.coh_case_v(st, hd.ctx, base, s, u)? {
            return Ok(vec![]);
        }
        let ci = self.info(st, hd.ctx);
        let mut tops = vec![];
        for &x in rho {
            tops.push(self.top_s(st, x)?);
        }
        let mut out = vec![];
        for tup in ci.top.iter() {
            let mut acc: TSet = vec![vec![]];
            for &w in tup {
                let tw = &tops[w as usize];
                let mut nacc = vec![];
                for a in &acc {
                    for b in tw.iter() {
                        let mut c = a.clone();
                        c.extend(b.iter().copied());
                        nacc.push(c);
                    }
                }
                acc = nacc;
            }
            out.extend(acc);
        }
        Ok(norm(out))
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

    /// The side condition (coh!), spec/kernel-summary.md §2 and
    /// notes/three-simplifications.md §1: a type t → u over the pasting
    /// context has a coherence iff 𝔉(Δ) has exactly one cell from ⟦t⟧ to
    /// ⟦u⟧. Some(true) when that cell is empty (⟦t⟧ = ⟦u⟧, what the
    /// coherence case was), Some(false) for any other cell, None when there
    /// is none or more than one. With KSC_COMPARE the old two-case test is
    /// run beside it and differences are printed.
    pub fn side(&mut self, st: &Store, h: HeadId) -> Result<Option<bool>, String> {
        let hd = st.heads.get(h).clone();
        if !matches!(st.tyd(hd.ty), Ty::Arr(..)) {
            return Err("a coherence's type must be an arrow type".into());
        }
        let w = self.side_one(st, h)?;
        let r = w.as_ref().map(|w| w.is_empty());
        if let Some(c) = r {
            self.coh_case.insert(h, c);
        }
        if std::env::var("KSC_COMPARE").is_ok() {
            self.compare(st, h, w.as_deref());
        }
        Ok(r)
    }

    fn compare(&mut self, st: &Store, h: HeadId, w: Option<&TSet>) {
        let old = self.side_old(st, h);
        let hd = st.heads.get(h).clone();
        let ci = self.info(st, hd.ctx);
        let tag = match (&old, w) {
            (Ok(Some(true)), Some(w)) if w.is_empty() => "same-coh",
            (Ok(Some(false)), Some(w)) if *w == ci.top => "same-op",
            (Ok(Some(_)), Some(_)) => "DIFF-value",
            (Ok(Some(_)), None) => "DIFF-old-only",
            (Ok(None), Some(w)) if w.is_empty() => "new-only-empty",
            (Ok(None), Some(_)) => "new-only-cell",
            (Ok(None), None) => "both-refuse",
            (Err(_), Some(_)) => "old-err-new-accepts",
            (Err(_), None) => "old-err-new-refuses",
        };
        let why = if w.is_none() { self.refusal.get(&h).cloned().unwrap_or_default() } else { String::new() };
        eprintln!("SCCMP {} head={} {}", tag, h, why);
    }

    /// (coh!) at a head, cached: its one cell, or None.
    pub fn side_one(&mut self, st: &Store, h: HeadId) -> Result<Option<Rc<TSet>>, String> {
        if let Some(w) = self.witness.get(&h) {
            return Ok(Some(w.clone()));
        }
        if self.refusal.contains_key(&h) {
            return Ok(None);
        }
        let hd = st.heads.get(h).clone();
        let (a, t, u) = match st.tyd(hd.ty) {
            Ty::Arr(a, t, u) => (*a, *t, *u),
            _ => return Err("a coherence's type must be an arrow type".into()),
        };
        self.calls += 1;
        let ci = self.info(st, hd.ctx);
        let res = self.one_cell(st, &ci, a, t, u)?;
        match res {
            One::One(w) => {
                let w = Rc::new(w);
                self.witness.insert(h, w.clone());
                Ok(Some(w))
            }
            One::None => {
                self.refusal.insert(h, "𝔉(Δ) has no cell of this type".into());
                Ok(None)
            }
            One::Two(w1, w2) => {
                let names: Vec<String> = st.ctx_names.get(&hd.ctx).cloned().unwrap_or_else(|| (0..ci.len).map(|i| format!("#{}", i)).collect());
                self.refusal.insert(h, format!("𝔉(Δ) has more than one cell of this type, e.g. {} and {}", Self::show(&w1, &names), Self::show(&w2, &names)));
                self.two.insert(h, (w1, w2));
                Ok(None)
            }
            One::TooLarge => Err("(coh!): the search for cells of this type is too large".into()),
        }
    }

    /// The homs of 𝔉(Δ) between the type's 0-dimensional ends: the range
    /// of the context's homs, by position (homs[i..j] for objects i ≤ j).
    fn hom_range(st: &Store, ci: &CtxInfo, a: TyId, t: TmId, u: TmId) -> Option<(usize, usize)> {
        let (x, y) = match st.tyd(a) {
            Ty::Star => (t, u),
            _ => ends_ty(st, a)?,
        };
        let i = ci.objs.iter().position(|&o| Some(o) == lvl_of(st, x))?;
        let j = ci.objs.iter().position(|&o| Some(o) == lvl_of(st, y))?;
        Some((i, j))
    }

    /// The generators of hom-dimension m in homs[i..j] (tuples, one cell
    /// of each hom, of total dimension m).
    fn gens(ci: &CtxInfo, i: usize, j: usize, m: u32) -> TSet {
        fn go(hs: &[HomT], m: u32, pre: &mut Vec<u32>, out: &mut TSet) {
            if hs.is_empty() {
                if m == 0 {
                    out.push(pre.clone());
                }
                return;
            }
            for c in &hs[0].hcs {
                if c.hdim <= m {
                    pre.push(c.lvl);
                    go(&hs[1..], m - c.hdim, pre, out);
                    pre.pop();
                }
            }
        }
        let mut out = vec![];
        go(&ci.homs[i..j], m, &mut vec![], &mut out);
        out
    }

    /// The signed boundary of one generator, by the Leibniz formula.
    fn bd_gen(ci: &CtxInfo, t: &Tuple, m: &mut std::collections::BTreeMap<Tuple, i64>) {
        let mut sg = 1i64;
        for i in 0..t.len() {
            let c = Self::find_el(ci, t[i]).unwrap();
            if c.hdim > 0 {
                for (b, e) in [(c.tgt, 1i64), (c.src, -1i64)] {
                    let mut v = t.clone();
                    v[i] = b;
                    *m.entry(v).or_insert(0) += sg * e;
                }
            }
            if c.hdim % 2 == 1 {
                sg = -sg;
            }
        }
    }

    /// (coh!)'s decision, notes/three-simplifications.md §1.5: the sets w of
    /// generators one dimension above t and u with ∂w = ⟦u⟧ − ⟦t⟧, counted
    /// up to two. At objects, w is one path of arrows.
    fn one_cell(&mut self, st: &Store, ci: &CtxInfo, a: TyId, t: TmId, u: TmId) -> Result<One, String> {
        let Some((i, j)) = Self::hom_range(st, ci, a, t, u) else { return Ok(One::None) };
        if i > j {
            return Ok(One::None);
        }
        if matches!(st.tyd(a), Ty::Star) {
            let g = Self::gens(ci, i, j, 0);
            return Ok(match g.len() {
                0 => One::None,
                1 => One::One(g),
                _ => One::Two(vec![g[0].clone()], vec![g[1].clone()]),
            });
        }
        let x = self.top_s(st, t)?;
        let y = self.top_s(st, u)?;
        // 1. d = 0: the empty set is the only cell (the basis is loop-free)
        if *x == *y {
            return Ok(One::One(vec![]));
        }
        let mut d = std::collections::BTreeMap::new();
        for g in y.iter() {
            *d.entry(g.clone()).or_insert(0i64) += 1;
        }
        for g in x.iter() {
            *d.entry(g.clone()).or_insert(0i64) -= 1;
        }
        d.retain(|_, v| *v != 0);
        // 2./3. the 0/1 solutions of ∂w = d over the generators of
        // dimension n, by a search with bounds on each row (at most one
        // exists when nothing lies above; the search finds it)
        let n = st.ty_dim(a);
        let vars = Self::gens(ci, i, j, n);
        let mut rows: std::collections::BTreeMap<Tuple, usize> = std::collections::BTreeMap::new();
        let mut cols: Vec<Vec<(usize, i64)>> = vec![];
        for g in &vars {
            let mut m = std::collections::BTreeMap::new();
            Self::bd_gen(ci, g, &mut m);
            let mut col = vec![];
            for (k, v) in m {
                if v == 0 {
                    continue;
                }
                let r = rows.len();
                let r = *rows.entry(k).or_insert(r);
                col.push((r, v));
            }
            cols.push(col);
        }
        let mut target = vec![0i64; rows.len()];
        for (k, v) in &d {
            match rows.get(k) {
                Some(&r) => target[r] = *v,
                None => return Ok(One::None),
            }
        }
        let mut sols: Vec<Vec<bool>> = vec![];
        let mut s = Search::new(&cols, &target);
        let mut nodes = 0u64;
        let ok = s.run(&mut sols, &mut nodes, 2_000_000);
        self.search_nodes += nodes;
        if !ok {
            return Ok(One::TooLarge);
        }
        let to_set = |b: &Vec<bool>| -> TSet { norm(vars.iter().zip(b.iter()).filter(|(_, x)| **x).map(|(g, _)| g.clone()).collect()) };
        Ok(match sols.len() {
            0 => One::None,
            1 => One::One(to_set(&sols[0])),
            _ => One::Two(to_set(&sols[0]), to_set(&sols[1])),
        })
    }

    /// The old two-case side condition (`Gray/SupportG ∅ ccV`: the
    /// variable-form coherence case and the operation case in closure
    /// form), kept for the comparison run (KSC_COMPARE).
    pub fn side_old(&mut self, st: &Store, h: HeadId) -> Result<Option<bool>, String> {
        let hd = st.heads.get(h).clone();
        let (a, t, u) = match st.tyd(hd.ty) {
            Ty::Arr(a, t, u) => (*a, *t, *u),
            _ => return Err("a coherence's type must be an arrow type".into()),
        };
        let saved = std::mem::replace(&mut self.tops, std::mem::take(&mut self.tops_old));
        self.old_mode = true;
        let r = (|| -> Result<Option<bool>, String> {
            if self.coh_case_v(st, hd.ctx, a, t, u)? {
                return Ok(Some(true));
            }
            if self.op_case(st, hd.ctx, a, t, u)? {
                return Ok(Some(false));
            }
            Ok(None)
        })();
        self.old_mode = false;
        self.tops_old = std::mem::replace(&mut self.tops, saved);
        r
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

    /// Why (coh!) fails: the type's top chains, and either that no set of
    /// generators has the right boundary or two cells of it.
    pub fn diagnose(&mut self, st: &Store, h: HeadId, names: &[String]) -> Result<String, String> {
        let hd = st.heads.get(h).clone();
        let (a, t, u) = match st.tyd(hd.ty) {
            Ty::Arr(a, t, u) => (*a, *t, *u),
            _ => return Ok(String::new()),
        };
        let mut out = String::new();
        if !matches!(st.tyd(a), Ty::Star) {
            let (x, y) = (self.top_s(st, t)?, self.top_s(st, u)?);
            out.push_str(&format!(" Source {}, target {}.", Self::show(&x, names), Self::show(&y, names)));
        }
        match self.two.get(&h) {
            Some((w1, w2)) => out.push_str(&format!(" 𝔉(Δ) has more than one cell of this type, e.g. {} and {}.", Self::show(w1, names), Self::show(w2, names))),
            None => out.push_str(" 𝔉(Δ) has no cell of this type."),
        }
        Ok(out)
    }
}
