//! The two-tier side condition, computed in the free Gray-enriched category
//! 𝔉(Γ) by Steiner supports. A line-by-line port of
//! `archive/agda/src/CaTTExp/Gray/Support.agda` (graySide's operation clause, `cells`,
//! `homs`, the tables of T, `down`, `sameDown`) and of the §2.2 coherence
//! clause `cohCaseV` of `archive/agda/src/CaTTExp/Gray/CohCaseVar.agda` (graySideV).
//!
//! Terms here are over a closed context (Lvl variables only); the term
//! formers allowed inside a coherence's type are variables and coherences.

use crate::syntax::*;
use crate::fxmap::{HashMap, New};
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
    pub top: TSet,
}

pub struct Gray {
    /// terms that `op_free` has found operation-free
    free: crate::fxmap::HashSet<TmId>,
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

impl Gray {
    pub fn new() -> Gray {
        Gray { free: Default::default(), ctx_info: HashMap::new(), tops: HashMap::new(), coh_case: HashMap::new(), witness: HashMap::new(), refusal: HashMap::new(), two: HashMap::new(), calls: 0, search_nodes: 0 }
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
        let info = Rc::new(CtxInfo { len: es.len() as u32, objs, cells, homs, top });
        self.ctx_info.insert(c, info.clone());
        info
    }

    // ---------- order and closures ----------

    fn find_el<'a>(ci: &'a CtxInfo, n: u32) -> Option<&'a El> {
        ci.cells.iter().find(|c| c.lvl == n)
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
            Tm::Coh(h, rho) if matches!(st.tyd(st.heads.get(h).ty), Ty::Eqv(..)) => {
                self.op_free(st, &rho)?;
                vec![]
            }
            Tm::Coh(h, rho) if st.mixed.contains_key(&h) => {
                let (h0, keep) = st.mixed[&h].clone();
                self.op_free(st, &rho)?;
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

    /// Operation-free (sheet §2): built from variables and coherences only, at
    /// every depth. `top_s` calls it for the arguments that have no part in the
    /// value: those of a coherence of type ≡, and the contracted ones.
    fn op_free(&mut self, st: &Store, ts: &[TmId]) -> Result<(), String> {
        let mut todo = ts.to_vec();
        while let Some(t) = todo.pop() {
            if !self.free.insert(t) {
                continue;
            }
            match st.tmd(t) {
                Tm::Lvl(_) => {}
                Tm::Coh(_, rho) => todo.extend(rho),
                _ => {
                    self.free.clear();
                    return Err("only variables and coherences may occur in a coherence's type".into());
                }
            }
        }
        Ok(())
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

    /// The side condition (coh!), spec/kernel-summary.md §2 and
    /// notes/three-simplifications.md §1: a type t → u over the pasting
    /// context has a coherence iff 𝔉(Δ) has exactly one cell from ⟦t⟧ to
    /// ⟦u⟧. Some(true) when that cell is empty (⟦t⟧ = ⟦u⟧, what the
    /// coherence case was), Some(false) for any other cell, None when there
    /// is none or more than one.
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
        Ok(r)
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
        self.cell_between(ci, i, j, st.ty_dim(a), &x, &y)
    }

    /// The cells of 𝔉 from x to y, in the homs i..j and of hom-dimension n
    pub(crate) fn cell_between(&mut self, ci: &CtxInfo, i: usize, j: usize, n: u32, x: &TSet, y: &TSet) -> Result<One, String> {
        // 1. d = 0: the empty set is the only cell (the basis is loop-free)
        if x == y {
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

    // ---------- diagnosis (Q2.3 option B) ----------

    pub(crate) fn show(s: &TSet, names: &[String]) -> String {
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
