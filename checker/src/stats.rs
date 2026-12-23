//! Measurements: DAG size (distinct nodes) and unshared tree size of the
//! kernel term an item elaborates to, and its check time.

use crate::check::{Checker, Counters};
use crate::syntax::*;
use std::collections::{HashMap, HashSet};
use std::time::Duration;

pub struct ItemResult {
    pub file: String,
    pub name: String,
    pub line: usize,
    pub ok: bool,
    pub expect_fail: bool,
    pub msg: String,
    pub dag: usize,
    pub tree: u128,
    pub micros: u128,
    pub heads: u64,
    pub inserted: u64,
    pub holes: u64,
    pub lifts: u64,
    pub curried: u64,
    pub rewrites: u64,
    pub infer_calls: u64,
    pub reports: Vec<String>,
    /// S74: truncation witnesses by kind (filler variable, Hyp, Cum, Lim, Init)
    pub trw: [u64; 6],
}

pub fn children(st: &Store, t: TmId, out: &mut Vec<TmId>, tys: &mut Vec<TyId>) {
    let brep = |b: BrepId, out: &mut Vec<TmId>, tys: &mut Vec<TyId>| match st.breps.get(b) {
        Brep::Lim(c, s) => {
            out.extend(s.iter().copied());
            for e in st.ctxs.get(*c) {
                tys.push(e.ty);
            }
        }
        Brep::Mu(es) => {
            for e in es {
                tys.push(e.ty);
            }
        }
    };
    match st.tmd(t) {
        Tm::Var(_) | Tm::Lvl(_) | Tm::BVar(_, _) => {}
        Tm::MM(_, a) => out.extend(a.iter().copied()),
        Tm::Refl(a) => out.push(*a),
        Tm::EqInd(m, _, d, b, c) => { out.extend([m.a, *d, *b, *c]); }
        Tm::Path(t, w, _) => { out.push(*t); match w { Wit::Data(a, b, c, d) => out.extend([*a, *b, *c, *d]), Wit::Lift(c, d) => out.extend([*c, *d]), _ => {} } }
        Tm::Cm(_, a, b) => {
            out.extend(a.iter().copied());
            out.extend(b.iter().copied());
        }
        Tm::Opq(o, a) => {
            out.extend(a.iter().copied());
            let d = &st.opqs[*o as usize];
            tys.push(d.ty);
            for e in st.ctxs.get(d.ctx) {
                tys.push(e.ty);
            }
        }
        Tm::Coh(h, s) => {
            out.extend(s.iter().copied());
            let hd = st.heads.get(*h);
            tys.push(hd.ty);
            for e in st.ctxs.get(hd.ctx) {
                tys.push(e.ty);
            }
        }
        Tm::Des(_, x) => out.push(*x),
        Tm::Ev(x, _, a) => {
            out.push(*x);
            out.extend(a.iter().copied());
        }
        Tm::Obj(b) => brep(*b, out, tys),
        Tm::Pi(b, m, _) => {
            brep(*b, out, tys);
            out.extend(m.iter().copied());
        }
        Tm::LamCU(b, u, u2, m) => {
            brep(*b, out, tys);
            out.push(*u);
            out.push(*u2);
            out.extend(m.iter().copied());
        }
        Tm::BetaCU(b, u, u2, m, sg, _) => {
            brep(*b, out, tys);
            out.push(*u);
            out.push(*u2);
            out.extend(m.iter().copied());
            out.extend(sg.iter().copied());
        }
        Tm::Lam(b, w, c) | Tm::LamC(b, w, c) => {
            brep(*b, out, tys);
            out.push(*w);
            out.extend(c.iter().copied());
        }
        Tm::Beta(b, _, m, w, c, _) => {
            brep(*b, out, tys);
            out.extend(m.iter().copied());
            out.push(*w);
            out.extend(c.iter().copied());
        }
        Tm::BetaC(b, _, m, w, g) => {
            brep(*b, out, tys);
            out.extend(m.iter().copied());
            out.push(*w);
            out.push(*g);
        }
        Tm::BetaCL(b, _, w, c, _) => {
            brep(*b, out, tys);
            out.push(*w);
            out.extend(c.iter().copied());
        }
        Tm::Eta(b, _, f) => {
            brep(*b, out, tys);
            out.push(*f);
        }
        Tm::Cone(b, _, s, tt, h, cs) => {
            brep(*b, out, tys);
            out.extend(s.iter().copied());
            out.extend(tt.iter().copied());
            out.push(*h);
            out.extend(cs.iter().copied());
        }
    }
}

pub fn ty_children(st: &Store, t: TyId, out: &mut Vec<TmId>, tys: &mut Vec<TyId>) {
    if let Ty::Arr(a, s, u) = st.tyd(t) {
        tys.push(*a);
        out.push(*s);
        out.push(*u);
    }
}

pub fn dag_size(st: &Store, root: TmId) -> usize {
    let mut seen_t: HashSet<TmId> = HashSet::new();
    let mut seen_y: HashSet<TyId> = HashSet::new();
    let mut stack_t = vec![root];
    let mut stack_y: Vec<TyId> = vec![];
    while !stack_t.is_empty() || !stack_y.is_empty() {
        if let Some(t) = stack_t.pop() {
            if seen_t.insert(t) {
                children(st, t, &mut stack_t, &mut stack_y);
            }
        } else if let Some(y) = stack_y.pop() {
            if seen_y.insert(y) {
                ty_children(st, y, &mut stack_t, &mut stack_y);
            }
        }
    }
    seen_t.len() + seen_y.len()
}

/// Unshared size. The memo tables persist across items (nodes are immutable).
#[derive(Default)]
pub struct SizeMemo {
    mt: HashMap<TmId, u128>,
    my: HashMap<TyId, u128>,
}

pub fn tree_size(st: &Store, root: TmId, m: &mut SizeMemo) -> u128 {
    tsize(st, root, &mut m.mt, &mut m.my)
}

fn tsize(st: &Store, t: TmId, mt: &mut HashMap<TmId, u128>, my: &mut HashMap<TyId, u128>) -> u128 {
    if let Some(&s) = mt.get(&t) {
        return s;
    }
    let mut cs = vec![];
    let mut ys = vec![];
    children(st, t, &mut cs, &mut ys);
    let mut s: u128 = 1;
    for c in cs {
        s = s.saturating_add(tsize(st, c, mt, my));
    }
    for y in ys {
        s = s.saturating_add(ysize(st, y, mt, my));
    }
    mt.insert(t, s);
    s
}

fn ysize(st: &Store, t: TyId, mt: &mut HashMap<TmId, u128>, my: &mut HashMap<TyId, u128>) -> u128 {
    if let Some(&s) = my.get(&t) {
        return s;
    }
    let mut cs = vec![];
    let mut ys = vec![];
    ty_children(st, t, &mut cs, &mut ys);
    let mut s: u128 = 1;
    for c in cs {
        s = s.saturating_add(tsize(st, c, mt, my));
    }
    for y in ys {
        s = s.saturating_add(ysize(st, y, mt, my));
    }
    my.insert(t, s);
    s
}

#[allow(clippy::too_many_arguments)]
pub fn measure(
    ck: &Checker,
    memo: &mut SizeMemo,
    with_dag: bool,
    file: &str,
    name: &str,
    line: usize,
    ok: bool,
    expect_fail: bool,
    msg: String,
    term: Option<TmId>,
    _ty: Option<TyId>,
    elapsed: Duration,
    c0: &Counters,
) -> ItemResult {
    let (dag, tree) = match term {
        Some(t) => (if with_dag { dag_size(&ck.st, t) } else { 0 }, tree_size(&ck.st, t, memo)),
        None => (0, 0),
    };
    ItemResult {
        file: file.to_string(),
        name: name.to_string(),
        line,
        ok,
        expect_fail,
        msg,
        dag,
        tree,
        micros: elapsed.as_micros(),
        heads: ck.cnt.heads_checked - c0.heads_checked,
        inserted: ck.cnt.inserted - c0.inserted,
        holes: ck.cnt.holes - c0.holes,
        lifts: ck.cnt.lifts - c0.lifts,
        curried: ck.cnt.curried - c0.curried,
        rewrites: ck.cnt.rewrites - c0.rewrites,
        reports: ck.reports[c0.reports as usize..].to_vec(),
        trw: if term.is_some() { ck.last_trw } else { [0; 6] },
        infer_calls: ck.cnt.infer_calls - c0.infer_calls,
    }
}
