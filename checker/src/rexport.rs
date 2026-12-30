//! Export of checked items to the Rocq kernel (`rocq/Kernel/`), for
//! `cross-check.sh`: `rocq/Tests/replay.ml` reads the file and runs the table
//! of `rocq/Kernel/Rules.v` on it.
//!
//! The export is not trusted. A wrong translation gives a term that the Rocq
//! table refuses, or a term of another type, and both count as a failure.
//! What this file does decide is which statement is checked: the context and
//! the type of an item are translated by the same functions as its term.
//!
//! The file has one line for each node, and a line refers to earlier lines by
//! their numbers. Contexts and argument lists are in the order of the checker;
//! the reader reverses them. Terms:
//!
//! ```text
//! v n                 a variable, as a de Bruijn index
//! c k T₁…T_k A a₁…    coh_{Θ,A}[a]
//! g S i   l S i a₁…   the entry i of the universal structure, and of a lift
//! n S C k σ₁…σ_k p e…       (con) at (mor); N … p for conβ
//! nv S C B F/f G/g k σ₁…σ_k p e…    (con) with families over B; Nv … p for conβ
//!                                 f and g are maps to the families' bases or "-"
//! u S C k σ₁…σ_k p e…       (con) at (lift); U … p for conβ
//! w T f g₁…           f with multimaps in its slots; g is "-" or "T/g"
//! x n T f T′ g        a cell g in the slot n of f
//! y T c k J a b e     c with the arrow e : a → b of J in the slot k
//! d l g T u C p y c   (con) at (≡), with y ≡ u for l = 0; D l g T u C p for conβ
//! M T c k p κ₀ q κ₁   mv(c[i]; κ₀, κ₁) for a cell c with the input I in the slot k
//! ```
//!
//! Types are `*`, `m Z X₁…` and `t g A x y`, `e g A x y`; a signature is
//! `S first|last e₁…` with entries `X`, `P/B`, `V/w`, `F/A/r₁,…` (rᵢ the part of
//! the signature recorded with the source i of A, a number of entries, or `-`
//! for over Γ: unfolding keeps it, sheet §6), and over ⋆ `E/v/s`,
//! `W/w/r`, `C/w/c/i,…/r`, `T/k/F/G/r/s:t,…`, and `W1/w/r`, `C1/w/r`,
//! `T1/F/G/r/s:t,…` for the first part alone. A family and a term of ⋆ are
//! nodes too: `f v s G₁…G₈`, `p S t N F` and `h N F`. The items are
//! `K` (accepted) and `R` (refused).
//!
//! An opaque definition is written once, `O name body type entries…`, and a use
//! of it is the operation symbol after those of the kernel (sheet §10). Inside
//! its block a definition may use the bodies of the others, and §10 has no
//! blocks. So a definition that the type of another one in its block mentions
//! is unfolded everywhere (`Checker::shown`).
//!
//! A coherence between cells in the last gap is applied by the checker to
//! cells in any gap. In the Rocq kernel these are two coherences, and the
//! gap of the arguments gives the one that is meant.
//!
//! Labels are not in the Rocq kernel. An entry labelled `inv` is followed by
//! its two cells c and d, and an inverse is read off them (`Checker::des`).

use crate::check::Checker;
use crate::starsig::star_at;
use crate::syntax::*;
use crate::fxmap::{HashMap, HashSet, New};
use std::collections::BTreeMap;
use std::fmt::Write;
use std::rc::Rc;

type R<T> = Result<T, String>;

/// Where the free variables stand: the levels of each, more than one for an
/// object that stands for a list of inputs.
#[derive(Clone, Default)]
struct Scope {
    at: HashMap<VarId, Vec<usize>>,
    size: usize,
    id: usize,
    /// the gap of the cells of a coherence that the checker writes in the last gap
    gap: Option<usize>,
}

/// The number of a line, and what was met on the way to it: a label, and an
/// opaque definition that was unfolded
type Line = (usize, bool, bool);

/// the target of the maps that a type is about
fn end_of(ck: &Checker, mut t: TyId) -> Option<TmId> {
    while ck.op_parts(t).is_none() {
        t = match ck.st.tyd(t) {
            Ty::Arr(b, _, _) | Ty::Gap(_, b, _, _) | Ty::Eqv(b, _, _) => *b,
            _ => return None,
        };
    }
    Some(ck.op_parts(t)?.1)
}

/// u ≡ v between maps into a carrier with a family of the side `before`
fn first_gap(ck: &Checker, es: &[Entry], stars: &[Star], j: usize) -> bool {
    let valued = matches!(star_at(stars, j + 1), Some(Star { at, k: StarK::OverC(..) | StarK::OverC1(..) }) if *at as usize == j + 1);
    let maps = matches!(ck.st.tyd(es[j].ty), Ty::Eqv(b, _, _) if ck.op_parts(*b).is_some());
    valued
        && maps
        && match end_of(ck, es[j].ty).map(|x| ck.st.tmd(x).clone()) {
            Some(Tm::BVar(0, x)) => matches!(star_at(stars, x as usize + 1), Some(Star { k: StarK::El(v), .. }) if v.before),
            _ => false,
        }
}

/// `symbol_count` of rocq/Kernel/Operations.v: the symbols of src/core.ktt,
/// which is read only when a file needs it
const KERNEL_SYMBOLS: usize = 8;

#[derive(Default)]
pub struct RExport {
    pub out: String,
    lines: HashMap<String, usize>,
    memo: HashMap<(usize, usize, TmId), Line>,
    /// displayed types and signatures, which bind variables of their own
    bound: HashMap<(usize, usize, TyId, usize), Line>,
    sigs: HashMap<(usize, usize, BrepId), Line>,
    /// The variables of a type, for the places of a scope that have it. They are
    /// the same in all items, so a term under two binders is one term
    binders: HashMap<TyId, Vec<VarId>>,
    /// The free variables of a term, and those of their types: the line of a
    /// lift has the types of its arguments
    met: HashMap<TmId, Rc<[VarId]>>,
    /// The line of a term, by the places of the variables in `met`, counted
    /// from the innermost one, the gap of the scope, and the grpd₁ data of the
    /// item, from which Inv of a variable is written. It is kept for all items
    placed: HashMap<(TmId, Option<usize>, Vec<usize>, usize), Line>,
    /// the number of the grpd₁ data that an item has, and that of this item
    data: HashMap<Vec<(VarId, TmId, TmId)>, usize>,
    datum: usize,
    /// The number of a scope: the scope before its last variable, that variable
    /// and its number of objects, or the gap that is set. Equal numbers are
    /// equal scopes
    chain: HashMap<(usize, VarId, usize), usize>,
    heads: HashMap<(HeadId, Vec<usize>, Option<usize>), (String, Vec<VarId>)>,
    /// a label was met, in the item or in a coherence it uses
    labels: bool,
    labelled_heads: HashSet<HeadId>,
    unfolded_heads: HashSet<HeadId>,
    /// an opaque definition was unfolded in the item
    unfolded: bool,
    /// the opaque definitions with a line of their own, and their symbols, and
    /// those that are unfolded because they have none
    defs: HashMap<OpqId, Option<usize>>,
    def_count: usize,
    /// definitions with `shown` ones unfolded in their types
    opened: HashMap<OpqId, OpqId>,
    open_memo: HashMap<(TmId, u32), TmId>,
    seen: usize,
    pub accepted: usize,
    /// lets passed to `check` (S174), and how many of them were exported
    pub lets: usize,
    pub lets_exported: usize,
    pub refused: usize,
    pub skipped: BTreeMap<String, usize>,
    pub skipped_items: Vec<(String, String)>,
}

fn join(xs: &[usize]) -> String {
    xs.iter().map(|x| format!(" {}", x)).collect()
}

fn vs_name(v: Vs, sep: &str) -> String {
    format!("{}{}{}", if v.cart { "cart" } else { "cocart" }, sep, if v.before { "before" } else { "after" })
}

/// the name of a term's former
fn kind(ck: &Checker, t: TmId) -> String {
    format!("{:?}", ck.st.tmd(t)).split(|c: char| !c.is_alphanumeric()).next().unwrap_or("").to_string()
}

impl RExport {
    /// Nodes are numbered in one file, but the arenas of two files are not one
    pub fn begin_file(&mut self) {
        self.memo.clear();
        self.bound.clear();
        self.sigs.clear();
        self.binders.clear();
        self.placed.clear();
        self.data.clear();
        self.met.clear();
        self.chain.clear();
        self.heads.clear();
        self.labelled_heads.clear();
        self.unfolded_heads.clear();
        self.defs.clear();
        self.opened.clear();
        self.seen = 0;
        self.open_memo.clear();
        self.out.push_str("file\n");
    }

    fn line(&mut self, s: String) -> usize {
        if let Some(&i) = self.lines.get(&s) {
            return i;
        }
        let i = self.lines.len();
        writeln!(self.out, "{}", s).unwrap();
        self.lines.insert(s, i);
        i
    }

    /// `sc` with another gap. The empty scope has the number 0, so all contexts
    /// with one gap start with one number, and `push` tells them apart
    fn with_gap(&mut self, sc: Scope, gap: Option<usize>) -> Scope {
        let id = self.step(sc.id, VarId::MAX, gap.map_or(0, |g| g + 1));
        Scope { id, gap, ..sc }
    }

    /// The line that `f` makes, with what it meets
    fn meeting(&mut self, f: impl FnOnce(&mut Self) -> R<usize>) -> R<Line> {
        let before = (std::mem::take(&mut self.labels), std::mem::take(&mut self.unfolded));
        let i = f(self);
        let met = (self.labels, self.unfolded);
        self.labels |= before.0;
        self.unfolded |= before.1;
        Ok((i?, met.0, met.1))
    }

    /// a line that was made before
    fn again(&mut self, (i, labels, unfolded): Line) -> R<usize> {
        self.labels |= labels;
        self.unfolded |= unfolded;
        Ok(i)
    }

    fn step(&mut self, id: usize, v: VarId, n: usize) -> usize {
        let k = self.chain.len() + 1;
        *self.chain.entry((id, v, n)).or_insert(k)
    }

    fn push(&mut self, sc: &mut Scope, v: VarId, n: usize) {
        sc.at.insert(v, (sc.size..sc.size + n).collect());
        sc.size += n;
        sc.id = self.step(sc.id, v, n);
    }

    /// a variable of type `ty` under those of `sc`
    fn bind(&mut self, ck: &mut Checker, sc: &mut Scope, ty: TyId) -> TmId {
        let vs = self.binders.entry(ty).or_default();
        let v = match vs.iter().find(|v| !sc.at.contains_key(v)) {
            Some(&v) => v,
            None => {
                vs.push(ck.st.fresh_var("b", ty, Marks::default()));
                vs[vs.len() - 1]
            }
        };
        self.push(sc, v, 1);
        ck.st.var(v)
    }

    /// The objects that a source stands for: a list of inputs or one object
    fn sources(&mut self, ck: &mut Checker, sc: &Scope, x: TmId) -> R<Vec<usize>> {
        match ck.st.tmd(x).clone() {
            Tm::MM(Mm::Lst, xs) => {
                let mut r = vec![];
                for y in xs {
                    r.extend(self.sources(ck, sc, y)?);
                }
                Ok(r)
            }
            Tm::Var(v) => {
                let ls = sc.at.get(&v).cloned().ok_or("a variable that is not in the context")?;
                Ok(ls.iter().map(|l| self.line(format!("v {}", sc.size - 1 - l))).collect())
            }
            _ => Ok(vec![self.tm(ck, sc, x)?]),
        }
    }

    fn args(&mut self, ck: &mut Checker, sc: &Scope, a: &[TmId]) -> R<Vec<usize>> {
        a.iter().map(|&x| self.tm(ck, sc, x)).collect()
    }

    /// The type; for a type of multimaps or of cells between them also the
    /// number of inputs before each of the checker's input slots, and the gap
    /// of the cells over it
    fn ty_slots(&mut self, ck: &mut Checker, sc: &Scope, a: TyId) -> R<(usize, Option<(Vec<usize>, usize)>)> {
        let star = ck.st.star;
        let (k, gap, b, x, y) = match ck.st.tyv(a) {
            Ty::Star => return Ok((self.line("*".into()), None)),
            Ty::Arr(b, x, z) if b == star => return self.maps(ck, sc, &[x], z),
            Ty::Multi(xs, z) => return self.maps(ck, sc, &xs, z),
            Ty::Arr(b, x, y) => ("t", None, b, x, y),
            Ty::Gap(g, b, x, y) => ("t", Some(g), b, x, y),
            Ty::Eqv(b, x, y) => ("e", None, b, x, y),
        };
        let (bi, slots) = self.ty_slots(ck, sc, b)?;
        let slots = slots.map(|(s, last)| {
            let g = match (gap, sc.gap) {
                (Some(g), _) => s[g as usize],
                (None, Some(g)) => g.min(last),
                _ => last,
            };
            (s, g)
        });
        let g = slots.as_ref().map_or(0, |s| s.1);
        let (x, y) = (self.tm(ck, sc, x)?, self.tm(ck, sc, y)?);
        Ok((self.line(format!("{} {} {} {} {}", k, g, bi, x, y)), slots))
    }

    fn maps(&mut self, ck: &mut Checker, sc: &Scope, xs: &[TmId], z: TmId) -> R<(usize, Option<(Vec<usize>, usize)>)> {
        let mut ins = vec![];
        let mut slots = vec![0];
        for &x in xs {
            ins.extend(self.sources(ck, sc, x)?);
            slots.push(ins.len());
        }
        let z = self.tm(ck, sc, z)?;
        Ok((self.line(format!("m {}{}", z, join(&ins))), Some((slots, ins.len()))))
    }

    fn ty(&mut self, ck: &mut Checker, sc: &Scope, a: TyId) -> R<usize> {
        Ok(self.ty_slots(ck, sc, a)?.0)
    }

    /// A closed context, opened with variables. `lens` gives the number of
    /// objects that each entry stands for; with `cells`, an entry labelled
    /// `inv` is followed by its cells c and d
    fn open_ctx(&mut self, ck: &mut Checker, c: CtxId, lens: &[usize], gap: Option<usize>, cells: bool) -> R<(Scope, Vec<usize>, Vec<TmId>, Vec<VarId>)> {
        let es = ck.st.ctxs.get(c).clone();
        let mut sc = self.with_gap(Scope::default(), gap);
        let (mut tys, mut ts, mut labelled) = (vec![], vec![], vec![]);
        for (i, e) in es.iter().enumerate() {
            let t = ck.st.inst_ty(e.ty, &ts);
            let v = ck.st.fresh_var(&format!("x{}", i), t, e.marks);
            ts.push(ck.st.var(v));
            self.entry(ck, &mut sc, &mut tys, v, lens[i], cells, &mut labelled)?;
        }
        Ok((sc, tys, ts, labelled))
    }

    fn entry(&mut self, ck: &mut Checker, sc: &mut Scope, tys: &mut Vec<usize>, v: VarId, len: usize, cells: bool, labelled: &mut Vec<VarId>) -> R<()> {
        let a = ck.st.vars[v as usize].ty;
        let marks = ck.st.vars[v as usize].marks;
        self.labels |= !marks.is_empty();
        for _ in 0..len {
            tys.push(self.ty(ck, sc, a)?);
            if len != 1 && a != ck.st.star {
                return Err("a list of inputs at an entry that is not an object".into());
            }
        }
        self.push(sc, v, len);
        if cells && marks.inv {
            let x = ck.st.var(v);
            let (c, d) = ck.inv_coh(x)?;
            for y in [c, d] {
                let Tm::Var(w) = ck.st.tmd(y).clone() else { return Err("Inv of a labelled entry is not a pair of variables".into()) };
                let b = ck.st.vars[w as usize].ty;
                tys.push(self.ty(ck, sc, b)?);
                self.push(sc, w, 1);
            }
            // they are in the context, so an inverse may mention them
            ck.inv_unbound.clear();
            labelled.push(v);
        }
        Ok(())
    }

    /// A head applied to arguments
    fn coh(&mut self, ck: &mut Checker, sc: &Scope, h: HeadId, a: &[TmId]) -> R<usize> {
        if let Some(i) = self.at_arrow(ck, sc, h, a)? {
            return Ok(i);
        }
        let lens: Vec<usize> = a
            .iter()
            .map(|&x| match ck.st.tmd(x).clone() {
                Tm::MM(Mm::Lst, _) => Ok(self.sources(ck, sc, x)?.len()),
                Tm::Var(v) => Ok(sc.at.get(&v).map_or(1, |l| l.len())),
                _ => Ok(1),
            })
            .collect::<R<_>>()?;
        let c = ck.st.heads.get(h).ctx;
        let gap = match ck.sub_gap(c, a)? {
            None => sc.gap,
            Some(_) => {
                let x = *a.iter().find(|&&x| ck.infer(x).map_or(false, |t| ck.ty_has_gap(t))).unwrap();
                let t = ck.infer(x)?;
                self.ty_slots(ck, sc, t)?.1.map(|s| s.1)
            }
        };
        let gap = if self.has_cells(ck, c) { gap } else { None };
        let key = (h, lens.clone(), gap);
        if !self.heads.contains_key(&key) {
            let hd = ck.st.heads.get(h).clone();
            let before = (std::mem::take(&mut self.labels), std::mem::take(&mut self.unfolded));
            // the cells of the labelled entries only if the type needs them
            let mut r = Err(String::new());
            for cells in [false, true] {
                r = self.open_ctx(ck, hd.ctx, &lens, gap, cells).and_then(|(s, tys, ts, lab)| {
                    let t = ck.st.inst_ty(hd.ty, &ts);
                    let t = self.ty(ck, &s, t)?;
                    let pos: Vec<VarId> = lab.iter().map(|v| ts.iter().position(|&t| t == ck.st.var(*v)).unwrap() as VarId).collect();
                    Ok((format!("c {}{} {}", tys.len(), join(&tys), t), pos))
                });
                if r.is_ok() {
                    break;
                }
            }
            if std::mem::replace(&mut self.labels, before.0) {
                self.labelled_heads.insert(h);
            }
            if std::mem::replace(&mut self.unfolded, before.1) {
                self.unfolded_heads.insert(h);
            }
            self.heads.insert(key.clone(), r?);
        }
        self.labels |= self.labelled_heads.contains(&h);
        self.unfolded |= self.unfolded_heads.contains(&h);
        let (s, lab) = self.heads[&key].clone();
        let xs = self.closed_args(ck, sc, a, &lab)?;
        Ok(self.line(format!("{}{}", s, join(&xs))))
    }

    /// A context without multimap types and with cells between maps, which is
    /// one coherence for each gap
    fn has_cells(&mut self, ck: &mut Checker, c: CtxId) -> bool {
        let es = ck.st.ctxs.get(c).clone();
        es.iter().all(|e| ck.ty_globular(e.ty)) && es.iter().any(|e| ck.st.ty_dim(e.ty) >= 1)
    }

    /// The checker's coherence c[e] for a cell c (`arrow_head`), at_arrow in
    /// the Rocq kernel. The move mv(c[i]; κ₀, κ₁) is written as the plain
    /// coherence that it is in both (arrow_move in the table, S178)
    fn at_arrow(&mut self, ck: &mut Checker, sc: &Scope, h: HeadId, a: &[TmId]) -> R<Option<usize>> {
        if !ck.st.head_named(h, &|n| n == "ci") {
            return Ok(None);
        }
        let n = a.len() - 4;
        let tc = ck.infer(a[n])?;
        let (c, e) = (a[n], &a[n + 1..n + 4]);
        let (tc2, slots) = self.ty_slots(ck, sc, tc)?;
        let k = slots.ok_or("c[i] at a cell between objects")?.1;
        let c = self.tm(ck, sc, c)?;
        let te = ck.infer(e[0])?;
        let j = ck.op_parts(te).ok_or("c[e] at a cell that is not between points")?.1;
        let mut xs = vec![self.tm(ck, sc, j)?];
        xs.extend(self.args(ck, sc, e)?);
        Ok(Some(self.line(format!("y {} {} {}{}", tc2, c, k, join(&xs)))))
    }

    /// Arguments for a closed context, with Inv at the labelled entries
    fn closed_args(&mut self, ck: &mut Checker, sc: &Scope, a: &[TmId], lab: &[VarId]) -> R<Vec<usize>> {
        let mut xs = vec![];
        for (i, &x) in a.iter().enumerate() {
            xs.extend(self.sources(ck, sc, x)?);
            if lab.contains(&(i as VarId)) {
                let (c, d) = ck.inv_coh(x)?;
                xs.push(self.tm(ck, sc, c)?);
                xs.push(self.tm(ck, sc, d)?);
            }
        }
        Ok(xs)
    }

    /// A signature. The first signature's X with p : X → B is `P`, and the
    /// cell o after an entry that ends in such an X is `V`
    /// The carrier before the entry j : X → B lies over B. In a signature for
    /// (mor) that is not first, j may be an entry like any other: then B is
    /// not over Γ, or an entry that ends in X has no cell after it
    fn over_object(ck: &mut Checker, es: &[Entry], stars: &[Star], j: usize) -> bool {
        let gens: Vec<TmId> = (0..es.len()).map(|k| { let ty = ck.st.star; let v = ck.st.fresh_var(&format!("e{}", k), ty, Marks::default()); ck.st.var(v) }).collect();
        let var = |ck: &Checker, k: usize| match *ck.st.tmd(gens[k]) { Tm::Var(v) => v, _ => unreachable!() };
        let p = var(ck, j);
        let tj = ck.st.open_ty(es[j].ty, &gens[..j]);
        let Some(b) = end_of(ck, tj) else { return false };
        let all: Vec<VarId> = (0..es.len()).map(|k| var(ck, k)).collect();
        if ck.st.mentions_var(b, &all) {
            return false;
        }
        let mut k = j + 1;
        while k < es.len() {
            let t = ck.st.open_ty(es[k].ty, &gens[..k]);
            if star_at(stars, k).is_none() && t != ck.st.star && end_of(ck, t) == Some(gens[j - 1]) && k + 1 < es.len() {
                let next = ck.st.open_ty(es[k + 1].ty, &gens[..k + 1]);
                let d = var(ck, k);
                match ck.st.tyd(next).clone() {
                    Ty::Eqv(_, l, w) if ck.st.mentions_var(l, &[d]) && ck.st.mentions_var(l, &[p]) && !ck.st.mentions_var(w, &[d]) => k += 1,
                    _ => return false,
                }
            }
            k += 1;
        }
        true
    }

    fn sig(&mut self, ck: &mut Checker, sc: &Scope, b: BrepId) -> R<usize> {
        let Brep::Sig(last, es, rec, stars) = ck.st.breps.get(b).clone() else { return Err("a limit or initial model of the old formers".into()) };
        let key = (sc.id, sc.size, b);
        if let Some(&l) = self.sigs.get(&key) {
            return self.again(l);
        }
        let l = self.meeting(|me| me.sig_(ck, sc, last, es, rec, stars))?;
        self.sigs.insert(key, l);
        Ok(l.0)
    }

    fn sig_(&mut self, ck: &mut Checker, sc: &Scope, last: bool, es: Vec<Entry>, rec: SigRec, stars: Vec<Star>) -> R<usize> {
        let star = ck.st.star;
        let mut sc = sc.clone();
        let mut s = format!("S {}", if last { "last" } else { "first" });
        let mut gens: Vec<TmId> = vec![];
        let mut based: Vec<TmId> = vec![];
        let mut over = false;
        // a record counts parts here, and entries there
        let part = |r: &(u32, bool)| if r.0 == 0 { "-".to_string() } else { (0..r.0 as usize).filter(|&k| star_at(&stars, k).map_or(true, |s| s.at as usize == k)).count().to_string() };
        for (j, e) in es.iter().enumerate() {
            if let Some(st) = star_at(&stars, j) {
                let a = ck.st.open_ty(e.ty, &gens);
                if st.at as usize == j {
                    let r = rec[j].first().map(part).unwrap_or_default();
                    let k = ck.st.open_star(&st.k, &gens);
                    let bd = |me: &mut Self, ck: &mut Checker, bs: &[(TmId, TmId)]| -> R<String> {
                        let mut l = vec![];
                        for &(x, y) in bs {
                            l.push(format!("{}:{}", me.tm(ck, &sc, x)?, me.tm(ck, &sc, y)?));
                        }
                        Ok(l.join(","))
                    };
                    let t = match &k {
                        StarK::El(v) => format!("E/{}", vs_name(*v, "/")),
                        StarK::OverV(w) => format!("W/{}/{}", self.val(ck, &sc, w)?, r),
                        StarK::OverV1(w) => format!("W1/{}/{}", self.val(ck, &sc, w)?, r),
                        StarK::OverC(w, c, i) => {
                            let i: Vec<String> = self.args(ck, &sc, i)?.iter().map(|x| x.to_string()).collect();
                            format!("C/{}/{}/{}/{}", self.tm(ck, &sc, *w)?, self.tm(ck, &sc, *c)?, i.join(","), r)
                        }
                        StarK::OverC1(w) => format!("C1/{}/{}", self.tm(ck, &sc, *w)?, r),
                        StarK::Cell(q, f, g, bs) => format!("T/{}/{}/{}/{}/{}", if *q { "e" } else { "t" }, self.val(ck, &sc, f)?, self.val(ck, &sc, g)?, r, bd(self, ck, bs)?),
                        StarK::Cell1(f, g, bs) => format!("T1/{}/{}/{}/{}", self.val(ck, &sc, f)?, self.val(ck, &sc, g)?, r, bd(self, ck, bs)?),
                    };
                    write!(s, " {}", t).unwrap();
                    over = false;
                }
                gens.push(self.bind(ck, &mut sc, a));
                continue;
            }
            let a = ck.st.open_ty(e.ty, &gens);
            let proj = match ck.st.tyd(a).clone() {
                Ty::Arr(b0, x, z) if !last && b0 == star && j > 0 && es[j - 1].ty == star && gens.last() == Some(&x) && Self::over_object(ck, &es, &stars, j) => Some(z),
                _ => None,
            };
            if a == star {
                s.push_str(" X");
            } else if let Some(z) = proj {
                write!(s, " P/{}", self.tm(ck, &sc, z)?).unwrap();
                based.push(gens[j - 1]);
            } else if over {
                let Ty::Eqv(_, l, w) = ck.st.tyd(a).clone() else { return Err("a carrier over an object without its cell".into()) };
                // the export has w only, and o_d starts from d
                let Tm::Var(d) = *ck.st.tmd(*gens.last().unwrap()) else { unreachable!() };
                if !ck.st.mentions_var(l, &[d]) {
                    return Err("o_d of the wrong side".into());
                }
                write!(s, " V/{}", self.tm(ck, &sc, w)?).unwrap();
                over = false;
            } else {
                // with the part of Δ recorded with each source ("-": over Γ)
                let r: Vec<String> = rec.get(j).cloned().unwrap_or_default().iter().map(part).collect();
                // the checker's u ≡ v between maps has no gap. Over ⋆ the entry
                // stands in the gap of the side of the family
                let mut at = sc.clone();
                if first_gap(ck, &es, &stars, j) {
                    at = self.with_gap(at, Some(0));
                }
                write!(s, " F/{}/{}", self.ty(ck, &at, a)?, r.join(",")).unwrap();
                over = based.contains(&end_of(ck, a).ok_or("a signature entry between objects")?);
            }
            gens.push(self.bind(ck, &mut sc, a));
        }
        Ok(self.line(s))
    }

    /// a term of ⋆
    fn val(&mut self, ck: &mut Checker, sc: &Scope, w: &Val) -> R<usize> {
        let (n, f) = match w {
            Val::Pull { n, f, .. } | Val::Itself { n, f } => (*n, f),
            Val::Struct { z, b, .. } => {
                let (z, p) = (self.tm(ck, sc, *z)?, self.sig(ck, sc, *b)?);
                return Ok(self.line(format!("st {} {}", z, p)));
            }
        };
        let f = match f {
            Fam::Fib(v, g) => {
                let g = self.args(ck, sc, g)?;
                self.line(format!("f {}{}", vs_name(*v, " "), join(&g)))
            }
            Fam::Val(w) => {
                let w = self.val(ck, sc, w)?;
                self.line(format!("fw {}", w))
            }
        };
        let n = self.tm(ck, sc, n)?;
        Ok(match w {
            Val::Pull { s, t, .. } => {
                let (s, t) = (self.tm(ck, sc, *s)?, self.tm(ck, sc, *t)?);
                self.line(format!("p {} {} {} {}", s, t, n, f))
            }
            Val::Itself { .. } => self.line(format!("h {} {}", n, f)),
            Val::Struct { .. } => unreachable!(),
        })
    }

    fn displayed_scope(&mut self, ck: &mut Checker, sc: &Scope, vs: Vec<VarId>) -> (Scope, Vec<TmId>) {
        let mut sc = sc.clone();
        let (mut map, mut ts) = (HashMap::new(), vec![]);
        for v in vs {
            let ty = ck.st.vars[v as usize].ty;
            let ty = ck.st.subst_ty(ty, &map, &mut HashMap::new());
            let t = self.bind(ck, &mut sc, ty);
            map.insert(v, t);
            ts.push(t);
        }
        (sc, ts)
    }

    /// C, displayed over n variables. `vars` gives them, with their types
    fn displayed(&mut self, ck: &mut Checker, sc: &Scope, c: TyId, n: usize, vars: &mut dyn FnMut(&mut Checker) -> R<Vec<VarId>>) -> R<usize> {
        let key = (sc.id, sc.size, c, n);
        if let Some(&l) = self.bound.get(&key) {
            return self.again(l);
        }
        let vs = vars(ck)?;
        let (sc, ts) = self.displayed_scope(ck, sc, vs);
        let c = ck.st.open_ty(c, &ts);
        let l = self.meeting(|me| me.ty(ck, &sc, c))?;
        self.bound.insert(key, l);
        Ok(l.0)
    }

    /// The family values are bound by the same generic τ and h as C.
    fn motive_families(&mut self, ck: &mut Checker, sc: &Scope, w: WitId, ts: &[TmId]) -> R<String> {
        let witnesses = ck.st.wits.get(w).clone();
        let [left, right] = witnesses.as_slice() else {
            return Err("a family motive must display two values".into());
        };
        let (left, left_map) = (ck.st.open_val(&left.0, ts), left.1.map(|f| ck.st.open_tm(f, ts)));
        let (right, right_map) = (ck.st.open_val(&right.0, ts), right.1.map(|f| ck.st.open_tm(f, ts)));
        let base = match left_map {
            Some(f) => ck.ends(f)?.0,
            None => ck.val_source(&left),
        };
        let base = self.tm(ck, sc, base)?;
        let mut endpoint = |w: &Val, f: Option<TmId>| -> R<String> {
            let w = self.val(ck, sc, w)?;
            let f = match f {
                Some(f) => self.tm(ck, sc, f)?.to_string(),
                None => "-".into(),
            };
            Ok(format!("{}/{}", w, f))
        };
        Ok(format!(" {} {} {}", base, endpoint(&left, left_map)?, endpoint(&right, right_map)?))
    }

    fn variables(&mut self, ck: &mut Checker, t: TmId) -> Rc<[VarId]> {
        if let Some(vs) = self.met.get(&t) {
            return vs.clone();
        }
        let vs = ck.st.facts(t).0;
        let mut all = vs.to_vec();
        if let (Tm::Var(v), [_]) = (ck.st.tmd(t).clone(), &vs[..]) {
            for w in ck.st.facts_ty(ck.st.vars[v as usize].ty) {
                let w = ck.st.var(w);
                all.extend(self.variables(ck, w).iter());
            }
        } else {
            for &v in vs.iter() {
                let x = ck.st.var(v);
                all.extend(self.variables(ck, x).iter());
            }
        }
        all.sort_unstable();
        all.dedup();
        let all: Rc<[VarId]> = all.into();
        self.met.insert(t, all.clone());
        all
    }

    fn tm(&mut self, ck: &mut Checker, sc: &Scope, t: TmId) -> R<usize> {
        if let Some(&l) = self.memo.get(&(sc.id, sc.size, t)) {
            return self.again(l);
        }
        // the line depends only on where these variables stand, unless one of
        // them is labelled: then its cells c and d are met too
        let vs = self.variables(ck, t);
        let mut at = Some(vec![]);
        for v in vs.iter() {
            match sc.at.get(v) {
                Some(ls) if !ck.st.vars[*v as usize].marks.inv => {
                    let at = at.as_mut().unwrap();
                    at.push(ls.len());
                    at.extend(ls.iter().map(|l| sc.size - 1 - l));
                }
                _ => {
                    at = None;
                    break;
                }
            }
        }
        let key = at.map(|at| (t, sc.gap, at, self.datum));
        if let Some(&l) = key.as_ref().and_then(|k| self.placed.get(k)) {
            self.memo.insert((sc.id, sc.size, t), l);
            return self.again(l);
        }
        let l = self.meeting(|me| me.tm_(ck, sc, t))?;
        if let Some(k) = key {
            self.placed.insert(k, l);
        }
        self.memo.insert((sc.id, sc.size, t), l);
        Ok(l.0)
    }

    fn tm_(&mut self, ck: &mut Checker, sc: &Scope, t: TmId) -> R<usize> {
        match ck.st.tmd(t).clone() {
            Tm::Var(_) => match self.sources(ck, sc, t)?[..] {
                [x] => Ok(x),
                _ => Err("a list of inputs as an object".into()),
            },
            Tm::Coh(h, a) => self.coh(ck, sc, h, &a),
            Tm::Ev(x, ..) => self.tm(ck, sc, x),
            Tm::Des(k, x) => {
                let r = match k {
                    DesKind::GivC => ck.inv_coh(x)?.0,
                    DesKind::GivD => ck.inv_coh(x)?.1,
                    _ => ck.des(k, x)?,
                };
                let r = if (r == t || matches!(ck.st.tmd(r), Tm::Des(..))) && matches!(k, DesKind::GivC | DesKind::GivD) {
                    // a variable's Inv under a grpd₁ datum is kept as names; the
                    // export writes the derivation from the datum (S176)
                    match ck.datum_inv_built(x)? {
                        Some((c, d)) => if k == DesKind::GivC { c } else { d },
                        None => r,
                    }
                } else { r };
                if r == t || matches!(ck.st.tmd(r), Tm::Des(..)) {
                    return Err(format!("Inv is read off a label, not built ({})", kind(ck, x)));
                }
                self.tm(ck, sc, r)
            }
            Tm::Opq(o, a) => self.opq(ck, sc, o, &a),
            Tm::Sg(k, b, a) => self.sg(ck, sc, k, b, &a),
            Tm::Res(k, a) => self.res(ck, sc, k, &a),
            Tm::MM(k, a) => self.mm(ck, sc, k, &a),
            // ⊤ and the maps to it, which the checker still has as the limit
            // of the empty diagram

            _ => Err(format!("a former that the Rocq kernel does not have ({})", kind(ck, t))),
        }
    }

    fn opq(&mut self, ck: &mut Checker, sc: &Scope, o: OpqId, a: &[TmId]) -> R<usize> {
        let d = ck.st.opqs[o as usize].clone();
        if let Some(h) = ck.symbols.iter().position(|&s| s == o) {
            let xs = self.args(ck, sc, a)?;
            return Ok(self.line(format!("o {}{}", h, join(&xs))));
        }
        if let Some((vs, t)) = ck.con_terms.get(&o).cloned() {
            let sub = vs.into_iter().zip(a.iter().copied()).collect();
            let mut t = ck.st.subst_tm(t, &sub, &mut HashMap::new());
            if !ck.shown.is_empty() {
                t = self.open_tm(ck, t);
            }
            return self.tm(ck, sc, t);
        }
        if d.prim {
            if d.name != "eqv" && d.name != "eqvo" {
                return Err(format!("a primitive head ({})", d.name));
            }
            // the arguments are the sphere, then x, y, t, s, l, s′, r
            let ty = ck.infer(a[a.len() - 5])?;
            let (b, _, _) = match ck.st.tyd(ty).clone() {
                Ty::Arr(b, x, y) | Ty::Gap(_, b, x, y) => (b, x, y),
                _ => return Err("(eqv) at a cell of another type".into()),
            };
            let (b2, slots) = self.ty_slots(ck, sc, b)?;
            // between multimaps the gap is the one of t
            let g = match slots {
                None => 0,
                Some(_) => self.ty_slots(ck, sc, ty)?.1.map_or(0, |s| s.1),
            };
            let xs = self.args(ck, sc, &a[a.len() - 7..])?;
            if let (Some((ins, w)), Some((_, last))) = (ck.op_parts(b), self.ty_slots(ck, sc, b)?.1) {
                if g != last {
                    let inv = |c: u8| format!("i {} {} {}{}", c, g, b2, join(&xs));
                    let (i0, i1) = (self.line(inv(0)), self.line(inv(1)));
                    let mut os = vec![];
                    for x in ins {
                        os.extend(self.sources(ck, sc, x)?);
                    }
                    os.push(self.tm(ck, sc, w)?);
                    let (x, y, t) = (a[a.len() - 7], a[a.len() - 6], xs[2]);
                    return self.moved_eqv(ck, sc, b, &os, (g, last), (x, y), (i0, i1, t), d.name == "eqvo");
                }
            }
            return Ok(self.line(format!("i {} {} {}{}", (d.name == "eqvo") as u8, g, b2, join(&xs))));
        }
        if let Some(h) = self.define(ck, o) {
            let xs = self.args(ck, sc, a)?;
            return Ok(self.line(format!("o {}{}", h, join(&xs))));
        }
        self.unfolded = true;
        let t = ck.st.inst_tm1(d.body, a);
        self.tm(ck, sc, t)
    }

    /// The symbol of an opaque definition, which is written at its first use.
    /// None if it can't be one: a label in its context, a body that is a
    /// variable (§10), or a part that is not exported
    fn define(&mut self, ck: &mut Checker, o: OpqId) -> Option<usize> {
        if let Some(&h) = self.defs.get(&o) {
            return h;
        }
        let d = ck.st.opqs[o as usize].clone();
        let n = ck.st.ctxs.get(d.ctx).len();
        let before = (std::mem::take(&mut self.labels), std::mem::take(&mut self.unfolded));
        let r = self.open_ctx(ck, d.ctx, &vec![1; n], None, false).and_then(|(s, tys, ts, _)| {
            let (a, mut w) = (ck.st.inst_ty(d.ty, &ts), ck.st.inst_tm1(d.body, &ts));
            // the context and the type are open already
            if !ck.shown.is_empty() {
                self.open_defs(ck);
                w = self.open_tm(ck, w);
            }
            if matches!(ck.st.tmd(w), Tm::Var(_)) {
                return Err("a variable".into());
            }
            let (a, w) = (self.ty(ck, &s, a)?, self.tm(ck, &s, w)?);
            Ok(format!("{} {}{}", w, a, join(&tys)))
        });
        let labels = std::mem::replace(&mut self.labels, before.0);
        self.unfolded = before.1;
        let h = match r {
            Ok(s) if !labels => {
                writeln!(self.out, "O opaque:{} {}", d.name, s).unwrap();
                self.def_count += 1;
                Some(KERNEL_SYMBOLS + self.def_count - 1)
            }
            _ => None,
        };
        self.defs.insert(o, h);
        h
    }

    /// t with the `shown` definitions unfolded, also in the types of the others
    fn open_tm(&mut self, ck: &mut Checker, t: TmId) -> TmId {
        // what a term becomes depends on `shown` and `opened` only, so one
        // memory serves all terms until `opened` grows
        let mut memo = std::mem::take(&mut self.open_memo);
        let mut cur = t;
        loop {
            let next = ck.st.map_tm(cur, 0, &mut |st, n, _| {
                let Tm::Opq(o, a) = n else { return None };
                if ck.shown.contains(o) {
                    let b = st.opqs[*o as usize].body;
                    return Some(st.inst_tm1(b, a));
                }
                let o2 = *self.opened.get(o)?;
                let a = a.clone();
                Some(st.tm(Tm::Opq(o2, a)))
            }, &mut memo);
            if next == cur {
                self.open_memo = memo;
                return cur;
            }
            cur = next;
        }
    }

    fn open_ty(&mut self, ck: &mut Checker, t: TyId) -> TyId {
        match ck.st.tyd(t).clone() {
            Ty::Star => t,
            Ty::Multi(xs, z) => {
                let xs = xs.iter().map(|&x| self.open_tm(ck, x)).collect();
                let z = self.open_tm(ck, z);
                ck.st.multi(xs, z)
            }
            Ty::Arr(b, x, y) | Ty::Eqv(b, x, y) | Ty::Gap(_, b, x, y) => {
                let b2 = self.open_ty(ck, b);
                let (x, y) = (self.open_tm(ck, x), self.open_tm(ck, y));
                match ck.st.tyd(t).clone() {
                    Ty::Eqv(..) => ck.st.ty(Ty::Eqv(b2, x, y)),
                    Ty::Gap(g, ..) => ck.st.ty(Ty::Gap(g, b2, x, y)),
                    _ => ck.st.arr(b2, x, y),
                }
            }
        }
    }

    /// The definitions so far, with `shown` ones unfolded in their types
    fn open_defs(&mut self, ck: &mut Checker) {
        while self.seen < ck.st.opqs.len() {
            let o = self.seen as OpqId;
            self.seen += 1;
            let d = ck.st.opqs[o as usize].clone();
            if d.prim || ck.shown.contains(&o) || self.opened.values().any(|&p| p == o) {
                continue;
            }
            let es = ck.st.ctxs.get(d.ctx).clone();
            let es2: Vec<Entry> = es.iter().map(|e| Entry { ty: self.open_ty(ck, e.ty), marks: e.marks }).collect();
            let (ctx, ty) = (ck.st.ctxs.intern(es2), self.open_ty(ck, d.ty));
            if (ctx, ty) != (d.ctx, d.ty) {
                let body = self.open_tm(ck, d.body);
                self.open_memo.clear();
                self.opened.insert(o, ck.st.opqs.len() as OpqId);
                ck.st.opqs.push(OpqDef { ctx, ty, body, ..d });
            }
        }
    }

    /// An item with the `shown` definitions unfolded
    fn open_item(&mut self, ck: &mut Checker, vs: &[VarId], a: TyId, w: TmId) -> (Vec<VarId>, TyId, TmId) {
        if ck.shown.is_empty() {
            return (vs.to_vec(), a, w);
        }
        self.open_defs(ck);
        let mut to = HashMap::new();
        let mut us = vec![];
        for &v in vs {
            let i = ck.st.vars[v as usize].clone();
            let t = ck.st.subst_ty(i.ty, &to, &mut HashMap::new());
            let t = self.open_ty(ck, t);
            if t == i.ty {
                us.push(v);
                continue;
            }
            let x = ck.st.fresh_var(&i.name, t, i.marks);
            if let Some(&d) = ck.grpd_datum.get(&v) {
                ck.grpd_datum.insert(x, d);
            }
            let y = ck.st.var(x);
            to.insert(v, y);
            us.push(x);
        }
        let a = ck.st.subst_ty(a, &to, &mut HashMap::new());
        let w = ck.st.subst_tm(w, &to, &mut HashMap::new());
        (us, self.open_ty(ck, a), self.open_tm(ck, w))
    }

    /// A coherence over n objects, a map x between them and more entries.
    /// `es` writes the entries and the type from the type of maps, each under
    /// the entries before it, and `v n` is a variable
    fn over_map(&mut self, n: usize, es: &dyn Fn(&mut Self, usize, usize) -> usize, m: usize, args: Vec<usize>) -> usize {
        let star = self.line("*".into());
        let mut tys = vec![star; n];
        for k in 0..=m {
            // the type of maps under n + k entries
            let zs: Vec<usize> = (0..n).map(|i| self.line(format!("v {}", n + k - 1 - i))).collect();
            let maps = self.line(format!("m {}{}", zs[n - 1], join(&zs[..n - 1])));
            tys.push(es(self, k, maps));
        }
        let a = tys.pop().unwrap();
        self.line(format!("c {}{} {}{}", tys.len(), join(&tys), a, join(&args)))
    }

    /// (eqv) for t : x → y between maps in a gap g before the last one. The
    /// table concludes x ≡ y in the gap g. The checker writes ≡ between maps in
    /// the last gap, so its rule is that one followed by (con):
    ///   eqv  = con[y, c : x ≡_g y](refl)[y, inv] : x ≡ y in the last gap
    ///   eqv° : |eqv| ≡ |inv| by (con) and (conβ), then |inv| ≡ t
    fn moved_eqv(&mut self, ck: &mut Checker, sc: &Scope, b: TyId, os: &[usize], (g, last): (usize, usize), (x, y): (TmId, TmId), (i0, i1, t): (usize, usize, usize), second: bool) -> R<usize> {
        let n = os.len();
        let v = |me: &mut Self, i: usize| me.line(format!("v {}", i));
        let with = |more: &[usize]| [os, more].concat();
        // refl in the gap h, and |c| in the gap g for c in the gap h
        let refl = |me: &mut Self, h: usize, a: Vec<usize>| {
            me.over_map(n, &|me, k, m| if k == 0 { m } else { let x = v(me, 0); me.line(format!("e {} {} {} {}", h, m, x, x)) }, 1, a)
        };
        let abs = |me: &mut Self, h: usize, a: Vec<usize>| {
            me.over_map(n, &|me, k, m| match k {
                0 | 1 => m,
                2 => { let (x, y) = (v(me, 1), v(me, 0)); me.line(format!("e {} {} {} {}", h, m, x, y)) }
                _ => { let (x, y) = (v(me, 2), v(me, 1)); me.line(format!("t {} {} {} {}", g, m, x, y)) }
            }, 3, a)
        };
        // the motive x ≡ y over (y, c), and with it con(refl)[y, c]
        let ab = self.ty(ck, sc, b)?;
        let (xi, yi) = (self.tm(ck, sc, x)?, self.tm(ck, sc, y)?);
        let under = |me: &mut Self, sc: &Scope| -> (Scope, TmId) {
            let mut sc = me.with_gap(sc.clone(), None);
            let y = me.bind(ck, &mut sc, b);
            let e = ck.st.ty(Ty::Eqv(b, x, y));
            me.bind(ck, &mut sc, e);
            (sc, y)
        };
        let mut under = under;
        let (s1, y1) = under(self, sc);
        let (s2, _) = under(self, &s1);
        drop(under);
        let e1 = ck.st.ty(Ty::Eqv(b, x, y1));
        let c1 = self.ty(ck, &s1, e1)?;
        let r1 = refl(self, last, with(&[xi]));
        let e = self.line(format!("d 1 {} {} {} {} {} {} {}", g, ab, xi, c1, r1, yi, i0));
        if !second {
            return Ok(e);
        }
        // the same under (y, c)
        let mut os1 = vec![];
        let (ins, w) = ck.op_parts(b).unwrap();
        for z in ins {
            os1.extend(self.sources(ck, &s1, z)?);
        }
        os1.push(self.tm(ck, &s1, w)?);
        let y2 = match s2.at.iter().find(|(_, l)| l[0] + 2 == s2.size) {
            Some((&z, _)) => ck.st.var(z),
            None => unreachable!(),
        };
        let e2 = ck.st.ty(Ty::Eqv(b, x, y2));
        let c1u = self.ty(ck, &s2, e2)?;
        let (abu, xu, yu, cu) = (self.ty(ck, &s1, b)?, self.tm(ck, &s1, x)?, v(self, 1), v(self, 0));
        let r1u = refl(self, last, [&os1[..], &[xu]].concat());
        let eu = self.line(format!("d 1 {} {} {} {} {} {} {}", g, abu, xu, c1u, r1u, yu, cu));
        let l = abs(self, last, [&os1[..], &[xu, yu, eu]].concat());
        let r = abs(self, g, [&os1[..], &[xu, yu, cu]].concat());
        let to = self.line(format!("t {} {} {} {}", g, abu, xu, yu));
        let c2 = self.line(format!("e {} {} {} {}", g, to, l, r));
        // at the point: |con(refl)[x, refl]| ≡ |refl|, from conβ
        let r0 = refl(self, g, with(&[xi]));
        let at = self.line(format!("d 1 {} {} {} {} {} {} {}", g, ab, xi, c1, r1, xi, r0));
        let beta = self.line(format!("D 1 {} {} {} {} {}", g, ab, xi, c1, r1));
        let p = self.over_map(n, &|me, k, m| {
            let objs = |me: &mut Self, more: &[usize]| -> Vec<usize> { (0..n).map(|i| v(me, n + k - 1 - i)).chain(more.iter().copied()).collect() };
            match k {
                0 => m,
                1 => { let x = v(me, 0); me.line(format!("e {} {} {} {}", last, m, x, x)) }
                2 => {
                    let (x, e) = (v(me, 1), v(me, 0));
                    let a = objs(me, &[x]);
                    let (xx, r) = (me.line(format!("e {} {} {} {}", last, m, x, x)), refl(me, last, a));
                    me.line(format!("e {} {} {} {}", last, xx, e, r))
                }
                _ => {
                    let (x, e) = (v(me, 2), v(me, 1));
                    let a = objs(me, &[x]);
                    let r = refl(me, g, a);
                    let (a, b) = (objs(me, &[x, x, e]), objs(me, &[x, x, r]));
                    let (a, b) = (abs(me, last, a), abs(me, g, b));
                    let to = me.line(format!("t {} {} {} {}", g, m, x, x));
                    me.line(format!("e {} {} {} {}", g, to, a, b))
                }
            }
        }, 3, with(&[xi, at, beta]));
        let q = self.line(format!("d 1 {} {} {} {} {} {} {}", g, ab, xi, c2, p, yi, i0));
        // |eqv| ≡ |inv| ≡ t
        let (ae, ai) = (abs(self, last, with(&[xi, yi, e])), abs(self, g, with(&[xi, yi, i0])));
        Ok(self.over_map(n, &|me, k, m| {
            let cell = |me: &mut Self| { let (x, y) = (v(me, k - 1), v(me, k - 2)); me.line(format!("t {} {} {} {}", g, m, x, y)) };
            let eq = |me: &mut Self, a: usize, b: usize| { let (c, a, b) = (cell(me), v(me, a), v(me, b)); me.line(format!("e {} {} {} {}", g, c, a, b)) };
            match k {
                0 | 1 => m,
                2 => cell(me),
                3 => cell(me),
                4 => eq(me, 1, 0),
                5 => cell(me),
                6 => eq(me, 2, 0),
                _ => eq(me, 4, 1),
            }
        }, 7, with(&[xi, yi, ae, ai, q, t, i1])))
    }

    fn sg(&mut self, ck: &mut Checker, sc: &Scope, k: SgK, b: BrepId, a: &[TmId]) -> R<usize> {
        match k {
            SgK::ArrL | SgK::ArrK0 | SgK::ArrK1 | SgK::ArrKi | SgK::ArrU(_) | SgK::ArrUB(_) => return self.arrow(ck, sc, k, a),
            _ => {}
        }
        if let Brep::Sig(_, es, _, stars) = ck.st.breps.get(b).clone() {
            if !matches!(k, SgK::Car(_)) && (0..es.len()).any(|j| first_gap(ck, &es, &stars, j)) {
                return Err("a cell u ≡ v between maps in the first gap, which the checker writes without a gap".into());
            }
        }
        let n = ck.sig_entries(b)?.1.len();
        let s = self.sig(ck, sc, b)?;
        let (l, c, mor, witness) = match k {
            SgK::Car(j) | SgK::Up(j) => return Ok(self.line(format!("g {} {}", s, j))),
            SgK::Lift(j) => {
                let xs = self.args(ck, sc, a)?;
                return Ok(self.line(format!("l {} {}{}", s, j, join(&xs))));
            }
            SgK::Nat(c) => ("n", c, true, None),
            SgK::NatB(c) => ("N", c, true, None),
            SgK::NatV(c, w) => ("nv", c, true, Some(w)),
            SgK::NatVB(c, w) => ("Nv", c, true, Some(w)),
            SgK::Unit(c) => ("u", c, false, None),
            SgK::UnitB(c) => ("U", c, false, None),
            _ => unreachable!(),
        };
        let m = ck.sig_comps(b).len();
        let mut vars = |ck: &mut Checker| if mor { Ok(ck.generic_for(b, &a[..n], n, c, witness)?.0) } else { Self::lift_generic(ck, b, &a[..n]) };
        let (c, families) = match witness {
            Some(w) => {
                let vs = vars(ck)?;
                let (displayed, ts) = self.displayed_scope(ck, sc, vs);
                let c = ck.st.open_ty(c, &ts);
                (self.ty(ck, &displayed, c)?, self.motive_families(ck, &displayed, w, &ts)?)
            }
            None => (self.displayed(ck, sc, c, if mor { n + m } else { m }, &mut vars)?, String::new()),
        };
        let xs = self.args(ck, sc, a)?;
        let p = xs[xs.len() - 1];
        Ok(self.line(format!("{} {} {}{} {}{} {}{}", l, s, c, families, n, join(&xs[..n]), p, join(&xs[n..xs.len() - 1]))))
    }

    /// generic h : υ → σ (h : σ → υ for a last signature)
    fn lift_generic(ck: &mut Checker, b: BrepId, s: &[TmId]) -> R<Vec<VarId>> {
        let (last, _) = ck.sig_entries(b)?;
        let up = ck.sig_upsilon(b)?;
        let (from, to) = if last { (s, &up[..]) } else { (&up[..], s) };
        let (mut vs, mut ts) = (vec![], vec![]);
        for j in 0..ck.sig_comps(b).len() {
            let a = ck.sig_mor_ty(b, from, to, &ts, j)?;
            let v = ck.st.fresh_var(&format!("h{}", j), a, Marks::default());
            vs.push(v);
            ts.push(ck.st.var(v));
        }
        Ok(vs)
    }

    fn arrow(&mut self, ck: &mut Checker, sc: &Scope, k: SgK, a: &[TmId]) -> R<usize> {
        // the frame: p, q, r, and before them the ends of the cell c
        let nf = match k {
            SgK::ArrU(_) => a.len() - 5,
            SgK::ArrUB(_) => a.len() - 1,
            _ => a.len(),
        };
        let tr = ck.infer(a[nf - 1])?;
        let gap = self.ty_slots(ck, sc, tr)?.1.ok_or("(arrow): r is a cell between multimaps")?.1;
        let bi = ck.interval()?;
        let lift = ck.st.tm(Tm::Sg(SgK::ArrL, bi, a[..nf].to_vec()));
        let tc = ck.infer(lift)?;
        let tc = self.ty(ck, sc, tc)?;
        let head = format!("{} {}{}", tc, gap, join(&self.args(ck, sc, &a[nf - 3..nf])?));
        match k {
            SgK::ArrL | SgK::ArrK0 | SgK::ArrK1 | SgK::ArrKi => {
                let i = match k { SgK::ArrL => 0, SgK::ArrK0 => 1, SgK::ArrK1 => 2, _ => 3 };
                Ok(self.line(format!("a {} {}", i, head)))
            }
            SgK::ArrU(c) | SgK::ArrUB(c) => {
                let names: Vec<String> = ["c", "k0", "k1", "ki"].iter().map(|s| s.to_string()).collect();
                let vars = if nf == 3 { ck.arrow_generic(a[0], a[1], a[2], &names)? } else { ck.arrow_generic1(&a[..nf], &names)? };
                let c = self.displayed(ck, sc, c, vars.len(), &mut |_| Ok(vars.clone()))?;
                let xs = self.args(ck, sc, &a[nf..])?;
                let l = if matches!(k, SgK::ArrU(_)) { "q" } else { "Q" };
                Ok(self.line(format!("{} {} {} {}{}", l, head, c, xs[xs.len() - 1], join(&xs[..xs.len() - 1]))))
            }
            _ => unreachable!(),
        }
    }

    /// `r l|r i T t`: [t] and [t] ; υ ≡ t; T is the type of t
    fn res(&mut self, ck: &mut Checker, sc: &Scope, k: ResK, a: &[TmId]) -> R<usize> {
        let row = |r: Row| -> R<&'static str> {
            match r { Row::L => Ok("l"), Row::R => Ok("r"), _ => Err("a residual at another row".into()) }
        };
        let t = ck.infer(a[0])?;
        if let ResK::Pt(flip, c) | ResK::PtB(flip, c) = k {
            let q = if flip { |ck: &mut Checker, t, u, y| ck.eqt(t, y, u) } else { |ck: &mut Checker, t, u, y| ck.eqt(t, u, y) };
            let e = q(ck, t, a[0], a[0]);
            let g = self.ty_slots(ck, sc, e)?.1.map_or(0, |s| s.1);
            let y = ck.st.fresh_var("y", t, Marks::default());
            let yt = ck.st.var(y);
            let tc = q(ck, t, a[0], yt);
            let v = ck.st.fresh_var("c", tc, Marks::default());
            let c = self.displayed(ck, sc, c, 2, &mut |_| Ok(vec![y, v]))?;
            let (t, xs) = (self.ty(ck, sc, t)?, self.args(ck, sc, a)?);
            let l = if matches!(k, ResK::Pt(..)) { "d" } else { "D" };
            return Ok(self.line(format!("{} {} {} {} {} {}{}", l, !flip as u8, g, t, xs[0], c, join(&xs[1..]))));
        }
        let (t, x) = (self.ty(ck, sc, t)?, self.tm(ck, sc, a[0])?);
        match k {
            ResK::Pt(..) | ResK::PtB(..) => unreachable!(),
            ResK::Cell(r) => Ok(self.line(format!("r {} 1 {} {}", row(r)?, t, x))),
            ResK::U(r, c) | ResK::UB(r, c) => {
                let vars = ck.res_generic(r, a[0], &["f".into(), "k".into()])?;
                let c = self.displayed(ck, sc, c, vars.len(), &mut |_| Ok(vars.clone()))?;
                let xs = self.args(ck, sc, &a[1..])?;
                let l = if matches!(k, ResK::U(..)) { "z" } else { "Z" };
                Ok(self.line(format!("{} {} {} {} {} {}{}", l, row(r)?, t, x, c, xs[xs.len() - 1], join(&xs[..xs.len() - 1]))))
            }
        }
    }

    fn mm(&mut self, ck: &mut Checker, sc: &Scope, k: Mm, a: &[TmId]) -> R<usize> {
        // ⟨name⟩ X Y: the objects and maps that rocq/Kernel/Core.v names
        let named = |me: &mut Self, ck: &mut Checker, s: &str, x: TmId, y: TmId| -> R<usize> {
            let (x, y) = (me.tm(ck, sc, x)?, me.tm(ck, sc, y)?);
            Ok(me.line(format!("{} {} {}", s, x, y)))
        };
        match k {
            Mm::Tensor => named(self, ck, "tensor", a[0], a[1]),
            Mm::Pair => named(self, ck, "pair", a[0], a[1]),
            Mm::LRes => named(self, ck, "lres", a[0], a[1]),
            Mm::RRes => named(self, ck, "rres", a[1], a[0]),
            Mm::EvL => named(self, ck, "evl", a[0], a[1]),
            Mm::EvR => named(self, ck, "evr", a[0], a[1]),
            Mm::CutC(r @ (Row::L | Row::R)) => {
                let t = ck.infer(a[0])?;
                let (t, x) = (self.ty(ck, sc, t)?, self.tm(ck, sc, a[0])?);
                Ok(self.line(format!("r {} 0 {} {}", if r == Row::L { "l" } else { "r" }, t, x)))
            }
            Mm::Comp => {
                self.comp(ck, sc, a)
            }
            _ => Err(format!("a former that the Rocq kernel does not have ({})", format!("{:?}", k).split('(').next().unwrap())),
        }
    }

    /// f(h⃗) with a cell in one slot and maps in others, as a coherence: its
    /// context is a generic copy of f, the h's and the cell (fresh objects in
    /// every place, so that the context is a pasting one), its type the
    /// composite's, and the given parts are its arguments
    fn beside_head(ck: &mut Checker, a: &[TmId], tys: &[TyId]) -> R<(HeadId, Vec<TmId>)> {
        // a generic copy of a type of maps or cells; `out` fixes the target
        // object of the maps under it
        fn gen(ck: &mut Checker, t: TyId, out: Option<TmId>, g: &mut crate::grpd::Gen, args: &mut Vec<TmId>) -> R<TyId> {
            let star = ck.st.star;
            if let Some((ins, o)) = ck.op_parts(t) {
                let mut gi = vec![];
                for x in ins.iter().copied().chain(std::iter::once(o).filter(|_| out.is_none())) {
                    if matches!(ck.st.tmd(x), Tm::MM(Mm::Lst, _)) || ck.infer(x)? != star {
                        return Err("a cell in a slot beside other maps, with a list among the objects".into());
                    }
                    gi.push(g.v(ck, "X", star));
                    args.push(x);
                }
                let go = match out { Some(z) => z, None => gi.pop().unwrap() };
                return Ok(ck.st.multi(gi, go));
            }
            match ck.st.tyd(t).clone() {
                Ty::Arr(b, x, y) | Ty::Gap(_, b, x, y) => {
                    let gb = gen(ck, b, out, g, args)?;
                    let gx = g.v(ck, "s", gb);
                    args.push(x);
                    let gy = g.v(ck, "t", gb);
                    args.push(y);
                    Ok(match ck.st.tyd(t).clone() {
                        Ty::Gap(k, ..) => ck.st.ty(Ty::Gap(k, gb, gx, gy)),
                        _ => ck.st.arr(gb, gx, gy),
                    })
                }
                _ => Err("a cell in a slot beside other maps, of a type the export does not copy".into()),
            }
        }
        let mut g = crate::grpd::Gen { vs: vec![] };
        let mut args = vec![];
        let tf = gen(ck, tys[0], None, &mut g, &mut args)?;
        let (fins, _) = ck.op_parts(tf).ok_or("a cell in a slot beside other maps: f is not a map")?;
        let gf = g.v(ck, "f", tf);
        args.push(a[0]);
        let mut ga = vec![gf];
        for i in 1..a.len() {
            if ck.is_slot(a[i]) {
                let e = ck.slot(fins[i - 1])?;
                ga.push(e);
            } else {
                let t = gen(ck, tys[i], Some(fins[i - 1]), &mut g, &mut args)?;
                ga.push(g.v(ck, "h", t));
                args.push(a[i]);
            }
        }
        let t = ck.mm(Mm::Comp, ga);
        let ty = ck.infer(t)?;
        let h = ck.gen_head(&g, ty, "beside").map_err(|e| format!("a cell in a slot beside other maps: {}", e))?;
        Ok((h, args))
    }

    /// Planar substitution. An empty slot is no plug
    fn comp(&mut self, ck: &mut Checker, sc: &Scope, a: &[TmId]) -> R<usize> {
        let tys: Vec<TyId> = a.iter().map(|&x| ck.arg_ty(x)).collect::<R<_>>()?;
        let cell = (1..a.len()).find(|&i| ck.op_parts(tys[i]).is_none());
        let f = (self.ty(ck, sc, tys[0])?, self.tm(ck, sc, a[0])?);
        if let Some(p) = cell {
            if (1..a.len()).any(|i| i != p && !ck.is_slot(a[i])) {
                // the composite is a coherence over a generic copy of its
                // parts (S180): the table has no plug of a cell beside maps
                let (h, args) = Self::beside_head(ck, a, &tys)?;
                return self.coh(ck, sc, h, &args);
            }
            let g = (self.ty(ck, sc, tys[p])?, self.tm(ck, sc, a[p])?);
            if let Ok((pt, x, y)) = ck.cell_parts(tys[p], "") {
                if let Some((ins, j)) = ck.op_parts(pt).filter(|(ins, _)| ins.is_empty()) {
                    debug_assert!(ins.is_empty());
                    let (j, e) = (self.tm(ck, sc, j)?, self.args(ck, sc, &[x, y, a[p]])?);
                    let slots = self.ty_slots(ck, sc, tys[0])?.1.unwrap().0;
                    return Ok(self.line(format!("y {} {} {} {}{}", f.0, f.1, slots[p - 1], j, join(&e))));
                }
            }
            let slots = self.ty_slots(ck, sc, tys[0])?.1.unwrap().0;
            return Ok(self.line(format!("x {} {} {} {} {}", slots[p - 1], f.0, f.1, g.0, g.1)));
        }
        let mut s = format!("w {} {}", f.0, f.1);
        for i in 1..a.len() {
            if ck.is_slot(a[i]) {
                s.push_str(" -");
            } else {
                write!(s, " {}/{}", self.ty(ck, sc, tys[i])?, self.tm(ck, sc, a[i])?).unwrap();
            }
        }
        Ok(self.line(s))
    }

    fn item(&mut self, ck: &mut Checker, vs: &[VarId], a: TyId, w: TmId) -> R<String> {
        let given = (vs.to_vec(), a, w);
        let (vs, a, w) = self.open_item(ck, vs, a, w);
        let opened = (vs.clone(), a, w) != given;
        // every key of these tables has the id of a scope, and the scopes of
        // earlier items are seldom met again: keeping them only costs memory
        self.memo.clear();
        self.bound.clear();
        self.sigs.clear();
        let mut data: Vec<_> = ck.grpd_datum.iter().map(|(&v, &(c, d))| (v, c, d)).collect();
        data.sort_unstable();
        let k = self.data.len();
        self.datum = *self.data.entry(data).or_insert(k);
        let mut sc = self.with_gap(Scope::default(), None);
        let mut tys = vec![];
        self.labels = false;
        self.unfolded = opened;
        for &v in &vs {
            self.entry(ck, &mut sc, &mut tys, v, 1, true, &mut vec![])?;
        }
        let (a, w) = (self.ty(ck, &sc, a)?, self.tm(ck, &sc, w)?);
        Ok(format!("{} {}{}", w, a, join(&tys)))
    }

    pub fn check(&mut self, ck: &mut Checker, label: &str, vs: &[VarId], a: TyId, w: TmId) {
        match self.item(ck, vs, a, w) {
            Ok(s) => {
                writeln!(self.out, "K {} {}", label, s).unwrap();
                self.accepted += 1;
            }
            Err(e) => self.skip(label, e),
        }
    }

    /// A coherence, over its own context
    pub fn head(&mut self, ck: &mut Checker, name: &str, h: HeadId, accepted: bool) {
        // what is left of a coherence after its cells of type ≡ are contracted.
        // The checker reads the side condition there, and writes a type t ≡ u
        // as t → u; the coherence itself is an item
        if accepted && name.ends_with('₀') && ck.st.mixed.values().any(|m| m.0 == h) {
            return;
        }
        let hd = ck.st.heads.get(h).clone();
        let (mut vs, mut ts) = (vec![], vec![]);
        for (i, e) in ck.st.ctxs.get(hd.ctx).clone().iter().enumerate() {
            let t = ck.st.inst_ty(e.ty, &ts);
            let v = ck.st.fresh_var(&format!("x{}", i), t, e.marks);
            vs.push(v);
            ts.push(ck.st.var(v));
        }
        let a = ck.st.inst_ty(hd.ty, &ts);
        let t = ck.st.tm(Tm::Coh(h, ts));
        let label = format!("coherence:{}", name.replace(' ', "_"));
        if accepted {
            self.check(ck, &label, &vs, a, t);
        } else {
            self.reject(ck, &label, &vs, a, t);
        }
    }

    /// An item that the checker refuses. With labels in the context the
    /// refusal can be about a label, and the Rocq kernel has none
    pub fn reject(&mut self, ck: &mut Checker, label: &str, vs: &[VarId], a: TyId, w: TmId) {
        if vs.iter().any(|&v| !ck.st.vars[v as usize].marks.is_empty()) {
            return self.skip(label, "a refused item with labels".into());
        }
        match self.item(ck, vs, a, w) {
            Ok(_) if self.labels => self.skip(label, "a refused item with labels".into()),
            // the refusal can be about what the definition hides
            Ok(_) if self.unfolded => self.skip(label, "a refused item with an opaque definition".into()),
            Ok(s) => {
                writeln!(self.out, "R {} {}", label, s).unwrap();
                self.refused += 1;
            }
            Err(e) => self.skip(label, format!("a refused item: {}", e)),
        }
    }

    fn skip(&mut self, label: &str, why: String) {
        *self.skipped.entry(why.clone()).or_default() += 1;
        self.skipped_items.push((label.to_string(), why));
    }
}
