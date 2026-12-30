//! The surface relation ≈ (spec Q0.3, notes/surface-faithfulness.md §1),
//! decided by the normal form (NF′) of `rocq/Surface/NormalForm.v` (at commit ead440351), ported
//! here verbatim (`nf_equal`: words equal by (A), (U), (D₀) have literally
//! equal normal forms; `equal_iff_nf`: typed words with one normal form are
//! equal). The algorithm is notes/surface-decision-procedure.md.
//!
//! A kernel term is read as a word over atoms:
//! * a variable is an atom;
//! * an operation-case head whose pasting context is *linear* (each
//!   composite along dimension d has at most one factor above d + 1) is the
//!   word of its pasting, with the words of its arguments put in: comp,
//!   comp3, vcomp, the whiskers, and every unbiased composite of that shape;
//! * a coherence-case head whose generic ends have one normal form over its
//!   own context (clause (ii), decided before σ) is the identity on its
//!   source;
//! * every other term is an atom: a non-linear composite (a horizontal
//!   composite of two 2-cells), a coherence with different generic ends
//!   (an interchanger), a former, an opaque name. An atom is compared by its
//!   head literally and by the normal forms of its arguments (congruence).
//!   An opaque name is an atom with its arguments: it is never unfolded for
//!   the comparison, and its body's normal form is never computed.
//!
//! Gate (pragma `-- kcheck: surface`): the inserter (insert.rs) closes a
//! gap u ⇝ u′ only when u ≈ u′. A gap that the kernel would close but ≈
//! does not (an interchanger, a cell between different atoms) is reported.

use crate::check::Checker;
use crate::syntax::*;
use crate::fxmap::{HashMap, New};
use std::rc::Rc;

type R<T> = Result<T, String>;
pub type Atom = u32;

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum AtomKey {
    Var(VarId),
    /// a generic entry of a head's context (for clause (ii))
    Gen(HeadId, u32),
    /// a head that is not a word, with the normal forms of its arguments
    Coh(HeadId, Vec<Val>),
    /// an opaque definition, by name, with its arguments' normal forms
    Opq(OpqId, Vec<Val>),
    /// a former or a planar substitution: the node without its arguments, and
    /// their normal forms. What stands in the node itself (a signature, a
    /// displayed type) is compared literally
    Node(Tm, Vec<Val>),
    /// any other term, literally
    Lit(TmId),
}

// ---------------------------------------------------------------------
// NF′, ported from rocq/Surface/NormalForm.v

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Block {
    At(Vec<Block>, Atom, Vec<Block>),
    Whisker(u32, Vec<Block>, Vec<Block>, Vec<Block>),
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Val {
    Pt(Atom),
    Word(u32, Vec<Block>),
    Unit(Box<Val>),
}

pub fn vdim(v: &Val) -> u32 {
    match v {
        Val::Pt(_) => 0,
        Val::Word(n, _) => *n,
        Val::Unit(v) => 1 + vdim(v),
    }
}

fn app(s: &[Block], t: &[Block]) -> Vec<Block> {
    let mut r = s.to_vec();
    r.extend_from_slice(t);
    r
}

fn before(u: &[Block], s: &[Block]) -> Vec<Block> {
    s.iter().map(|b| before_block(u, b)).collect()
}
fn before_block(u: &[Block], b: &Block) -> Block {
    match b {
        Block::At(u2, x, v) => Block::At(app(u, u2), *x, v.clone()),
        Block::Whisker(j, l, n, r) => Block::Whisker(*j, before(u, l), before(u, n), before(u, r)),
    }
}
fn after(u: &[Block], s: &[Block]) -> Vec<Block> {
    s.iter().map(|b| after_block(u, b)).collect()
}
fn after_block(u: &[Block], b: &Block) -> Block {
    match b {
        Block::At(u2, x, v) => Block::At(u2.clone(), *x, app(v, u)),
        Block::Whisker(j, l, n, r) => Block::Whisker(*j, after(u, l), after(u, n), after(u, r)),
    }
}

fn left_whisker(j: u32, a: &[Block], s: &[Block]) -> Vec<Block> {
    if let [Block::Whisker(i, l, n, r)] = s {
        if *i == j {
            return vec![Block::Whisker(j, app(a, l), n.clone(), r.clone())];
        }
    }
    vec![Block::Whisker(j, a.to_vec(), s.to_vec(), vec![])]
}
fn right_whisker(j: u32, a: &[Block], s: &[Block]) -> Vec<Block> {
    if let [Block::Whisker(i, l, n, r)] = s {
        if *i == j {
            return vec![Block::Whisker(j, l.clone(), n.clone(), app(r, a))];
        }
    }
    vec![Block::Whisker(j, vec![], s.to_vec(), a.to_vec())]
}
fn join_left(p: u32, s: &[Block], t: &[Block]) -> Vec<Block> {
    if p == 1 { before(s, t) } else { left_whisker(p, s, t) }
}
fn join_right(p: u32, s: &[Block], t: &[Block]) -> Vec<Block> {
    if p == 1 { after(s, t) } else { right_whisker(p, s, t) }
}
fn join(p: u32, s: &[Block], q: u32, t: &[Block]) -> Val {
    if p == q {
        Val::Word(p, app(s, t))
    } else if p < q {
        Val::Word(q, join_left(p, s, t))
    } else {
        Val::Word(p, join_right(q, t, s))
    }
}
fn cmp_word(a: &Val, b: &Val) -> Val {
    match b {
        Val::Unit(e) => {
            if vdim(b) <= vdim(a) { a.clone() } else { Val::Unit(Box::new(cmp_word(a, e))) }
        }
        Val::Word(q, t) => match a {
            Val::Word(p, s) => join(*p, s, *q, t),
            _ => a.clone(),
        },
        Val::Pt(_) => a.clone(),
    }
}
/// The composite of two values, along min(dim a, dim b) − 1.
pub fn cmp(a: &Val, b: &Val) -> Val {
    match a {
        Val::Unit(e) => {
            if vdim(a) <= vdim(b) { b.clone() } else { Val::Unit(Box::new(cmp(e, b))) }
        }
        _ => cmp_word(a, b),
    }
}
pub fn leaf(x: Atom, d: u32) -> Val {
    if d == 0 { Val::Pt(x) } else { Val::Word(d, vec![Block::At(vec![], x, vec![])]) }
}

// ---------------------------------------------------------------------

#[derive(Default)]
pub struct ApproxState {
    pub atoms: HashMap<AtomKey, Atom>,
    pub memo: HashMap<TmId, Val>,
    /// clause (ii) for a head: its generic ends have one normal form
    pub triv: HashMap<HeadId, bool>,
    /// the head's pasting read as a word: the expression tree, or None
    pub linear: HashMap<HeadId, Option<Expr>>,
    pub refused: usize,
    pub closed: usize,
    /// the atoms by number
    keys: Vec<AtomKey>,
    /// the value of a let: its body and the arguments of its parameters
    pub(crate) insts: HashMap<TmId, (TmId, Rc<HashMap<VarId, TmId>>)>,
}

/// An expression over the positions of a head's context.
#[derive(Clone, Debug)]
pub enum Expr {
    Pos(usize),
    Comp(Box<Expr>, Box<Expr>),
}

impl Checker {
    fn ax_atom(&mut self, k: AtomKey) -> Atom {
        if let Some(&a) = self.ax.atoms.get(&k) {
            return a;
        }
        let n = self.ax.keys.len() as Atom;
        self.ax.keys.push(k.clone());
        self.ax.atoms.insert(k, n);
        n
    }

    /// The normal form of a let's body b at arguments sol, from that of b at
    /// its parameters (surface-decision-procedure.md §1.2)
    fn ax_let(&mut self, b: TmId, sol: &HashMap<VarId, TmId>) -> R<Val> {
        let v = self.ax_nf(b)?;
        self.ax_put(&v, sol, &mut HashMap::new())
    }

    fn ax_put(&mut self, v: &Val, sol: &HashMap<VarId, TmId>, memo: &mut HashMap<Atom, Val>) -> R<Val> {
        match v {
            Val::Pt(x) => self.ax_put_atom(*x, 0, sol, memo),
            Val::Unit(v) => Ok(Val::Unit(Box::new(self.ax_put(v, sol, memo)?))),
            Val::Word(d, bs) => self.ax_put_word(*d, bs, sol, memo),
        }
    }

    fn ax_put_word(&mut self, d: u32, bs: &[Block], sol: &HashMap<VarId, TmId>, memo: &mut HashMap<Atom, Val>) -> R<Val> {
        let mut r: Option<Val> = None;
        for b in bs {
            // a block is its middle with a word before and a word after it
            let (j, l, m, u) = match b {
                Block::At(l, x, u) => (1, l, self.ax_put_atom(*x, d, sol, memo)?, u),
                Block::Whisker(j, l, n, u) => (*j, l, self.ax_put_word(d, n, sol, memo)?, u),
            };
            let mut m = m;
            if !l.is_empty() {
                m = cmp(&self.ax_put_word(j, l, sol, memo)?, &m);
            }
            if !u.is_empty() {
                m = cmp(&m, &self.ax_put_word(j, u, sol, memo)?);
            }
            r = Some(match r {
                None => m,
                Some(r) => cmp(&r, &m),
            });
        }
        r.ok_or_else(|| "an empty word".into())
    }

    fn ax_put_atom(&mut self, x: Atom, d: u32, sol: &HashMap<VarId, TmId>, memo: &mut HashMap<Atom, Val>) -> R<Val> {
        if let Some(v) = memo.get(&x) {
            return Ok(v.clone());
        }
        let v = match self.ax.keys[x as usize].clone() {
            AtomKey::Var(p) => match sol.get(&p) {
                Some(&t) => self.ax_nf(t)?,
                None => leaf(x, d),
            },
            AtomKey::Gen(..) => leaf(x, d),
            AtomKey::Coh(h, a) => {
                let a = a.iter().map(|v| self.ax_put(v, sol, memo)).collect::<R<Vec<_>>>()?;
                self.ax_head(h, a)?
            }
            AtomKey::Opq(o, a) => {
                let a = a.iter().map(|v| self.ax_put(v, sol, memo)).collect::<R<Vec<_>>>()?;
                leaf(self.ax_atom(AtomKey::Opq(o, a)), d)
            }
            AtomKey::Node(n, a) => {
                let a = a.iter().map(|v| self.ax_put(v, sol, memo)).collect::<R<Vec<_>>>()?;
                // the signature and the displayed type in the node
                let n = if matches!(n, Tm::Sg(..) | Tm::Res(..)) {
                    let t = self.st.tm(n);
                    let t = self.st.subst_tm_kept(t, sol);
                    self.st.tmd(t).clone()
                } else { n };
                leaf(self.ax_atom(AtomKey::Node(n, a)), d)
            }
            AtomKey::Lit(t) => {
                let t = self.st.subst_tm_kept(t, sol);
                self.ax_nf(t)?
            }
        };
        memo.insert(x, v.clone());
        Ok(v)
    }

    /// The normal form of a term (closed in the item's context).
    pub fn ax_nf(&mut self, t: TmId) -> R<Val> {
        if let Some(v) = self.ax.memo.get(&t) {
            return Ok(v.clone());
        }
        if let Some((b, sol)) = self.ax.insts.get(&t).cloned() {
            let v = self.ax_let(b, &sol)?;
            #[cfg(debug_assertions)]
            {
                // the same as from the term itself
                self.ax.insts.remove(&t);
                assert!(self.ax_nf(t)? == v, "the normal form of a let differs from that of its instance");
            }
            self.ax.memo.insert(t, v.clone());
            return Ok(v);
        }
        let v = match self.st.tmd(t).clone() {
            Tm::Var(x) => {
                let ty = self.infer(t)?;
                let d = self.st.ty_dim(ty);
                let a = self.ax_atom(AtomKey::Var(x));
                leaf(a, d)
            }
            Tm::Coh(h, sig) => {
                let mut args = vec![];
                for &s in &sig {
                    args.push(self.ax_nf(s)?);
                }
                self.ax_head(h, args)?
            }
            Tm::Opq(o, sig) => {
                let mut args = vec![];
                for &s in &sig {
                    args.push(self.ax_nf(s)?);
                }
                let ty = self.infer(t)?;
                let d = self.st.ty_dim(ty);
                let a = self.ax_atom(AtomKey::Opq(o, args));
                leaf(a, d)
            }
            n @ (Tm::Sg(..) | Tm::MM(..) | Tm::Res(..) | Tm::Des(..)) => {
                let (node, sig) = match n {
                    Tm::Sg(k, b, a) => (Tm::Sg(k, b, vec![]), a),
                    Tm::MM(k, a) => (Tm::MM(k, vec![]), a),
                    Tm::Res(k, a) => (Tm::Res(k, vec![]), a),
                    Tm::Des(k, x) => (Tm::Des(k, 0), vec![x]),
                    _ => unreachable!(),
                };
                let args = sig.iter().map(|&s| self.ax_nf(s)).collect::<R<Vec<_>>>()?;
                // an empty place has no type of its own; it stands among arguments
                let d = if matches!(node, Tm::MM(Mm::Slot, _)) { 1 } else {
                    let ty = self.infer(t)?;
                    self.st.ty_dim(ty)
                };
                let a = self.ax_atom(AtomKey::Node(node, args));
                leaf(a, d)
            }
            _ => {
                let ty = self.infer(t)?;
                let d = self.st.ty_dim(ty);
                let a = self.ax_atom(AtomKey::Lit(t));
                leaf(a, d)
            }
        };
        self.ax.memo.insert(t, v.clone());
        Ok(v)
    }

    /// The normal form of a term over a head's own context, with the
    /// entries as generic atoms (for clause (ii), before σ).
    fn ax_nf_gen(&mut self, h: HeadId, t: TmId, dims: &[u32]) -> R<Val> {
        match self.st.tmd(t).clone() {
            Tm::Lvl(i) => {
                let a = self.ax_atom(AtomKey::Gen(h, i));
                Ok(leaf(a, dims[i as usize]))
            }
            Tm::Coh(h2, sig) => {
                let mut args = vec![];
                for &s in &sig {
                    args.push(self.ax_nf_gen(h, s, dims)?);
                }
                self.ax_head(h2, args)
            }
            _ => Err("a coherence type mentions a term that is not a coherence".into()),
        }
    }

    /// coh_h[σ] from the normal forms of σ.
    fn ax_head(&mut self, h: HeadId, args: Vec<Val>) -> R<Val> {
        let hd = self.st.heads.get(h).clone();
        let es = self.st.ctxs.get(hd.ctx).clone();
        let dims: Vec<u32> = es.iter().map(|e| self.st.ty_dim(e.ty)).collect();
        let dp = dims.iter().copied().max().unwrap_or(0);
        let da = self.st.ty_dim(hd.ty);
        let atom = |me: &mut Self, args: Vec<Val>| -> Val {
            let a = me.ax_atom(AtomKey::Coh(h, args));
            leaf(a, da)
        };
        if da > dp {
            // coherence case: clause (ii) on the generic type
            let triv = match self.ax.triv.get(&h) {
                Some(b) => *b,
                None => {
                    let b = match self.st.tyd(hd.ty).clone() {
                        Ty::Arr(_, s, u) | Ty::Eqv(_, s, u) => {
                            let ns = self.ax_nf_gen(h, s, &dims);
                            let nu = self.ax_nf_gen(h, u, &dims);
                            // over ≡ entries the ends must agree after the
                            // contraction too (surface-decision-procedure.md §2)
                            matches!((ns, nu), (Ok(a), Ok(b)) if a == b) && (!self.is_mixed_head(h) || self.ax_triv_contracted(h))
                        }
                        _ => false,
                    };
                    self.ax.triv.insert(h, b);
                    b
                }
            };
            if !triv {
                return Ok(atom(self, args));
            }
            let (Ty::Arr(_, s, _) | Ty::Eqv(_, s, _)) = self.st.tyd(hd.ty).clone() else { unreachable!() };
            let src = self.ax_inst(s, &args, &dims)?;
            return Ok(Val::Unit(Box::new(src)));
        }
        let ex = match self.ax.linear.get(&h) {
            Some(e) => e.clone(),
            None => {
                let e = self.ax_linear(h, &dims);
                self.ax.linear.insert(h, e.clone());
                e
            }
        };
        match ex {
            Some(e) => Ok(eval(&e, &args)),
            None => Ok(atom(self, args)),
        }
    }

    /// A term over a head's context (level form) with σ's normal forms put in.
    fn ax_inst(&mut self, t: TmId, args: &[Val], dims: &[u32]) -> R<Val> {
        match self.st.tmd(t).clone() {
            Tm::Lvl(i) => Ok(args[i as usize].clone()),
            Tm::Coh(h2, sig) => {
                let mut a2 = vec![];
                for &s in &sig {
                    a2.push(self.ax_inst(s, args, dims)?);
                }
                self.ax_head(h2, a2)
            }
            _ => Err("a coherence type mentions a term that is not a coherence".into()),
        }
    }

    /// The pasting of an operation-case head as an expression in the
    /// composite of `NormalForm.v` (along min(dim) − 1), or None if a
    /// composite along d has two factors above d + 1 (not a word).
    fn ax_linear(&mut self, h: HeadId, dims: &[u32]) -> Option<Expr> {
        let hd = self.st.heads.get(h).clone();
        let es = self.st.ctxs.get(hd.ctx).clone();
        let mut bnd: Vec<Option<(usize, usize)>> = vec![None; es.len()];
        let mut eqv = false;
        for (i, e) in es.iter().enumerate() {
            // a cell of type ≡ is read through its arrow (§2.1)
            eqv |= matches!(self.st.tyd(e.ty), Ty::Eqv(..));
            if let Ty::Arr(_, s, u) | Ty::Eqv(_, s, u) = self.st.tyv(e.ty) {
                match (self.st.tmd(s).clone(), self.st.tmd(u).clone()) {
                    (Tm::Lvl(a), Tm::Lvl(b)) => bnd[i] = Some((a as usize, b as usize)),
                    _ => return None,
                }
            }
        }
        let all: Vec<usize> = (0..es.len()).collect();
        let e = lin(&all, 0, dims, &bnd).map(|(e, _)| e)?;
        if eqv {
            // over ≡ entries the type is not fixed by the context: c⁻¹ and
            // the moves of a cell along ≡ are no composites. The head is the
            // word only if its ends are the source and target composites
            let (Ty::Arr(_, s, u) | Ty::Eqv(_, s, u)) = self.st.tyd(hd.ty).clone() else { return None };
            let top = dims.iter().copied().max()?;
            for (t, src) in [(s, true), (u, false)] {
                let gone: Vec<usize> = (0..es.len()).filter(|&i| dims[i] == top).filter_map(|i| bnd[i].map(|b| if src { b.1 } else { b.0 })).collect();
                let part: Vec<usize> = all.iter().copied().filter(|i| dims[*i] < top && !gone.contains(i)).collect();
                let (e, _) = lin(&part, 0, dims, &bnd)?;
                let gens: Vec<Val> = (0..es.len()).map(|i| leaf(self.ax_atom(AtomKey::Gen(h, i as u32)), dims[i])).collect();
                if self.ax_nf_gen(h, t, dims).ok()? != eval(&e, &gens) {
                    return None;
                }
            }
        }
        Some(e)
    }

    /// Clause (ii) after the contraction of the ≡ entries
    fn ax_triv_contracted(&mut self, h: HeadId) -> bool {
        let Ok(c) = self.contract_head(h) else { return false };
        let hd = self.st.heads.get(c.h0).clone();
        let dims: Vec<u32> = self.st.ctxs.get(hd.ctx).clone().iter().map(|e| self.st.ty_dim(e.ty)).collect();
        let (Ty::Arr(_, s, u) | Ty::Eqv(_, s, u)) = self.st.tyd(hd.ty).clone() else { return false };
        matches!((self.ax_nf_gen(c.h0, s, &dims), self.ax_nf_gen(c.h0, u, &dims)), (Ok(a), Ok(b)) if a == b)
    }

    /// Is the coherence an identity in the normal form (clause (ii))? None if
    /// its type has terms that the normal form does not read
    pub(crate) fn ax_trivial(&mut self, h: HeadId) -> Option<bool> {
        let hd = self.st.heads.get(h).clone();
        let dims: Vec<u32> = self.st.ctxs.get(hd.ctx).clone().iter().map(|e| self.st.ty_dim(e.ty)).collect();
        let (Ty::Arr(_, s, u) | Ty::Eqv(_, s, u)) = self.st.tyd(hd.ty).clone() else { return None };
        let (a, b) = (self.ax_nf_gen(h, s, &dims).ok()?, self.ax_nf_gen(h, u, &dims).ok()?);
        Some(a == b && (!self.is_mixed_head(h) || self.ax_triv_contracted(h)))
    }

    /// The gate: u ≈ u′.
    pub fn ax_eq(&mut self, u: TmId, u2: TmId) -> R<bool> {
        Ok(u == u2 || self.ax_nf(u)? == self.ax_nf(u2)?)
    }

    pub fn ax_show(&self, v: &Val) -> String {
        let at = |a: &Atom| -> String {
            match self.ax.keys.get(*a as usize) {
                Some(AtomKey::Var(x)) => self.st.vars[*x as usize].name.clone(),
                Some(AtomKey::Gen(_, i)) => format!("#{}", i),
                Some(AtomKey::Coh(h, _)) => format!("[{}…]", self.st.head_names.get(h).cloned().unwrap_or("coh".into())),
                Some(AtomKey::Opq(o, _)) => format!("[{}…]", self.st.opqs[*o as usize].name),
                Some(AtomKey::Node(n, _)) => match n {
                    Tm::Sg(SgK::Car(j), b, _) => format!("[car{} B{}]", j, b),
                    Tm::Sg(SgK::Up(j), b, _) => format!("[υ{} B{}]", j, b),
                    Tm::Sg(SgK::Lift(j), b, _) => format!("[lift{} B{}…]", j, b),
                    Tm::MM(Mm::Comp, _) => "[mcomp…]".into(),
                    _ => "[former…]".into(),
                },
                Some(AtomKey::Lit(t)) => format!("[{}]", self.pp(*t)),
                None => "?".into(),
            }
        };
        fn seq(s: &[Block], at: &dyn Fn(&Atom) -> String) -> String {
            s.iter().map(|b| blk(b, at)).collect::<Vec<_>>().join(" · ")
        }
        fn blk(b: &Block, at: &dyn Fn(&Atom) -> String) -> String {
            match b {
                Block::At(u, x, v) => {
                    let mut p = vec![];
                    if !u.is_empty() { p.push(seq(u, at)); }
                    p.push(at(x));
                    if !v.is_empty() { p.push(seq(v, at)); }
                    p.join(";")
                }
                Block::Whisker(j, l, n, r) => format!("({} ◁{} ({}) ▷{} {})", seq(l, at), j, seq(n, at), j, seq(r, at)),
            }
        }
        fn val(v: &Val, at: &dyn Fn(&Atom) -> String) -> String {
            match v {
                Val::Pt(a) => at(a),
                Val::Word(_, s) => seq(s, at),
                Val::Unit(v) => format!("1({})", val(v, at)),
            }
        }
        val(v, &at)
    }
}

fn eval(e: &Expr, args: &[Val]) -> Val {
    match e {
        Expr::Pos(i) => args[*i].clone(),
        Expr::Comp(a, b) => cmp(&eval(a, args), &eval(b, args)),
    }
}

/// The composite of the positions `pos` at level d, as an expression, with
/// its dimension; None if it is not a word.
fn lin(pos: &[usize], d: u32, dims: &[u32], bnd: &[Option<(usize, usize)>]) -> Option<(Expr, u32)> {
    let objs: Vec<usize> = pos.iter().copied().filter(|&p| dims[p] == d).collect();
    if objs.is_empty() {
        return None;
    }
    if objs.len() == 1 {
        let hi: Vec<usize> = pos.iter().copied().filter(|&p| dims[p] > d).collect();
        if hi.is_empty() {
            return Some((Expr::Pos(objs[0]), d));
        }
        return None;
    }
    let bd = |mut p: usize| -> Option<(usize, usize)> {
        while dims[p] > d + 1 {
            p = bnd[p]?.0;
        }
        bnd[p]
    };
    let mut acc: Option<(Expr, u32)> = None;
    for w in objs.windows(2) {
        let sub: Vec<usize> = pos.iter().copied().filter(|&p| dims[p] > d && bd(p) == Some((w[0], w[1]))).collect();
        let piece = lin(&sub, d + 1, dims, bnd)?;
        acc = Some(match acc {
            None => piece,
            Some((a, da)) => {
                // the composite of NormalForm.v is along min − 1; here it must be d
                if da.min(piece.1) != d + 1 {
                    return None;
                }
                (Expr::Comp(Box::new(a), Box::new(piece.0)), da.max(piece.1))
            }
        });
    }
    acc
}
