//! Kernel syntax, hash-consed into an arena.
//!
//! Every type and term is interned: structurally equal nodes get the same id,
//! so syntactic equality (the kernel's only equality, spec §1.1) is id
//! equality, and every subterm is stored once (DAG sharing).
//!
//! Three classes of variables:
//! * `Var(v)`: a free variable with a globally unique id and a fixed type;
//! * `Lvl(i)`: entry i of a closed context (a coherence head's pasting
//!   context, a limit's diagram context), de Bruijn level;
//! * `BVar(d, j)`: entry j of the BREP binder d levels out (locally nameless,
//!   spec §1.1 "Binders").

use crate::fxmap::{HashMap, New};
use std::rc::Rc;

pub type TmId = u32;
pub type TyId = u32;
pub type HeadId = u32;
pub type CtxId = u32;
pub type BrepId = u32;
pub type VarId = u32;
pub type OpqId = u32;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Marks {
    pub inv: bool,
    pub ps: bool,
    /// greatest p with linv_p (u32::MAX: every p)
    pub linv: Option<u32>,
    /// least k with grpd_k
    pub grpd: Option<u32>,
    /// least n with trunc n
    pub trunc: Option<i32>,
}

impl Marks {
    pub fn is_empty(&self) -> bool {
        *self == Marks::default()
    }
    /// Close an object marking under the entailments of spec §3.2.
    pub fn close_obj(mut self) -> Marks {
        if let Some(n) = self.trunc {
            let k = if n + 1 < 1 { 1 } else { (n + 1) as u32 };
            self.grpd = Some(self.grpd.map_or(k, |g| g.min(k)));
        }
        // grpd_1 ⇒ linv_p for every p
        if self.grpd.map_or(false, |g| g <= 1) {
            self.linv = Some(u32::MAX);
        }
        self
    }
    /// Does `self` (closed) entail every atom of `req`?
    pub fn entails_obj(&self, req: &Marks) -> bool {
        let s = self.close_obj();
        req.linv.map_or(true, |p| s.linv.map_or(false, |q| p <= q))
            && req.grpd.map_or(true, |k| s.grpd.map_or(false, |g| g <= k))
            // the decision only: every use of a trunc entry asks
            // `trunc_witness` for the filler term (S94)
            && req.trunc.map_or(true, |n| s.trunc.map_or(false, |m| m <= n))
    }
    /// Meet of two closed object markings (what holds of both).
    pub fn meet_obj(a: Marks, b: Marks) -> Marks {
        let a = a.close_obj();
        let b = b.close_obj();
        Marks {
            inv: false,
            ps: false,
            linv: match (a.linv, b.linv) {
                (Some(x), Some(y)) => Some(x.min(y)),
                _ => None,
            },
            grpd: match (a.grpd, b.grpd) {
                (Some(x), Some(y)) => Some(x.max(y)),
                _ => None,
            },
            trunc: match (a.trunc, b.trunc) {
                (Some(x), Some(y)) => Some(x.max(y)),
                _ => None,
            },
        }
    }
    /// Former clauses read `linv_p` only through `grpd_1` (spec §3.2).
    pub fn without_linv(&self) -> Marks {
        Marks { linv: None, ..*self }
    }
    pub fn obj_part(&self) -> Marks {
        Marks { inv: false, ps: false, ..*self }
    }
    pub fn show(&self) -> String {
        let mut v = vec![];
        if self.inv { v.push("inv".to_string()) }
        if self.ps { v.push("ps".to_string()) }
        if let Some(p) = self.linv { v.push(if p == u32::MAX { "linv ∞".to_string() } else { format!("linv {}", p) }) }
        if let Some(k) = self.grpd { v.push(format!("grpd {}", k)) }
        if let Some(n) = self.trunc { v.push(format!("trunc {}", n)) }
        v.join(", ")
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Ty {
    Star,
    Arr(TyId, TmId, TmId),
    /// Chapter 8's multimap type (X₁, …, Xₙ ▸ Z), n ≠ 1 (a unary multimap
    /// is an ordinary map X → Z; `Store::multi` normalizes). A cell over it
    /// (`Arr` with this base) has its time slot in the rightmost gap.
    Multi(Vec<TmId>, TmId),
    /// S101 (experimental, `--eqv`): t ≡_B u, the type of invertible cells
    /// (notes/kernel-without-marks.md §1.1). B is any type.
    Eqv(TyId, TmId, TmId),
    /// An arrow s →_g t between multimaps s, t of the type B = (X₁, …, Xₙ ▸ Z)
    /// standing in the inner gap g < n: after the first g inputs (sheet §5,
    /// Gaps). The last gap g = n is `Arr`. Cells over it stand in the same gap.
    Gap(u32, TyId, TmId, TmId),
}

/// The rows of chapter 8 §8.3 that the checker implements (n = 0 goals).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Row {
    /// left evaluation: (Φ ▸ A\C) against (A, Φ ▸ C)
    L,
    /// right evaluation: (Φ ▸ C/A) against (Φ, A ▸ C)
    R,
    /// pair at slot i: (L, U⊗V, R ▸ Z) against (L, U, V, R ▸ Z)
    Pair(u32),
    /// unit at slot i: (L, ⊤, R ▸ Z) against (L, R ▸ Z)
    Unit(u32),
}

/// Chapter 8's formers (multimaps), all in one node kind.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Mm {
    /// objects: A ⊗ B, A\C, C/A (args [A, B], [A, C], [C, A])
    Tensor,
    LRes,
    RRes,
    /// corollas: m_{U,V} [U, V]; e^ℓ_{A,C} [A, C]; e^r_{A,C} [A, C]; tt []
    Pair,
    EvL,
    EvR,
    Tt,
    /// planar substitution f ∘ (g₁, …, gₙ): args [f, g₁, …, gₙ], where gᵢ may
    /// be an empty slot
    Comp,
    /// an empty slot of `Comp`, args [X]: the input X of f is left alone. The
    /// identity 1_X in the slot is another term, joined to this one by a
    /// unit law (sheet §§1, 5)
    Slot,
    /// S77(p): an input list ⟪W₁, …, W_k⟫ (k ≠ 1) as the apex of Λ and β
    /// over an initial model (spec §9.3 E1); not an object elsewhere
    Lst,
    /// the goals of (GB-cut_{ρ,0}) at a ball b: c (args [b]) and ε (args [b])
    CutC(Row),
    CutE(Row),
}

/// Provenance of a truncation witness (spec §9.1 after S74), computed from
/// the object by `Checker::trunc_kind`; a label for reports, not checked.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TrK {
    /// the telescope parameter of a coherence head's own context variable
    Hyp,
    /// (T-cum) from a lower declared level: the J-replacement of
    /// `trunc-definable.md` §3. The atom stays only when no cumulativity
    /// lemma is registered for a level (`-- kcheck: trunc-cum`, K24); with
    /// one, the producer builds the witness from the declared filler
    Cum,
    /// (T-lim): a lemma whose witness `grpd-locality.md` §9.2 constructs
    /// (sketch; not built by this checker)
    Lim,
}

/// FULL and SUB (spec §6.8, §6.9): the comprehension formers.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Cmp {
    /// Full(L; x. c ms): args [L], body c under one binder (x : ⊤ → L is
    /// BVar(depth, 0))
    Full(Marks),
    /// ι : F → L, args [F]
    Iota,
    /// ⟨h⟩, args [F, h]: h a map W → L (or, for FULL, a 2-cell between
    /// such maps: ι is full on cells)
    Uni,
    /// ε_h : ι ∘ ⟨h⟩ ⇒ h (true: ε⁻_h), args [F, h]
    Eps(bool),
    /// η_f : ⟨ι ∘ f⟩ ⇒ f (true: η⁻_f), args [F, f]. Not a kernel rule
    /// since S83 (spec §6.8): η is the lift of ε_{ι∘f}, η⁻ is (DES)'s; the
    /// kernel refuses this node, the elaborator builds the derived term
    /// (FULL-lift), (SUB-lift): ᾱ : u ⇒ u′ for parallel maps u, u′ : W → F
    /// and α : ι·u ⇒ ι·u′; args [F, u, u′, α]
    Lift,
    /// its comparison E_α : ι·ᾱ ⇛ α, inv; args [F, u, u′, α]
    LiftE,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum EvK {
    Bang,
    Intro,
    Can,
    DInv,
    DLam,
    DRho,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum DesKind {
    L,
    R,
    Lam,
    Rho,
    /// the two entries of Inv(t) for a former whose rebuild is pending:
    /// c⟨t⟩ : u ≡ v and d⟨t⟩ : |c⟨t⟩| ≡ t, read off its label
    GivC,
    GivD,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Tm {
    Var(VarId),
    Lvl(u32),
    BVar(u32, u32),
    Coh(HeadId, Vec<TmId>),
    Des(DesKind, TmId),
    /// Evidence (spec §3.7, ledger S85): Ev(t, k, a) is t, with evidence
    /// that t is inv. Its type is t's; it is inv. The evidence's parts are
    /// terms: Bang []; Intro [s, s′, Ev(l, e_l), Ev(r, e_r)] (inv-intro,
    /// l : s ; t ⇛ 1, r : t ; s′ ⇛ 1); Can [a_i or Ev(a_i, e_i)] for t a
    /// coherence application with arguments a_i (arguments upgraded by
    /// evidence, fed to §3.3); DInv/DLam/DRho [Ev(x, e)] for t = linv(e) or
    /// rinv(e), λ(e), ρ(e) of the evidenced cell x. Types never contain Ev:
    /// a substitution into a head's type uses its arguments with Ev removed.
    Ev(TmId, EvK, Vec<TmId>),
    /// chapter 8 (multimaps)
    MM(Mm, Vec<TmId>),
    /// FULL and SUB: (former, arguments, body under one binder)
    Cm(Cmp, Vec<TmId>, Option<TmId>),
    /// An opaque definition applied to its parameters: entry `o` of
    /// `Store::opqs`, args in the order of its closed context. Its only
    /// rule is (opq): Γ ⊢ σ : Δ_o ⟹ Γ ⊢ o[σ] : B_o[σ]. It is not identical
    /// to its body (notes/opaque-definitions.md).
    Opq(OpqId, Vec<TmId>),
    /// The rules of sheet §6 on a signature `Brep::Sig` (sig.rs).
    Sg(SgK, BrepId, Vec<TmId>),
    /// The residual case of sheet §6 "Inputs beside the carrier" (arrow.rs);
    /// its (lift) [σ] is `MM(CutC(row), [σ])`.
    Res(ResK, Vec<TmId>),
}

/// The residual case of sheet §6: for σ : (A, W⃗ ▸ C) (row L; C/A at row R),
/// Cell : [σ] ; υ ≡ σ (args [σ]); U(C) : (unit) with C displayed over
/// (f, κ) (args [σ, f, κ, p]); UB(C) : (unit-β) (args [σ, p]).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ResK {
    Cell(Row),
    U(Row, TyId),
    UB(Row, TyId),
    /// (con) at (≡), over (y, c : u ≡ y), or (y, c : y ≡ u) if the flag is
    /// set, with C displayed over (y, c); arguments u, p, y, c. And (con-β);
    /// arguments u, p
    Pt(bool, TyId),
    PtB(bool, TyId),
}

/// The formers of sheet §6 on a signature Δ.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum SgK {
    /// (form): U at carrier entry j
    Car(u32),
    /// (form): υ at entry j (not a carrier)
    Up(u32),
    /// (lift): [σ] at entry j; arguments σ
    Lift(u32),
    /// (nat): p⟨h⟩ with C displayed, closed over (τ⃗, h⃗); arguments σ⃗, τ⃗, h⃗, p
    Nat(TyId),
    /// (nat-β): p⟨1_σ⟩ ≡ p; arguments σ⃗, p
    NatB(TyId),
    /// (nat) and (nat-β) at a type C between terms of ⋆, with these terms
    NatV(TyId, WitId),
    NatVB(TyId, WitId),
    /// (unit): p⦃h⦄ with C displayed, closed over h⃗; arguments τ⃗, h⃗, p
    Unit(TyId),
    /// (unit-β): p⦃[τ]⦄ ≡ p; arguments τ⃗, p
    UnitB(TyId),
    /// (arrow), j = 0 (arrow.rs): [p, q, r] and its three cells; arguments p, q, r
    ArrL,
    ArrK0,
    ArrK1,
    ArrKi,
    /// (arrow)'s (unit) with C displayed, closed over (c, κ₀, κ₁, κᵢ);
    /// arguments p, q, r, c, κ₀, κ₁, κᵢ, p_C
    ArrU(TyId),
    /// its (unit-β); arguments p, q, r, p_C
    ArrUB(TyId),
}

/// A opaque definition: an operation head whose context, type and marks
/// were established once from a checked body (notes/opaque-definitions.md).
#[derive(Clone, Debug)]
pub struct OpqDef {
    pub name: String,
    /// closed context (level form), with the parameters' marks
    pub ctx: CtxId,
    /// the interface type over `ctx` (level form); may mention earlier
    /// opaque heads
    pub ty: TyId,
    /// the body over `ctx` (level form). Kept for `--unfold-opaque` and the
    /// audit; the kernel's (opq) rule never reads it.
    pub body: TmId,
    /// the marks the body was shown to have in `ctx` (stored once)
    pub inv: bool,
    pub ps: bool,
    pub obj: Option<Marks>,
    /// explicit parameters, for printing
    pub explicit: Vec<bool>,
    /// a primitive with no body: a head of the contraction rule (`con`),
    /// its (con-β), or a head that cohinv declares. Never unfolded.
    pub prim: bool,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Entry {
    pub ty: TyId,
    pub marks: Marks,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Head {
    pub ctx: CtxId,
    pub ty: TyId,
    /// the displayed contraction of an index with ≡-entries (spec §4,
    /// "Displayed boundaries"): an entry of `Store::disps`; 0 is the empty
    /// display (no step, the inherited order)
    pub disp: u32,
}

/// A displayed contraction: the steps in order, each (c, y) the ≡-entry c
/// and the end y it removes (entry indices of Δ), and the order of the
/// entries left (empty: the inherited order). The kernel verifies it.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct Disp {
    pub steps: Vec<(u32, u32)>,
    pub order: Vec<u32>,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Brep {
    /// A signature of sheet §6 (rebuild item 4): carriers (⋆), operations
    /// and cells; entry types use BVar(0, j) for earlier entries. Whether
    /// the flag says which structure is meant (μΔ: false, ∀Δ: true), and
    /// the table of places (sig.rs) must allow it.
    ///
    /// The last field lists the entries over ⋆ (`Star`): each is written in
    /// `es` as its parts, so that a structure has one term for each part, and
    /// says what the parts are. The types of the parts are computed from it
    /// (star.rs) and compared with `es`.
    Sig(bool, Vec<Entry>, SigRec, Vec<Star>),
}

/// Variance and side of a family (sheet §7): cartesian or cocartesian, and
/// cells before the object (▷) or after it (◁).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Vs {
    pub cart: bool,
    pub before: bool,
}

/// A family over an object N, by its parts E, p, α, o, ℓ, c, j₁, j₂ (sheet
/// §7), or a term of ⋆ over N inside another term of ⋆.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Fam {
    Fib(Vs, Vec<TmId>),
    Val(Box<Val>),
}

/// A term of ⋆ over an object S (sheet §8), in one of its forms.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Val {
    /// t ; F for t : S → N and F over N
    Pull { s: TmId, t: TmId, n: TmId, f: Fam },
    /// F over N = S
    Itself { n: TmId, f: Fam },
    /// U(Ψ) over S = Core(z), for a signature Ψ over Core(z)
    Struct { z: TmId, s: TmId, b: BrepId },
}

/// An entry over ⋆ (sheet §6, "Carriers over a base"). `BVar(0, j)` in it is
/// the part j of the signature.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum StarK {
    /// El : Fib(X) for the carrier X just before it: eight parts
    El(Vs),
    /// o : d ; El ≡ w for the operation d just before it: a map from the
    /// total object of w to E, its cell over X, and inverse data
    OverV(Val),
    /// o : r ▹ El ≡ (w, c) for the cell r just before it: two parts. If r is
    /// u ≡ v between maps, i is inverse data for the value (w, c)
    OverC(TmId, TmId, Vec<TmId>),
    /// a cell between families, → or (if the flag is set) ≡: a map of total
    /// objects with its cell over the source, and inverse data for ≡. With a
    /// boundary it is a cell ≡ between the last two pairs of it
    Cell(bool, Val, Val, Vec<(TmId, TmId)>),
    /// the first part alone, at the end of a signature at (mor)
    OverV1(Val),
    OverC1(TmId),
    /// the boundary has the maps of total objects only
    Cell1(Val, Val, Vec<(TmId, TmId)>),
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Star {
    /// the part at which the entry starts
    pub at: u32,
    pub k: StarK,
}

impl Star {
    /// the number of parts
    pub fn size(&self) -> usize {
        match &self.k {
            StarK::El(_) => 8,
            StarK::OverV(_) => 4,
            StarK::Cell(true, _, _, bs) if bs.is_empty() => 4,
            StarK::OverC(..) | StarK::Cell(..) => 2,
            StarK::OverV1(_) | StarK::OverC1(_) | StarK::Cell1(..) => 1,
        }
    }
    /// the number of components of a morphism at the entry. At El they are
    /// the two of the square and its inverse data; lifts have none
    pub fn comps(&self) -> usize {
        match &self.k {
            StarK::El(_) => 4,
            StarK::OverV(_) | StarK::OverC(..) | StarK::Cell(..) => 2,
            StarK::OverV1(_) | StarK::OverC1(_) | StarK::Cell1(..) => 1,
        }
    }
}

impl StarK {
    /// the entry up to its first part
    pub fn first(&self) -> StarK {
        match self {
            StarK::OverV(w) => StarK::OverV1(w.clone()),
            StarK::OverC(w, _, _) => StarK::OverC1(*w),
            StarK::Cell(_, f, g, bs) => StarK::Cell1(f.clone(), g.clone(), bs.chunks(2).map(|c| (c[0].0, c[1].0)).collect()),
            k => k.clone(),
        }
    }
}

impl Star {
    pub fn first_part(&self) -> bool {
        matches!(self.k, StarK::OverV1(_) | StarK::OverC1(_) | StarK::Cell1(..))
    }
}

/// The families that (nat) at a type between terms of ⋆ rests on: terms of ⋆
/// over (τ⃗, h⃗), each maybe after a map (sheet §6, the condition on C).
pub type Wit = Vec<(Val, Option<TmId>)>;
pub type WitId = u32;

/// What a signature records with each source of each entry (sheet §6): per
/// entry, per input of the multimap type it is or lies over, the length of
/// the initial part of Δ over which the source is typed (0: none), and
/// whether it mentions a carrier (false: it is over Γ, and S(h) is left
/// out). The elaborator records the shortest part; unfolding a definition
/// keeps the record, so a source that stops mentioning an entry keeps its
/// part (`Checker::sig_mk`, `place_nat`).
pub type SigRec = Vec<Vec<(u32, bool)>>;

#[derive(Clone)]
pub struct VarInfo {
    pub name: String,
    pub ty: TyId,
    pub marks: Marks,
}

pub struct Interner<T: std::hash::Hash + Eq + Clone> {
    pub items: Vec<T>,
    map: HashMap<T, u32>,
}

impl<T: std::hash::Hash + Eq + Clone> Interner<T> {
    pub fn new() -> Self {
        Interner { items: vec![], map: HashMap::new() }
    }
    pub fn intern(&mut self, x: T) -> u32 {
        if let Some(&i) = self.map.get(&x) {
            return i;
        }
        let i = self.items.len() as u32;
        self.items.push(x.clone());
        self.map.insert(x, i);
        i
    }
    pub fn get(&self, i: u32) -> &T {
        &self.items[i as usize]
    }
    pub fn len(&self) -> usize {
        self.items.len()
    }
}

/// The table of a traversal is keyed by a term and its depth. The types and the
/// signatures it went through are in the same table, with these bits set in the
/// place of the depth (a depth is the number of binders around a subterm, far
/// below them).
const MEMO_TY: u32 = 1 << 30;
const MEMO_SIG: u32 = 1 << 31;

/// The terms that a traversal does not change, so that it need not enter them
enum Keep {
    /// it may change every term
    Nothing,
    /// it changes bound variables that are free in the term
    Closed,
    /// it changes these variables
    Without(Vec<VarId>),
    /// it changes, or looks for, levels (`Lvl`)
    Levels,
    /// it looks for variables of any kind, and changes nothing
    AnyVar,
    /// none: it only lists the subterms of one node, with their depth
    List(Vec<(TmId, u32)>, bool),
}

pub struct Store {
    pub tms: Interner<Tm>,
    pub tys: Interner<Ty>,
    pub ctxs: Interner<Vec<Entry>>,
    pub heads: Interner<Head>,
    pub disps: Interner<Disp>,
    pub breps: Interner<Brep>,
    pub wits: Interner<Wit>,
    pub vars: Vec<VarInfo>,
    pub star: TyId,
    /// what `map_tm` may leave as it is, at this moment
    keep: Keep,
    /// KEEP_CHECK, see `map_tm`
    keep_check: bool,
    /// the variables and the free binder levels of the terms asked for so far,
    /// and whether they mention a `Lvl`
    facts: Vec<Option<(Rc<[VarId]>, u32, bool)>>,
    /// the substitutions of `subst_tm_kept`: a term and what replaces its
    /// variables, sorted; the result, and the signatures that were changed
    substs: HashMap<(TmId, Vec<(VarId, TmId)>), (TmId, Rc<[(BrepId, BrepId)]>)>,
    /// while set: the signatures that traversals change, with what they become
    sig_log: Option<Vec<(BrepId, BrepId)>>,
    /// display names for closed contexts and binders (first seen)
    pub ctx_names: HashMap<CtxId, Vec<String>>,
    /// every naming a closed context was given (diagram entries are found
    /// by any of them: prod's (a b) and P_1's (x y) are one context)
    pub ctx_alias: HashMap<CtxId, Vec<Vec<String>>>,
    pub brep_names: HashMap<BrepId, Vec<String>>,
    /// every list of entry names under which a signature was written. Two
    /// signatures that differ in names only are one node
    pub sig_names: HashMap<BrepId, Vec<Vec<String>>>,
    pub head_names: HashMap<HeadId, String>,
    /// The names that the checker's constructions (`mk_head`) and its own
    /// files (the prelude, core.ktt) gave a head, the files' first. One head
    /// can be made by several constructions. A user's coherence with the same
    /// context and type keeps its own name in `head_names` only, so a
    /// construction that recognises its heads reads these
    pub gen_names: HashMap<HeadId, Vec<String>>,
    /// opaque definitions, in order (an entry mentions only earlier ones)
    pub opqs: Vec<OpqDef>,
    /// --unfold-opaque: a primitive head whose context or type mentions an
    /// opaque definition, and its copy over the unfolded ones
    pub unfold_prim: HashMap<u32, u32>,
    /// map_tm removes Ev nodes (strip_ev)
    pub strip_ev: bool,
    /// some evidence node exists (else strip_ev is the identity)
    pub any_ev: bool,
    /// experimental (cohinv.rs): a mixed head's contraction h₀ and kept positions
    pub mixed: HashMap<HeadId, (HeadId, Vec<usize>)>,
}

impl Store {
    /// record a name of a head made by the checker (`gen_names`); `first`
    /// for the checker's own files
    pub fn add_gen_name(&mut self, h: HeadId, name: &str, first: bool) {
        let v = self.gen_names.entry(h).or_default();
        if let Some(i) = v.iter().position(|x| x == name) {
            v.remove(i);
        } else if !first {
            v.push(name.to_string());
            return;
        }
        if first { v.insert(0, name.to_string()); } else { v.push(name.to_string()); }
    }
    /// the canonical name of a head: its first checker name, else the user's
    pub fn canon_name(&self, h: HeadId) -> Option<&String> {
        self.gen_names.get(&h).and_then(|v| v.first()).or_else(|| self.head_names.get(&h))
    }
    /// whether some name of the head (a checker name or the user's) satisfies f
    pub fn head_named(&self, h: HeadId, f: &dyn Fn(&str) -> bool) -> bool {
        self.gen_names.get(&h).is_some_and(|v| v.iter().any(|n| f(n))) || self.head_names.get(&h).is_some_and(|n| f(n))
    }
    pub fn new() -> Store {
        let mut tys = Interner::new();
        let star = tys.intern(Ty::Star);
        Store {
            tms: Interner::new(),
            tys,
            ctxs: Interner::new(),
            heads: Interner::new(),
            disps: { let mut d = Interner::new(); d.intern(Disp::default()); d },
            breps: Interner::new(),
            wits: Interner::new(),
            vars: vec![],
            star,
            keep: Keep::Nothing,
            keep_check: std::env::var("KEEP_CHECK").is_ok(),
            facts: vec![],
            substs: HashMap::new(),
            sig_log: None,
            ctx_names: HashMap::new(),
            ctx_alias: HashMap::new(),
            brep_names: HashMap::new(),
            sig_names: HashMap::new(),
            head_names: HashMap::new(),
            gen_names: HashMap::new(),
            opqs: vec![],
            unfold_prim: HashMap::new(),
            strip_ev: false,
            any_ev: false,
            mixed: HashMap::new(),
        }
    }
    /// Record a naming of a closed context (the first one is for display).
    pub fn name_ctx(&mut self, c: CtxId, names: Vec<String>) {
        self.ctx_names.entry(c).or_insert(names.clone());
        let al = self.ctx_alias.entry(c).or_default();
        if !al.contains(&names) {
            al.push(names);
        }
    }
    /// t with every evidence node replaced by its subject (S85): the form
    /// of a term that a type may mention.
    pub fn strip_ev(&mut self, t: TmId) -> TmId {
        if !self.any_ev {
            return t;
        }
        let mut memo = HashMap::new();
        self.strip_ev = true;
        let r = self.map_tm(t, 0, &mut |_, _, _| None, &mut memo);
        self.strip_ev = false;
        r
    }
    /// Inside an evidence slot (S85, review of PR 1772, N1): keep every
    /// evidence node and strip the evidence from their subjects, so the
    /// slot stays consistent with stripped arguments. Called with
    /// `strip_ev` set.
    fn strip_keep(&mut self, t: TmId) -> TmId {
        match self.tmd(t).clone() {
            Tm::Ev(y, k, ps) => {
                let mut memo = HashMap::new();
                let y2 = self.map_tm(y, 0, &mut |_, _, _| None, &mut memo);
                let ps2: Vec<TmId> = ps.iter().map(|p| self.strip_keep(*p)).collect();
                self.tm(Tm::Ev(y2, k, ps2))
            }
            _ => {
                let mut memo = HashMap::new();
                self.map_tm(t, 0, &mut |_, _, _| None, &mut memo)
            }
        }
    }
    pub fn tm(&mut self, t: Tm) -> TmId {
        if matches!(t, Tm::Ev(..)) {
            self.any_ev = true;
        }
        self.tms.intern(t)
    }
    pub fn ty(&mut self, t: Ty) -> TyId {
        self.tys.intern(t)
    }
    pub fn arr(&mut self, a: TyId, s: TmId, t: TmId) -> TyId {
        self.ty(Ty::Arr(a, s, t))
    }
    pub fn var(&mut self, v: VarId) -> TmId {
        self.tm(Tm::Var(v))
    }
    pub fn lvl(&mut self, i: u32) -> TmId {
        self.tm(Tm::Lvl(i))
    }
    pub fn fresh_var(&mut self, name: &str, ty: TyId, marks: Marks) -> VarId {
        let id = self.vars.len() as VarId;
        self.vars.push(VarInfo { name: name.to_string(), ty, marks });
        id
    }
    pub fn tyd(&self, t: TyId) -> &Ty {
        self.tys.get(t)
    }
    pub fn tmd(&self, t: TmId) -> &Tm {
        self.tms.get(t)
    }
    /// Agda's dim: ⋆ = 0.
    pub fn ty_dim(&self, t: TyId) -> u32 {
        match self.tyd(t) {
            Ty::Star => 0,
            Ty::Arr(a, _, _) => 1 + self.ty_dim(*a),
            Ty::Multi(..) => 1,
            // S101: t ≡_B u sits one level above B, as t → u does
            Ty::Eqv(a, _, _) => 1 + self.ty_dim(*a),
            Ty::Gap(_, a, _, _) => 1 + self.ty_dim(*a),
        }
    }
    /// (X₁, …, Xₙ ▸ Z), an ordinary map type when n = 1.
    /// S1′ (spec §8, BrepGB): a multimap type (W₁, …, W_k ▸ Z) is the
    /// arrow type ⟪W₁, …, W_k⟫ → Z out of the list object lst(W₁, …, W_k)
    /// (k ≠ 1; for k = 1 it is W₁ → Z). There is one representation, so
    /// coherence heads apply to multimaps and their cells as to maps; `tyv`
    /// gives the multimap view.
    pub fn multi(&mut self, ins: Vec<TmId>, out: TmId) -> TyId {
        let s = self.star;
        if ins.len() == 1 {
            self.arr(s, ins[0], out)
        } else {
            let l = self.tm(Tm::MM(Mm::Lst, ins));
            self.arr(s, l, out)
        }
    }
    /// The multimap view of a type: an arrow out of a list object of
    /// k ≠ 1 items is shown as Ty::Multi (never interned).
    pub fn tyv(&self, t: TyId) -> Ty {
        if let Ty::Arr(a, s, u) = self.tyd(t) {
            if *a == self.star {
                if let Tm::MM(Mm::Lst, xs) = self.tmd(*s) {
                    if xs.len() != 1 {
                        return Ty::Multi(xs.clone(), *u);
                    }
                }
            }
        }
        self.tyd(t).clone()
    }

    // ---------- generic traversal ----------

    /// The variables of t, sorted, and the number of binders around t that it
    /// may refer to: t is closed at a depth of at least this. Kept for each
    /// term. (The arguments of heads are not entered: heads are closed.) The
    /// last part says whether t mentions a level of a closed context.
    pub fn facts(&mut self, t: TmId) -> (Rc<[VarId]>, u32, bool) {
        if let Some(Some(x)) = self.facts.get(t as usize) {
            return x.clone();
        }
        let r: (Rc<[VarId]>, u32, bool) = match self.tmd(t) {
            Tm::Var(v) => (Rc::from([*v]), 0, false),
            Tm::BVar(k, _) => (Rc::from([]), k + 1, false),
            Tm::Lvl(_) => (Rc::from([]), 0, true),
            _ => {
                // one step of the traversal, which rebuilds the node as it is
                let l = self.parts(true, |st| { st.map_tm(t, 0, &mut |_, _, _| None, &mut HashMap::new()); });
                let (mut vs, mut n, mut lv): (Rc<[VarId]>, u32, bool) = (Rc::from([]), 0, false);
                for (x, d) in l {
                    let (ws, m, l) = self.facts(x);
                    lv |= l;
                    n = n.max(m.saturating_sub(d));
                    if vs.is_empty() {
                        vs = ws;
                    } else if ws.iter().any(|w| vs.binary_search(w).is_err()) {
                        let mut u = [&vs[..], &ws[..]].concat();
                        u.sort_unstable();
                        u.dedup();
                        vs = u.into();
                    }
                }
                (vs, n, lv)
            }
        };
        if self.facts.len() <= t as usize {
            self.facts.resize(self.tms.len(), None);
        }
        self.facts[t as usize] = Some(r.clone());
        r
    }
    /// The variables of a type, sorted, from what is kept for its terms
    pub fn facts_ty(&mut self, t: TyId) -> Vec<VarId> {
        let l = self.parts(false, |st| { st.map_ty(t, 0, &mut |_, _, _| None, &mut HashMap::new()); });
        let mut vs = vec![];
        for (x, _) in l {
            vs.extend(self.facts(x).0.iter());
        }
        vs.sort_unstable();
        vs.dedup();
        vs
    }
    /// the terms that a traversal meets first, with their depths; `top` if it
    /// starts at a term, which is entered
    fn parts(&mut self, top: bool, g: impl FnOnce(&mut Store)) -> Vec<(TmId, u32)> {
        let keep = std::mem::replace(&mut self.keep, Keep::List(vec![], top));
        let strip = std::mem::replace(&mut self.strip_ev, false);
        g(self);
        self.strip_ev = strip;
        let Keep::List(l, _) = std::mem::replace(&mut self.keep, keep) else { unreachable!() };
        l
    }
    /// run a traversal that leaves the terms of `k` as they are
    fn keeping<A>(&mut self, k: Keep, g: impl FnOnce(&mut Store) -> A) -> A {
        let old = std::mem::replace(&mut self.keep, k);
        let r = g(self);
        self.keep = old;
        r
    }

    /// Replace the terms of `seed` (keys with depth 0) in a type or a term.
    /// `seed` becomes the table of the traversal, and can be given again with
    /// the same terms. A part that has no variable of `pick` is left as it is:
    /// see `pick_vars`.
    pub fn replace_ty(&mut self, t: TyId, pick: &Option<Vec<VarId>>, seed: &mut HashMap<(TmId, u32), TmId>) -> TyId {
        let k = pick.clone().map_or(Keep::Nothing, Keep::Without);
        self.keeping(k, |st| st.map_ty(t, 0, &mut |_, _, _| None, seed))
    }
    pub fn replace_tm(&mut self, t: TmId, pick: &Option<Vec<VarId>>, seed: &mut HashMap<(TmId, u32), TmId>) -> TmId {
        let k = pick.clone().map_or(Keep::Nothing, Keep::Without);
        self.keeping(k, |st| st.map_tm(t, 0, &mut |_, _, _| None, seed))
    }
    /// One variable of each term. A term in which one of `ts` occurs has the
    /// variables of that one, so it has one of these. None if one of `ts` has
    /// no variable.
    pub fn pick_vars(&mut self, ts: &[TmId]) -> Option<Vec<VarId>> {
        ts.iter().map(|&t| self.facts(t).0.last().copied()).collect()
    }

    /// Rebuild a term bottom-up with a variable map `f` applied at the
    /// leaves (Var/Lvl/BVar), with the binder depth passed along. Memoised
    /// per (term, depth).
    ///
    /// Invariant: every variable of a term is reached through calls of
    /// `map_tm` on its subterms, with the right depth. `facts` reads the
    /// variables of a term off these calls, and `mentions_var`, substitution,
    /// `open` and `close` leave a term alone if `facts` says so. So a node that
    /// holds a VarId, or a traversal that returns before it has seen all
    /// subterms, would make them wrong without a message. With KEEP_CHECK=1
    /// each term that is left alone is gone through, to see that nothing in it
    /// would have changed.
    pub fn map_tm(
        &mut self,
        t: TmId,
        depth: u32,
        f: &mut dyn FnMut(&mut Store, &Tm, u32) -> Option<TmId>,
        memo: &mut HashMap<(TmId, u32), TmId>,
    ) -> TmId {
        let kept = match &mut self.keep {
            Keep::Nothing => false,
            Keep::List(_, top @ true) => {
                *top = false;
                false
            }
            Keep::List(l, false) => {
                l.push((t, depth));
                true
            }
            Keep::Closed => self.facts(t).1 <= depth,
            Keep::Levels => !self.facts(t).2,
            Keep::AnyVar => self.facts(t).0.is_empty(),
            Keep::Without(_) => {
                let vs = self.facts(t).0;
                matches!(&self.keep, Keep::Without(w) if !w.iter().any(|v| vs.binary_search(v).is_ok()))
            }
        };
        if kept {
            if self.keep_check && !matches!(self.keep, Keep::List(..)) {
                // the term is left alone: go through all of it, and see
                let keep = std::mem::replace(&mut self.keep, Keep::Nothing);
                let r = self.map_tm(t, depth, f, &mut HashMap::new());
                self.keep = keep;
                assert!(r == t, "KEEP_CHECK: a traversal would have changed the term {} at depth {}", t, depth);
            }
            return t;
        }
        if let Some(&r) = memo.get(&(t, depth)) {
            return r;
        }
        let node = self.tmd(t).clone();
        let r = match &node {
            Tm::Var(_) | Tm::Lvl(_) | Tm::BVar(_, _) => match f(self, &node, depth) {
                Some(r) => r,
                None => t,
            },
            Tm::Coh(h, s) => {
                let s2: Vec<TmId> = s.iter().map(|&x| self.map_tm(x, depth, f, memo)).collect();
                self.tm(Tm::Coh(*h, s2))
            }
            Tm::Des(k, x) => {
                let x2 = self.map_tm(*x, depth, f, memo);
                self.tm(Tm::Des(*k, x2))
            }
            Tm::Ev(x, k, a) => {
                let x2 = self.map_tm(*x, depth, f, memo);
                if self.strip_ev {
                    x2
                } else {
                    let a2 = self.map_vec(a, depth, f, memo);
                    self.tm(Tm::Ev(x2, *k, a2))
                }
            }


            Tm::Sg(k, b, a) => {
                let b2 = self.map_brep(*b, depth, f, memo);
                let a2 = self.map_vec(a, depth, f, memo);
                // a displayed type C sits under its own binder (τ⃗, h⃗)
                let k2 = match *k {
                    SgK::Nat(c) => SgK::Nat(self.map_ty(c, depth + 1, f, memo)),
                    SgK::NatB(c) => SgK::NatB(self.map_ty(c, depth + 1, f, memo)),
                    SgK::NatV(c, w) => SgK::NatV(self.map_ty(c, depth + 1, f, memo), self.map_wit(w, depth + 1, f, memo)),
                    SgK::NatVB(c, w) => SgK::NatVB(self.map_ty(c, depth + 1, f, memo), self.map_wit(w, depth + 1, f, memo)),
                    SgK::Unit(c) => SgK::Unit(self.map_ty(c, depth + 1, f, memo)),
                    SgK::UnitB(c) => SgK::UnitB(self.map_ty(c, depth + 1, f, memo)),
                    SgK::ArrU(c) => SgK::ArrU(self.map_ty(c, depth + 1, f, memo)),
                    SgK::ArrUB(c) => SgK::ArrUB(self.map_ty(c, depth + 1, f, memo)),
                    k => k,
                };
                self.tm(Tm::Sg(k2, b2, a2))
            }
            Tm::Res(k, a) => {
                let a2 = self.map_vec(a, depth, f, memo);
                let k2 = match *k {
                    ResK::U(r, c) => ResK::U(r, self.map_ty(c, depth + 1, f, memo)),
                    ResK::UB(r, c) => ResK::UB(r, self.map_ty(c, depth + 1, f, memo)),
                    ResK::Pt(b, c) => ResK::Pt(b, self.map_ty(c, depth + 1, f, memo)),
                    ResK::PtB(b, c) => ResK::PtB(b, self.map_ty(c, depth + 1, f, memo)),
                    k => k,
                };
                self.tm(Tm::Res(k2, a2))
            }








            Tm::Cm(k, a, b) => {
                let a2 = self.map_vec(a, depth, f, memo);
                // S85 (review of PR 1772, N1): the evidence slot of an
                // evidenced ⟨h⟩ / ε (`uniby`, `epsby`) is the premise itself,
                // not a subterm a type mentions: stripping keeps its outer
                // evidence node and strips only its subject, so the slot
                // stays consistent with the stripped arguments
                let b2 = if self.strip_ev { b.map(|x| self.strip_keep(x)) } else { b.map(|x| self.map_tm(x, depth + 1, f, memo)) };
                self.tm(Tm::Cm(*k, a2, b2))
            }
            Tm::MM(k, a) => {
                let a2 = self.map_vec(a, depth, f, memo);
                self.tm(Tm::MM(*k, a2))
            }
            // the leaf function sees the node with its arguments already
            // mapped (used by `unfold`; the variable maps return None)
            Tm::Opq(o, a) => {
                let a2 = self.map_vec(a, depth, f, memo);
                let n2 = Tm::Opq(*o, a2.clone());
                match f(self, &n2, depth) {
                    Some(r) => r,
                    None => self.tm(n2),
                }
            }
        };
        memo.insert((t, depth), r);
        r
    }


    fn map_vec(
        &mut self,
        v: &[TmId],
        depth: u32,
        f: &mut dyn FnMut(&mut Store, &Tm, u32) -> Option<TmId>,
        memo: &mut HashMap<(TmId, u32), TmId>,
    ) -> Vec<TmId> {
        v.iter().map(|&x| self.map_tm(x, depth, f, memo)).collect()
    }

    pub fn map_ty(
        &mut self,
        t: TyId,
        depth: u32,
        f: &mut dyn FnMut(&mut Store, &Tm, u32) -> Option<TmId>,
        memo: &mut HashMap<(TmId, u32), TmId>,
    ) -> TyId {
        if t == self.star {
            return t;
        }
        // types are shared like terms, and the table holds them too
        if let Some(&r) = memo.get(&(t, depth | MEMO_TY)) {
            return r;
        }
        let r = match self.tyd(t).clone() {
            Ty::Star => t,
            Ty::Arr(a, s, u) => {
                let a2 = self.map_ty(a, depth, f, memo);
                let s2 = self.map_tm(s, depth, f, memo);
                let u2 = self.map_tm(u, depth, f, memo);
                self.arr(a2, s2, u2)
            }
            Ty::Eqv(a, s, u) => {
                let a2 = self.map_ty(a, depth, f, memo);
                let s2 = self.map_tm(s, depth, f, memo);
                let u2 = self.map_tm(u, depth, f, memo);
                self.ty(Ty::Eqv(a2, s2, u2))
            }
            Ty::Gap(g, a, s, u) => {
                let a2 = self.map_ty(a, depth, f, memo);
                let s2 = self.map_tm(s, depth, f, memo);
                let u2 = self.map_tm(u, depth, f, memo);
                self.ty(Ty::Gap(g, a2, s2, u2))
            }
            Ty::Multi(ins, out) => {
                let i2 = self.map_vec(&ins, depth, f, memo);
                let o2 = self.map_tm(out, depth, f, memo);
                self.multi(i2, o2)
            }
        };
        memo.insert((t, depth | MEMO_TY), r);
        r
    }

    fn map_wit(&mut self, w: WitId, depth: u32, f: &mut dyn FnMut(&mut Store, &Tm, u32) -> Option<TmId>, memo: &mut HashMap<(TmId, u32), TmId>) -> WitId {
        let ws = self.wits.get(w).clone();
        let ws2 = ws.iter().map(|(v, t)| (self.map_val(v, depth, f, memo), t.map(|t| self.map_tm(t, depth, f, memo)))).collect();
        self.wits.intern(ws2)
    }

    pub fn map_val(&mut self, v: &Val, depth: u32, f: &mut dyn FnMut(&mut Store, &Tm, u32) -> Option<TmId>, memo: &mut HashMap<(TmId, u32), TmId>) -> Val {
        let mut fam = |st: &mut Store, x: &Fam, memo: &mut HashMap<(TmId, u32), TmId>| match x {
            Fam::Fib(vs, g) => Fam::Fib(*vs, st.map_vec(g, depth, f, memo)),
            Fam::Val(w) => Fam::Val(Box::new(st.map_val(w, depth, f, memo))),
        };
        match v {
            Val::Pull { s, t, n, f: x } => {
                let x = fam(self, x, memo);
                Val::Pull { s: self.map_tm(*s, depth, f, memo), t: self.map_tm(*t, depth, f, memo), n: self.map_tm(*n, depth, f, memo), f: x }
            }
            Val::Itself { n, f: x } => {
                let x = fam(self, x, memo);
                Val::Itself { n: self.map_tm(*n, depth, f, memo), f: x }
            }
            Val::Struct { z, s, b } => Val::Struct { z: self.map_tm(*z, depth, f, memo), s: self.map_tm(*s, depth, f, memo), b: self.map_brep(*b, depth, f, memo) },
        }
    }

    pub fn map_star(&mut self, k: &StarK, depth: u32, f: &mut dyn FnMut(&mut Store, &Tm, u32) -> Option<TmId>, memo: &mut HashMap<(TmId, u32), TmId>) -> StarK {
        let bd = |st: &mut Store, bs: &Vec<(TmId, TmId)>, f: &mut dyn FnMut(&mut Store, &Tm, u32) -> Option<TmId>, memo: &mut HashMap<(TmId, u32), TmId>| -> Vec<(TmId, TmId)> {
            bs.iter().map(|&(a, b)| (st.map_tm(a, depth, f, memo), st.map_tm(b, depth, f, memo))).collect()
        };
        match k {
            StarK::El(v) => StarK::El(*v),
            StarK::OverV(w) => StarK::OverV(self.map_val(w, depth, f, memo)),
            StarK::OverV1(w) => StarK::OverV1(self.map_val(w, depth, f, memo)),
            StarK::OverC(w, c, i) => StarK::OverC(self.map_tm(*w, depth, f, memo), self.map_tm(*c, depth, f, memo), self.map_vec(i, depth, f, memo)),
            StarK::OverC1(w) => StarK::OverC1(self.map_tm(*w, depth, f, memo)),
            StarK::Cell(e, a, b, bs) => StarK::Cell(*e, self.map_val(a, depth, f, memo), self.map_val(b, depth, f, memo), bd(self, bs, f, memo)),
            StarK::Cell1(a, b, bs) => StarK::Cell1(self.map_val(a, depth, f, memo), self.map_val(b, depth, f, memo), bd(self, bs, f, memo)),
        }
    }

    /// A value or an entry over ⋆ with BVar(0, j) replaced by args[j], and back
    pub fn open_val(&mut self, v: &Val, args: &[TmId]) -> Val {
        let a = args.to_vec();
        self.keeping(Keep::Closed, |st| st.map_val(v, 0, &mut |_, n, d| if let Tm::BVar(k, j) = n { if *k == d { a.get(*j as usize).copied() } else { None } } else { None }, &mut HashMap::new()))
    }
    pub fn open_star(&mut self, v: &StarK, args: &[TmId]) -> StarK {
        let a = args.to_vec();
        self.keeping(Keep::Closed, |st| st.map_star(v, 0, &mut |_, n, d| if let Tm::BVar(k, j) = n { if *k == d { a.get(*j as usize).copied() } else { None } } else { None }, &mut HashMap::new()))
    }
    pub fn close_val(&mut self, v: &Val, gens: &[VarId]) -> Val {
        let g = gens.to_vec();
        self.keeping(Keep::Without(gens.to_vec()), |st| st.map_val(v, 0, &mut |st, n, d| if let Tm::Var(v) = n { g.iter().position(|x| x == v).map(|j| st.tm(Tm::BVar(d, j as u32))) } else { None }, &mut HashMap::new()))
    }
    pub fn close_star(&mut self, v: &StarK, gens: &[VarId]) -> StarK {
        let g = gens.to_vec();
        self.keeping(Keep::Without(gens.to_vec()), |st| st.map_star(v, 0, &mut |st, n, d| if let Tm::Var(v) = n { g.iter().position(|x| x == v).map(|j| st.tm(Tm::BVar(d, j as u32))) } else { None }, &mut HashMap::new()))
    }
    /// does the entry over ⋆ mention the variable?
    pub fn star_mentions(&mut self, k: &StarK, x: VarId) -> bool {
        let mut found = false;
        self.map_star(k, 0, &mut |_, n, _| { found |= matches!(n, Tm::Var(v) if *v == x); None }, &mut HashMap::new());
        found
    }
    /// does the value mention one of the variables?
    pub fn val_mentions(&mut self, v: &Val, vs: &[VarId]) -> bool {
        let mut found = false;
        self.keeping(Keep::Without(vs.to_vec()), |st| st.map_val(v, 0, &mut |_, n, _| { if let Tm::Var(v) = n { found |= vs.contains(v); } None }, &mut HashMap::new()));
        found
    }

    fn map_brep(
        &mut self,
        b: BrepId,
        depth: u32,
        f: &mut dyn FnMut(&mut Store, &Tm, u32) -> Option<TmId>,
        memo: &mut HashMap<(TmId, u32), TmId>,
    ) -> BrepId {
        if let Some(&r) = memo.get(&(b, depth | MEMO_SIG)) {
            return r;
        }
        let r = match self.breps.get(b).clone() {


            Brep::Sig(last, es, rec, st) => {
                let es2 = es
                    .iter()
                    .map(|e| Entry { ty: self.map_ty(e.ty, depth + 1, f, memo), marks: e.marks })
                    .collect();
                let st2 = st.iter().map(|x| Star { at: x.at, k: self.map_star(&x.k, depth + 1, f, memo) }).collect();
                Brep::Sig(last, es2, rec, st2)
            }
        };
        let nb = self.breps.intern(r);
        if nb != b {
            self.copy_names(b, nb);
            if let Some(l) = &mut self.sig_log {
                l.push((b, nb));
            }
        }
        memo.insert((b, depth | MEMO_SIG), nb);
        nb
    }

    /// a signature that a traversal made from b goes by the names of b too
    fn copy_names(&mut self, b: BrepId, nb: BrepId) {
        if !self.brep_names.contains_key(&nb) {
            if let Some(n) = self.brep_names.get(&b).cloned() {
                self.brep_names.insert(nb, n);
            }
        }
        let Some(al) = self.sig_names.get(&b) else { return };
        let have = self.sig_names.get(&nb);
        let more: Vec<Vec<String>> = al.iter().filter(|a| !have.is_some_and(|e| e.contains(a))).cloned().collect();
        if !more.is_empty() {
            self.sig_names.entry(nb).or_default().extend(more);
        }
    }

    // ---------- substitutions ----------

    /// Replace Lvl(i) by args[i] (instantiate a closed context).
    pub fn inst_tm(&mut self, t: TmId, args: &[TmId], memo: &mut HashMap<(TmId, u32), TmId>) -> TmId {
        let a = args.to_vec();
        self.keeping(Keep::Levels, |st| st.map_tm(t, 0, &mut |_, n, _| if let Tm::Lvl(i) = n { a.get(*i as usize).copied() } else { None }, memo))
    }
    pub fn inst_ty(&mut self, t: TyId, args: &[TmId]) -> TyId {
        self.inst_ty_in(t, args, &mut HashMap::new())
    }
    /// `inst_ty` for several types with the same `args`, which share the table
    pub fn inst_ty_in(&mut self, t: TyId, args: &[TmId], memo: &mut HashMap<(TmId, u32), TmId>) -> TyId {
        let a = args.to_vec();
        self.keeping(Keep::Levels, |st| st.map_ty(t, 0, &mut |_, n, _| if let Tm::Lvl(i) = n { a.get(*i as usize).copied() } else { None }, memo))
    }
    pub fn inst_tm1(&mut self, t: TmId, args: &[TmId]) -> TmId {
        let mut memo = HashMap::new();
        self.inst_tm(t, args, &mut memo)
    }

    /// Replace free variables by terms.
    pub fn subst_tm(&mut self, t: TmId, s: &HashMap<VarId, TmId>, memo: &mut HashMap<(TmId, u32), TmId>) -> TmId {
        self.keeping(Keep::Without(s.keys().copied().collect()), |st| st.map_tm(t, 0, &mut |_, n, _| if let Tm::Var(v) = n { s.get(v).copied() } else { None }, memo))
    }
    /// `subst_tm`, with the result kept: definitions are applied to the same
    /// arguments many times over. Terms never change, so what is kept stays right.
    pub fn subst_tm_kept(&mut self, t: TmId, s: &HashMap<VarId, TmId>) -> TmId {
        let mut k: Vec<(VarId, TmId)> = s.iter().map(|(v, x)| (*v, *x)).collect();
        k.sort_unstable();
        let k = (t, k);
        if let Some((r, sigs)) = self.substs.get(&k).cloned() {
            // a signature in t may have got another name since
            for &(b, nb) in sigs.iter() {
                self.copy_names(b, nb);
            }
            return r;
        }
        let old = self.sig_log.replace(vec![]);
        let r = self.subst_tm(t, s, &mut HashMap::new());
        let sigs = std::mem::replace(&mut self.sig_log, old).unwrap_or_default();
        self.substs.insert(k, (r, sigs.into()));
        r
    }
    pub fn subst_ty(&mut self, t: TyId, s: &HashMap<VarId, TmId>, memo: &mut HashMap<(TmId, u32), TmId>) -> TyId {
        self.keeping(Keep::Without(s.keys().copied().collect()), |st| st.map_ty(t, 0, &mut |_, n, _| if let Tm::Var(v) = n { s.get(v).copied() } else { None }, memo))
    }

    /// Open: BVar(k, j) at binder depth k ↦ args[j].
    pub fn open_tm(&mut self, t: TmId, args: &[TmId]) -> TmId {
        let a = args.to_vec();
        let mut memo = HashMap::new();
        self.keeping(Keep::Closed, |st| st.map_tm(t, 0, &mut |_, n, d| if let Tm::BVar(k, j) = n { if *k == d { a.get(*j as usize).copied() } else { None } } else { None }, &mut memo))
    }
    pub fn open_ty(&mut self, t: TyId, args: &[TmId]) -> TyId {
        let a = args.to_vec();
        let mut memo = HashMap::new();
        self.keeping(Keep::Closed, |st| st.map_ty(t, 0, &mut |_, n, d| if let Tm::BVar(k, j) = n { if *k == d { a.get(*j as usize).copied() } else { None } } else { None }, &mut memo))
    }
    /// Close: Var(gens[j]) ↦ BVar(depth, j).
    pub fn close_tm(&mut self, t: TmId, gens: &[VarId]) -> TmId {
        let g = gens.to_vec();
        let mut memo = HashMap::new();
        self.keeping(Keep::Without(gens.to_vec()), |st| st.map_tm(t, 0, &mut |st, n, d| {
            if let Tm::Var(v) = n {
                g.iter().position(|x| x == v).map(|j| st.tm(Tm::BVar(d, j as u32)))
            } else {
                None
            }
        }, &mut memo))
    }
    pub fn close_ty(&mut self, t: TyId, gens: &[VarId]) -> TyId {
        let g = gens.to_vec();
        let mut memo = HashMap::new();
        self.keeping(Keep::Without(gens.to_vec()), |st| st.map_ty(t, 0, &mut |st, n, d| {
            if let Tm::Var(v) = n {
                g.iter().position(|x| x == v).map(|j| st.tm(Tm::BVar(d, j as u32)))
            } else {
                None
            }
        }, &mut memo))
    }

    /// Does t mention BVar(0, _) relative to its own position (a dangling
    /// bound variable)? Used for "W over Γ alone".
    pub fn has_dangling_bvar(&mut self, t: TmId) -> bool {
        self.facts(t).1 > 0
    }
    /// Every variable in t (bound motive variables included).
    pub fn vars_in(&mut self, t: TmId, out: &mut Vec<VarId>) {
        let mut memo = HashMap::new();
        self.keeping(Keep::AnyVar, |st| st.map_tm(t, 0, &mut |_, n, _| {
            if let Tm::Var(v) = n {
                out.push(*v);
            }
            None
        }, &mut memo));
    }
    pub fn vars_in_ty(&mut self, t: TyId, out: &mut Vec<VarId>) {
        let mut memo = HashMap::new();
        self.keeping(Keep::AnyVar, |st| st.map_ty(t, 0, &mut |_, n, _| {
            if let Tm::Var(v) = n {
                out.push(*v);
            }
            None
        }, &mut memo));
    }

    /// S101: an (ind) node; the motive is already closed.

    pub fn mentions_var(&mut self, t: TmId, vs: &[VarId]) -> bool {
        let ws = self.facts(t).0;
        vs.iter().any(|v| ws.binary_search(v).is_ok())
    }

    pub fn mentions_var_ty(&mut self, t: TyId, vs: &[VarId]) -> bool {
        let mut found = false;
        self.keeping(Keep::Without(vs.to_vec()), |st| st.map_ty(t, 0, &mut |_, n, _| { if let Tm::Var(v) = n { found |= vs.contains(v); } None }, &mut HashMap::new()));
        found
    }

    // ---------- opaque definitions ----------

    /// The unfolding |t| (notes/opaque-definitions.md §3): every o[σ] is
    /// replaced by B's body at |σ|. One pass replaces every opaque node by
    /// its body; bodies mention only earlier entries, so the largest
    /// remaining index drops at each pass.
    pub fn unfold_tm(&mut self, t: TmId) -> TmId {
        let mut cur = t;
        loop {
            let mut memo = HashMap::new();
            let mut any = false;
            let next = self.map_tm(cur, 0, &mut |st, n, _| {
                if let Tm::Opq(o, a) = n {
                    if st.opqs[*o as usize].prim {
                        // a primitive is not unfolded, but the definitions
                        // in its context and type are (Thm 13)
                        let o2 = st.unfold_prim_head(*o);
                        if o2 == *o {
                            return None;
                        }
                        any = true;
                        let a2 = a.clone();
                        return Some(st.tm(Tm::Opq(o2, a2)));
                    }
                    any = true;
                    let b = st.opqs[*o as usize].body;
                    Some(st.inst_tm1(b, a))
                } else {
                    None
                }
            }, &mut memo);
            if !any {
                return next;
            }
            cur = next;
        }
    }
    /// The primitive head o over unfolded definitions: o itself if its
    /// context and type mention none, else a copy whose context, type and
    /// body are unfolded (memoized)
    fn unfold_prim_head(&mut self, o: u32) -> u32 {
        if let Some(&o2) = self.unfold_prim.get(&o) {
            return o2;
        }
        let d = self.opqs[o as usize].clone();
        let es = self.ctxs.get(d.ctx).clone();
        let mut ts: Vec<TmId> = vec![];
        let mut seen = vec![];
        for e in &es {
            self.ty_tms(e.ty, &mut ts);
        }
        self.ty_tms(d.ty, &mut ts);
        let mut has = false;
        for t in ts {
            if seen.contains(&t) { continue; }
            seen.push(t);
            let mut f = false;
            let mut memo = HashMap::new();
            self.map_tm(t, 0, &mut |st, n, _| {
                if let Tm::Opq(p, _) = n {
                    if !st.opqs[*p as usize].prim || st.unfold_prim_head(*p) != *p {
                        f = true;
                    }
                }
                None
            }, &mut memo);
            if f { has = true; break; }
        }
        if !has {
            self.unfold_prim.insert(o, o);
            return o;
        }
        let es2: Vec<Entry> = es.iter().map(|e| Entry { ty: self.unfold_ty(e.ty), marks: e.marks }).collect();
        let ctx2 = self.ctxs.intern(es2);
        let ty2 = self.unfold_ty(d.ty);
        let body2 = self.unfold_tm(d.body);
        let mut d2 = d.clone();
        d2.ctx = ctx2;
        d2.ty = ty2;
        d2.body = body2;
        let o2 = self.opqs.len() as u32;
        self.opqs.push(d2);
        self.unfold_prim.insert(o, o2);
        self.unfold_prim.insert(o2, o2);
        o2
    }

    /// The opaque definitions that the context and the type of o mention, also
    /// in the contexts and types of the primitive heads there
    pub fn opqs_in_interface(&mut self, o: u32) -> Vec<u32> {
        let d = self.opqs[o as usize].clone();
        let mut ts = vec![];
        for e in self.ctxs.get(d.ctx).clone() {
            self.ty_tms(e.ty, &mut ts);
        }
        self.ty_tms(d.ty, &mut ts);
        let mut met = vec![];
        for t in ts {
            self.map_tm(t, 0, &mut |_, n, _| {
                if let Tm::Opq(p, _) = n {
                    if !met.contains(p) { met.push(*p); }
                }
                None
            }, &mut HashMap::new());
        }
        let mut out = vec![];
        for p in met {
            if self.opqs[p as usize].prim {
                if p < o { out.extend(self.opqs_in_interface(p)); }
            } else {
                out.push(p);
            }
        }
        out
    }

    /// the terms of a type, its bases' included
    fn ty_tms(&self, t: TyId, out: &mut Vec<TmId>) {
        match self.tyd(t).clone() {
            Ty::Star => {}
            Ty::Arr(a, x, y) | Ty::Eqv(a, x, y) | Ty::Gap(_, a, x, y) => {
                out.push(x);
                out.push(y);
                self.ty_tms(a, out);
            }
            Ty::Multi(ins, o) => {
                out.extend(ins);
                out.push(o);
            }
        }
    }

    pub fn unfold_ty(&mut self, t: TyId) -> TyId {
        match self.tyd(t).clone() {
            Ty::Star => t,
            Ty::Arr(a, s, u) => {
                let a2 = self.unfold_ty(a);
                let s2 = self.unfold_tm(s);
                let u2 = self.unfold_tm(u);
                self.arr(a2, s2, u2)
            }
            Ty::Eqv(a, s, u) => {
                let a2 = self.unfold_ty(a);
                let s2 = self.unfold_tm(s);
                let u2 = self.unfold_tm(u);
                self.ty(Ty::Eqv(a2, s2, u2))
            }
            Ty::Gap(g, a, s, u) => {
                let a2 = self.unfold_ty(a);
                let s2 = self.unfold_tm(s);
                let u2 = self.unfold_tm(u);
                self.ty(Ty::Gap(g, a2, s2, u2))
            }
            Ty::Multi(ins, out) => {
                let i2: Vec<TmId> = ins.iter().map(|&x| self.unfold_tm(x)).collect();
                let o2 = self.unfold_tm(out);
                self.multi(i2, o2)
            }
        }
    }
    /// Does t contain a opaque node?
    pub fn has_opq(&mut self, t: TmId) -> bool {
        let mut found = false;
        let mut memo = HashMap::new();
        self.map_tm(t, 0, &mut |_, n, _| {
            if let Tm::Opq(..) = n {
                found = true;
            }
            None
        }, &mut memo);
        found
    }
}
