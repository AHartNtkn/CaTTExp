//! The kernel's judgments: typing (with memoisation on the hash-consed DAG),
//! the side condition of `coh`, Inv built by the rules with (DES), and the first and last structures
//! formers in the slice described in `checker/README.md`.

pub static PP_FULL: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
use crate::gray::Gray;
use crate::pasting;
use crate::syntax::*;
use crate::fxmap::{HashMap, New};

/// A planar tree of the free planar multicategory on a bare context: a
/// node variable over its children, or an input object.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum STree {
    Leaf(TmId),
    Node(TmId, Vec<STree>),
}

#[derive(Clone, Copy, Debug)]
pub struct HeadInfo {
    pub coh_case: bool,
}

#[derive(Default, Debug, Clone)]
pub struct Counters {
    pub heads_checked: u64,
    pub infer_calls: u64,
    pub infer_hits: u64,
    pub inv_calls: u64,
    /// heads produced by coherence insertion (untrusted producer, insert.rs)
    pub inserted: u64,
    /// holes filled and lifts given by match (S73(a), fill.rs)
    pub holes: u64,
    pub lifts: u64,
    /// currying steps inserted by the elaborator (Q8.3 B)
    pub curried: u64,
    /// cells applied by `rw` (rewrite.rs)
    pub rewrites: u64,
    /// length of Checker::reports
    pub reports: u64,
}

/// Copy variables of GEN's linearization: each copy's base variable, and a
/// union-find over the copies
#[derive(Default, Clone)]
pub(crate) struct LinUf {
    pub base: HashMap<VarId, VarId>,
    pub parent: HashMap<VarId, VarId>,
    /// debugging: pairs of copies that must stay apart, and whether a merge
    /// of one was reported
    pub watch: Vec<(VarId, VarId)>,
    pub fired: bool,
}

impl LinUf {
    pub(crate) fn find(&self, mut v: VarId) -> VarId {
        while let Some(&p) = self.parent.get(&v) {
            if p == v { break; }
            v = p;
        }
        v
    }
}

/// A registered datum (s, ε) of `trunc n` at an object C with parameters:
/// objects, each with the entries (m, s, ε) of its own datum if it has them
#[derive(Clone)]
pub struct TrScheme {
    pub n: i32,
    pub c: TmId,
    pub s: TmId,
    pub e: TmId,
    pub objs: Vec<(VarId, Option<(i32, VarId, VarId)>)>,
}

pub struct Checker {
    pub st: Store,
    pub gray: Gray,
    pub heads: HashMap<HeadId, HeadInfo>,
    pub head_gens: HashMap<HeadId, Vec<TmId>>,
    pub ty_memo: HashMap<TmId, TyId>,
    /// GEN linearization's own memo, kept only while `lin` is set (the
    /// unions there only grow, so a result found once stays valid in that
    /// session; it never reaches `ty_memo`, review L-1)
    pub(crate) lin_memo: HashMap<TmId, TyId>,
    pub(crate) slots: HashMap<&'static str, TmId>,
    /// betaC at an arrow entry: the generic components of the cones at the
    /// other arrow entries and their arrows θ (a term that mentions them
    /// belongs to another arrow)
    pub(crate) abc_others: Vec<TmId>,
    /// the steps of the betaC construction that failed, in order (its error when it does not close)
    pub(crate) abc_why: Vec<String>,
    /// GEN's linearization (elaborator only): while set, a type mismatch
    /// at an argument is retried as a unification of copy variables
    /// (`acrt.rs`, `gen_linearize`); never set while the kernel checks
    pub(crate) lin: Option<LinUf>,
    pub inv_memo: HashMap<TmId, bool>,
    /// (cohinv.rs): contracted mixed heads, values in 𝔉
    pub contracted: HashMap<HeadId, crate::cohinv::Contracted>,
    pub plain_heads: crate::fxmap::HashSet<HeadId>,
    /// > 0 while the checker checks a head that it built itself (a
    /// contracted head h0, a chain head); user heads get the (v) check
    pub internal_depth: u32,
    pub inv_hyp2: HashMap<VarId, (TmId, TmId)>,
    pub invrule_fail: crate::fxmap::HashSet<TmId>,
    pub renorm_memo: HashMap<TmId, TmId>,
    pub inv_bound: crate::fxmap::HashSet<VarId>,
    pub inv_param_of: HashMap<VarId, (VarId, bool)>,

    /// Inv built from an object's grpd₁ datum
    pub cohinv_datum: usize,

    pub cohinv_given: u64,
    /// (eqv) and eqv° at each dimension of B (primitive heads)
    pub eqv_prims: HashMap<(u32, bool, bool), crate::syntax::OpqId>,
    pub invcoh_memo: HashMap<TmId, (TmId, TmId)>,
    /// an opaque head whose body is invertible: the two further opaque
    /// heads that export its Inv entries c and d (sheet §10)
    pub opq_inv: HashMap<crate::syntax::OpqId, (crate::syntax::OpqId, crate::syntax::OpqId)>,
    /// variables whose Inv was derived from the datum and is kept as the
    /// names c⟨t⟩, d⟨t⟩ (review H-1)
    pub datum_named: crate::fxmap::HashSet<TmId>,
    /// (built, not built, reasons, largest dag, total dag)
    pub cohinv_audit: Option<(u64, u64, HashMap<String, u64>, usize, u64)>,
    /// the audit's node budget per term (`--cohinv-audit`)
    pub eqv_budget: usize,
    pub structure_gens: HashMap<StructureId, Vec<VarId>>,
    /// sheet §6: the displayed C of each morphism cell, and the signatures whose table holds
    /// the generic morphism out of the first parts of a structure
    pub sig_generic_memo: HashMap<(StructureId, u32, Vec<TmId>), (Vec<VarId>, Vec<TmId>)>,
    pub sig_cty_memo: HashMap<(StructureId, u32, Vec<TmId>), (SgK, SgK)>,
    /// star.rs: the coherences written there by shape, with the order of
    /// their entries; the signatures of §7 by name and arguments; the types C
    /// of (con) at (≡) that are checked; and 1_σ at El by p : E → X
    pub star_heads: HashMap<String, (HeadId, Vec<usize>)>,
    pub star_sigs: HashMap<(&'static str, Option<Vs>, Vec<TmId>), StructureId>,
    pub pt_ok: crate::fxmap::HashSet<(bool, TyId, TmId)>,
    pub self_pull_memo: HashMap<TmId, (TmId, TmId)>,
    /// starsig.rs: the family El of a carrier variable; families by their
    /// total object, as candidates for (nat); and those that are checked
    pub el_of: HashMap<TmId, (Vs, Vec<TmId>)>,
    pub families: HashMap<TmId, Vec<(TmId, Fam)>>,
    /// the operation symbols in the order of rocq/Kernel/Operations.v, and
    /// what the rule for terms of ⋆ over Core(Z) uses of core.ktt: the
    /// definitions with their parameters
    pub symbols: Vec<crate::syntax::OpqId>,
    /// The opaque definitions that the type of another one in their block
    /// mentions. The body of that one was checked with them unfolded, so the
    /// rule of the sheet's §10, which has no blocks, needs them unfolded
    pub shown: crate::fxmap::HashSet<crate::syntax::OpqId>,
    /// the heads of `con` and of their (con-β), as terms of (con) at (≡) over
    /// their context: the export writes these
    pub con_terms: HashMap<OpqId, (Vec<VarId>, TmId)>,
    pub core: HashMap<&'static str, (Vec<VarId>, TmId)>,
    /// P₃(C), C₁C, δ₁ and the filler of `trunc 1`, from trunc1.ktt
    pub trunc1: HashMap<&'static str, (Vec<VarId>, TmId)>,
    /// sig.rs: the types C at (mor) and at (lift) that are checked over
    /// their generic telescope
    pub nat_ok: crate::fxmap::HashSet<(StructureId, Vec<TmId>, TyId, Option<WitId>)>,
    pub unit_ok: crate::fxmap::HashSet<(StructureId, Vec<TmId>, TyId, Option<WitId>)>,
    pub fib_checked: crate::fxmap::HashSet<(Vs, TmId, Vec<TmId>)>,
    pub cone_lueq_head: Option<HeadId>,
    pub cone_heads: HashMap<String, HeadId>,
    /// the generic variables of a first signature, and G : [υ] ≡ 1
    pub mf_gen_vars: HashMap<StructureId, Vec<VarId>>,
    pub mf_g_memo: HashMap<StructureId, TmId>,
    /// Λ on cells into a cone is a built term; its components, so
    /// that a coercion can close a gap leg by leg
    pub cone_lamc_of: HashMap<TmId, (StructureId, TmId, Vec<TmId>, Vec<TmId>, Vec<TmId>)>,
    /// Λ on cells into a cone with arrows, mv(σ(1⃗, i), κ₀, κ₁), with its components
    /// (for the (LAM-inv) read, as cone_lamc_cyl for cones)
    pub sig_table_ok: crate::fxmap::HashSet<StructureId>,
    /// signatures that (mor) takes
    pub sig_any_ok: crate::fxmap::HashSet<StructureId>,
    /// S127: the 1-dual of a globular head, for its instances in gap 0
    pub op_head_memo: HashMap<HeadId, R<(HeadId, Vec<usize>)>>,
    /// the proposed clause (LAM-inv), ledger S67(a)
    pub structure_ok: HashMap<StructureId, ()>,
    pub canon: HashMap<&'static str, HeadId>,
    pub cnt: Counters,
    /// untrusted reports shown beside an item (Q4.1 C: the ⊢hpol report)
    pub reports: Vec<String>,
    /// K6: the definition each node came from, with its explicit arguments,
    /// so that error messages print what the author wrote
    pub fold: HashMap<TmId, (String, Vec<TmId>)>,
    /// print heads by their canonical names (`Store::gen_names`), for the
    /// constructions that read printed terms (`ppr`)
    pub canon_print: bool,
    /// entry names of local heads (per head: two heads may share a context)
    pub head_entry_names: HashMap<HeadId, Vec<Vec<String>>>,
    /// explicit (locally maximal) argument positions of each named head
    pub head_explicit: HashMap<HeadId, Vec<u32>>,
    /// print elaborated terms in full (no folding)
    pub raw_print: bool,
    /// heads made by coherence insertion (producer bookkeeping: which
    /// inserted heads survive in a producer's final term)
    pub inserted_heads: crate::fxmap::HashSet<HeadId>,
    /// indexes in normal form (indexnf.rs), an untrusted producer's tables
    pub(crate) idx: crate::indexnf::IndexState,
    /// inside a congruence of gap.rs, whose ends have been compared
    pub(crate) gap_inner: bool,
    /// strict normal forms (fill.rs)
    pub nf_memo: HashMap<TmId, crate::fill::Pt>,
    /// the surface relation ≈ (approx.rs) and its gate on insertion
    pub ax: crate::approx::ApproxState,
    pub surface: bool,
    pub fill_stats: crate::fill::FillStats,
    /// a cache: C ↦ (n, fill_C, ctr_C), the filler and the centre derived
    /// from C's `Trunc(C, n)` entries by `fill_from_datum`
    pub trunc_fill: HashMap<VarId, (i32, TmId, Option<TmId>)>,
    /// the entries (n, s_C, ε_C) of a `Trunc(C, n)` datum
    pub trunc_datum: HashMap<VarId, (i32, TmId, TmId)>,
    /// the grpd₁ datum derived from a variable's `Trunc` entries
    pub trunc_grpd1_memo: HashMap<TmId, Option<(TmId, TmId)>>,
    /// S94: registered data (`-- kcheck: trunc-datum S E`): a closed object C
    /// ↦ (n, s_C, ε_C), two checked lets whose types are those of the datum
    pub trunc_reg: HashMap<TmId, (i32, TmId, TmId)>,
    /// S94: registered data with parameters
    pub trunc_schemes: Vec<TrScheme>,
    /// object ↦ the schemes that it is an instance of, highest level first,
    /// with the objects put for their parameters (`reg_match`)
    pub trunc_match: HashMap<TmId, Vec<(usize, Vec<TmId>)>>,
    /// registered steps (T-cum): level n ↦ a datum of trunc n + 1 at a
    /// variable C, from C's datum of trunc n (`-- kcheck: trunc-datum`)
    pub trunc_up: HashMap<i32, TrScheme>,
    /// the lemmas for (T-lim) at n = 1 (tlimone.rs)
    pub(crate) trunc_lim1: crate::tlimone::Lim1,
    /// (SLOT-coh) heads accepted so far (`notes/slot-coherence.md`): they may
    /// occur in the types of further (SLOT-coh) heads
    pub slot_heads: crate::fxmap::HashSet<HeadId>,
    /// the one cell of a (planar) head's type, over its chain of shapes: its
    /// generators, each one entry of the head for each shape
    pub slot_w: HashMap<HeadId, std::rc::Rc<Vec<Vec<usize>>>>,
    /// and the values of the ends of its type, lowest first
    pub slot_f: HashMap<HeadId, std::rc::Rc<Vec<(Vec<Vec<usize>>, Vec<Vec<usize>>)>>>,
    /// an object variable's grpd_k datum (k, c_C, d_C), Inv(ev_k)
    pub grpd_datum: HashMap<VarId, (u32, TmId, TmId)>,
    /// the cones Δ_k(C) of grpdk.rs
    pub globe_cones: HashMap<(TmId, usize), StructureId>,
    /// the cells N_e of grpdk.rs at a structure σ: C and p
    pub grpdk_names: HashMap<(StructureId, Vec<TmId>), (TyId, TmId)>,
    /// a cell variable's entries of Inv(□_t), the datum `Ps(t)` (ps.rs)
    pub ps_hyp: HashMap<VarId, (TmId, TmId)>,
    pub ps_param_of: HashMap<VarId, (VarId, bool)>,
    /// a map's entries of Inv(□_m), the datum `Mix(m)`
    pub mix_hyp: HashMap<VarId, (TmId, TmId)>,
    pub mix_param_of: HashMap<VarId, (VarId, bool)>,
    /// the moves of psn.rs, by the shape of their context
    pub psn_moves: HashMap<String, crate::psn::Sandwich>,
    /// the coherences of ps.rs, per number of inputs
    pub ps_moved: HashMap<usize, [HeadId; 5]>,
    /// the datum parameters c_C, d_C of a let, by C and which one
    pub grpd_param_of: HashMap<VarId, (VarId, u32, bool)>,
    /// the converse: fill_C or ctr_C ↦ (C, n, is ctr)
    pub fill_of: HashMap<VarId, (VarId, i32, bool)>,
    /// the truncation witnesses in the last checked item's term, by
    /// provenance (declared filler, Cum, Lim)
    pub last_trw: [u64; 6],
    /// terms and types that `trunc_provenance` went through and that contain
    /// nothing it counts, for this number of declared fillers
    trw_none: (crate::fxmap::HashSet<TmId>, crate::fxmap::HashSet<TyId>, usize),
}

pub(crate) type R<T> = Result<T, String>;

impl Checker {
    pub fn new() -> Checker {
        let mut c = Checker {
            st: Store::new(),
            gray: Gray::new(),
            heads: HashMap::new(),
            head_gens: HashMap::new(),
            ty_memo: HashMap::new(),
            lin_memo: HashMap::new(),
            slots: HashMap::new(),
            abc_others: vec![],
            abc_why: vec![],
            lin: None,
            inv_memo: HashMap::new(),
            contracted: HashMap::new(),
            plain_heads: Default::default(),
            internal_depth: 0,
            inv_hyp2: HashMap::new(),
            invrule_fail: Default::default(),
            renorm_memo: HashMap::new(),
            inv_bound: Default::default(),
            inv_param_of: HashMap::new(),
            cohinv_datum: 0,
            cohinv_given: 0,
            eqv_prims: HashMap::new(),
            invcoh_memo: HashMap::new(),
            opq_inv: HashMap::new(),
            datum_named: Default::default(),
            cohinv_audit: None,
            eqv_budget: usize::MAX,
            structure_gens: HashMap::new(),
            sig_generic_memo: HashMap::new(),
            sig_cty_memo: HashMap::new(),
            star_heads: HashMap::new(),
            star_sigs: HashMap::new(),
            pt_ok: Default::default(),
            self_pull_memo: HashMap::new(),
            el_of: HashMap::new(),
            families: HashMap::new(),
            symbols: vec![],
            shown: crate::fxmap::HashSet::new(),
            con_terms: HashMap::new(),
            core: HashMap::new(),
            trunc1: HashMap::new(),
            nat_ok: Default::default(),
            unit_ok: Default::default(),
            fib_checked: Default::default(),
            cone_lueq_head: None,
            cone_heads: HashMap::new(),
            mf_gen_vars: HashMap::new(),
            mf_g_memo: HashMap::new(),
            cone_lamc_of: HashMap::new(),
            sig_table_ok: crate::fxmap::HashSet::new(),
            sig_any_ok: crate::fxmap::HashSet::new(),
            op_head_memo: HashMap::new(),
            structure_ok: HashMap::new(),
            canon: HashMap::new(),
            cnt: Counters::default(),
            reports: vec![],
            fold: HashMap::new(),
            canon_print: false,
            head_entry_names: HashMap::new(),
            head_explicit: HashMap::new(),
            raw_print: false,
            inserted_heads: Default::default(),
            gap_inner: false,
            idx: Default::default(),
            nf_memo: HashMap::new(),
            ax: Default::default(),
            surface: false,
            fill_stats: Default::default(),
            trunc_fill: HashMap::new(),
            trunc_datum: HashMap::new(),
            trunc_grpd1_memo: HashMap::new(),
            trunc_up: HashMap::new(),
            trunc_lim1: HashMap::new(),
            trunc_reg: HashMap::new(),
            trunc_schemes: vec![],
            trunc_match: HashMap::new(),
            slot_heads: crate::fxmap::HashSet::new(),
            slot_w: HashMap::new(),
            slot_f: HashMap::new(),
            grpd_datum: HashMap::new(),
            globe_cones: HashMap::new(),
            grpdk_names: HashMap::new(),
            ps_hyp: HashMap::new(),
            ps_param_of: HashMap::new(),
            mix_hyp: HashMap::new(),
            mix_param_of: HashMap::new(),
            psn_moves: HashMap::new(),
            ps_moved: HashMap::new(),
            grpd_param_of: HashMap::new(),
            fill_of: HashMap::new(),
            last_trw: [0; 6],
            trw_none: Default::default(),
        };
        c.build_canonical();
        c
    }

    // ---------------------------------------------------------------
    // Canonical coherence heads used in the types of the inverse laws and of structures.

    pub(crate) fn kcell_ty(&mut self, k: u32) -> TyId {
        if k == 0 {
            return self.st.star;
        }
        let lower = self.kcell_ty(k - 1);
        let a = self.st.lvl(2 * k - 2);
        let b = self.st.lvl(2 * k - 1);
        self.st.arr(lower, a, b)
    }
    pub fn kcell_ty_pub(&mut self, k: u32) -> TyId {
        self.kcell_ty(k)
    }
    pub fn sphere_pub(&mut self, k: u32) -> Vec<Entry> {
        self.sphere(k)
    }
    pub(crate) fn sphere(&mut self, k: u32) -> Vec<Entry> {
        let mut es = vec![];
        for i in 0..k {
            let t = self.kcell_ty(i);
            es.push(Entry { ty: t });
            es.push(Entry { ty: t });
        }
        es
    }
    pub fn mk_head(&mut self, es: Vec<Entry>, ty: TyId, name: &str) -> HeadId {
        let c = self.st.ctxs.intern(es);
        let h = self.st.heads.intern(Head { ctx: c, ty, disp: 0 });
        self.st.head_names.entry(h).or_insert(name.to_string());
        self.st.add_gen_name(h, name, false);
        let h2 = self.displayed(h);
        self.st.add_gen_name(h2, name, false);
        h2
    }
    /// The binary composite of (k+1)-cells along a k-cell, any k.
    pub fn comp_head(&mut self, k: u32) -> HeadId {
        let mut es = self.sphere(k);
        let tk = self.kcell_ty(k);
        let (a, b, c) = (self.st.lvl(2 * k), self.st.lvl(2 * k + 1), self.st.lvl(2 * k + 3));
        let fa = self.st.arr(tk, a, b);
        let gb = self.st.arr(tk, b, c);
        for t in [tk, tk, fa, tk, gb] {
            es.push(Entry { ty: t });
        }
        let ty = self.st.arr(tk, a, c);
        self.mk_head(es, ty, "comp")
    }
    fn build_canonical(&mut self) {
        for k in 0..4u32 {
            // identity on a k-cell
            let mut es = self.sphere(k);
            let tk = self.kcell_ty(k);
            es.push(Entry { ty: tk });
            let x = self.st.lvl(2 * k);
            let ty = self.st.arr(tk, x, x);
            let h = self.mk_head(es, ty, "id");
            self.canon.insert(["id0", "id1", "id2", "id3"][k as usize], h);
            // binary composite of (k+1)-cells along a k-cell
            let mut es = self.sphere(k);
            let (a, b, c) = (self.st.lvl(2 * k), self.st.lvl(2 * k + 1), self.st.lvl(2 * k + 3));
            let fa = self.st.arr(tk, a, b);
            let gb = self.st.arr(tk, b, c);
            es.push(Entry { ty: tk });
            es.push(Entry { ty: tk });
            es.push(Entry { ty: fa });
            es.push(Entry { ty: tk });
            es.push(Entry { ty: gb });
            let ty = self.st.arr(tk, a, c);
            let h = self.mk_head(es, ty, "comp");
            self.canon.insert(["comp0", "comp1", "comp2", "comp3"][k as usize], h);
            // ternary composite
            let mut es = self.sphere(k);
            let d = self.st.lvl(2 * k + 5);
            let hc = self.st.arr(tk, c, d);
            for t in [tk, tk, fa, tk, gb, tk, hc] {
                es.push(Entry { ty: t });
            }
            let ty = self.st.arr(tk, a, d);
            let h = self.mk_head(es, ty, "comp3");
            self.canon.insert(["comp3_0", "comp3_1", "comp3_2", "comp3_3"][k as usize], h);
        }
        let s = self.st.star;
        let l: Vec<TmId> = (0..9).map(|i| self.st.lvl(i)).collect();
        let c0 = self.canon["comp0"];
        // whiskL: (x, y, f : x→y, z, g h : y→z, α : g→h) : f;g → f;h
        {
            let fty = self.st.arr(s, l[0], l[1]);
            let gty = self.st.arr(s, l[1], l[3]);
            let aty = self.st.arr(gty, l[4], l[5]);
            let es = vec![s, s, fty, s, gty, gty, aty].into_iter().map(|ty| Entry { ty }).collect();
            let fg = self.st.tm(Tm::Coh(c0, vec![l[0], l[1], l[2], l[3], l[4]]));
            let fh = self.st.tm(Tm::Coh(c0, vec![l[0], l[1], l[2], l[3], l[5]]));
            let xz = self.st.arr(s, l[0], l[3]);
            let ty = self.st.arr(xz, fg, fh);
            let h = self.mk_head(es, ty, "whiskL");
            self.canon.insert("whiskL", h);
        }
        // whiskR: (x, y, f g : x→y, α : f→g, z, h : y→z) : f;h → g;h
        {
            let fty = self.st.arr(s, l[0], l[1]);
            let aty = self.st.arr(fty, l[2], l[3]);
            let hty = self.st.arr(s, l[1], l[5]);
            let es = vec![s, s, fty, fty, aty, s, hty].into_iter().map(|ty| Entry { ty }).collect();
            let fh = self.st.tm(Tm::Coh(c0, vec![l[0], l[1], l[2], l[5], l[6]]));
            let gh = self.st.tm(Tm::Coh(c0, vec![l[0], l[1], l[3], l[5], l[6]]));
            let xz = self.st.arr(s, l[0], l[5]);
            let ty = self.st.arr(xz, fh, gh);
            let h = self.mk_head(es, ty, "whiskR");
            self.canon.insert("whiskR", h);
        }
        // whiskR2: (x, y, f g : x→y, a b : f→g, m : a→b, z, h : y→z) :
        // whiskR(a, h) → whiskR(b, h), the whisker of a level-2 cell by a map
        // (Agda's Cy.rwT 0 2; read by the tail's use rule, S78(a1′))
        {
            let wr = self.canon["whiskR"];
            let fty = self.st.arr(s, l[0], l[1]);
            let aty = self.st.arr(fty, l[2], l[3]);
            let mty = self.st.arr(aty, l[4], l[5]);
            let hty = self.st.arr(s, l[1], l[7]);
            let es = vec![s, s, fty, fty, aty, aty, mty, s, hty].into_iter().map(|ty| Entry { ty }).collect();
            let ah = self.st.tm(Tm::Coh(wr, vec![l[0], l[1], l[2], l[3], l[4], l[7], l[8]]));
            let bh = self.st.tm(Tm::Coh(wr, vec![l[0], l[1], l[2], l[3], l[5], l[7], l[8]]));
            let fh = self.st.tm(Tm::Coh(c0, vec![l[0], l[1], l[2], l[7], l[8]]));
            let gh = self.st.tm(Tm::Coh(c0, vec![l[0], l[1], l[3], l[7], l[8]]));
            let xz = self.st.arr(s, l[0], l[7]);
            let fhgh = self.st.arr(xz, fh, gh);
            let ty = self.st.arr(fhgh, ah, bh);
            let h = self.mk_head(es, ty, "whiskR2");
            self.canon.insert("whiskR2", h);
        }
        // assoc': (x,y,f,z,g,w,h) : f;(g;h) → (f;g);h
        {
            let f = self.st.arr(s, l[0], l[1]);
            let g = self.st.arr(s, l[1], l[3]);
            let hh = self.st.arr(s, l[3], l[5]);
            let es = vec![s, s, f, s, g, s, hh].into_iter().map(|ty| Entry { ty }).collect();
            let gh = self.st.tm(Tm::Coh(c0, vec![l[1], l[3], l[4], l[5], l[6]]));
            let lhs = self.st.tm(Tm::Coh(c0, vec![l[0], l[1], l[2], l[5], gh]));
            let fg = self.st.tm(Tm::Coh(c0, vec![l[0], l[1], l[2], l[3], l[4]]));
            let rhs = self.st.tm(Tm::Coh(c0, vec![l[0], l[3], fg, l[5], l[6]]));
            let xw = self.st.arr(s, l[0], l[5]);
            let ty = self.st.arr(xw, lhs, rhs);
            let h = self.mk_head(es, ty, "assoc'");
            self.canon.insert("assoc'", h);
            let es2 = self.st.heads.get(h).ctx;
            let es2 = self.st.ctxs.get(es2).clone();
            let ty2 = self.st.arr(xw, rhs, lhs);
            let h2 = self.mk_head(es2, ty2, "assoc");
            self.canon.insert("assoc", h2);
        }
        // ru': (x, y, f) : f → f;id(y)
        {
            let f = self.st.arr(s, l[0], l[1]);
            let es = vec![s, s, f].into_iter().map(|ty| Entry { ty }).collect();
            let idy = self.st.tm(Tm::Coh(self.canon["id0"], vec![l[1]]));
            let fid = self.st.tm(Tm::Coh(c0, vec![l[0], l[1], l[2], l[1], idy]));
            let xy = self.st.arr(s, l[0], l[1]);
            let ty = self.st.arr(xy, l[2], fid);
            let h = self.mk_head(es, ty, "ru'");
            self.canon.insert("ru'", h);
            // ru: (x, y, f) : f;id(y) → f
            let es2 = self.st.heads.get(h).ctx;
            let es2 = self.st.ctxs.get(es2).clone();
            let ty2 = self.st.arr(xy, fid, l[2]);
            let h2 = self.mk_head(es2, ty2, "ru");
            self.canon.insert("ru", h2);
        }
    }

    pub fn sphere_args(&self, t: TyId) -> Vec<TmId> {
        match self.st.tyd(t).clone() {
            Ty::Multi(..) | Ty::Eqv(..) => vec![],
            Ty::Star => vec![],
            Ty::Arr(a, s, u) | Ty::Gap(_, a, s, u) => {
                let mut v = self.sphere_args(a);
                v.push(s);
                v.push(u);
                v
            }
        }
    }

    /// t ; s, composed along their common boundary.
    pub fn comp(&mut self, t: TmId, s: TmId) -> R<TmId> {
        let tt = self.infer(t)?;
        let ts = self.infer(s)?;
        let (a, x, y) = self.arr_parts(tt, "composite, left")?;
        let (a2, y2, z) = self.arr_parts(ts, "composite, right")?;
        if a != a2 || y != y2 {
            return Err(format!("cannot compose {} and {}: boundaries differ", self.pp(t), self.pp(s)));
        }
        let k = self.st.ty_dim(a);
        let h = self.canon[["comp0", "comp1", "comp2", "comp3"].get(k as usize).ok_or("dimension too high")?];
        let mut sig = self.sphere_args(a);
        sig.extend([x, y, t, z, s]);
        Ok(self.st.tm(Tm::Coh(h, sig)))
    }
    pub fn comp3(&mut self, t: TmId, s: TmId, r: TmId) -> R<TmId> {
        let tt = self.infer(t)?;
        let (a, x, y) = self.arr_parts(tt, "composite")?;
        let (_, _, z) = { let ts = self.infer(s)?; self.arr_parts(ts, "composite")? };
        let (_, _, w) = { let tr = self.infer(r)?; self.arr_parts(tr, "composite")? };
        let k = self.st.ty_dim(a);
        let h = self.canon[["comp3_0", "comp3_1", "comp3_2", "comp3_3"].get(k as usize).ok_or("dimension too high")?];
        let mut sig = self.sphere_args(a);
        sig.extend([x, y, t, z, s, w, r]);
        Ok(self.st.tm(Tm::Coh(h, sig)))
    }
    /// an empty slot at an input X of a multimap
    pub(crate) fn slot(&mut self, x: TmId) -> R<TmId> {
        self.obj(x)?;
        Ok(self.mm(Mm::Slot, vec![x]))
    }

    pub(crate) fn is_slot(&self, t: TmId) -> bool {
        matches!(self.st.tmd(t), Tm::MM(Mm::Slot, _))
    }

    pub fn id(&mut self, x: TmId) -> R<TmId> {
        let tx = self.infer(x)?;
        let k = self.st.ty_dim(tx);
        let h = self.canon[["id0", "id1", "id2", "id3"].get(k as usize).ok_or("dimension too high")?];
        let mut sig = self.sphere_args(tx);
        sig.push(x);
        Ok(self.st.tm(Tm::Coh(h, sig)))
    }
    /// f ◃ α for a 1-cell f and a 2-cell α.
    pub fn whisk_l(&mut self, f: TmId, a: TmId) -> R<TmId> {
        let tf = self.infer(f)?;
        let (_, x, y) = self.arr_parts(tf, "whiskering")?;
        let ta = self.infer(a)?;
        let (b, g, h) = self.arr_parts(ta, "whiskering")?;
        let (_, _, z) = self.arr_parts(b, "whiskering")?;
        let hd = self.canon["whiskL"];
        Ok(self.st.tm(Tm::Coh(hd, vec![x, y, f, z, g, h, a])))
    }
    /// α ▹ h for a 2-cell α and a 1-cell h.
    pub fn whisk_r(&mut self, a: TmId, h: TmId) -> R<TmId> {
        let ta = self.infer(a)?;
        let (b, f, g) = self.arr_parts(ta, "whiskering")?;
        let (_, x, y) = self.arr_parts(b, "whiskering")?;
        let th = self.infer(h)?;
        let (_, _, z) = self.arr_parts(th, "whiskering")?;
        let hd = self.canon["whiskR"];
        Ok(self.st.tm(Tm::Coh(hd, vec![x, y, f, g, a, z, h])))
    }
    /// ru(f) : f ; id(y) ⇒ f for a 1-cell f : x → y.
    pub fn ru(&mut self, f: TmId) -> R<TmId> {
        let (_, x, y) = { let t = self.infer(f)?; self.arr_parts(t, "unitor")? };
        let hd = self.canon["ru"];
        Ok(self.st.tm(Tm::Coh(hd, vec![x, y, f])))
    }
    /// ru'(f) : f ⇒ f ; id(y).
    pub fn ru_inv(&mut self, f: TmId) -> R<TmId> {
        let (_, x, y) = { let t = self.infer(f)?; self.arr_parts(t, "unitor")? };
        let hd = self.canon["ru'"];
        Ok(self.st.tm(Tm::Coh(hd, vec![x, y, f])))
    }
    /// (f ; g) ; h ⇒ f ; (g ; h)
    pub fn assoc_fwd(&mut self, f: TmId, g: TmId, h: TmId) -> R<TmId> {
        self.assoc_at("assoc", f, g, h)
    }
    pub fn assoc_r(&mut self, f: TmId, g: TmId, h: TmId) -> R<TmId> {
        self.assoc_at("assoc'", f, g, h)
    }
    fn assoc_at(&mut self, n: &'static str, f: TmId, g: TmId, h: TmId) -> R<TmId> {
        let (_, x, y) = { let t = self.infer(f)?; self.arr_parts(t, "assoc")? };
        let (_, _, z) = { let t = self.infer(g)?; self.arr_parts(t, "assoc")? };
        let (_, _, w) = { let t = self.infer(h)?; self.arr_parts(t, "assoc")? };
        let hd = self.canon[n];
        Ok(self.st.tm(Tm::Coh(hd, vec![x, y, f, z, g, w, h])))
    }

    pub(crate) fn arr_parts(&self, t: TyId, what: &str) -> R<(TyId, TmId, TmId)> {
        match self.st.tyd(t) {
            Ty::Multi(..) => Err(format!("{}: expected an arrow type, got a multimap type", what)),
            Ty::Arr(a, s, u) => Ok((*a, *s, *u)),
            Ty::Star => Err(format!("{}: expected an arrow type, got ⋆", what)),
            Ty::Eqv(..) => Err(format!("{}: expected an arrow type, got an ≡-type", what)),
            Ty::Gap(g, ..) => Err(format!("{}: expected an arrow type in the last gap, got a cell in gap {}", what, g)),
        }
    }
    /// the parts of an arrow type in any gap
    pub(crate) fn cell_parts(&self, t: TyId, what: &str) -> R<(TyId, TmId, TmId)> {
        match self.st.tyd(t) {
            Ty::Gap(_, a, s, u) => Ok((*a, *s, *u)),
            _ => self.arr_parts(t, what),
        }
    }
    pub(crate) fn map_ty(&mut self, a: TmId, b: TmId) -> TyId {
        // S1′: a map out of a list apex is the multimap (W₁, …, W_k ▸ b)
        if let Tm::MM(Mm::Lst, ws) = self.st.tmd(a).clone() {
            return self.st.multi(ws, b);
        }
        let s = self.st.star;
        self.st.arr(s, a, b)
    }

    // ---------------------------------------------------------------
    // Pretty printing (for errors).

    /// The smallest differing subterms of two types (for debugging).
    pub fn ty_diff(&self, a: TyId, b: TyId) -> String {
        match (self.st.tyd(a).clone(), self.st.tyd(b).clone()) {
            (Ty::Arr(x, s, t), Ty::Arr(y, u, v)) => {
                if x != y { return self.ty_diff(x, y); }
                if s != u { return self.tm_diff(s, u); }
                self.tm_diff(t, v)
            }
            (Ty::Eqv(x, s, t), Ty::Eqv(y, u, v)) => {
                if x != y { return self.ty_diff(x, y); }
                if s != u { return self.tm_diff(s, u); }
                self.tm_diff(t, v)
            }
            _ => format!("{}  VS  {}", self.pp_ty(a), self.pp_ty(b)),
        }
    }
    pub fn tm_diff(&self, a: TmId, b: TmId) -> String {
        let (na, ca) = self.tm_split(a);
        let (nb, cb) = self.tm_split(b);
        if na == nb && ca.len() == cb.len() {
            for (x, y) in ca.iter().zip(cb.iter()) {
                if x != y {
                    return self.tm_diff(*x, *y);
                }
            }
        }
        format!("{}  VS  {}", self.pp(a), self.pp(b))
    }

    pub fn pp(&self, t: TmId) -> String {
        let mut s = String::new();
        self.pp_into(t, &mut s, 0);
        if s.chars().count() > 400 && !PP_FULL.load(std::sync::atomic::Ordering::Relaxed) {
            let cut: String = s.chars().take(400).collect();
            format!("{}…", cut)
        } else {
            s
        }
    }
    pub fn pp_into_pub(&self, t: TmId, out: &mut String) { self.pp_into(t, out, 0) }
    fn pp_into(&self, t: TmId, out: &mut String, depth: u32) {
        if out.len() > 2000 && !PP_FULL.load(std::sync::atomic::Ordering::Relaxed) {
            return;
        }
        let join = |c: &Checker, v: &[TmId], out: &mut String| {
            for (i, x) in v.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                c.pp_into(*x, out, depth + 1);
            }
        };
        if !self.raw_print {
            if let Some((n, args)) = self.fold.get(&t) {
                out.push_str(n);
                if !args.is_empty() {
                    out.push('(');
                    join(self, args, out);
                    out.push(')');
                }
                return;
            }
        }
        match self.st.tmd(t) {
            Tm::MM(k, a) => {
                let a = a.clone();
                let p = |i: usize, out: &mut String| self.pp_into(a[i], out, depth + 1);
                match k {
                    // Q8.2: residuals by position, A\C and C/A
                    Mm::Tensor => { out.push('('); p(0, out); out.push_str(" ⊗ "); p(1, out); out.push(')'); }
                    Mm::LRes => { out.push('('); p(0, out); out.push('\\'); p(1, out); out.push(')'); }
                    Mm::RRes => { out.push('('); p(0, out); out.push('/'); p(1, out); out.push(')'); }
                    Mm::Tt => out.push_str("tt()"),
                    Mm::Lst => { out.push_str("lst("); for i in 0..a.len() { if i > 0 { out.push_str(", "); } p(i, out); } out.push(')'); }
                    _ => {
                        let (name, pre) = match k {
                            Mm::Pair => ("mpair".to_string(), String::new()),
                            Mm::EvL => ("evl".into(), String::new()),
                            Mm::EvR => ("evr".into(), String::new()),
                            Mm::Comp => ("mcomp".into(), String::new()),
                            Mm::Slot => {
                                out.push('_');
                                return;
                            }
                            Mm::CutC(r) | Mm::CutE(r) => (
                                if matches!(k, Mm::CutC(_)) { "cutc".into() } else { "cute".into() },
                                match r { Row::L => "l; ".into(), Row::R => "r; ".into(), Row::Pair(i) => format!("pair{}; ", i), Row::Unit(i) => format!("unit{}; ", i) },
                            ),
                            _ => unreachable!(),
                        };
                        out.push_str(&name);
                        out.push('(');
                        out.push_str(&pre);
                        for i in 0..a.len() {
                            if i > 0 {
                                out.push_str(if *k == Mm::Comp && i == 1 { "; " } else { ", " });
                            }
                            p(i, out);
                        }
                        out.push(')');
                    }
                }
            }
            Tm::Var(v) => out.push_str(&self.st.vars[*v as usize].name),
            Tm::Lvl(i) => out.push_str(&format!("#{}", i)),
            Tm::BVar(d, j) => out.push_str(&format!("^{}.{}", d, j)),
            Tm::Coh(h, s) if !self.raw_print && self.head_explicit.contains_key(h) && self.st.head_names.contains_key(h) => {
                out.push_str(&self.st.head_names[h]);
                let ex: Vec<TmId> = self.head_explicit[h].iter().map(|&i| s[i as usize]).collect();
                out.push('(');
                join(self, &ex, out);
                out.push(')');
            }
            Tm::Coh(h, s) => {
                let nm = if self.canon_print { self.st.canon_name(*h) } else { self.st.head_names.get(h) };
                out.push_str(nm.map(|x| x.as_str()).unwrap_or("coh"));
                out.push('[');
                join(self, s, out);
                out.push(']');
            }
            Tm::Des(k, x) => {
                out.push_str(match k { DesKind::L => "inv_l(", DesKind::R => "inv_r(", DesKind::Lam => "inv_lam(", DesKind::Rho => "inv_rho(", DesKind::GivC => "c⟨", DesKind::GivD => "d⟨" });
                self.pp_into(*x, out, depth + 1);
                out.push(')');
            }

            Tm::Res(k, a) => {
                let nm = match k {
                    ResK::Cell(Row::L) => "rescellL",
                    ResK::Cell(_) => "rescellR",
                    ResK::U(Row::L, _) => "resunitL",
                    ResK::U(..) => "resunitR",
                    ResK::UB(Row::L, _) => "resunitβL",
                    ResK::UB(..) => "resunitβR",
                    ResK::Pt(..) => "con",
                    ResK::PtB(..) => "conβ",
                };
                out.push_str(nm);
                out.push('(');
                for (i, x) in a.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    self.pp_into(*x, out, depth + 1);
                }
                out.push(')');
            }
            Tm::Sg(k, b, a) => {
                let nm = match k {
                    SgK::Car(j) => format!("U{}", j),
                    SgK::Up(j) => format!("υ{}", j),
                    SgK::Lift(j) => format!("lift{}", j),
                    SgK::Nat(_) | SgK::NatV(..) => "nat".into(),
                    SgK::NatB(_) | SgK::NatVB(..) => "natβ".into(),
                    SgK::Unit(_) => "unit".into(),
                    SgK::UnitB(_) => "unitβ".into(),
                    SgK::ArrL => "dlift".into(),
                    SgK::ArrK0 => "dlift0".into(),
                    SgK::ArrK1 => "dlift1".into(),
                    SgK::ArrKi => "dlifti".into(),
                    SgK::ArrU(_) => "arrunit".into(),
                    SgK::ArrUB(_) => "arrunitβ".into(),
                };
                out.push_str(&format!("{}(B{}", nm, b));
                for x in a {
                    out.push_str(", ");
                    self.pp_into(*x, out, depth + 1);
                }
                out.push(')');
            }









            Tm::Opq(o, a) => {
                let d = &self.st.opqs[*o as usize];
                out.push_str(&d.name);
                let shown: Vec<TmId> = a.iter().zip(d.explicit.iter()).filter(|(_, e)| **e).map(|(x, _)| *x).collect();
                if !shown.is_empty() {
                    out.push('(');
                    join(self, &shown, out);
                    out.push(')');
                }
            }
        }
    }
    // ---------------------------------------------------------------
    // Chapter 8: multimaps (S73(c)). A slice of `Gray/Biclosed/Syntax`:
    // objects ⊗, \, /; corollas m, e^ℓ, e^r, tt; planar substitution; the
    // n = 0 goals c and ε of the left, right, pair and unit rows. Cells over
    // a multimap type have their time slot in the rightmost gap; cells in
    // inner gaps, the probe pair row, pseudo gaps and n ≥ 1 cuts are not here.

    /// (inputs, output) of an operation type; None for a cell type or ⋆.
    pub fn op_parts(&self, t: TyId) -> Option<(Vec<TmId>, TmId)> {
        match self.st.tyv(t) {
            Ty::Multi(ins, out) => Some((ins, out)),
            Ty::Arr(a, x, z) if a == self.st.star => Some((vec![x], z)),
            _ => None,
        }
    }

    fn obj(&mut self, x: TmId) -> R<()> {
        self.not_list(x)?;
        if self.infer(x)? != self.st.star {
            return Err(format!("{} is not an object", self.pp(x)));
        }
        Ok(())
    }

    fn is_list(&self, x: TmId) -> bool {
        matches!(self.st.tmd(x), Tm::MM(Mm::Lst, _))
    }

    /// `lst(W₁, …, W_k)` is a way to write the sources of a map or of a
    /// coherence (S1′). It is no object: the sheet has (lift), ⊗ and targets
    /// at objects only, and derives what holds at a list (vignette 112)
    pub(crate) fn not_list(&self, x: TmId) -> R<()> {
        if self.is_list(x) {
            return Err(format!("{} is a list of sources, not an object (use a tensor)", self.pp(x)));
        }
        Ok(())
    }

    pub fn top_obj(&mut self) -> TmId {
        // ⊤ is the cone Last{ (W : *) }
        let star = self.st.star;
        let b = self.st.structures.intern(Structure::Sig(true, vec![Entry { ty: star }], vec![vec![]], vec![]));
        self.st.structure_names.entry(b).or_insert(vec!["W".into()]);
        self.st.tm(Tm::Sg(SgK::Car(0), b, vec![]))
    }

    pub(crate) fn mm(&mut self, k: Mm, a: Vec<TmId>) -> TmId {
        self.st.tm(Tm::MM(k, a))
    }

    fn infer_mm(&mut self, k: Mm, a: &[TmId]) -> R<TyId> {
        let arity = |n: usize| -> R<()> {
            if a.len() != n {
                Err(format!("this chapter 8 former takes {} arguments", n))
            } else {
                Ok(())
            }
        };
        match k {
            Mm::Tensor | Mm::LRes | Mm::RRes => {
                arity(2)?;
                self.obj(a[0])?;
                self.obj(a[1])?;
                Ok(self.st.star)
            }
            Mm::Pair => {
                arity(2)?;
                self.obj(a[0])?;
                self.obj(a[1])?;
                let t = self.mm(Mm::Tensor, a.to_vec());
                Ok(self.st.multi(a.to_vec(), t))
            }
            Mm::EvL => {
                arity(2)?;
                self.obj(a[0])?;
                self.obj(a[1])?;
                let r = self.mm(Mm::LRes, vec![a[0], a[1]]);
                Ok(self.st.multi(vec![a[0], r], a[1]))
            }
            Mm::EvR => {
                arity(2)?;
                self.obj(a[0])?;
                self.obj(a[1])?;
                let r = self.mm(Mm::RRes, vec![a[1], a[0]]);
                Ok(self.st.multi(vec![r, a[0]], a[1]))
            }
            Mm::Tt => {
                arity(0)?;
                let t = self.top_obj();
                Ok(self.st.multi(vec![], t))
            }
            Mm::Comp => self.infer_mcomp(a),
            Mm::Slot => Err("an empty slot `_` stands only among the arguments of mcomp".into()),
            // S1′: the list object ⟪W₁, …, W_k⟫ (k ≠ 1) is an object, and a
            // multimap (W₁, …, W_k ▸ Z) is a map out of it (the multimap form's ⟪–⟫)
            Mm::Lst => {
                if a.len() == 1 {
                    return Err("lst(W) of one item is W itself; write W".into());
                }
                for x in a.iter() {
                    self.obj(*x)?;
                }
                Ok(self.st.star)
            }
            Mm::CutC(row) | Mm::CutE(row) => {
                arity(1)?;
                let b = a[0];
                let tb = self.infer(b)?;
                let (ins, z) = self.op_parts(tb).ok_or("a cut's ball b must be an operation (n = 0)")?;
                let n = ins.len();
                // H and r(c) for c the goal
                let (h_ins, h_out): (Vec<TmId>, TmId) = match row {
                    Row::L => {
                        if n == 0 {
                            return Err("the left row needs an input to curry".into());
                        }
                        (ins[1..].to_vec(), self.mm(Mm::LRes, vec![ins[0], z]))
                    }
                    Row::R => {
                        if n == 0 {
                            return Err("the right row needs an input to curry".into());
                        }
                        (ins[..n - 1].to_vec(), self.mm(Mm::RRes, vec![z, ins[n - 1]]))
                    }
                    Row::Pair(i) => {
                        let i = i as usize;
                        if i + 1 >= n {
                            return Err(format!("the pair row at slot {} needs inputs {} and {}", i, i, i + 1));
                        }
                        let mut h = ins[..i].to_vec();
                        h.push(self.mm(Mm::Tensor, vec![ins[i], ins[i + 1]]));
                        h.extend_from_slice(&ins[i + 2..]);
                        (h, z)
                    }
                    Row::Unit(i) => {
                        let i = i as usize;
                        if i > n {
                            return Err(format!("the unit row at slot {} is past the last input", i));
                        }
                        let mut h = ins[..i].to_vec();
                        h.push(self.top_obj());
                        h.extend_from_slice(&ins[i..]);
                        (h, z)
                    }
                };
                let hty = self.st.multi(h_ins.clone(), h_out);
                if let Mm::CutC(_) = k {
                    return Ok(hty);
                }
                if matches!(row, Row::L | Row::R) {
                    return Err("ε at the residual rows is |rescell(row; σ)| (sheet §6), not a primitive".into());
                }
                let c = self.mm(Mm::CutC(row), vec![b]);
                let rc = self.row_restrict(row, c, &h_ins, h_out, &ins, z)?;
                let trc = self.infer(rc)?;
                if trc != tb {
                    return Err(format!("internal: r(c) has type {}, expected {}", self.pp_ty(trc), self.pp_ty(tb)));
                }
                Ok(self.st.arr(tb, rc, b))
            }
        }
    }

    /// A chain of currying steps from tt to exp (each the left or right row),
    /// found by peeling exp's residual outputs and tt's: (term, steps).
    pub fn curry_path(&mut self, t: TmId, tt: TyId, exp: TyId, fuel: u32) -> R<Option<(TmId, u64)>> {
        if tt == exp {
            return Ok(Some((t, 0)));
        }
        if fuel == 0 {
            return Ok(None);
        }
        let (Some((ai, az)), Some((ei, ez))) = (self.op_parts(tt), self.op_parts(exp)) else { return Ok(None) };
        // exp = (Φ |> A\C): reach (A, Φ |> C) and curry; (Φ |> C/A): reach (Φ, A |> C)
        match self.st.tmd(ez).clone() {
            Tm::MM(Mm::LRes, v) => {
                let mut mi = vec![v[0]];
                mi.extend(ei.iter().copied());
                let mid = self.st.multi(mi, v[1]);
                if let Some((t1, k)) = self.curry_path(t, tt, mid, fuel - 1)? {
                    return Ok(Some((self.mm(Mm::CutC(Row::L), vec![t1]), k + 1)));
                }
            }
            Tm::MM(Mm::RRes, v) => {
                let mut mi = ei.clone();
                mi.push(v[1]);
                let mid = self.st.multi(mi, v[0]);
                if let Some((t1, k)) = self.curry_path(t, tt, mid, fuel - 1)? {
                    return Ok(Some((self.mm(Mm::CutC(Row::R), vec![t1]), k + 1)));
                }
            }
            _ => {}
        }
        // tt = (Φ |> A\C): uncurry to (A, Φ |> C) and continue; likewise C/A
        match self.st.tmd(az).clone() {
            Tm::MM(Mm::LRes, v) => {
                let mut mi = vec![v[0]];
                mi.extend(ai.iter().copied());
                let t1 = self.row_restrict(Row::L, t, &ai, az, &mi, v[1])?;
                let tt1 = self.infer(t1)?;
                if let Some((t2, k)) = self.curry_path(t1, tt1, exp, fuel - 1)? {
                    return Ok(Some((t2, k + 1)));
                }
            }
            Tm::MM(Mm::RRes, v) => {
                let mut mi = ai.clone();
                mi.push(v[1]);
                let t1 = self.row_restrict(Row::R, t, &ai, az, &mi, v[0])?;
                let tt1 = self.infer(t1)?;
                if let Some((t2, k)) = self.curry_path(t1, tt1, exp, fuel - 1)? {
                    return Ok(Some((t2, k + 1)));
                }
            }
            _ => {}
        }
        Ok(None)
    }

    /// r(x) of a row (chapter 8 §8.3), for x of type H = (h_ins ▸ h_out) and
    /// B = (ins ▸ z).
    pub fn row_restrict(&mut self, row: Row, x: TmId, h_ins: &[TmId], h_out: TmId, ins: &[TmId], z: TmId) -> R<TmId> {
        let _ = h_out;
        let ids = |ck: &mut Checker, xs: &[TmId]| -> R<Vec<TmId>> { xs.iter().map(|&y| ck.slot(y)).collect() };
        Ok(match row {
            Row::L => {
                let ida = self.slot(ins[0])?;
                let e = self.mm(Mm::EvL, vec![ins[0], z]);
                self.mm(Mm::Comp, vec![e, ida, x])
            }
            Row::R => {
                let n = ins.len();
                let ida = self.slot(ins[n - 1])?;
                let e = self.mm(Mm::EvR, vec![ins[n - 1], z]);
                self.mm(Mm::Comp, vec![e, x, ida])
            }
            Row::Pair(i) => {
                let i = i as usize;
                let mut gs = ids(self, &h_ins[..i])?;
                gs.push(self.mm(Mm::Pair, vec![ins[i], ins[i + 1]]));
                gs.extend(ids(self, &h_ins[i + 1..])?);
                let mut a = vec![x];
                a.extend(gs);
                self.mm(Mm::Comp, a)
            }
            Row::Unit(i) => {
                let i = i as usize;
                let mut gs = ids(self, &h_ins[..i])?;
                gs.push(self.mm(Mm::Tt, vec![]));
                gs.extend(ids(self, &h_ins[i + 1..])?);
                let mut a = vec![x];
                a.extend(gs);
                self.mm(Mm::Comp, a)
            }
        })
    }

    /// Planar substitution f ∘ (g₁, …, gₙ), with whiskering when f or one gⱼ
    /// is a cell (time slot in the rightmost gap of the result only).
    fn infer_mcomp(&mut self, a: &[TmId]) -> R<TyId> {
        if a.is_empty() {
            return Err("mcomp(f; g₁, …, gₙ) needs f".into());
        }
        if a[1..].iter().all(|&x| self.is_slot(x)) {
            return Err("mcomp(f; g₁, …, gₙ) with every slot empty: write f".into());
        }
        let tys: Vec<TyId> = a.iter().map(|&x| self.arg_ty(x)).collect::<R<_>>()?;
        // the one argument that is a cell, if any
        let cells: Vec<usize> = (0..a.len()).filter(|&i| self.op_parts(tys[i]).is_none()).collect();
        if cells.len() > 1 {
            return Err("mcomp: at most one argument may be a cell (two time slots meeting: the probe pair row, not in this slice)".into());
        }
        let base = |ck: &Checker, mut t: TyId| -> R<TyId> {
            loop {
                if ck.op_parts(t).is_some() {
                    return Ok(t);
                }
                match ck.st.tyd(t) {
                    Ty::Arr(b, _, _) | Ty::Gap(_, b, _, _) => t = *b,
                    _ => return Err("mcomp: arguments are operations or cells of operations".into()),
                }
            }
        };
        let bases: Vec<TyId> = tys.iter().map(|&t| base(self, t)).collect::<R<_>>()?;
        let parts: Vec<(Vec<TmId>, TmId)> = bases.iter().map(|&t| self.op_parts(t).unwrap()).collect();
        if parts.iter().all(|(i, _)| i.len() == 1) {
            return Err("mcomp of unary maps: write comp, whiskL or whiskR".into());
        }
        let (fins, fout) = parts[0].clone();
        if fins.len() != a.len() - 1 {
            return Err(format!("mcomp: f has {} inputs, given {} arguments", fins.len(), a.len() - 1));
        }
        let mut ins = vec![];
        for j in 1..a.len() {
            if parts[j].1 != fins[j - 1] && self.lin.is_some() && std::env::var("KGEN_DEBUG").is_ok() {
                let ok = self.lin_unify_tm(parts[j].1, fins[j - 1]);
                let m = format!("mcomp{:?} arg {}", a.iter().map(|x| self.pp(*x)).collect::<Vec<_>>(), j);
                self.lin_watch("an mcomp", m);
                if !ok { return Err("lin: mcomp mismatch".into()); }
            }
            if parts[j].1 != fins[j - 1] && !self.lin_unify_tm(parts[j].1, fins[j - 1]) {
                return Err(format!(
                    "mcomp: argument {} has output {}, f's input {} is {}",
                    j,
                    self.pp(parts[j].1),
                    j,
                    self.pp(fins[j - 1])
                ));
            }
            ins.extend(parts[j].0.iter().copied());
        }
        let opty = self.st.multi(ins, fout);
        let Some(&p) = cells.first() else { return Ok(opty) };
        // the gap of the whiskered cell (sheet §5): a cell in gap g of f
        // stands after the inputs of f's first g arguments; a cell in gap g
        // of argument p stands after the inputs of the arguments before p
        // and the first g of its own
        let g_in = self.cell_gap(tys[p])?;
        let g_out = if p == 0 {
            parts[1..1 + g_in as usize].iter().map(|(i, _)| i.len() as u32).sum::<u32>()
        } else {
            parts[1..p].iter().map(|(i, _)| i.len() as u32).sum::<u32>() + g_in
        };
        // rebuild the cell type level by level
        self.mcomp_cell_ty(tys[p], a, p, opty, g_out)
    }

    /// the gap of a cell type over a map or multimap: `g` for `->[g]`, the
    /// number of inputs for the last gap
    pub(crate) fn cell_gap(&self, mut t: TyId) -> R<u32> {
        loop {
            match self.st.tyd(t).clone() {
                Ty::Gap(g, _, _, _) => return Ok(g),
                Ty::Arr(b, _, _) | Ty::Eqv(b, _, _) => {
                    if let Some((ins, _)) = self.op_parts(b) {
                        if b != self.st.star {
                            return Ok(ins.len() as u32);
                        }
                    }
                    t = b;
                }
                _ => return Err("not a cell type over a map".into()),
            }
        }
    }

    /// the type of an argument of mcomp: X → X at an empty slot
    pub(crate) fn arg_ty(&mut self, t: TmId) -> R<TyId> {
        match self.st.tmd(t) {
            Tm::MM(Mm::Slot, a) => {
                let x = a[0];
                self.obj(x)?;
                Ok(self.st.arr(self.st.star, x, x))
            }
            _ => self.infer(t),
        }
    }

    /// K-I23: a unary mcomp has one spelling, mcomp(g; f) = comp(f, g),
    /// mcomp(α; f) = f ◃ α, mcomp(g; α) = α ▹ g, for α a cell in the last
    /// gap; any other mcomp is itself
    pub(crate) fn mcomp_canon(&mut self, a: Vec<TmId>) -> R<TmId> {
        if a.len() > 1 && a[1..].iter().all(|&x| self.is_slot(x)) {
            return Ok(a[0]);
        }
        if a.len() == 2 {
            if let (Ok(tx), Ok(ty)) = (self.infer(a[0]), self.infer(a[1])) {
                let star = self.st.star;
                // comp takes points ( ▸ Y) as maps; a whisker is of a cell
                // between maps X → Y, not between points (a cell between
                // points is in their one gap, read by the planar rule)
                let is_map = |ck: &Checker, t: TyId| matches!(ck.st.tyd(t), Ty::Arr(b, _, _) if *b == star);
                let is_unary = |ck: &Checker, t: TyId| matches!(ck.st.tyv(t), Ty::Arr(b, _, _) if b == star);
                let is_cell = |ck: &Checker, t: TyId| matches!(ck.st.tyv(t), Ty::Arr(b, _, _) if is_unary(ck, b));
                let (xm, ym) = (is_map(self, tx), is_map(self, ty));
                if xm && ym {
                    return self.comp(a[1], a[0]);
                }
                if is_cell(self, tx) && is_unary(self, ty) {
                    return self.whisk_l(a[1], a[0]);
                }
                if is_unary(self, tx) && is_cell(self, ty) {
                    return self.whisk_r(a[1], a[0]);
                }
            }
        }
        Ok(self.mm(Mm::Comp, a))
    }

    fn mcomp_cell_ty(&mut self, t: TyId, a: &[TmId], p: usize, opty: TyId, g: u32) -> R<TyId> {
        if self.op_parts(t).is_some() {
            return Ok(opty);
        }
        let (b, s, u) = match self.st.tyv(t) {
            Ty::Arr(b, s, u) | Ty::Gap(_, b, s, u) => (b, s, u),
            _ => return Err("mcomp: arguments are operations or cells of operations".into()),
        };
        let b2 = self.mcomp_cell_ty(b, a, p, opty, g)?;
        let mut sa = a.to_vec();
        sa[p] = s;
        let mut ua = a.to_vec();
        ua[p] = u;
        let s2 = self.mcomp_canon(sa)?;
        let u2 = self.mcomp_canon(ua)?;
        if b2 == opty {
            if let Some((ins, _)) = self.op_parts(opty) {
                if (g as usize) < ins.len() {
                    return Ok(self.st.ty(Ty::Gap(g, b2, s2, u2)));
                }
            }
        }
        Ok(self.st.arr(b2, s2, u2))
    }

    pub fn pp_ty(&self, t: TyId) -> String {
        match self.st.tyd(t) {
            Ty::Multi(ins, out) => { let xs: Vec<String> = ins.iter().map(|x| self.pp(*x)).collect(); format!("({} |> {})", xs.join(", "), self.pp(*out)) }
            Ty::Star => "*".into(),
            Ty::Arr(_, s, u) => format!("{} -> {}", self.pp(*s), self.pp(*u)),
            Ty::Eqv(_, s, u) => format!("{} == {}", self.pp(*s), self.pp(*u)),
            Ty::Gap(g, _, s, u) => format!("{} ->[{}] {}", self.pp(*s), g, self.pp(*u)),
        }
    }

    // ---------------------------------------------------------------
    // Coherence heads.

    /// check a head that the checker built itself (h0 of a contraction, the
    /// chain head of a planar cell head): it may write a type ≡ as →
    pub(crate) fn check_head_internal(&mut self, h: HeadId) -> R<HeadInfo> {
        self.internal_depth += 1;
        let r = self.check_head(h);
        self.internal_depth -= 1;
        r
    }

    pub fn check_head(&mut self, h: HeadId) -> R<HeadInfo> {
        let hd = self.st.heads.get(h).clone();
        // sheet §1: →_A only for A with no ≡ in it (S160 (v)). Checked before
        // the cache, and for every head but the checker's own internal ones,
        // which write a type ≡ as →: a user head equal to an earlier h0 is
        // the same HeadId, so the exemption is a property of the call
        if self.internal_depth == 0 {
            let es = self.st.ctxs.get(hd.ctx).clone();
            for t in es.iter().map(|e| e.ty).chain(std::iter::once(hd.ty)) {
                if let Ty::Arr(a, _, _) = self.st.tyd(t).clone() {
                    if self.tower_has_eqv(a) {
                        return Err(format!("a cell type → over {}, which has ≡ in it (a cell between invertible cells is a ≡)", self.pp_ty(a)));
                    }
                }
            }
        }
        if let Some(i) = self.heads.get(&h) {
            return Ok(*i);
        }
        if !self.plain_heads.contains(&h) && self.is_mixed_head(h) {
            return self.check_mixed_head(h);
        }
        if self.slot_shaped(h) {
            return self.check_slot_head(h);
        }
        pasting::is_pasting(&self.st, hd.ctx).map_err(|e| format!("not a pasting context: {}", e))?;
        let es = self.st.ctxs.get(hd.ctx).clone();
        // the type is well formed over the context
        let gens = self.head_gens(h);
        let ty = self.st.inst_ty(hd.ty, &gens);
        self.check_ty(ty)?;
        if matches!(self.st.tyd(ty), Ty::Star) {
            return Err("a coherence's type must be an arrow type".into());
        }
        // review K-R2: a head's context and type are pure CaTT (levels and
        // coherences only), checked explicitly before the side condition
        if !self.plain_heads.contains(&h) && !self.pure_head(h) {
            return Err("a coherence's context and type may contain only its variables and coherences".into());
        }
        let case = self.gray.side(&self.st, h)?;
        self.cnt.heads_checked += 1;
        match case {
            Some(cc) => {
                let info = HeadInfo { coh_case: cc };
                self.heads.insert(h, info);
                Ok(info)
            }
            None => {
                // Q2.3 option C: say when the reversed type would be accepted
                let mut hint = String::new();
                if let Ty::Arr(a, t, u) = self.st.tyv(hd.ty) {
                    let rty = self.st.arr(a, u, t);
                    let rh = self.st.heads.intern(Head { ctx: hd.ctx, ty: rty, disp: 0 });
                    if let Ok(Some(_)) = self.gray.side(&self.st, rh) {
                        hint = " The reversed type is accepted.".into();
                    }
                }
                let mut tys = self.pp_ty(ty);
                if tys.chars().count() > 160 {
                    tys = tys.chars().take(160).collect::<String>() + "…";
                }
                let why = self.gray.refusal.get(&h).cloned().unwrap_or_default();
                Err(format!(
                    "side condition fails for the coherence of type {}: {}.{}",
                    tys, if why.is_empty() { "𝔉(Δ) does not have exactly one cell of it".to_string() } else { why }, hint
                ))
            }
        }
    }

    // ---------------------------------------------------------------
    // (SLOT-coh): coherence of planar substitution (notes/slot-coherence.md
    // §2.1–2.2, the bare form; the cell form §2.3 is not here).

    /// A head goes to (SLOT-coh) when its context has a multimap node or its
    /// type mentions planar substitution or a list object.
    pub(crate) fn slot_shaped(&mut self, h: HeadId) -> bool {
        let hd = self.st.heads.get(h).clone();
        let es = self.st.ctxs.get(hd.ctx).clone();
        if es.iter().any(|e| matches!(self.op_parts(e.ty), Some((ins, _)) if ins.len() != 1)) {
            return true;
        }
        // a cell in an inner gap is planar even over unary maps
        if es.iter().any(|e| self.ty_has_gap(e.ty)) || self.ty_has_gap(hd.ty) {
            return true;
        }
        let mut seen = crate::fxmap::HashSet::new();
        self.ty_mentions_mm(hd.ty, &mut seen)
    }

    pub(crate) fn ty_has_gap(&self, a: TyId) -> bool {
        match self.st.tyd(a) {
            Ty::Gap(..) => true,
            Ty::Arr(b, _, _) | Ty::Eqv(b, _, _) => self.ty_has_gap(*b),
            _ => false,
        }
    }

    fn ty_mentions_mm(&self, a: TyId, seen: &mut crate::fxmap::HashSet<TmId>) -> bool {
        match self.st.tyd(a).clone() {
            Ty::Star => false,
            Ty::Multi(..) => true,
            Ty::Arr(b, s, t) | Ty::Eqv(b, s, t) | Ty::Gap(_, b, s, t) => self.ty_mentions_mm(b, seen) || self.tm_mentions_mm(s, seen) || self.tm_mentions_mm(t, seen),
        }
    }

    fn tm_mentions_mm(&self, t: TmId, seen: &mut crate::fxmap::HashSet<TmId>) -> bool {
        if !seen.insert(t) {
            return false;
        }
        match self.st.tmd(t).clone() {
            Tm::MM(Mm::Comp | Mm::Lst | Mm::Slot, _) => true,
            Tm::MM(_, a) | Tm::Coh(_, a) => a.iter().any(|x| self.tm_mentions_mm(*x, seen)),
            _ => false,
        }
    }

    /// The bare (SLOT-coh) side condition: Π is a bare planar pasting
    /// context (objects, and nodes (x₁, …, xₙ ▸ y) between earlier objects),
    /// without data; the type is a cell type of dimension ≥ 2 built from Π's
    /// variables, list objects, planar substitution, CaTT coherences and
    /// accepted (SLOT-coh) heads; and the two lowest maps have the same
    /// image in the free strict monoidal category on Π (a planar forest).
    /// They need not use every variable of Π (sheet §2, SC).
    pub(crate) fn check_slot_head(&mut self, h: HeadId) -> R<HeadInfo> {
        // directed cells on the spine (spec §8.1 (P3))
        if self.has_cell_entries(h) {
            return self.check_slot_cell_head(h);
        }
        let hd = self.st.heads.get(h).clone();
        let es = self.st.ctxs.get(hd.ctx).clone();
        for (i, e) in es.iter().enumerate() {
            if self.st.tyv(e.ty) == Ty::Star {
                continue;
            }
            let Some((ins, out)) = self.op_parts(e.ty) else {
                return Err(format!("(SLOT-coh): entry {} is a cell; a bare planar pasting context has objects and nodes only (the cell form, §2.3, is not in this slice)", i + 1));
            };
            for x in ins.iter().chain(std::iter::once(&out)) {
                match self.st.tmd(*x) {
                    Tm::Lvl(j) if (*j as usize) < i && self.st.tyv(es[*j as usize].ty) == Ty::Star => {}
                    _ => return Err(format!("(SLOT-coh): node {} must go between earlier object entries", i + 1)),
                }
            }
        }
        // one planar tree, each edge used once (sheet §5; S160 (iv)): an
        // object is the output of at most one node and an input at most once,
        // and with nodes there is one root and no object outside them
        {
            let mut produced: Vec<Option<usize>> = vec![None; es.len()];
            let mut consumed: Vec<Option<usize>> = vec![None; es.len()];
            let mut nodes = vec![];
            for (i, e) in es.iter().enumerate() {
                let Some((ins, out)) = self.op_parts(e.ty) else { continue };
                let lv = |t: TmId| match self.st.tmd(t) { Tm::Lvl(j) => *j as usize, _ => usize::MAX };
                let o = lv(out);
                if produced[o].replace(i).is_some() {
                    return Err("(SLOT-coh): the context is not a tree: an object is the output of two nodes".into());
                }
                for x in ins {
                    if consumed[lv(x)].replace(i).is_some() {
                        return Err("(SLOT-coh): the context is not a tree: an object is used at two places (a coherence over it is an instance of the one over its tree, with the copies named apart)".into());
                    }
                }
                nodes.push(o);
            }
            if nodes.is_empty() && es.len() != 1 {
                return Err("(SLOT-coh): the context is not one tree: several objects and no node".into());
            }
            if !nodes.is_empty() {
                let roots: Vec<usize> = nodes.iter().copied().filter(|&o| consumed[o].is_none()).collect();
                if roots.len() != 1 {
                    return Err(format!("(SLOT-coh): the context is not one tree: {} roots", roots.len()));
                }
                // every node is reached from the root (no cycle beside the tree)
                let mut seen = 0usize;
                let mut stack = vec![roots[0]];
                let mut visited = vec![false; es.len()];
                while let Some(o) = stack.pop() {
                    let Some(v) = produced[o] else { continue };
                    if visited[v] { continue; }
                    visited[v] = true;
                    seen += 1;
                    if let Some((ins, _)) = self.op_parts(es[v].ty) {
                        for x in ins {
                            if let Tm::Lvl(j) = self.st.tmd(x) { stack.push(*j as usize); }
                        }
                    }
                }
                if seen != nodes.len() {
                    return Err("(SLOT-coh): the context is not one tree: some nodes form a cycle off the root".into());
                }
                for (j, e) in es.iter().enumerate() {
                    if self.st.tyv(e.ty) == Ty::Star && produced[j].is_none() && consumed[j].is_none() {
                        return Err(format!("(SLOT-coh): the context is not one tree: object {} is on no node", j + 1));
                    }
                }
            }
        }
        let gens = self.head_gens(h);
        let ty = self.st.inst_ty(hd.ty, &gens);
        self.check_ty(ty)?;
        // allowed heads only
        let mut seen = crate::fxmap::HashSet::new();
        self.slot_allowed_ty(ty, &mut seen)?;
        // dimension 1 (S160 (vi)): the type is a type of multimaps, and the
        // one cell is the composite of the tree, from its input word to its
        // root's output (sheet §2.2, the operation case)
        if self.st.tyv(ty) != Ty::Star {
            if self.op_parts(ty).is_some() {
                // of which the type may name a part (sheet §2, SC)
                self.slot_tree_img(&es, hd.ty, &gens).map_err(|e| format!("side condition fails for (SLOT-coh): {}", e))?;
                self.cnt.heads_checked += 1;
                let info = HeadInfo { coh_case: false };
                self.heads.insert(h, info);
                self.slot_heads.insert(h);
                return Ok(info);
            }
        }
        // the lowest maps
        let mut a = ty;
        let (s0, u0) = loop {
            match self.st.tyv(a) {
                // a tree with no shape is a cell in every gap (sheet §5 Gaps)
                // a ≡ left in the type after contraction (a mixed head's
                // Θ₀, A₀) is a cell like any other here: the bare form
                // looks at the lowest maps only
                Ty::Arr(b, s, u) | Ty::Gap(_, b, s, u) | Ty::Eqv(b, s, u) => {
                    if self.op_parts(b).is_some() && self.st.tyv(b) != Ty::Star {
                        break (s, u);
                    }
                    if self.st.tyv(b) == Ty::Star {
                        return Err("(SLOT-coh): the type must be a cell type of dimension ≥ 2".into());
                    }
                    a = b;
                }
                _ => return Err("(SLOT-coh): the type must be a cell type of dimension ≥ 2".into()),
            }
        };
        let fs = self.slot_img(s0)?;
        let fu = self.slot_img(u0)?;
        if fs != fu {
            return Err(format!(
                "side condition fails for (SLOT-coh): {} and {} have different images in the free planar multicategory on the context",
                self.pp(s0),
                self.pp(u0)
            ));
        }
        self.cnt.heads_checked += 1;
        let info = HeadInfo { coh_case: true };
        self.heads.insert(h, info);
        self.slot_heads.insert(h);
        Ok(info)
    }

    pub(crate) fn slot_allowed_ty(&mut self, a: TyId, seen: &mut crate::fxmap::HashSet<TmId>) -> R<()> {
        match self.st.tyd(a).clone() {
            Ty::Star | Ty::Multi(..) => Ok(()),
            Ty::Arr(b, s, t) | Ty::Eqv(b, s, t) | Ty::Gap(_, b, s, t) => {
                self.slot_allowed_ty(b, seen)?;
                self.slot_allowed_tm(s, seen)?;
                self.slot_allowed_tm(t, seen)
            }
        }
    }

    fn slot_allowed_tm(&mut self, t: TmId, seen: &mut crate::fxmap::HashSet<TmId>) -> R<()> {
        if !seen.insert(t) {
            return Ok(());
        }
        match self.st.tmd(t).clone() {
            Tm::Var(_) | Tm::Lvl(_) => Ok(()),
            Tm::MM(Mm::Comp | Mm::Lst | Mm::Slot, a) => a.iter().try_for_each(|x| self.slot_allowed_tm(*x, seen)),
            Tm::Coh(h2, a) => {
                if !(self.slot_heads.contains(&h2) || self.pure_head(h2)) {
                    return Err(format!("(SLOT-coh): the head of {} is not one the former knows (only CaTT coherences, planar substitution, list objects and (SLOT-coh) heads)", self.pp(t)));
                }
                a.iter().try_for_each(|x| self.slot_allowed_tm(*x, seen))
            }
            _ => Err(format!("(SLOT-coh): {} is not one of the former's terms (only CaTT coherences, planar substitution, list objects and (SLOT-coh) heads)", self.pp(t))),
        }
    }

    pub(crate) fn forest_vars(f: &[STree], out: &mut crate::fxmap::HashSet<TmId>) {
        for t in f {
            match t {
                STree::Leaf(x) => {
                    out.insert(*x);
                }
                STree::Node(v, ch) => {
                    out.insert(*v);
                    Self::forest_vars(ch, out);
                }
            }
        }
    }

    /// The image of a map term over a bare planar context in the free
    /// strict monoidal category on its nodes: a planar forest, one tree
    /// per output, leaves the inputs in order.
    pub(crate) fn slot_img(&mut self, t: TmId) -> R<Vec<STree>> {
        if let Tm::MM(Mm::Slot, a) = self.st.tmd(t) {
            return Ok(vec![STree::Leaf(a[0])]);
        }
        let ty = self.infer(t)?;
        match self.st.tmd(t).clone() {
            Tm::Var(_) => {
                let (ins, _) = self.op_parts(ty).ok_or("(SLOT-coh): a cell where a map is expected")?;
                Ok(vec![STree::Node(t, ins.into_iter().map(STree::Leaf).collect())])
            }
            Tm::MM(Mm::Comp, a) => {
                let f = self.slot_img(a[0])?;
                let mut gs = vec![];
                for &g in &a[1..] {
                    gs.extend(self.slot_img(g)?);
                }
                Self::forest_subst(f, gs)
            }
            Tm::Coh(h, args) if self.slot_heads.contains(&h) && self.op_parts(self.st.heads.get(h).ty).is_some() && self.st.tyv(self.st.heads.get(h).ty) != Ty::Star => {
                // a (SLOT-coh) head of dimension 1: the composite of its tree.
                // Cells of type ≡ in the context are contracted first
                let (h, args) = if self.is_mixed_head(h) {
                    let c = self.contract_head(h)?;
                    (c.h0, c.keep.iter().map(|&i| args[i]).collect())
                } else {
                    (h, args)
                };
                let es = self.st.ctxs.get(self.st.heads.get(h).ctx).clone();
                let ty = self.st.heads.get(h).ty;
                self.slot_tree_img(&es, ty, &args)
            }
            Tm::Coh(h, args) => {
                if !matches!(self.st.tyv(self.st.heads.get(h).ty), Ty::Arr(b, _, _) if b == self.st.star) {
                    return Err("(SLOT-coh): a cell where a map is expected".into());
                }
                // here too the cells of type ≡ are contracted first
                let (h, args) = if self.is_mixed_head(h) {
                    let c = self.contract_head(h)?;
                    (c.h0, c.keep.iter().map(|&i| args[i]).collect())
                } else {
                    (h, args)
                };
                let hd = self.st.heads.get(h).clone();
                let es = self.st.ctxs.get(hd.ctx).clone();
                if es.iter().all(|e| self.st.tyv(e.ty) == Ty::Star) {
                    // the identity on an object
                    return Ok(vec![STree::Leaf(*args.last().ok_or("(SLOT-coh): an empty coherence")?)]);
                }
                // a one-dimensional coherence is over a chain: the composite
                // of its arrows in order
                let mut acc: Option<Vec<STree>> = None;
                for (i, e) in es.iter().enumerate() {
                    if self.st.tyv(e.ty) == Ty::Star {
                        continue;
                    }
                    let fi = self.slot_img(args[i])?;
                    acc = Some(match acc {
                        None => fi,
                        Some(prev) => Self::forest_subst(fi, prev)?,
                    });
                }
                acc.ok_or_else(|| "(SLOT-coh): an empty composite".into())
            }
            _ => Err(format!("(SLOT-coh): {} has no image in the free planar multicategory", self.pp(t))),
        }
    }

    /// The one map from the inputs to the output of the type `ty` that the
    /// nodes of a planar tree give: from the output on, each object that is not
    /// the next input is made by its node. A tree uses each object once, so
    /// there is at most one such map if each vertex on the way has one node
    pub(crate) fn slot_tree_img(&mut self, es: &[Entry], ty: TyId, args: &[TmId]) -> R<Vec<STree>> {
        let lv = |ck: &Checker, t: TmId| match ck.st.tmd(t) { Tm::Lvl(j) => Ok(*j as usize), _ => Err("a node between non-entries".to_string()) };
        let mut produced: HashMap<usize, Vec<usize>> = HashMap::new();
        for (i, e) in es.iter().enumerate() {
            if let Some((_, out)) = self.op_parts(e.ty) {
                produced.entry(lv(self, out)?).or_default().push(i);
            }
        }
        let (ins, out) = self.op_parts(ty).ok_or("internal: a type of maps")?;
        let ins: Vec<usize> = ins.iter().map(|&x| lv(self, x)).collect::<R<_>>()?;
        type Next<'a> = std::iter::Peekable<std::slice::Iter<'a, usize>>;
        fn go(ck: &mut Checker, x: usize, es: &[Entry], args: &[TmId], produced: &HashMap<usize, Vec<usize>>, ins: &mut Next, depth: usize) -> R<Vec<STree>> {
            if ins.peek() == Some(&&x) {
                ins.next();
                return Ok(vec![STree::Leaf(args[x])]);
            }
            if depth > es.len() { return Err("the context is not a tree".into()); }
            let v = match produced.get(&x).map(|v| &v[..]) {
                Some([v]) => *v,
                Some(_) => return Err("the type has more than one map, since a vertex between its ends has several".into()),
                None => return Err("the type has no map: no part of the tree goes from its inputs to its output".into()),
            };
            let f = ck.slot_img(args[v])?;
            let mut gs = vec![];
            for y in ck.op_parts(es[v].ty).unwrap().0 {
                let Tm::Lvl(j) = *ck.st.tmd(y) else { return Err("a node between non-entries".into()) };
                gs.extend(go(ck, j as usize, es, args, produced, ins, depth + 1)?);
            }
            Checker::forest_subst(f, gs)
        }
        let mut next = ins.iter().peekable();
        let out = lv(self, out)?;
        let f = go(self, out, es, args, &produced, &mut next, 0)?;
        if next.next().is_some() {
            return Err("the type has no map: no part of the tree goes from its inputs to its output".into());
        }
        Ok(f)
    }

    /// f's leaves, in order, replaced by the trees of gs.
    fn forest_subst(f: Vec<STree>, gs: Vec<STree>) -> R<Vec<STree>> {
        fn go(t: STree, gs: &mut std::vec::IntoIter<STree>) -> R<STree> {
            match t {
                STree::Leaf(_) => gs.next().ok_or_else(|| "(SLOT-coh): arity mismatch in a composite".to_string()),
                STree::Node(v, ch) => Ok(STree::Node(v, ch.into_iter().map(|c| go(c, gs)).collect::<R<_>>()?)),
            }
        }
        let mut it = gs.into_iter();
        let out = f.into_iter().map(|t| go(t, &mut it)).collect::<R<Vec<_>>>()?;
        if it.next().is_some() {
            return Err("(SLOT-coh): arity mismatch in a composite".into());
        }
        Ok(out)
    }

    fn pure_tm(&self, t: TmId, seen: &mut crate::fxmap::HashSet<TmId>) -> bool {
        if !seen.insert(t) {
            return true;
        }
        match self.st.tmd(t) {
            Tm::Lvl(_) => true,
            Tm::Coh(h, args) => {
                let args = args.clone();
                let h = *h;
                self.pure_head_in(h, seen) && args.iter().all(|a| self.pure_tm(*a, seen))
            }
            _ => false,
        }
    }

    fn pure_ty(&self, a: TyId, seen: &mut crate::fxmap::HashSet<TmId>) -> bool {
        match self.st.tyd(a) {
            Ty::Multi(..) => false,
            Ty::Star => true,
            Ty::Arr(b, s, t) | Ty::Eqv(b, s, t) | Ty::Gap(_, b, s, t) => {
                let (b, s, t) = (*b, *s, *t);
                self.pure_ty(b, seen) && self.pure_tm(s, seen) && self.pure_tm(t, seen)
            }
        }
    }

    /// Operation-free (sheet §2) at a head over a mixed context: its context
    /// and type are built from variables, coherences and planar substitution
    /// only, at every depth. Asked of the head as it is written, since the
    /// contraction and the value drop parts of it: what is below a cell of
    /// type ≡, and the types of contracted entries. The heads of the
    /// coherences in it were checked where these were typed.
    pub(crate) fn op_free_head(&self, h: HeadId) -> R<()> {
        let hd = self.st.heads.get(h);
        let mut tys: Vec<TyId> = self.st.ctxs.get(hd.ctx).iter().map(|e| e.ty).collect();
        tys.push(hd.ty);
        let mut todo: Vec<TmId> = vec![];
        while let Some(a) = tys.pop() {
            match self.st.tyd(a) {
                Ty::Star => {}
                Ty::Multi(ins, out) => todo.extend(ins.iter().chain(std::iter::once(out))),
                Ty::Arr(b, s, t) | Ty::Eqv(b, s, t) | Ty::Gap(_, b, s, t) => {
                    tys.push(*b);
                    todo.extend([*s, *t]);
                }
            }
        }
        let mut seen: crate::fxmap::HashSet<TmId> = Default::default();
        while let Some(t) = todo.pop() {
            if !seen.insert(t) {
                continue;
            }
            match self.st.tmd(t) {
                Tm::Lvl(_) => {}
                Tm::Coh(_, a) | Tm::MM(Mm::Comp | Mm::Lst | Mm::Slot, a) => todo.extend(a.iter()),
                _ => return Err("only variables and coherences may occur in a coherence's context and type (sheet §2, operation-free)".into()),
            }
        }
        Ok(())
    }

    fn pure_head_in(&self, h: HeadId, seen: &mut crate::fxmap::HashSet<TmId>) -> bool {
        let hd = self.st.heads.get(h).clone();
        self.st.ctxs.get(hd.ctx).clone().iter().all(|e| self.pure_ty(e.ty, seen)) && self.pure_ty(hd.ty, seen)
    }

    pub fn pure_head(&self, h: HeadId) -> bool {
        self.pure_head_in(h, &mut crate::fxmap::HashSet::new())
    }

    pub fn head_gens_pub(&mut self, h: HeadId) -> Vec<TmId> {
        self.head_gens(h)
    }
    fn head_gens(&mut self, h: HeadId) -> Vec<TmId> {
        if let Some(g) = self.head_gens.get(&h) {
            return g.clone();
        }
        let hd = self.st.heads.get(h).clone();
        let es = self.st.ctxs.get(hd.ctx).clone();
        let names = self.st.ctx_names.get(&hd.ctx).cloned().unwrap_or_default();
        let mut gens: Vec<TmId> = vec![];
        for (i, e) in es.iter().enumerate() {
            let ty = self.st.inst_ty(e.ty, &gens);
            let nm = names.get(i).cloned().unwrap_or(format!("#{}", i));
            let v = self.st.fresh_var(&nm, ty);
            gens.push(self.st.var(v));
        }
        self.head_gens.insert(h, gens.clone());
        gens
    }

    // ---------------------------------------------------------------
    // Typing.

    /// whether ≡ occurs in the tower of a type
    pub(crate) fn tower_has_eqv(&self, a: TyId) -> bool {
        match self.st.tyd(a) {
            Ty::Eqv(..) => true,
            Ty::Arr(b, _, _) | Ty::Gap(_, b, _, _) => self.tower_has_eqv(*b),
            _ => false,
        }
    }

    pub fn check_ty(&mut self, t: TyId) -> R<()> {
        match self.st.tyv(t) {
            Ty::Multi(ins, out) => { for x in ins.iter().chain(std::iter::once(&out)) { self.not_list(*x)?; if self.infer(*x)? != self.st.star { return Err(format!("{} is not an object", self.pp(*x))); } } Ok(()) }
            Ty::Star => Ok(()),
            Ty::Arr(a, s, u) => {
                self.check_ty(a)?;
                self.not_list(u)?;
                let ts = self.infer(s)?;
                let tu = self.infer(u)?;
                if !self.lin_unify_ty(ts, a) {
                    return Err(format!("{} has type {}, expected {}", self.pp(s), self.pp_ty(ts), self.pp_ty(a)));
                }
                if !self.lin_unify_ty(tu, a) {
                    return Err(format!("{} has type {}, expected {}", self.pp(u), self.pp_ty(tu), self.pp_ty(a)));
                }
                Ok(())
            }
            // S101: t ≡_B u for any type B
            Ty::Eqv(a, s, u) => {
                self.check_ty(a)?;
                for x in [s, u] {
                    self.not_list(x)?;
                    let tx = self.infer(x)?;
                    if !self.lin_unify_ty(tx, a) {
                        return Err(format!("{} has type {}, expected {} (≡-type)", self.pp(x), self.pp_ty(tx), self.pp_ty(a)));
                    }
                }
                Ok(())
            }
            // a cell in an inner gap g of a multimap type with n inputs: g < n
            // (g = n is the last gap, an `Arr`)
            Ty::Gap(g, a, s, u) => {
                let n = match self.st.tyv(a) {
                    Ty::Multi(ins, _) => ins.len() as u32,
                    // a map X → Z: its gaps are 0 (before X, oplax) and 1
                    Ty::Arr(b, _, _) if b == self.st.star => 1,
                    _ => return Err("a gap is a position between the inputs of a multimap type".into()),
                };
                if g >= n {
                    return Err(format!("gap {} of a multimap with {} inputs: the last gap is written ->", g, n));
                }
                self.check_ty(a)?;
                for x in [s, u] {
                    let tx = self.infer(x)?;
                    if !self.lin_unify_ty(tx, a) {
                        return Err(format!("{} has type {}, expected {}", self.pp(x), self.pp_ty(tx), self.pp_ty(a)));
                    }
                }
                Ok(())
            }
        }
    }

    // ---------------------------------------------------------------
    // S101: the ≡ layer (sheet §4).

    /// Is `t` a comparison cell (β, η, ε, cone, …)?
    pub fn eqv_cmp_cell_pub(&self, t: TmId) -> bool {
        self.eqv_cmp_cell(t)
    }
    fn eqv_cmp_cell(&self, t: TmId) -> bool {
        matches!(
            self.st.tmd(t),
            Tm::Des(..) | Tm::MM(Mm::CutE(_), _)
        )
    }


    /// Check a substitution into a closed context.
    /// A globular context (no multimap or gap types of its own) instantiated
    /// with cells in an inner gap g: the cells between multimaps with fixed
    /// inputs and output in gap g form an ω-category, and the instance
    /// stands in it. Returns g when some argument is such a cell.
    pub(crate) fn sub_gap(&mut self, c: CtxId, sig: &[TmId]) -> R<Option<u32>> {
        let es = self.st.ctxs.get(c).clone();
        if !es.iter().all(|e| self.ty_globular(e.ty)) {
            return Ok(None);
        }
        let mut gap = None;
        for &x in sig {
            let tx = self.infer(x)?;
            if self.ty_has_gap(tx) {
                let g = self.cell_gap(tx)?;
                match gap {
                    Some(g0) if g0 != g => return Err(format!("cells in gaps {} and {} in one instance of a globular coherence", g0, g)),
                    _ => gap = Some(g),
                }
            }
        }
        Ok(gap)
    }

    pub(crate) fn ty_globular(&self, a: TyId) -> bool {
        match self.st.tyd(a) {
            Ty::Star => true,
            Ty::Multi(..) | Ty::Gap(..) => false,
            Ty::Arr(b, s, u) | Ty::Eqv(b, s, u) => {
                !matches!(self.st.tmd(*s), Tm::MM(..)) && !matches!(self.st.tmd(*u), Tm::MM(..)) && self.ty_globular(*b)
            }
        }
    }

    /// put the level of a cell type over a multimap type in gap g
    pub(crate) fn regap(&mut self, a: TyId, g: u32) -> TyId {
        match self.st.tyv(a) {
            Ty::Arr(b, s, u) => {
                if b != self.st.star {
                    if let Some((ins, _)) = self.op_parts(b) {
                        return if (g as usize) < ins.len() { self.st.ty(Ty::Gap(g, b, s, u)) } else { a };
                    }
                }
                if b == self.st.star {
                    return a;
                }
                let b2 = self.regap(b, g);
                self.st.arr(b2, s, u)
            }
            Ty::Eqv(b, s, u) => {
                let b2 = self.regap(b, g);
                self.st.ty(Ty::Eqv(b2, s, u))
            }
            _ => a,
        }
    }

    /// GEN's linearization: unify two types whose only differences are
    /// copies of one variable (merging the copies); false outside it
    pub(crate) fn lin_unify_ty(&mut self, a: TyId, b: TyId) -> bool {
        if a == b { return true; }
        if self.lin.is_none() { return false; }
        match (self.st.tyd(a).clone(), self.st.tyd(b).clone()) {
            (Ty::Star, Ty::Star) => true,
            (Ty::Arr(x, s, u), Ty::Arr(y, s2, u2)) | (Ty::Eqv(x, s, u), Ty::Eqv(y, s2, u2)) => self.lin_unify_ty(x, y) && self.lin_unify_tm(s, s2) && self.lin_unify_tm(u, u2),
            (Ty::Gap(g, x, s, u), Ty::Gap(g2, y, s2, u2)) => g == g2 && self.lin_unify_ty(x, y) && self.lin_unify_tm(s, s2) && self.lin_unify_tm(u, u2),
            (Ty::Multi(i1, o1), Ty::Multi(i2, o2)) => i1.len() == i2.len() && i1.iter().zip(i2.iter()).all(|(p, q)| self.lin_unify_tm(*p, *q)) && self.lin_unify_tm(o1, o2),
            _ => false,
        }
    }

    pub(crate) fn lin_watch(&mut self, what: &str, a: String) {
        let Some(l) = self.lin.as_ref() else { return };
        if l.fired { return; }
        if l.watch.iter().any(|&(x, y)| l.find(x) == l.find(y)) {
            self.lin.as_mut().unwrap().fired = true;
            eprintln!("GEN linearize: copies merged at {}: {}", what, a.chars().take(3000).collect::<String>());
        }
    }

    pub(crate) fn lin_unify_tm(&mut self, a: TmId, b: TmId) -> bool {
        if a == b { return true; }
        if self.lin.is_none() { return false; }
        match (self.st.tmd(a).clone(), self.st.tmd(b).clone()) {
            (Tm::Var(x), Tm::Var(y)) => {
                let lin = self.lin.as_ref().unwrap();
                let (Some(&bx), Some(&by)) = (lin.base.get(&x), lin.base.get(&y)) else { return false };
                if bx != by { return false; }
                let (rx, ry) = (lin.find(x), lin.find(y));
                if rx == ry { return true; }
                self.lin.as_mut().unwrap().parent.insert(ry, rx);
                let (tx, ty) = (self.st.vars[x as usize].ty, self.st.vars[y as usize].ty);
                self.lin_unify_ty(tx, ty)
            }
            (Tm::Coh(h, p), Tm::Coh(h2, q)) => h == h2 && p.len() == q.len() && p.iter().zip(q.iter()).all(|(x, y)| self.lin_unify_tm(*x, *y)),
            (Tm::MM(k, p), Tm::MM(k2, q)) => k == k2 && p.len() == q.len() && p.iter().zip(q.iter()).all(|(x, y)| self.lin_unify_tm(*x, *y)),
            _ => false,
        }
    }

    pub fn check_sub(&mut self, c: CtxId, sig: &[TmId]) -> R<()> {
        let es = self.st.ctxs.get(c).clone();
        if es.len() != sig.len() {
            return Err(format!("substitution has {} terms, context has {} entries", sig.len(), es.len()));
        }
        let names = self.st.ctx_names.get(&c).cloned().unwrap_or_default();
        let ssig: Vec<TmId> = sig.iter().map(|&x| x).collect();
        let gap = self.sub_gap(c, sig)?;
        let mut memo = HashMap::new();
        for (i, e) in es.iter().enumerate() {
            let exp = self.st.inst_ty_in(e.ty, &ssig, &mut memo);
            let exp = match gap { Some(g) => self.regap(exp, g), None => exp };
            let got = self.infer(sig[i])?;
            let nm = names.get(i).cloned().unwrap_or(format!("#{}", i));
            if got != exp && self.lin.is_some() && std::env::var("KGEN_DEBUG").is_ok() {
                let ok = self.lin_unify_ty(got, exp);
                let m = format!("{} for {} in {}: got {} / expected {}", self.pp(sig[i]), names.get(i).cloned().unwrap_or_default(), self.st.head_names.values().next().map(|_| "").unwrap_or(""), self.pp_ty(got), self.pp_ty(exp));
                self.lin_watch("an argument", m);
                if !ok { return Err(format!("lin: argument {} mismatch", i)); }
            }
            if got != exp && !self.lin_unify_ty(got, exp) {
                if std::env::var("KDIFF_DBG").is_ok() {
                    eprintln!("KDIFF {}: {}", nm, self.ty_diff(got, exp));
                }
                return Err(format!(
                    "argument for {} is {} of type {}, expected {}",
                    nm,
                    self.pp(sig[i]),
                    self.pp_ty(got),
                    self.pp_ty(exp)
                ));
            }
        }
        Ok(())
    }

    pub fn infer(&mut self, t: TmId) -> R<TyId> {
        self.cnt.infer_calls += 1;
        if let Some(&r) = self.ty_memo.get(&t) {
            self.cnt.infer_hits += 1;
            return Ok(r);
        }
        if self.lin.is_some() {
            if let Some(&r) = self.lin_memo.get(&t) { return Ok(r); }
        }
        let r = self.infer_raw(t)?;
        // while GEN linearizes, mismatches between copy variables are let
        // through (`lin`), so a result is stored only in that session's
        // memo (review L-1)
        if self.lin.is_none() {
            self.ty_memo.insert(t, r);
        } else {
            self.lin_memo.insert(t, r);
        }
        Ok(r)
    }

    fn infer_raw(&mut self, t: TmId) -> R<TyId> {
        let node = self.st.tmd(t).clone();
        match node {
            Tm::Var(v) => Ok(self.st.vars[v as usize].ty),
            Tm::Lvl(_) | Tm::BVar(_, _) => Err("unbound variable".into()),
            Tm::Coh(h, sig) => {
                self.check_head(h)?;
                let hd = self.st.heads.get(h).clone();
                self.check_sub(hd.ctx, &sig)?;
                let ss: Vec<TmId> = sig.iter().map(|&x| x).collect();
                let ty = self.st.inst_ty(hd.ty, &ss);
                let ty = match self.sub_gap(hd.ctx, &sig)? {
                    Some(g) => {
                        // S127: across objects the gap matters. In gap 0
                        // the word lists the later map's shape first, so the
                        // instance is that of the 1-dual, which the rule must
                        // accept. In a gap g ≥ 1 only the first map of the
                        // chain can be a multimap (the others go from one
                        // object), so only its cells stand in gap g, and the
                        // word keeps the order of the chain.
                        if self.head_objects(h) >= 3 && g == 0 {
                            self.op_head(h)?;
                        }
                        self.regap(ty, g)
                    }
                    None => ty,
                };
                // at a list of sources the instance has to be a type: with a
                // list as a target it is none
                if sig.iter().any(|&x| self.is_list(x)) {
                    self.check_ty(ty).map_err(|e| { let n: String = self.pp(t).chars().take_while(|c| *c != '[' && *c != '{').collect(); format!("{} at a list of sources: {}", n, e) })?;
                }
                Ok(ty)
            }

            Tm::Des(k, x) => {
                let tx = self.infer(x)?;
                let (b, u, v) = self.arr_parts(tx, "a destructor's argument")?;
                if matches!(k, DesKind::GivC | DesKind::GivD) {
                    // the names stand for a derivation from the datum that
                    // succeeded (in this item: a term of an earlier one may
                    // name it, and then it is made here), or for the ≡ cell of
                    // a former of type ≡
                    if self.datum_named.contains(&x) || (self.datum_target(x)? && self.inv_coh(x).is_ok() && self.datum_named.contains(&x)) {
                    } else if self.datum_target(x)? {
                        return Err(format!("Inv of {} is derived from the datum, and that derivation has not been made", self.pp(x)));
                    } else if !self.eqv_cmp_cell_pub(x) {
                        return Err(format!("Inv of {} is not given", self.pp(x)));
                    }
                    let ce = self.st.ty(Ty::Eqv(b, u, v));
                    if k == DesKind::GivC {
                        return Ok(ce);
                    }
                    // types strip evidence (spec §3.7), the c in d's type too
                    let c = self.des(DesKind::GivC, x)?;
                    let c = c;
                    let ce = self.st.ty(Ty::Eqv(b, u, v));
                    let ac = self.coh_abs_at(c, ce)?;
                    let xs = x;
                    return Ok(self.st.ty(Ty::Eqv(tx, ac, xs)));
                }
                if !self.has_inv(x)? {
                    return Err(format!("(DES) needs {} inv", self.pp(x)));
                }
                match k {
                    DesKind::L | DesKind::R => Ok(self.st.arr(b, v, u)),
                    DesKind::Lam => {
                        let l = self.des(DesKind::L, x)?;
                        let c = self.comp(l, x)?;
                        let i = self.id(v)?;
                        let vv = self.st.arr(b, v, v);
                        Ok(self.st.arr(vv, c, i))
                    }
                    DesKind::Rho => {
                        let r = self.des(DesKind::R, x)?;
                        let c = self.comp(x, r)?;
                        let i = self.id(u)?;
                        let uu = self.st.arr(b, u, u);
                        Ok(self.st.arr(uu, c, i))
                    }
                    DesKind::GivC | DesKind::GivD => unreachable!(),
                }
            }
            Tm::Sg(k, b, a) => self.infer_sg(k, b, &a),
            Tm::Res(k, a) => self.infer_res(k, &a),

            Tm::MM(k, a) => self.infer_mm(k, &a),
            // (opq): a opaque definition is an operation head over its
            // closed context; its body is never consulted here
            Tm::Opq(o, sig) => {
                let d = self.st.opqs[o as usize].clone();
                self.check_sub(d.ctx, &sig)?;
                let ss: Vec<TmId> = sig.iter().map(|&x| x).collect();
                let mut ty = self.st.inst_ty(d.ty, &ss);
                // cells in an inner gap: (eqv) holds there too (the rule is
                // for t in any gap), so its type stands in that gap
                if let Some(g) = self.sub_gap(d.ctx, &sig)? {
                    if !self.eqv_prims.values().any(|&e| e == o) {
                        return Err(format!("{}: a cell in an inner gap for a cell in the last gap", d.name));
                    }
                    ty = self.regap(ty, g);
                }
                // the body was checked at objects: at a list of sources it is
                // checked again, since not every rule has lists
                if sig.iter().any(|&x| self.is_list(x)) {
                    self.check_ty(ty)?;
                    let body = match self.con_terms.get(&o).cloned() {
                        Some((vs, t)) => self.st.subst_tm(t, &vs.into_iter().zip(sig.iter().copied()).collect(), &mut HashMap::new()),
                        None if d.prim => return Ok(ty),
                        None => self.st.inst_tm1(d.body, &sig),
                    };
                    self.infer(body).map_err(|e| format!("{} at a list of sources: {}", d.name, e))?;
                }
                Ok(ty)
            }










        }
    }












    /// η_f, or (inv) its (DES) inverse.
    pub fn eta_s(&mut self, b: StructureId, inv: bool, f: TmId) -> R<TmId> {
        if let Structure::Sig(false, _, ..) = self.st.structures.get(b) {
            // η over a first structure, by (unit)
            return self.mf_eta(b, f, inv);
        }
        if let Structure::Sig(true, _, ..) = self.st.structures.get(b) {
            // item 4: η of a cone, by (unit)
            let e = self.cone_eta_eq(b, f)?;
            let e = if inv { self.esym1(e)? } else { e };
            return self.coh_abs(e);
        }
        unreachable!()
    }




    // ---------------------------------------------------------------
    // First and last structures.

    pub fn check_structure(&mut self, b: StructureId) -> R<()> {
        if self.structure_ok.contains_key(&b) {
            return Ok(());
        }
        match self.st.structures.get(b).clone() {
            Structure::Sig(last, es, ..) => self.check_sig(b, last, &es)?,


        }
        self.structure_ok.insert(b, ());
        Ok(())
    }







    pub fn gens_tm(&mut self, b: StructureId) -> R<Vec<TmId>> {
        self.check_structure(b)?;
        let g = self.structure_gens.get(&b).cloned().ok_or("this former is for initial models (μ), not limits")?;
        Ok(g.into_iter().map(|v| self.st.var(v)).collect())
    }

    /// K8: the action S(h) : S(A) → S(B) of an operation's source S (opened,
    /// X the generic sort xv) on h : A → B. S is X, or a finite limit whose
    /// object entries are again such sources or fixed objects, and whose
    /// arrows are fixed (the positivity check guarantees this shape).
    pub(crate) fn src_action(&mut self, s: TmId, xv: VarId, a: TmId, bb: TmId, h: TmId) -> R<TmId> {
        if s == self.st.var(xv) {
            return Ok(h);
        }
        if !self.st.mentions_var(s, &[xv]) {
            return self.id(s);
        }
        if let Tm::Sg(SgK::Car(0), cb, a0) = self.st.tmd(s).clone() {
            if let (true, true, Some(legs)) = (a0.is_empty(), true, self.cone_legs(cb)) {
                // at a discrete cone, [π_j ; θ_j(h)]
                let (mut ma, mut mb) = (HashMap::new(), HashMap::new());
                ma.insert(xv, a);
                mb.insert(xv, bb);
                let sa = self.st.subst_tm(s, &ma, &mut HashMap::new());
                let sb = self.st.subst_tm(s, &mb, &mut HashMap::new());
                let (Tm::Sg(_, ba, _), Tm::Sg(_, bbr, _)) = (self.st.tmd(sa).clone(), self.st.tmd(sb).clone()) else { unreachable!() };
                let mut sg = vec![sa];
                for (j, &l) in legs.iter().enumerate() {
                    let pj = self.st.tm(Tm::Sg(SgK::Up(j as u32 + 1), ba, vec![]));
                    if self.st.mentions_var(l, &[xv]) {
                        let sub = self.src_action(l, xv, a, bb, h)?;
                        sg.push(self.comp(pj, sub)?);
                    } else {
                        sg.push(pj);
                    }
                }
                let lam = self.st.tm(Tm::Sg(SgK::Lift(0), bbr, sg));
                self.infer(lam)?;
                return Ok(lam);
            }
            if a0.is_empty() && self.is_arrow_cone(cb) {
                // a cone with arrows, as the Lim{…} it stands for:
                // [π_v ; S_v(h) at the legs, π_f at a fixed arrow, and at an
                // identity arrow of X ((π_f ▹ h) ; (ru(π_x) ▹ h)) ; ru′(π_x ; h)]
                let (mut ma, mut mb) = (HashMap::new(), HashMap::new());
                ma.insert(xv, a);
                mb.insert(xv, bb);
                let sa = self.st.subst_tm(s, &ma, &mut HashMap::new());
                let sb = self.st.subst_tm(s, &mb, &mut HashMap::new());
                let (Tm::Sg(_, ba, _), Tm::Sg(_, bbr, _)) = (self.st.tmd(sa).clone(), self.st.tmd(sb).clone()) else { unreachable!() };
                let n = match self.st.structures.get(cb) { Structure::Sig(_, es, ..) => es.len(), _ => 0 };
                let xt = self.st.var(xv);
                let idx = self.id(xt)?;
                let mut sg = vec![sa];
                for j in 1..n {
                    let pj = self.st.tm(Tm::Sg(SgK::Up(j as u32), ba, vec![]));
                    if let Some(l) = self.cone_legs_at(cb, j) {
                        if self.st.mentions_var(l, &[xv]) {
                            let sub = self.src_action(l, xv, a, bb, h)?;
                            sg.push(self.comp(pj, sub)?);
                        } else {
                            sg.push(pj);
                        }
                        continue;
                    }
                    let (ix, _, th) = self.ac_arrow_ends(cb, j)?;
                    if !self.st.mentions_var(th, &[xv]) {
                        sg.push(pj);
                    } else if th == idx {
                        let px = self.st.tm(Tm::Sg(SgK::Up(ix as u32), ba, vec![]));
                        let s1 = self.whisk_r(pj, h)?;
                        let r = self.ru(px)?;
                        let s2 = self.whisk_r(r, h)?;
                        let pxh = self.comp(px, h)?;
                        let s3 = self.ru_inv(pxh)?;
                        let s12 = self.comp(s1, s2)?;
                        sg.push(self.comp(s12, s3)?);
                    } else {
                        return Err("cone: the action of a source whose arrows mention X other than as X's identity is not in this slice".into());
                    }
                }
                let lam = self.st.tm(Tm::Sg(SgK::Lift(0), bbr, sg));
                self.infer(lam)?;
                return Ok(lam);
            }
            if a0.is_empty() && matches!(self.st.structures.get(cb), Structure::Sig(false, _, ..)) {
                // a colimit source that is a first structure
                return self.src_action_first(s, xv, a, bb, h);
            }
        }
        match self.st.tmd(s).clone() {
            Tm::MM(k @ (Mm::Tensor | Mm::LRes | Mm::RRes), args) => self.src_action_mm(k, &args, xv, a, bb, h),
            _ => Err("cone: an operation's source must be built from X and fixed objects by finite limits, colimits, ⊗ and cotensors".into()),
        }
    }

    /// S77(m): the action of S₁ ⊗ S₂ (mcomp of the pairing with S₁(h), S₂(h),
    /// then the pair row), of P\S (S(h) after evaluation, then the left
    /// row) and of S/P (the right row).
    fn src_action_mm(&mut self, k: Mm, args: &[TmId], xv: VarId, a: TmId, bb: TmId, h: TmId) -> R<TmId> {
        let sub = |ck: &mut Checker, t: TmId, v: TmId| -> TmId {
            let mut m = HashMap::new();
            m.insert(xv, v);
            ck.st.subst_tm(t, &m, &mut HashMap::new())
        };
        let r = match k {
            Mm::Tensor => {
                let mut part = |ck: &mut Checker, s: TmId| if ck.st.mentions_var(s, &[xv]) { ck.src_action(s, xv, a, bb, h) } else { ck.slot(s) };
                let (f1, f2) = (part(self, args[0])?, part(self, args[1])?);
                let (b1, b2) = (sub(self, args[0], bb), sub(self, args[1], bb));
                let pr = self.mm(Mm::Pair, vec![b1, b2]);
                let m = self.mm(Mm::Comp, vec![pr, f1, f2]);
                self.mm(Mm::CutC(Row::Pair(0)), vec![m])
            }
            Mm::LRes => {
                // args = [P, S], P fixed: evl(P, S(A)) : (P, P\S(A) ▸ S(A))
                let f = self.src_action(args[1], xv, a, bb, h)?;
                let sa = sub(self, args[1], a);
                let ev = self.mm(Mm::EvL, vec![args[0], sa]);
                let m = self.comp(ev, f)?;
                self.mm(Mm::CutC(Row::L), vec![m])
            }
            _ => {
                // args = [S, P], P fixed: evr(P, S(A)) : (S(A)/P, P ▸ S(A))
                let f = self.src_action(args[0], xv, a, bb, h)?;
                let sa = sub(self, args[0], a);
                let ev = self.mm(Mm::EvR, vec![args[1], sa]);
                let m = self.comp(ev, f)?;
                self.mm(Mm::CutC(Row::R), vec![m])
            }
        };
        let ty = self.infer(r)?;
        let whole = self.st.tm(Tm::MM(k, args.to_vec()));
        let (sa, sb) = (sub(self, whole, a), sub(self, whole, bb));
        let exp = self.map_ty(sa, sb);
        if ty != exp {
            return Err(format!("internal: source action {} has type {}, expected {}", self.pp(r), self.pp_ty(ty), self.pp_ty(exp)));
        }
        Ok(r)
    }


    /// src_action_mu for a colimit source that is a first structure M(X)
    /// [M(B), m₁, …]_Y over M(A), mⱼ := S_j(h, M(B)) ; oⱼ with
    /// oⱼ := (S_j(B, [υ]) ; υⱼ), M(B)'s operation j at υ
    fn src_action_first(&mut self, s: TmId, xv: VarId, a: TmId, bb: TmId, h: TmId) -> R<TmId> {
        let sub = |ck: &mut Checker, t: TmId, v: TmId| -> TmId {
            let mut m = HashMap::new();
            m.insert(xv, v);
            ck.st.subst_tm(t, &m, &mut HashMap::new())
        };
        let (ma, mbt) = (sub(self, s, a), sub(self, s, bb));
        let (Tm::Sg(_, lba, _), Tm::Sg(_, lbb, _)) = (self.st.tmd(ma).clone(), self.st.tmd(mbt).clone()) else { unreachable!() };
        let Tm::Sg(_, lb0, _) = self.st.tmd(s).clone() else { unreachable!() };
        let (_, es) = self.sig_entries(lb0)?;
        let (_, esb) = self.sig_entries(lbb)?;
        let gvb = self.mf_gens(lbb)?;
        let gtb: Vec<TmId> = gvb.iter().map(|v| self.st.var(*v)).collect();
        let upsb = self.sig_upsilon(lbb)?;
        let mut model = vec![mbt];
        for j in 1..es.len() {
            let tj = self.st.open_ty(es[j].ty, &[mbt]);
            let src_x = match self.st.tyv(tj) {
                Ty::Arr(a0, sx, _) if a0 == self.st.star => sx,
                _ => return Err("cone: a colimit source with cell constructors is not in this slice".into()),
            };
            let tjb = self.st.open_ty(esb[j].ty, &gtb);
            let Ty::Arr(_, sy, _) = self.st.tyv(tjb) else { unreachable!() };
            let body = if self.st.mentions_var(sy, &[gvb[0]]) {
                let rec = self.st.tm(Tm::Sg(SgK::Lift(0), lbb, gtb.clone()));
                let act_y = self.src_action(sy, gvb[0], mbt, gtb[0], rec)?;
                self.comp(act_y, gtb[j])?
            } else {
                gtb[j]
            };
            let oj = self.mf_inst(lbb, body, &upsb)?;
            if self.st.mentions_var(src_x, &[xv]) {
                let act_x = self.src_action(src_x, xv, a, bb, h)?;
                model.push(self.comp(act_x, oj)?);
            } else {
                model.push(oj);
            }
        }
        let r = self.mf_rec(lba, &model)?;
        let ty = self.infer(r)?;
        let exp = self.map_ty(ma, mbt);
        if ty != exp {
            return Err(format!("internal: colimit source action has type {}, expected {}", self.pp_ty(ty), self.pp_ty(exp)));
        }
        Ok(r)
    }




    // ---------------------------------------------------------------
    // S74: truncation is defined. An n-truncated C is C with the
    // sheet's datum (s_C, ε_C) of §9, written `(t : Trunc(C, n))`. The filler and the
    // centre are derived from it (`fill_from_datum`); every use is a
    // witness term (`trunc_witness`), whose type is re-checked.

    /// P_m(C) := lim_{(∂Dᵐ)°}(const C) for m = 1, 2, 3, and its universal
    /// parallel pair (u₀, v₀) of level m − 1.
    pub fn pn(&mut self, c: TmId, m: u32) -> R<(TmId, TmId, TmId)> {
        if !(1..=3).contains(&m) {
            return Err(format!(
                "P_{}(C) is a limit over a diagram of dimension {}; this checker's limits are over diagrams of dimension ≤ 2, so trunc n is in this slice for n ≤ 1",
                m,
                m - 1
            ));
        }
        let star = self.st.star;
        let e0 = Entry { ty: star };
        let mut es = vec![e0.clone(), e0];
        let mut names: Vec<String> = vec!["x".into(), "y".into()];
        let mut th = vec![c, c];
        if m >= 2 {
            let (l0, l1) = (self.st.lvl(0), self.st.lvl(1));
            let a1 = self.st.arr(star, l0, l1);
            es.push(Entry { ty: a1 });
            es.push(Entry { ty: a1 });
            names.extend(["f".to_string(), "g".to_string()]);
            let idc = self.id(c)?;
            th.extend([idc, idc]);
            if m == 3 {
                let (l2, l3) = (self.st.lvl(2), self.st.lvl(3));
                let a2 = self.st.arr(a1, l2, l3);
                es.push(Entry { ty: a2 });
                es.push(Entry { ty: a2 });
                names.extend(["a".to_string(), "b".to_string()]);
                let i2 = self.id(idc)?;
                th.extend([i2, i2]);
            }
        }
        // the cone of the diagram, as the surface's Lim{…} is; the pair is its
        // last two entries
        let b = self.cone_structure_of(&es, &th, &names)?;
        let k = th.len() as u32;
        let p = self.st.tm(Tm::Sg(SgK::Car(0), b, vec![]));
        let u = self.st.tm(Tm::Sg(SgK::Up(k - 1), b, vec![]));
        let v = self.st.tm(Tm::Sg(SgK::Up(k), b, vec![]));
        Ok((p, u, v))
    }

    /// The type of fill_C for an n-truncated C: u₀ → v₀ over P_{max(n+2,1)}(C).
    pub fn fill_ty(&mut self, c: TmId, n: i32) -> R<TyId> {
        let m = if n <= -2 { 1 } else { (n + 2) as u32 };
        let (_, u, v) = self.pn(c, m)?;
        let tu = self.infer(u)?;
        let tv = self.infer(v)?;
        if tu != tv {
            return Err("internal: the universal pair of P_m(C) is not parallel".into());
        }
        Ok(self.st.arr(tu, u, v))
    }

    /// The type of ctr_C : ⊤ → C (n = −2).
    pub fn ctr_ty(&mut self, c: TmId) -> TyId {
        let t = self.top_obj();
        self.map_ty(t, c)
    }


    /// t : a is over the context Γ: it names no variable outside it. Memos are
    /// kept between items, and items share variables, so a datum of an
    /// earlier item could otherwise get into a later one unseen
    pub(crate) fn own_vars(&mut self, vs: &[VarId], t: TmId, a: TyId) -> R<()> {
        let mut used = self.st.facts(t).0.to_vec();
        used.extend(self.st.facts_ty(a));
        match used.iter().find(|v| !vs.contains(v)) {
            None => Ok(()),
            Some(&v) => Err(format!("internal: the term names {}, a variable that is not in its context", self.st.vars[v as usize].name)),
        }
    }

    /// the type of each entry of a context names only entries before it
    pub(crate) fn own_ctx(&mut self, vs: &[VarId]) -> R<()> {
        for (i, &v) in vs.iter().enumerate() {
            let t = self.st.vars[v as usize].ty;
            if let Some(&u) = self.st.facts_ty(t).iter().find(|u| !vs[..i].contains(u)) {
                return Err(format!("the type of {} names {}, which is not an entry before it", self.st.vars[v as usize].name, self.st.vars[u as usize].name));
            }
        }
        Ok(())
    }

    /// a definition of trunc1.ktt at the given arguments
    pub(crate) fn trunc1_at(&mut self, n: &'static str, args: &[TmId]) -> R<TmId> {
        let (ps, body) = self.trunc1.get(n).cloned().ok_or("internal: trunc1.ktt is not read")?;
        let m: HashMap<VarId, TmId> = ps.iter().copied().zip(args.iter().copied()).collect();
        Ok(self.st.subst_tm(body, &m, &mut HashMap::new()))
    }

    /// C_mC := [⟦Dᵐ⟧, C]; m = 0 (C itself) and m = 1 (C/I) so far (sheet §9)
    pub fn cm(&mut self, c: TmId, m: u32) -> R<TmId> {
        if m == 0 {
            Ok(c)
        } else if m == 1 {
            self.trunc1_at("A1", &[c])
        } else {
            Err(format!("C_{}C := [⟦D^{}⟧, C] is not built yet, so the datum of trunc {} is not either (S94)", m, m, m))
        }
    }

    /// the map ! : X → ⊤
    pub fn bang(&mut self, x: TmId) -> R<TmId> {
        let t = self.top_obj();
        let Tm::Sg(_, bt, _) = self.st.tmd(t).clone() else { return Err("internal: ⊤".into()) };
        let r = self.st.tm(Tm::Sg(SgK::Lift(0), bt, vec![x]));
        self.infer(r)?;
        Ok(r)
    }

    /// δ_n : C_mC → P_{n+2}(C), x ↦ (x, x) at n = −1 and (1_x, 1_x) at n = 0, 1
    /// (sheet §9)
    pub fn delta(&mut self, c: TmId, n: i32) -> R<TmId> {
        if n < -1 {
            return Err("internal: δ_n at n = −2 is the map to ⊤".into());
        }
        if n == 1 {
            return self.trunc1_at("d1", &[c]);
        }
        let (p, _, _) = self.pn(c, (n + 2) as u32)?;
        let Tm::Sg(SgK::Car(0), b, _) = self.st.tmd(p).clone() else { return Err("internal: P_m(C)".into()) };
        let i = self.id(c)?;
        let sg = match n {
            -1 => vec![c, i, i],
            0 => {
                let ii = self.comp(i, i)?;
                let ii = self.tglue(i, ii)?;
                vec![c, i, i, ii, ii]
            }
            _ => return Err(format!("δ_{} is not built yet (S94)", n)),
        };
        let d = self.st.tm(Tm::Sg(SgK::Lift(0), b, sg));
        self.infer(d).map_err(|e| format!("δ_{}: {}", n, e))?;
        Ok(d)
    }

    /// P_{n+2}(C) in the datum of `trunc n`, n ≥ −1
    pub(crate) fn trunc_p(&mut self, c: TmId, n: i32) -> R<TmId> {
        if n == 1 {
            return self.trunc1_at("P3", &[c]);
        }
        Ok(self.pn(c, (n + 2) as u32)?.0)
    }

    /// The type of the first entry s_C of `Trunc(C, n)`: P_{n+2}(C) → C_mC,
    /// and ⊤ → C at n = −2
    pub fn trunc_s_ty(&mut self, c: TmId, n: i32) -> R<TyId> {
        if n <= -2 {
            return Ok(self.ctr_ty(c));
        }
        let p = self.trunc_p(c, n)?;
        let t = self.cm(c, n.max(0) as u32)?;
        Ok(self.map_ty(p, t))
    }

    /// The type of the second entry ε_C: δ_n ∘ s_C ≡ 1, and s_C ∘ ! ≡ 1_C at
    /// n = −2
    pub fn trunc_e_ty(&mut self, c: TmId, n: i32, s: TmId) -> R<TyId> {
        let (x, l) = if n <= -2 {
            let b = self.bang(c)?;
            (c, self.comp(b, s)?)
        } else {
            let p = self.trunc_p(c, n)?;
            let d = self.delta(c, n)?;
            (p, self.comp(s, d)?)
        };
        let i = self.id(x)?;
        let t = self.map_ty(x, x);
        Ok(self.st.ty(Ty::Eqv(t, l, i)))
    }

    /// x → y by one coherence head, when the two have one normal form
    fn tglue(&mut self, x: TmId, y: TmId) -> R<TmId> {
        if x == y {
            return self.id(x);
        }
        let t = self.infer(x)?;
        self.insert_head(t, x, y)
    }

    /// a composite of a path of cells
    fn tchain(&mut self, cs: &[TmId]) -> R<TmId> {
        let mut r = cs[0];
        for &c in &cs[1..] {
            r = self.comp(r, c)?;
        }
        Ok(r)
    }

    /// (T-fill) and (T-ctr) derived from the datum (s_C, ε_C) of C (sheet
    /// §9): fill_C : u₀ → v₀ over P_{max(n+2,1)}(C), and ctr_C := s_C at
    /// n = −2. At n = −1, with β_j : δ ; π_j ≡ 1_C,
    /// fill := u₀ ⇒ ε⁻¹ ▹ u₀ ⇒ s ◃ β₁ ⇒ s ◃ β₂⁻¹ ⇒ ε ▹ v₀ ⇒ v₀ (re-bracketed by
    /// coherences); at n = −2, u₀ ⇒ u₀ ◃ ε⁻¹ ⇒ η⁻¹ ▹ s ⇒ η ▹ s ⇒ v₀ ◃ ε ⇒ v₀
    /// through the one map P₁(C) → ⊤. At n = 1 it is `fill1` of trunc1.ktt.
    pub fn fill_from_datum(&mut self, c: TmId, n: i32, s: TmId, e: TmId) -> R<(TmId, Option<TmId>)> {
        let (p, u, v) = self.pn(c, if n <= -2 { 1 } else { (n + 2) as u32 })?;
        let ei = self.esym1(e)?;
        let (ec, eic) = (self.coh_abs(e)?, self.coh_abs(ei)?);
        match n {
            -2 => {
                let t = self.top_obj();
                let Tm::Sg(_, bt, _) = self.st.tmd(t).clone() else { return Err("internal: ⊤".into()) };
                let bc = self.bang(c)?;
                let ic = self.id(c)?;
                let bs = self.comp(bc, s)?;
                let mut cs = vec![];
                let ui = self.comp(u, ic)?;
                cs.push(self.tglue(u, ui)?);
                cs.push(self.whisk_l(u, eic)?);
                let ub = self.comp(u, bc)?;
                let ubs = self.comp(ub, s)?;
                let ubs1 = self.comp(u, bs)?;
                cs.push(self.tglue(ubs1, ubs)?);
                let h0 = self.eta_s(bt, true, ub)?;
                cs.push(self.whisk_r(h0, s)?);
                let vb = self.comp(v, bc)?;
                let h1 = self.eta_s(bt, false, vb)?;
                cs.push(self.whisk_r(h1, s)?);
                let vbs = self.comp(vb, s)?;
                let vbs1 = self.comp(v, bs)?;
                cs.push(self.tglue(vbs, vbs1)?);
                cs.push(self.whisk_l(v, ec)?);
                let vi = self.comp(v, ic)?;
                cs.push(self.tglue(vi, v)?);
                let f = self.tchain(&cs)?;
                Ok((f, Some(s)))
            }
            -1 => {
                let d = self.delta(c, -1)?;
                let Tm::Sg(SgK::Car(0), b, _) = self.st.tmd(p).clone() else { return Err("internal: P₁(C)".into()) };
                let ic = self.id(c)?;
                let sg = vec![c, ic, ic];
                let b1 = self.cone_beta_eq(b, &sg, 1)?;
                let b2 = self.cone_beta_eq(b, &sg, 2)?;
                let b2i = self.esym1(b2)?;
                let (b1c, b2ic) = (self.coh_abs(b1)?, self.coh_abs(b2i)?);
                let ip = self.id(p)?;
                let sd = self.comp(s, d)?;
                let mut cs = vec![];
                for (k, w) in [(0, u), (1, v)] {
                    let iw = self.comp(ip, w)?;
                    let sdw = self.comp(sd, w)?;
                    let dw = self.comp(d, w)?;
                    let sdw1 = self.comp(s, dw)?;
                    let si = self.comp(s, ic)?;
                    if k == 0 {
                        cs.push(self.tglue(w, iw)?);
                        cs.push(self.whisk_r(eic, w)?);
                        cs.push(self.tglue(sdw, sdw1)?);
                        cs.push(self.whisk_l(s, b1c)?);
                        cs.push(self.tglue(si, s)?);
                    } else {
                        cs.push(self.tglue(s, si)?);
                        cs.push(self.whisk_l(s, b2ic)?);
                        cs.push(self.tglue(sdw1, sdw)?);
                        cs.push(self.whisk_r(ec, w)?);
                        cs.push(self.tglue(iw, w)?);
                    }
                }
                let f = self.tchain(&cs)?;
                Ok((f, None))
            }
            1 => Ok((self.trunc1_at("fill1", &[c, s, e])?, None)),
            _ => {
                if n > 0 {
                    return Err(format!("the filler of trunc {} is not derived from (s_C, ε_C) yet (S94)", n));
                }
                Ok((self.tz_fill(c, s, e)?, None))
            }
        }
    }

    /// The provenance of the witness of "C is n-truncated": None for the
    /// declared filler entry of C itself (a `Trunc(C, n)` datum)
    fn trunc_kind(&mut self, c: TmId, n: i32) -> R<Option<TrK>> {
        let same = |m: i32| m == n || (m == -2 && n == -1);
        if self.trunc_reg.get(&c).is_some_and(|x| x.0 <= n) {
            return Ok(Some(TrK::Reg));
        }
        Ok(match self.st.tmd(c).clone() {
            Tm::Var(v) => match self.trunc_datum.get(&v).copied() {
                Some((m, _, _)) if same(m) => None,
                Some((m, _, _)) if m < n => Some(TrK::Cum),
                _ => return Err(format!("{} has no Trunc datum at level ≤ {}", self.pp(c), n)),
            },
            Tm::Sg(SgK::Car(0), b, a) if a.is_empty() && self.is_lim(b) => Some(TrK::Lim),
            _ => {
                if !self.reg_match(c)?.iter().any(|(i, _)| self.trunc_schemes[*i].n <= n) {
                    return Err(format!("{} is not known to be {}-truncated", self.pp(c), n));
                }
                Some(TrK::Reg)
            }
        })
    }

    /// The registered schemes that C is an instance of. A parameter is looked
    /// for among the objects that occur in C as the end of a map type, and an
    /// instance is accepted only if the substitution gives C itself.
    fn reg_match(&mut self, c: TmId) -> R<Vec<(usize, Vec<TmId>)>> {
        if self.trunc_schemes.is_empty() {
            return Ok(vec![]);
        }
        if let Some(r) = self.trunc_match.get(&c) {
            return Ok(r.clone());
        }
        let mut objs: Vec<TmId> = vec![];
        let (mut st, mut sy) = (vec![c], vec![]);
        let (mut seen_t, mut seen_y) = (crate::fxmap::HashSet::new(), crate::fxmap::HashSet::new());
        loop {
            let (mut cs, mut ys) = (vec![], vec![]);
            if let Some(x) = st.pop() {
                if seen_t.insert(x) {
                    crate::stats::children(&self.st, x, &mut cs, &mut ys);
                }
            } else if let Some(y) = sy.pop() {
                if seen_y.insert(y) {
                    if let Ty::Arr(a, u, v) = self.st.tyd(y).clone() {
                        if a == self.st.star {
                            objs.extend([u, v]);
                        }
                    }
                    crate::stats::ty_children(&self.st, y, &mut cs, &mut ys);
                }
            } else {
                break;
            }
            st.extend(cs);
            sy.extend(ys);
        }
        objs.sort_unstable();
        objs.dedup();
        // `subst_tm` does not shift what it puts under a binder, so a bound
        // variable would be captured there: the carrier of the binary trees
        // μ(X; ⊤ → X; X × X → X) would make them an instance of the lists
        objs.retain(|&o| {
            let (_, d, l) = self.st.facts(o);
            d == 0 && !l
        });
        let mut found = vec![];
        for i in 0..self.trunc_schemes.len() {
            let sch = self.trunc_schemes[i].clone();
            let k = sch.objs.len() as u32;
            let total = objs.len().checked_pow(k).filter(|&t| t <= 4096).unwrap_or_else(|| {
                eprintln!("note: trunc-datum: {} candidates for {} parameters are not searched", objs.len(), k);
                0
            });
            for mut j in 0..total {
                let mut pick = vec![];
                for _ in 0..k {
                    pick.push(objs[j % objs.len()]);
                    j /= objs.len();
                }
                let m: HashMap<VarId, TmId> = sch.objs.iter().map(|o| o.0).zip(pick.iter().copied()).collect();
                if self.st.subst_tm(sch.c, &m, &mut HashMap::new()) == c {
                    found.push((i, pick));
                    break;
                }
            }
        }
        found.sort_by_key(|(i, _)| -self.trunc_schemes[*i].n);
        self.trunc_match.insert(c, found.clone());
        Ok(found)
    }

    /// The truncation witnesses a checked term uses, by provenance: the
    /// declared filler entries (`Trunc(C, n)` parts) that occur in it.
    pub fn trunc_provenance(&mut self, t: TmId) -> [u64; 6] {
        let mut out = [0u64; 6];
        let mut seen_t = crate::fxmap::HashSet::new();
        let mut seen_y = crate::fxmap::HashSet::new();
        let mut stack = vec![t];
        let mut ystack: Vec<TyId> = vec![];
        if self.trw_none.2 != self.fill_of.len() {
            self.trw_none = (Default::default(), Default::default(), self.fill_of.len());
        }
        let mut any = false;
        loop {
            if let Some(x) = stack.pop() {
                if self.trw_none.0.contains(&x) || !seen_t.insert(x) {
                    continue;
                }
                any |= match self.st.tmd(x) {
                    Tm::Var(v) => self.fill_of.contains_key(v),
                    _ => false,
                };
                match self.st.tmd(x).clone() {
                    Tm::Var(v) if self.fill_of.get(&v).map_or(false, |f| !f.2) => out[0] += 1,
                    _ => {}
                }
                let (mut cs, mut ys) = (vec![], vec![]);
                crate::stats::children(&self.st, x, &mut cs, &mut ys);
                stack.extend(cs);
                ystack.extend(ys);
            } else if let Some(y) = ystack.pop() {
                if self.trw_none.1.contains(&y) || !seen_y.insert(y) {
                    continue;
                }
                let (mut cs, mut ys) = (vec![], vec![]);
                crate::stats::ty_children(&self.st, y, &mut cs, &mut ys);
                stack.extend(cs);
                ystack.extend(ys);
            } else {
                break;
            }
        }
        if !any {
            self.trw_none.0.extend(seen_t);
            self.trw_none.1.extend(seen_y);
        }
        out
    }

    /// The witness of "C is n-truncated": (fill, ctr at n = −2). An untrusted
    /// producer: the kernel re-checks the witness's type (`check_sub`).
    pub fn trunc_witness(&mut self, c: TmId, n: i32) -> R<(TmId, Option<TmId>)> {
        let k = self.trunc_kind(c, n)?;
        let r = match k {
            None => {
                let v = match self.st.tmd(c) {
                    Tm::Var(v) => *v,
                    _ => unreachable!(),
                };
                let (m, f, ct) = match self.trunc_fill.get(&v).copied() {
                    Some(x) => x,
                    None => {
                        let (m, s, e) = self.trunc_datum[&v];
                        let (f, ct) = self.fill_from_datum(c, m, s, e)?;
                        self.trunc_fill.insert(v, (m, f, ct));
                        (m, f, ct)
                    }
                };
                let _ = m;
                (f, if n == -2 { ct } else { None })
            }
            // derived: from the datum (s, ε) that (T-lim), (T-cum) and the
            // registered data build. What cannot be built is refused; take it
            // as a visible assumption (a `Trunc(C, n)` entry) instead
            Some(_) => {
                let (s, e) = self.trunc_datum_of(c, n)?;
                self.fill_from_datum(c, n, s, e)?
            }
        };
        let exp = self.fill_ty(c, n)?;
        let got = self.infer(r.0)?;
        if got != exp {
            return Err(format!("internal: the truncation witness {} has type {}, expected {}", self.pp(r.0), self.pp_ty(got), self.pp_ty(exp)));
        }
        if let Some(ct) = r.1 {
            let exp = self.ctr_ty(c);
            if self.infer(ct)? != exp {
                return Err("internal: the centre of a (−2)-truncation witness has the wrong type".into());
            }
        }
        Ok(r)
    }

    /// The datum (s_C, ε_C) of `trunc n` at C: a variable's own `Trunc` entry,
    /// raised by (T-cum), a registered datum, or (T-lim) at a cone, n ≤ 0
    pub fn trunc_datum_of(&mut self, c: TmId, n: i32) -> R<(TmId, TmId)> {
        if let Tm::Var(v) = self.st.tmd(c).clone() {
            if let Some((m, s, e)) = self.trunc_datum.get(&v).copied() {
                if m <= n {
                    // (T-cum), one level at a time
                    let (mut s, mut e) = (s, e);
                    for l in m..n {
                        (s, e) = self.trunc_step(c, l, s, e)?;
                    }
                    return Ok((s, e));
                }
            }
        }
        // a registered datum, raised in the same way
        if let Some((m, mut s, mut e)) = self.trunc_reg.get(&c).copied() {
            if m <= n {
                for l in m..n {
                    (s, e) = self.trunc_step(c, l, s, e)?;
                }
                return Ok((s, e));
            }
        }
        // an instance of a registered datum with parameters, from their data
        for (i, objs) in self.reg_match(c)? {
            let sch = self.trunc_schemes[i].clone();
            if sch.n == n {
                if let Ok(r) = self.trunc_scheme_at(&sch, &objs) {
                    return Ok(r);
                }
            }
        }
        // (T-cum) from a datum one level below, if there is one
        if n > 0 || self.reg_match(c)?.iter().any(|(i, _)| self.trunc_schemes[*i].n < n) {
            let below = self.trunc_datum_of(c, n - 1);
            let own = match self.st.tmd(c).clone() {
                Tm::Sg(SgK::Car(0), b, a) => a.is_empty() && self.is_lim(b),
                Tm::Var(_) => true, // the message below names the level asked for
                _ => false,
            };
            if (n > 0 && !own) || below.is_ok() {
                let (s, e) = below?;
                return self.trunc_step(c, n - 1, s, e);
            }
        }
        // (T-lim), from the data of the legs
        if let Tm::Sg(SgK::Car(0), b, a) = self.st.tmd(c).clone() {
            if a.is_empty() && n == 1 && self.is_lim(b) {
                return self.t1_datum(c);
            }
            if a.is_empty() {
                if let Some(legs) = self.cone_legs(b) {
                    let parts = legs.iter().map(|&l| self.trunc_datum_of(l, n)).collect::<R<Vec<_>>>()?;
                    return self.tl_datum(c, n, &parts);
                }
                if self.is_lim(b) {
                    let k = self.sig_entries(b)?.1.len();
                    let mut parts = vec![];
                    for j in 1..k {
                        parts.push(match self.cone_legs_at(b, j) {
                            Some(l) => {
                                let (s, e) = self.trunc_datum_of(l, n)?;
                                Some((l, s, e))
                            }
                            None => None,
                        });
                    }
                    return self.tl_arrows(c, n, &parts);
                }
            }
        }
        Err(format!("the datum of trunc {} at {} is not built: it comes from a `Trunc` entry of level ≤ {}, or at a limit from its legs (S94)", n, self.pp(c), n))
    }

    /// a registered datum at the objects put for its parameters
    fn trunc_scheme_at(&mut self, sch: &TrScheme, objs: &[TmId]) -> R<(TmId, TmId)> {
        let mut m = HashMap::new();
        for ((v, d), &o) in sch.objs.iter().zip(objs) {
            m.insert(*v, o);
            if let Some((l, sv, ev)) = d {
                let (s, e) = self.trunc_datum_of(o, *l)?;
                m.insert(*sv, s);
                m.insert(*ev, e);
            }
        }
        Ok((self.st.subst_tm(sch.s, &m, &mut HashMap::new()), self.st.subst_tm(sch.e, &m, &mut HashMap::new())))
    }

    /// (T-cum): the datum of C at level n + 1 from the one at level n. Below
    /// level 0 it is built; from there on it is a registered step
    fn trunc_step(&mut self, c: TmId, n: i32, s: TmId, e: TmId) -> R<(TmId, TmId)> {
        if n < 0 {
            return self.tc_up(c, n, s, e);
        }
        let Some(u) = self.trunc_up.get(&n).cloned() else {
            return Err(format!("(T-cum) from trunc {} to trunc {} is not registered: from 0 to 1 it is in vignette 199, and it is not built above that (S94)", n, n + 1));
        };
        let (v, Some((_, sv, ev))) = u.objs[0] else { return Err("internal: a (T-cum) step".into()) };
        let m: HashMap<VarId, TmId> = [(v, c), (sv, s), (ev, e)].into_iter().collect();
        Ok((self.st.subst_tm(u.s, &m, &mut HashMap::new()), self.st.subst_tm(u.e, &m, &mut HashMap::new())))
    }

    /// Inv(t) is built: variables carry their entries (an `Inv(x)` datum),
    /// coherences get theirs by (coh) over a mixed context, cells into an
    /// object with a grpd₁ datum by use₁. Nothing else is invertible.
    pub fn has_inv(&mut self, t: TmId) -> R<bool> {
        if let Some(&b) = self.inv_memo.get(&t) {
            return Ok(b);
        }
        self.cnt.inv_calls += 1;
        self.infer(t)?;
        let r = match self.inv_coh(t) {
            Ok(_) => true,
            Err(e) => {
                if std::env::var("KC_INVDBG").is_ok() {
                    eprintln!("inv {}: {}", self.pp(t), e);
                }
                false
            }
        };
        self.inv_memo.insert(t, r);
        if r && self.cohinv_audit.is_some() {
            self.cohinv_audit(t);
        }
        Ok(r)
    }



}

