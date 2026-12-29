//! The kernel's judgments: typing (with memoisation on the hash-consed DAG),
//! the side condition of `coh`, the mark judgment with (DES), and the BREP
//! formers in the slice described in `checker/README.md`.

use crate::gray::Gray;
use crate::pasting;
use crate::syntax::*;
use std::collections::HashMap;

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

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum MK {
    Inv,
    Ps,
}

#[derive(Default, Debug, Clone)]
pub struct Counters {
    pub heads_checked: u64,
    pub infer_calls: u64,
    pub infer_hits: u64,
    pub mark_calls: u64,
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
    /// GEN's linearization (elaborator only): while set, a type mismatch
    /// at an argument is retried as a unification of copy variables
    /// (`acrt.rs`, `gen_linearize`); never set while the kernel checks
    pub(crate) lin: Option<LinUf>,
    pub mark_memo: HashMap<(TmId, MK), bool>,
    /// some ι of a Full/Sub object was inferred (enables the FULL/SUB-mark hooks)
    pub cm_used: bool,
    /// experimental (cohinv.rs): contracted mixed heads, values in 𝔉
    pub contracted: HashMap<HeadId, crate::cohinv::Contracted>,
    pub plain_heads: std::collections::HashSet<HeadId>,
    /// > 0 while the checker checks a head that it built itself (a
    /// contracted head h0, a chain head); user heads get the (v) check
    pub internal_depth: u32,
    pub inv_hyp2: HashMap<VarId, (TmId, TmId)>,
    pub old_inv: bool,
    pub no_ps_obj: bool,
    pub unfold_inv: bool,
    pub invrule_fail: std::collections::HashSet<TmId>,
    pub renorm_memo: HashMap<TmId, TmId>,
    pub inv_bound: std::collections::HashSet<VarId>,
    pub inv_param_of: HashMap<VarId, (VarId, bool)>,
    pub inv_unbound: Vec<VarId>,
    pub cohinv_legacy: usize,
    /// Inv built from an object's grpd₁ datum (item 2)
    pub cohinv_datum: usize,
    pub cohinv_legacy_kinds: HashMap<String, usize>,
    pub cohinv_given: u64,
    /// (eqv) and eqv° at each dimension of B (primitive heads)
    pub eqv_prims: HashMap<(u32, bool), crate::syntax::OpqId>,
    pub invcoh_memo: HashMap<TmId, (TmId, TmId)>,
    /// variables whose Inv was derived from the datum and is kept as the
    /// names c⟨t⟩, d⟨t⟩ (review H-1: only these are typed without a label)
    pub datum_named: std::collections::HashSet<TmId>,
    /// (built, not built, reasons, largest dag, total dag)
    pub cohinv_audit: Option<(u64, u64, HashMap<String, u64>, usize, u64)>,
    /// the audit's node budget per mark (`--cohinv-audit`)
    pub eqv_budget: usize,
    pub obj_memo: HashMap<TmId, Marks>,
    pub brep_gens: HashMap<BrepId, Vec<VarId>>,
    /// sheet §6: the displayed C of each morphism cell, and the signatures whose table holds
    pub sig_cty_memo: HashMap<(BrepId, u32, Vec<TmId>), (SgK, SgK)>,
    /// star.rs: the coherences written there by shape, with the order of
    /// their entries; the signatures of §7 by name and arguments; the types C
    /// of (con) at (≡) that are checked; and 1_σ at El by p : E → X
    pub star_heads: HashMap<String, (HeadId, Vec<usize>)>,
    pub star_sigs: HashMap<(&'static str, Option<Vs>, Vec<TmId>), BrepId>,
    pub pt_ok: std::collections::HashSet<(bool, TyId, TmId)>,
    pub self_pull_memo: HashMap<TmId, (TmId, TmId)>,
    /// starsig.rs: the family El of a carrier variable; families by their
    /// total object, as candidates for (nat); and those that are checked
    pub el_of: HashMap<TmId, (Vs, Vec<TmId>)>,
    pub families: HashMap<TmId, Vec<(TmId, Fam)>>,
    /// the operation symbols in the order of rocq/Kernel/Operations.v, and
    /// what the rule for terms of ⋆ over Core(Z) uses of core.ktt: the
    /// definitions with their parameters
    pub symbols: Vec<crate::syntax::OpqId>,
    pub core: HashMap<&'static str, (Vec<VarId>, TmId)>,
    /// sig.rs: in a whiskering S⃗(h) ; t, the sources over Γ
    pub fixed_slots: HashMap<TmId, Vec<usize>>,
    /// sig.rs: the types C at (mor) and at (lift) that are checked over
    /// their generic telescope
    pub nat_ok: std::collections::HashSet<(BrepId, Vec<TmId>, TyId, Option<WitId>)>,
    pub unit_ok: std::collections::HashSet<(BrepId, Vec<TmId>, TyId, Option<WitId>)>,
    pub fib_checked: std::collections::HashSet<(Vs, TmId, Vec<TmId>)>,
    pub cone_lueq_head: Option<HeadId>,
    pub cone_heads: HashMap<String, HeadId>,
    /// slice 5: the generic variables of a first signature, and G : [υ] ≡ 1
    pub mf_gen_vars: HashMap<BrepId, Vec<VarId>>,
    pub mf_g_memo: HashMap<BrepId, TmId>,
    /// Λ on cells into a cone (item 4) is a built term; its components, so
    /// that a coercion can close a gap leg by leg
    pub cone_lamc_of: HashMap<TmId, (BrepId, TmId, Vec<TmId>, Vec<TmId>, Vec<TmId>)>,
    /// Λ on cells into a cone with arrows, mv(σ(1⃗, i), κ₀, κ₁), with its components
    /// (for the (LAM-inv) read, as cone_lamc_cyl for cones)
    pub ac_lamc_cyl: HashMap<TmId, Vec<TmId>>,
    pub sig_table_ok: std::collections::HashSet<BrepId>,
    /// S127: the 1-dual of a globular head, for its instances in gap 0
    pub op_head_memo: HashMap<HeadId, R<(HeadId, Vec<usize>)>>,
    /// the proposed clause (LAM-inv), ledger S67(a)
    pub lam_inv: bool,
    pub brep_ok: HashMap<BrepId, ()>,
    pub canon: HashMap<&'static str, HeadId>,
    pub cnt: Counters,
    /// untrusted reports shown beside an item (Q4.1 C: the ⊢hpol report)
    pub reports: Vec<String>,
    /// K6: the definition each node came from, with its explicit arguments,
    /// so that error messages print what the author wrote
    pub fold: HashMap<TmId, (String, Vec<TmId>)>,
    /// entry names of local heads (per head: two heads may share a context)
    pub head_entry_names: HashMap<HeadId, Vec<Vec<String>>>,
    /// explicit (locally maximal) argument positions of each named head
    pub head_explicit: HashMap<HeadId, Vec<u32>>,
    /// print elaborated terms in full (no folding), as before K6
    pub raw_print: bool,
    /// rw uses a cell backwards only when written rev(c) (S75(b); off with
    /// `-- kcheck: rw-auto-inverse`)
    pub rw_explicit: bool,
    /// heads made by coherence insertion (producer bookkeeping: which
    /// inserted heads survive in a producer's final term)
    pub inserted_heads: std::collections::HashSet<HeadId>,
    /// strict normal forms (fill.rs)
    pub nf_memo: HashMap<TmId, crate::fill::Pt>,
    /// the surface relation ≈ (approx.rs) and its gate on insertion
    pub ax: crate::approx::ApproxState,
    pub surface: bool,
    pub fill_stats: crate::fill::FillStats,
    /// S74: a declared `(C : *)^{trunc n}` of an open context elaborates to
    /// C with grpd_{max(n+1,1)} and the filler variable fill_C (plus ctr_C at
    /// n = −2): C ↦ (n, fill_C, ctr_C)
    pub trunc_fill: HashMap<VarId, (i32, TmId, Option<TmId>)>,
    /// S74(c′): registered cumulativity lemmas (`-- kcheck: trunc-cum NAME`):
    /// level d ↦ (C, fill at d, body : fill at d + 1), a checked let whose
    /// only parameters are C (marked at most grpd_{max(d+1,1)}) and fill_C
    /// (C, filler, body, C's grpd₁ datum parameters if it has them)
    pub trunc_cum: HashMap<i32, (VarId, VarId, TmId, Option<(VarId, VarId)>)>,
    /// (SLOT-coh) heads accepted so far (`notes/slot-coherence.md`): they may
    /// occur in the types of further (SLOT-coh) heads
    pub slot_heads: std::collections::HashSet<HeadId>,
    /// a (planar) head's reading over its chain of shapes, and for each
    /// entry of that reading the entry of the head it is (None: a point)
    pub slot_l: HashMap<HeadId, (HeadId, Vec<Option<usize>>)>,
    /// rebuild item 2: an object variable's grpd₁ datum (c_C, d_C), Inv(ev₁)
    pub grpd_datum: HashMap<VarId, (TmId, TmId)>,
    /// the datum parameters c_C, d_C of a let, by C and which one
    pub grpd_param_of: HashMap<VarId, (VarId, bool)>,
    /// the converse: fill_C or ctr_C ↦ (C, n, is ctr)
    pub fill_of: HashMap<VarId, (VarId, i32, bool)>,
    /// the truncation witnesses in the last checked item's term, by
    /// provenance (declared filler, Hyp, Cum, Lim, Init, Sq)
    pub last_trw: [u64; 6],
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
            lin: None,
            mark_memo: HashMap::new(),
            cm_used: false,
            contracted: HashMap::new(),
            plain_heads: Default::default(),
            internal_depth: 0,
            inv_hyp2: HashMap::new(),
            old_inv: false,
            no_ps_obj: false,
            unfold_inv: false,
            invrule_fail: Default::default(),
            renorm_memo: HashMap::new(),
            inv_bound: Default::default(),
            inv_param_of: HashMap::new(),
            inv_unbound: vec![],
            cohinv_legacy: 0,
            cohinv_datum: 0,
            cohinv_legacy_kinds: HashMap::new(),
            cohinv_given: 0,
            eqv_prims: HashMap::new(),
            invcoh_memo: HashMap::new(),
            datum_named: Default::default(),
            cohinv_audit: None,
            eqv_budget: usize::MAX,
            obj_memo: HashMap::new(),
            brep_gens: HashMap::new(),
            sig_cty_memo: HashMap::new(),
            star_heads: HashMap::new(),
            star_sigs: HashMap::new(),
            pt_ok: Default::default(),
            self_pull_memo: HashMap::new(),
            el_of: HashMap::new(),
            families: HashMap::new(),
            symbols: vec![],
            core: HashMap::new(),
            fixed_slots: HashMap::new(),
            nat_ok: Default::default(),
            unit_ok: Default::default(),
            fib_checked: Default::default(),
            cone_lueq_head: None,
            cone_heads: HashMap::new(),
            mf_gen_vars: HashMap::new(),
            mf_g_memo: HashMap::new(),
            cone_lamc_of: HashMap::new(),
            ac_lamc_cyl: HashMap::new(),
            sig_table_ok: std::collections::HashSet::new(),
            op_head_memo: HashMap::new(),
            lam_inv: true,
            brep_ok: HashMap::new(),
            canon: HashMap::new(),
            cnt: Counters::default(),
            reports: vec![],
            fold: HashMap::new(),
            head_entry_names: HashMap::new(),
            head_explicit: HashMap::new(),
            raw_print: false,
            rw_explicit: false,
            inserted_heads: Default::default(),
            nf_memo: HashMap::new(),
            ax: Default::default(),
            surface: false,
            fill_stats: Default::default(),
            trunc_fill: HashMap::new(),
            trunc_cum: HashMap::new(),
            slot_heads: std::collections::HashSet::new(),
            slot_l: HashMap::new(),
            grpd_datum: HashMap::new(),
            grpd_param_of: HashMap::new(),
            fill_of: HashMap::new(),
            last_trw: [0; 6],
        };
        c.build_canonical();
        c
    }

    // ---------------------------------------------------------------
    // Canonical coherence heads used in the types of DES and BREP.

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
            es.push(Entry { ty: t, marks: Marks::default() });
            es.push(Entry { ty: t, marks: Marks::default() });
        }
        es
    }
    pub fn mk_head(&mut self, es: Vec<Entry>, ty: TyId, name: &str) -> HeadId {
        let c = self.st.ctxs.intern(es);
        let h = self.st.heads.intern(Head { ctx: c, ty, disp: 0 });
        self.st.head_names.entry(h).or_insert(name.to_string());
        self.displayed(h)
    }
    /// The binary composite of (k+1)-cells along a k-cell, any k.
    pub fn comp_head(&mut self, k: u32) -> HeadId {
        let mut es = self.sphere(k);
        let tk = self.kcell_ty(k);
        let (a, b, c) = (self.st.lvl(2 * k), self.st.lvl(2 * k + 1), self.st.lvl(2 * k + 3));
        let fa = self.st.arr(tk, a, b);
        let gb = self.st.arr(tk, b, c);
        for t in [tk, tk, fa, tk, gb] {
            es.push(Entry { ty: t, marks: Marks::default() });
        }
        let ty = self.st.arr(tk, a, c);
        self.mk_head(es, ty, "comp")
    }
    fn build_canonical(&mut self) {
        for k in 0..4u32 {
            // identity on a k-cell
            let mut es = self.sphere(k);
            let tk = self.kcell_ty(k);
            es.push(Entry { ty: tk, marks: Marks::default() });
            let x = self.st.lvl(2 * k);
            let ty = self.st.arr(tk, x, x);
            let h = self.mk_head(es, ty, "id");
            self.canon.insert(["id0", "id1", "id2", "id3"][k as usize], h);
            // binary composite of (k+1)-cells along a k-cell
            let mut es = self.sphere(k);
            let (a, b, c) = (self.st.lvl(2 * k), self.st.lvl(2 * k + 1), self.st.lvl(2 * k + 3));
            let fa = self.st.arr(tk, a, b);
            let gb = self.st.arr(tk, b, c);
            es.push(Entry { ty: tk, marks: Marks::default() });
            es.push(Entry { ty: tk, marks: Marks::default() });
            es.push(Entry { ty: fa, marks: Marks::default() });
            es.push(Entry { ty: tk, marks: Marks::default() });
            es.push(Entry { ty: gb, marks: Marks::default() });
            let ty = self.st.arr(tk, a, c);
            let h = self.mk_head(es, ty, "comp");
            self.canon.insert(["comp0", "comp1", "comp2", "comp3"][k as usize], h);
            // ternary composite
            let mut es = self.sphere(k);
            let d = self.st.lvl(2 * k + 5);
            let hc = self.st.arr(tk, c, d);
            for t in [tk, tk, fa, tk, gb, tk, hc] {
                es.push(Entry { ty: t, marks: Marks::default() });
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
            let es = vec![s, s, fty, s, gty, gty, aty].into_iter().map(|ty| Entry { ty, marks: Marks::default() }).collect();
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
            let es = vec![s, s, fty, fty, aty, s, hty].into_iter().map(|ty| Entry { ty, marks: Marks::default() }).collect();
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
            let es = vec![s, s, fty, fty, aty, aty, mty, s, hty].into_iter().map(|ty| Entry { ty, marks: Marks::default() }).collect();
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
            let es = vec![s, s, f, s, g, s, hh].into_iter().map(|ty| Entry { ty, marks: Marks::default() }).collect();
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
            let es = vec![s, s, f].into_iter().map(|ty| Entry { ty, marks: Marks::default() }).collect();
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
    pub fn assoc_r(&mut self, f: TmId, g: TmId, h: TmId) -> R<TmId> {
        let (_, x, y) = { let t = self.infer(f)?; self.arr_parts(t, "assoc")? };
        let (_, _, z) = { let t = self.infer(g)?; self.arr_parts(t, "assoc")? };
        let (_, _, w) = { let t = self.infer(h)?; self.arr_parts(t, "assoc")? };
        let hd = self.canon["assoc'"];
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
        if s.chars().count() > 400 && std::env::var("KCYL_DEBUG").is_err() {
            let cut: String = s.chars().take(400).collect();
            format!("{}…", cut)
        } else {
            s
        }
    }
    pub fn pp_into_pub(&self, t: TmId, out: &mut String) { self.pp_into(t, out, 0) }
    fn pp_into(&self, t: TmId, out: &mut String, depth: u32) {
        if out.len() > 2000 {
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
        if let Tm::Cm(k, a, b) = self.st.tmd(t).clone() {
            let name = match k {
                Cmp::Full(ms) => format!("Full[{}]", ms.show()),
                Cmp::Iota => "iota".into(),
                Cmp::Uni => "uni".into(),
                Cmp::Eps(i) => if i { "eps'".into() } else { "eps".into() },
                Cmp::Lift => "lift".into(),
                Cmp::LiftE => "liftE".into(),
            };
            out.push_str(&name);
            out.push('(');
            for (i, x) in a.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                self.pp_into(*x, out, depth + 1);
            }
            if let Some(b) = b {
                out.push_str("; x. ");
                self.pp_into(b, out, depth + 1);
            }
            out.push(')');
            return;
        }
        match self.st.tmd(t) {
            Tm::Cm(..) => unreachable!(),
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
                            Mm::Glue => ("glue".into(), String::new()),
                            Mm::Gp => ("gp".into(), String::new()),
                            Mm::Gin(j) => ("gin".into(), format!("{}; ", j)),
                            Mm::Gsq(j) => ("gsq".into(), format!("{}; ", j)),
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
                                out.push_str(if (*k == Mm::Comp || matches!(k, Mm::Glue | Mm::Gp | Mm::Gin(_) | Mm::Gsq(_))) && i == 1 { "; " } else { ", " });
                            }
                            p(i, out);
                        }
                        out.push(')');
                    }
                }
            }
            Tm::Ev(x, k, _) => {
                out.push_str("by(");
                self.pp_into(*x, out, depth + 1);
                out.push_str(&format!("; {:?})", k).to_lowercase());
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
                out.push_str(self.st.head_names.get(h).map(|x| x.as_str()).unwrap_or("coh"));
                out.push('[');
                join(self, s, out);
                out.push(']');
            }
            Tm::Des(k, x) => {
                out.push_str(match k { DesKind::L => "inv_l(", DesKind::R => "inv_r(", DesKind::Lam => "inv_lam(", DesKind::Rho => "inv_rho(", DesKind::GivC => "c⟨", DesKind::GivD => "d⟨" });
                self.pp_into(*x, out, depth + 1);
                out.push(')');
            }
            Tm::Obj(b) => out.push_str(&format!("B{}", b)),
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
            Tm::Pi(b, m, g) => {
                let mu = matches!(self.st.breps.get(*b), Brep::Mu(_));
                out.push_str(if mu && *g == 0 { "rec(" } else { "pi(" });
                self.pp_brep(*b, out, depth);
                out.push_str("; ");
                // a limit's leg by its vertex name; a recursor by its model
                let leg = match self.st.breps.get(*b) {
                    Brep::Sig(..) => None,
                    Brep::Lim(c, _) => self.st.ctx_names.get(c).and_then(|ns| ns.get(*g as usize).cloned()),
                    Brep::Mu(_) => None,
                };
                match leg {
                    Some(n) if m.is_empty() => out.push_str(&n),
                    _ if mu && *g == 0 => join(self, m, out),
                    _ => {
                        join(self, m, out);
                        out.push_str(&format!("; {}", g));
                    }
                }
                out.push(')');
            }
            Tm::Lam(b, w, c) => {
                out.push_str("Lam(");
                self.pp_brep(*b, out, depth);
                out.push_str("; ");
                self.pp_into(*w, out, depth + 1);
                out.push_str("; ");
                join(self, c, out);
                out.push(')');
            }
            Tm::Beta(b, i, _, _, _, g) => out.push_str(&format!("beta{}(B{}, {})", if *i { "'" } else { "" }, b, g)),
            Tm::BetaC(b, i, _, _, _) => out.push_str(&format!("betaC{}(B{})", if *i { "'" } else { "" }, b)),
            Tm::BetaCL(b, i, _, _, g) => out.push_str(&format!("betaC{}(B{}, {})", if *i { "'" } else { "" }, b, g)),
            Tm::Cone(b, i, _, _, _, _) => out.push_str(&format!("cone{}(B{})", if *i { "'" } else { "" }, b)),
            Tm::LamC(b, _, _) => out.push_str(&format!("LamC(B{})", b)),
            Tm::LamCU(b, _, _, _) => out.push_str(&format!("LamCU(B{})", b)),
            Tm::BetaCU(b, _, _, _, _, _) => out.push_str(&format!("betaCU(B{})", b)),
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
    // inner gaps, the probe pair row, gap marks and n ≥ 1 cuts are not here.

    /// (inputs, output) of an operation type; None for a cell type or ⋆.
    pub fn op_parts(&self, t: TyId) -> Option<(Vec<TmId>, TmId)> {
        match self.st.tyv(t) {
            Ty::Multi(ins, out) => Some((ins, out)),
            Ty::Arr(a, x, z) if a == self.st.star => Some((vec![x], z)),
            _ => None,
        }
    }

    fn obj(&mut self, x: TmId) -> R<()> {
        if self.infer(x)? != self.st.star {
            return Err(format!("{} is not an object", self.pp(x)));
        }
        Ok(())
    }

    pub fn top_obj(&mut self) -> TmId {
        if crate::elab::lim_sheet() {
            // item 4, slice 1: ⊤ is the cone Last{ (W : *) }
            let star = self.st.star;
            let b = self.st.breps.intern(Brep::Sig(true, vec![Entry { ty: star, marks: Marks::default() }], vec![vec![]], vec![]));
            self.st.brep_names.entry(b).or_insert(vec!["W".into()]);
            return self.st.tm(Tm::Sg(SgK::Car(0), b, vec![]));
        }
        let c = self.st.ctxs.intern(vec![]);
        let b = self.st.breps.intern(Brep::Lim(c, vec![]));
        self.st.tm(Tm::Obj(b))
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
            // S1′: the list object ⟪W₁, …, W_k⟫ (k ≠ 1) is an object, and a
            // multimap (W₁, …, W_k ▸ Z) is a map out of it (BrepGB's ⟪–⟫)
            Mm::Lst => {
                if a.len() == 1 {
                    return Err("lst(W) of one item is W itself; write W".into());
                }
                for x in a.iter() {
                    self.obj(*x)?;
                }
                Ok(self.st.star)
            }
            Mm::Glue => {
                self.desc_datum(a)?;
                Ok(self.st.star)
            }
            Mm::Gp => {
                let s = self.desc_datum(a)?;
                let g = self.mm(Mm::Glue, a.to_vec());
                Ok(self.map_ty(g, s))
            }
            Mm::Gin(j) => {
                self.desc_datum(a)?;
                let j = j as usize;
                if 2 * j + 2 >= a.len() + 1 {
                    return Err("gin: piece index out of range".into());
                }
                let g = self.mm(Mm::Glue, a.to_vec());
                Ok(self.map_ty(a[1 + 2 * j], g))
            }
            Mm::Gsq(j) => {
                let s = self.desc_datum(a)?;
                let ju = j as usize;
                if 2 * ju + 2 >= a.len() + 1 {
                    return Err("gsq: piece index out of range".into());
                }
                let gin = self.mm(Mm::Gin(j), a.to_vec());
                let gp = self.mm(Mm::Gp, a.to_vec());
                let l = self.comp(gin, gp)?;
                let iota = self.desc_leg(s, ju)?;
                let r = self.comp(a[2 + 2 * ju], iota)?;
                let base = self.map_ty(a[1 + 2 * ju], s);
                Ok(self.st.arr(base, l, r))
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

    /// DESC₀'s side condition in this slice: S is a discrete colimit
    /// μ(X, i_j : A_j → X) with Δ-free A_j (Γ discrete, so μ marks nothing
    /// and Desc(Γ; γ) is the pieces p_j : E_j → A_j), and each p_j is
    /// cocartesian because A_j is `grpd 1` (Lemma G0, spec §9.2). Returns S.
    fn desc_datum(&mut self, a: &[TmId]) -> R<TmId> {
        if a.is_empty() || a.len() % 2 != 1 {
            return Err("glue(S; E₁, p₁, …, Eₙ, pₙ): one object and one map per piece".into());
        }
        let s = a[0];
        let b = match self.st.tmd(s).clone() {
            Tm::Obj(b) => b,
            // a first structure (slice 5)
            Tm::Sg(SgK::Car(0), b, x) if x.is_empty() && matches!(self.st.breps.get(b), Brep::Sig(false, _, ..)) => b,
            _ => return Err("DESC₀: S must be an initial model".into()),
        };
        self.check_brep(b)?;
        let first = matches!(self.st.breps.get(b), Brep::Sig(false, _, ..));
        let es = match self.st.breps.get(b).clone() {
            Brep::Mu(es) | Brep::Sig(false, es, ..) => es,
            _ => return Err("DESC₀: S must be a colimit (an initial model)".into()),
        };
        if es.len() != (a.len() - 1) / 2 + 1 {
            return Err(format!("DESC₀: S has {} pieces, given {}", es.len() - 1, (a.len() - 1) / 2));
        }
        // the sort must be unmarked: with a mark such as trunc 0, μ is a
        // localisation (‖⊔A_j‖₀), not a discrete colimit, and descent along
        // it is DESC-tr's business (review of PR 1002, D1)
        if es[0].marks != Marks::default() {
            return Err("DESC₀: the sort X of S must carry no marks (a marked μ is a localisation, not a discrete colimit; descent along a truncation is DESC-tr)".into());
        }
        let (gens, gt) = if first {
            (self.mf_gens(b)?, self.mf_gens_tm(b)?)
        } else {
            (self.brep_gens[&b].clone(), self.gens_tm(b)?)
        };
        for j in 1..es.len() {
            let ty = self.st.open_ty(es[j].ty, &gt);
            let src = match self.st.tyv(ty) {
                Ty::Arr(st, x, _) if st == self.st.star && !self.st.mentions_var(x, &gens) => x,
                _ => return Err("DESC₀ in this slice: S must be a discrete colimit μ(X, i_j : A_j → X) with fixed A_j (diagrams with arrows: not yet)".into()),
            };
            if es[j].marks.inv {
                return Err("DESC₀: the pieces' operations carry no marks".into());
            }
            let (e, p) = (a[2 * j - 1], a[2 * j]);
            self.obj(e)?;
            let tp = self.infer(p)?;
            if tp != self.map_ty(e, src) {
                return Err(format!("DESC₀: piece {} must be a map {} -> {}", j, self.pp(e), self.pp(src)));
            }
            let m = self.obj_marks(src)?;
            if m.grpd.map_or(true, |k| k > 1) {
                return Err(format!(
                    "DESC₀: piece {} needs a cocartesian structure; this slice takes pieces over groupoids only (Lemma G0: {} must be grpd 1)",
                    j,
                    self.pp(src)
                ));
            }
        }
        Ok(s)
    }

    /// the colimit's leg ι_j = Λ(i_j) : A_j → S (the generic operation)
    fn desc_leg(&mut self, s: TmId, j: usize) -> R<TmId> {
        if let Tm::Sg(SgK::Car(0), b, _) = self.st.tmd(s).clone() {
            // a first structure: υ at the operation
            return Ok(self.st.tm(Tm::Sg(SgK::Up((j + 1) as u32), b, vec![])));
        }
        let b = match self.st.tmd(s).clone() {
            Tm::Obj(b) => b,
            _ => unreachable!(),
        };
        let es = match self.st.breps.get(b).clone() {
            Brep::Mu(es) => es,
            _ => unreachable!(),
        };
        let gt = self.gens_tm(b)?;
        let ty = self.st.open_ty(es[j + 1].ty, &gt);
        let src = match self.st.tyv(ty) {
            Ty::Arr(_, x, _) => x,
            _ => unreachable!(),
        };
        let body = self.st.tm(Tm::BVar(0, (j + 1) as u32));
        let lam = self.st.tm(Tm::Lam(b, src, vec![body]));
        self.infer(lam)?;
        Ok(lam)
    }

    /// DESC₀'s invertibility: the comparison E_j → glue ×_S A_j is `inv`
    /// (R_μ(glue, gp) ≅ e at piece j), written as Λ into the pseudo pullback
    /// Lim{(a c b : *)(f : a -> c)^inv (g : b -> c)^inv | glue, S, A_j, gp, ι_j}
    /// with cone (gin_j, p_j ; ι_j, p_j, gsq_j⁻¹, id). Built canonically.
    pub fn desc_comparison(&mut self, a: &[TmId], j: usize) -> R<TmId> {
        let s = self.desc_datum(a)?;
        let st = self.st.star;
        let (l0, l1, l2) = (self.st.lvl(0), self.st.lvl(1), self.st.lvl(2));
        let fty = self.st.arr(st, l0, l1);
        let gty = self.st.arr(st, l2, l1);
        let inv = Marks { inv: true, ..Marks::default() };
        let es = vec![
            Entry { ty: st, marks: Marks::default() },
            Entry { ty: st, marks: Marks::default() },
            Entry { ty: st, marks: Marks::default() },
            Entry { ty: fty, marks: inv },
            Entry { ty: gty, marks: inv },
        ];
        let c = self.st.ctxs.intern(es);
        self.st.name_ctx(c, vec!["a".into(), "c".into(), "b".into(), "f".into(), "g".into()]);
        let glue = self.mm(Mm::Glue, a.to_vec());
        let gp = self.mm(Mm::Gp, a.to_vec());
        let iota = self.desc_leg(s, j)?;
        let aj = {
            let t = self.infer(iota)?;
            self.arr_parts(t, "leg")?.1
        };
        let pb = self.st.breps.intern(Brep::Lim(c, vec![glue, s, aj, gp, iota]));
        let gin = self.mm(Mm::Gin(j as u32), a.to_vec());
        let p = a[2 + 2 * j];
        let pi = self.comp(p, iota)?;
        let sq = self.mm(Mm::Gsq(j as u32), a.to_vec());
        let sqi = self.des(DesKind::L, sq)?;
        let idc = self.id(pi)?;
        let e = a[1 + 2 * j];
        let lam = self.st.tm(Tm::Lam(pb, e, vec![gin, pi, p, sqi, idc]));
        self.infer(lam)?;
        Ok(lam)
    }

    /// r(x) of a row (chapter 8 §8.3), for x of type H = (h_ins ▸ h_out) and
    /// B = (ins ▸ z).
    pub fn row_restrict(&mut self, row: Row, x: TmId, h_ins: &[TmId], h_out: TmId, ins: &[TmId], z: TmId) -> R<TmId> {
        let _ = h_out;
        let ids = |ck: &mut Checker, xs: &[TmId]| -> R<Vec<TmId>> { xs.iter().map(|&y| ck.id(y)).collect() };
        Ok(match row {
            Row::L => {
                let ida = self.id(ins[0])?;
                let e = self.mm(Mm::EvL, vec![ins[0], z]);
                self.mm(Mm::Comp, vec![e, ida, x])
            }
            Row::R => {
                let n = ins.len();
                let ida = self.id(ins[n - 1])?;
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
        let tys: Vec<TyId> = a.iter().map(|&x| self.infer(x)).collect::<R<_>>()?;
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

    /// K-I23: a unary mcomp has one spelling, mcomp(g; f) = comp(f, g),
    /// mcomp(α; f) = f ◃ α, mcomp(g; α) = α ▹ g, for α a cell in the last
    /// gap; any other mcomp is itself
    pub(crate) fn mcomp_canon(&mut self, a: Vec<TmId>) -> R<TmId> {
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

    /// a BREP object as the author wrote it when it was named (K6), else B<n>
    fn pp_brep(&self, b: BrepId, out: &mut String, depth: u32) {
        match self.st.tms.find(&Tm::Obj(b)) {
            Some(o) => self.pp_into(o, out, depth + 1),
            None => out.push_str(&format!("B{}", b)),
        }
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
        for e in &es {
            let obj = matches!(self.st.tyd(e.ty), Ty::Star);
            if obj && (e.marks.inv || e.marks.ps) {
                return Err("an object variable cannot be marked inv or ps".into());
            }
            if !obj && !e.marks.obj_part().is_empty() {
                return Err("only object variables carry object marks".into());
            }
        }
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
        let mut seen = std::collections::HashSet::new();
        self.ty_mentions_mm(hd.ty, &mut seen)
    }

    pub(crate) fn ty_has_gap(&self, a: TyId) -> bool {
        match self.st.tyd(a) {
            Ty::Gap(..) => true,
            Ty::Arr(b, _, _) | Ty::Eqv(b, _, _) => self.ty_has_gap(*b),
            _ => false,
        }
    }

    fn ty_mentions_mm(&self, a: TyId, seen: &mut std::collections::HashSet<TmId>) -> bool {
        match self.st.tyd(a).clone() {
            Ty::Star => false,
            Ty::Multi(..) => true,
            Ty::Arr(b, s, t) | Ty::Eqv(b, s, t) | Ty::Gap(_, b, s, t) => self.ty_mentions_mm(b, seen) || self.tm_mentions_mm(s, seen) || self.tm_mentions_mm(t, seen),
        }
    }

    fn tm_mentions_mm(&self, t: TmId, seen: &mut std::collections::HashSet<TmId>) -> bool {
        if !seen.insert(t) {
            return false;
        }
        match self.st.tmd(t).clone() {
            Tm::MM(Mm::Comp, _) | Tm::MM(Mm::Lst, _) => true,
            Tm::MM(_, a) | Tm::Coh(_, a) => a.iter().any(|x| self.tm_mentions_mm(*x, seen)),
            _ => false,
        }
    }

    /// The bare (SLOT-coh) side condition: Π is a bare planar pasting
    /// context (objects, and nodes (x₁, …, xₙ ▸ y) between earlier objects),
    /// unmarked; the type is a cell type of dimension ≥ 2 built from Π's
    /// variables, list objects, planar substitution, CaTT coherences and
    /// accepted (SLOT-coh) heads; and the two lowest maps have the same
    /// image in the free strict monoidal category on Π (a planar forest)
    /// and each uses every variable of Π.
    fn check_slot_head(&mut self, h: HeadId) -> R<HeadInfo> {
        // directed cells on the spine (spec §8.1 (P3))
        if self.has_cell_entries(h) {
            return self.check_slot_cell_head(h);
        }
        let hd = self.st.heads.get(h).clone();
        let es = self.st.ctxs.get(hd.ctx).clone();
        for (i, e) in es.iter().enumerate() {
            if !e.marks.is_empty() {
                return Err("(SLOT-coh): a marked entry (a bare planar context has no marks)".into());
            }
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
        let mut seen = std::collections::HashSet::new();
        self.slot_allowed_ty(ty, &mut seen)?;
        // dimension 1 (S160 (vi)): the type is a type of multimaps, and the
        // one cell is the composite of the tree, from its input word to its
        // root's output (sheet §2.2, the operation case)
        if self.st.tyv(ty) != Ty::Star {
            if let Some((ins, out)) = self.op_parts(ty) {
                let f = self.slot_tree_img(&es, &gens)?;
                let tt = {
                    let mut lv = vec![];
                    fn leaves(t: &STree, out: &mut Vec<TmId>) { match t { STree::Leaf(x) => out.push(*x), STree::Node(_, ch) => ch.iter().for_each(|c| leaves(c, out)) } }
                    f.iter().for_each(|t| leaves(t, &mut lv));
                    lv
                };
                let root_out = match &f[..] {
                    [STree::Node(v, _)] => { let tv = self.infer(*v)?; self.op_parts(tv).map(|x| x.1) }
                    [STree::Leaf(x)] => Some(*x),
                    _ => None,
                };
                if tt != ins || root_out != Some(out) {
                    return Err("side condition fails for (SLOT-coh): the type is not the tree's input word to its root's output".into());
                }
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
        for (t, f) in [(s0, &fs), (u0, &fu)] {
            let mut used = std::collections::HashSet::new();
            Self::forest_vars(f, &mut used);
            let tt = self.infer(t)?;
            if let Some((ins, out)) = self.op_parts(tt) {
                used.extend(ins);
                used.insert(out);
            }
            // a node uses the objects of its type
            for &g in &gens {
                if used.contains(&g) {
                    let tg = self.infer(g)?;
                    if tg != self.st.star {
                        if let Some((ins, out)) = self.op_parts(tg) {
                            used.extend(ins);
                            used.insert(out);
                        }
                    }
                }
            }
            for &g in &gens {
                if !used.contains(&g) {
                    return Err(format!("side condition fails for (SLOT-coh): {} does not use the variable {}", self.pp(t), self.pp(g)));
                }
            }
        }
        self.cnt.heads_checked += 1;
        let info = HeadInfo { coh_case: true };
        self.heads.insert(h, info);
        self.slot_heads.insert(h);
        Ok(info)
    }

    pub(crate) fn slot_allowed_ty(&mut self, a: TyId, seen: &mut std::collections::HashSet<TmId>) -> R<()> {
        match self.st.tyd(a).clone() {
            Ty::Star | Ty::Multi(..) => Ok(()),
            Ty::Arr(b, s, t) | Ty::Eqv(b, s, t) | Ty::Gap(_, b, s, t) => {
                self.slot_allowed_ty(b, seen)?;
                self.slot_allowed_tm(s, seen)?;
                self.slot_allowed_tm(t, seen)
            }
        }
    }

    fn slot_allowed_tm(&mut self, t: TmId, seen: &mut std::collections::HashSet<TmId>) -> R<()> {
        if !seen.insert(t) {
            return Ok(());
        }
        match self.st.tmd(t).clone() {
            Tm::Var(_) | Tm::Lvl(_) => Ok(()),
            Tm::MM(Mm::Comp, a) | Tm::MM(Mm::Lst, a) => a.iter().try_for_each(|x| self.slot_allowed_tm(*x, seen)),
            Tm::Coh(h2, a) => {
                if !(self.slot_heads.contains(&h2) || self.pure_head(h2)) {
                    return Err(format!("(SLOT-coh): the head of {} is not one the former knows (only CaTT coherences, planar substitution, list objects and (SLOT-coh) heads)", self.pp(t)));
                }
                a.iter().try_for_each(|x| self.slot_allowed_tm(*x, seen))
            }
            _ => Err(format!("(SLOT-coh): {} is not one of the former's terms (only CaTT coherences, planar substitution, list objects and (SLOT-coh) heads)", self.pp(t))),
        }
    }

    pub(crate) fn forest_vars(f: &[STree], out: &mut std::collections::HashSet<TmId>) {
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
                // a (SLOT-coh) head of dimension 1: the composite of its tree
                let es = self.st.ctxs.get(self.st.heads.get(h).ctx).clone();
                self.slot_tree_img(&es, &args)
            }
            Tm::Coh(h, args) => {
                let hd = self.st.heads.get(h).clone();
                if !matches!(self.st.tyv(hd.ty), Ty::Arr(b, _, _) if b == self.st.star) {
                    return Err("(SLOT-coh): a cell where a map is expected".into());
                }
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

    /// The image of the tree of a bare planar context (objects and nodes,
    /// one tree) at the arguments `args`: the root's image with each input
    /// replaced by the image of the subtree that produces it.
    fn slot_tree_img(&mut self, es: &[Entry], args: &[TmId]) -> R<Vec<STree>> {
        let lv = |ck: &Checker, t: TmId| match ck.st.tmd(t) { Tm::Lvl(j) => Some(*j as usize), _ => None };
        let mut produced: HashMap<usize, usize> = HashMap::new();
        let mut consumed: std::collections::HashSet<usize> = std::collections::HashSet::new();
        let mut nodes = vec![];
        for (i, e) in es.iter().enumerate() {
            if let Some((ins, out)) = self.op_parts(e.ty) {
                if let Some(o) = lv(self, out) { produced.insert(o, i); }
                for x in ins { if let Some(j) = lv(self, x) { consumed.insert(j); } }
                nodes.push(i);
            }
        }
        if nodes.is_empty() {
            let objs: Vec<usize> = (0..es.len()).filter(|&i| self.st.tyv(es[i].ty) == Ty::Star).collect();
            if objs.len() != 1 { return Err("(SLOT-coh): a context with no node must be one object".into()); }
            return Ok(vec![STree::Leaf(args[objs[0]])]);
        }
        let roots: Vec<usize> = nodes.iter().copied().filter(|&v| { let (_, out) = self.op_parts(es[v].ty).unwrap(); !lv(self, out).map(|o| consumed.contains(&o)).unwrap_or(false) }).collect();
        if roots.len() != 1 { return Err("(SLOT-coh): the context is not one tree".into()); }
        fn go(ck: &mut Checker, v: usize, es: &[Entry], args: &[TmId], produced: &HashMap<usize, usize>, depth: usize) -> R<Vec<STree>> {
            if depth > es.len() { return Err("(SLOT-coh): the context is not a tree".into()); }
            let (ins, _) = ck.op_parts(es[v].ty).unwrap();
            let f = ck.slot_img(args[v])?;
            let mut gs = vec![];
            for x in ins {
                let j = match ck.st.tmd(x) { Tm::Lvl(j) => *j as usize, _ => return Err("(SLOT-coh): a node between non-entries".into()) };
                match produced.get(&j) {
                    Some(&c) => gs.extend(go(ck, c, es, args, produced, depth + 1)?),
                    None => gs.push(STree::Leaf(args[j])),
                }
            }
            Checker::forest_subst(f, gs)
        }
        go(self, roots[0], es, args, &produced, 0)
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

    fn pure_tm(&self, t: TmId, seen: &mut std::collections::HashSet<TmId>) -> bool {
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

    fn pure_ty(&self, a: TyId, seen: &mut std::collections::HashSet<TmId>) -> bool {
        match self.st.tyd(a) {
            Ty::Multi(..) => false,
            Ty::Star => true,
            Ty::Arr(b, s, t) | Ty::Eqv(b, s, t) | Ty::Gap(_, b, s, t) => {
                let (b, s, t) = (*b, *s, *t);
                self.pure_ty(b, seen) && self.pure_tm(s, seen) && self.pure_tm(t, seen)
            }
        }
    }

    fn pure_head_in(&self, h: HeadId, seen: &mut std::collections::HashSet<TmId>) -> bool {
        let hd = self.st.heads.get(h).clone();
        self.st.ctxs.get(hd.ctx).clone().iter().all(|e| self.pure_ty(e.ty, seen)) && self.pure_ty(hd.ty, seen)
    }

    pub fn pure_head(&self, h: HeadId) -> bool {
        self.pure_head_in(h, &mut std::collections::HashSet::new())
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
            let v = self.st.fresh_var(&nm, ty, e.marks);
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
            Ty::Multi(ins, out) => { for x in ins.iter().chain(std::iter::once(&out)) { if self.infer(*x)? != self.st.star { return Err(format!("{} is not an object", self.pp(*x))); } } Ok(()) }
            Ty::Star => Ok(()),
            Ty::Arr(a, s, u) => {
                self.check_ty(a)?;
                let ts = self.infer(s)?;
                let tu = self.infer(u)?;
                if ts != a {
                    return Err(format!("{} has type {}, expected {}", self.pp(s), self.pp_ty(ts), self.pp_ty(a)));
                }
                if tu != a {
                    return Err(format!("{} has type {}, expected {}", self.pp(u), self.pp_ty(tu), self.pp_ty(a)));
                }
                Ok(())
            }
            // S101: t ≡_B u for any type B
            Ty::Eqv(a, s, u) => {
                self.check_ty(a)?;
                for x in [s, u] {
                    let tx = self.infer(x)?;
                    if tx != a {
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
                    if tx != a {
                        return Err(format!("{} has type {}, expected {}", self.pp(x), self.pp_ty(tx), self.pp_ty(a)));
                    }
                }
                Ok(())
            }
        }
    }

    // ---------------------------------------------------------------
    // S101 (kernel-without-marks.md §1.1): the ≡ layer. Experimental; it
    // sits beside the marks and nothing reads it yet.

    /// Is `t` a comparison cell (β, η, ε, cone, the descent square, …)?
    pub fn eqv_cmp_cell_pub(&self, t: TmId) -> bool {
        self.eqv_cmp_cell(t)
    }
    fn eqv_cmp_cell(&self, t: TmId) -> bool {
        matches!(
            self.st.tmd(t),
            Tm::Beta(..) | Tm::BetaC(..) | Tm::BetaCL(..) | Tm::Cone(..)
                | Tm::Des(..) | Tm::MM(Mm::CutE(_) | Mm::Gsq(_), _)
                | Tm::Cm(Cmp::Eps(_) | Cmp::LiftE, _, _)
        )
    }


    /// Check a substitution into a closed context. With `marks`, it must
    /// preserve the context's marks (spec §3.2).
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

    pub fn check_sub(&mut self, c: CtxId, sig: &[TmId], marks: bool) -> R<()> {
        let es = self.st.ctxs.get(c).clone();
        if es.len() != sig.len() {
            return Err(format!("substitution has {} terms, context has {} entries", sig.len(), es.len()));
        }
        let names = self.st.ctx_names.get(&c).cloned().unwrap_or_default();
        let ssig: Vec<TmId> = sig.iter().map(|&x| self.st.strip_ev(x)).collect();
        let gap = self.sub_gap(c, sig)?;
        for (i, e) in es.iter().enumerate() {
            let exp = self.st.inst_ty(e.ty, &ssig);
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
            if marks {
                if e.marks.inv && !self.has_mark(sig[i], MK::Inv)? {
                    return Err(format!("argument for {} must be inv: {}", nm, self.pp(sig[i])));
                }
                if e.marks.ps && !self.has_mark(sig[i], MK::Ps)? {
                    return Err(format!("argument for {} must be ps: {}", nm, self.pp(sig[i])));
                }
                let om = e.marks.obj_part();
                if !om.is_empty() {
                    let have = self.obj_marks(sig[i])?;
                    if !have.entails_obj(&om) {
                        return Err(format!(
                            "object {} for {} has marks [{}], needs [{}]",
                            self.pp(sig[i]),
                            nm,
                            have.close_obj().show(),
                            om.show()
                        ));
                    }
                }
                // S74: a `trunc n` entry is the telescope C, fill_C: the
                // substitution must supply a witness, whose type is checked
                if let Some(n) = om.trunc {
                    self.trunc_witness(sig[i], n)?;
                }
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
                self.check_sub(hd.ctx, &sig, true)?;
                let ss: Vec<TmId> = sig.iter().map(|&x| self.st.strip_ev(x)).collect();
                let ty = self.st.inst_ty(hd.ty, &ss);
                match self.sub_gap(hd.ctx, &sig)? {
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
                        Ok(self.regap(ty, g))
                    }
                    None => Ok(ty),
                }
            }
            Tm::Ev(x, k, a) => self.check_ev(x, k, &a),
            Tm::Beta(_, true, ..) | Tm::BetaC(_, true, ..) | Tm::BetaCL(_, true, ..) | Tm::Cone(_, true, ..) => {
                Err("the primitive inverses β⁻, cone⁻ are not kernel rules (S83): use (DES)'s inv_l".into())
            }
            Tm::Des(k, x) => {
                let tx = self.infer(x)?;
                let (b, u, v) = self.arr_parts(tx, "a destructor's argument")?;
                if matches!(k, DesKind::GivC | DesKind::GivD) {
                    // review H-1: where the datum is in scope the label is not
                    // read: the names stand only for a derivation that succeeded
                    if self.datum_named.contains(&x) {
                    } else if self.datum_target(x)? {
                        return Err(format!("Inv of {} is derived from the datum, and that derivation has not been made", self.pp(x)));
                    } else if !self.obj_k_pub(x)? && !self.inv_raw_pub(x)? {
                        return Err(format!("{} has no label to read Inv from", self.pp(x)));
                    }
                    let ce = self.st.ty(Ty::Eqv(b, u, v));
                    if k == DesKind::GivC {
                        return Ok(ce);
                    }
                    // types strip evidence (spec §3.7), the c in d's type too
                    let c = self.des(DesKind::GivC, x)?;
                    let c = self.st.strip_ev(c);
                    let ce = self.st.ty(Ty::Eqv(b, u, v));
                    let ac = self.coh_abs_at(c, ce)?;
                    let xs = self.st.strip_ev(x);
                    return Ok(self.st.ty(Ty::Eqv(tx, ac, xs)));
                }
                if !self.has_mark(x, MK::Inv)? {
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
            Tm::Obj(b) => {
                self.check_brep(b)?;
                Ok(self.st.star)
            }
            Tm::MM(k, a) => self.infer_mm(k, &a),
            Tm::Cm(k, a, b) => self.infer_cm(k, &a, b),
            // (opq): a opaque definition is an operation head over its
            // closed context; its body is never consulted here
            Tm::Opq(o, sig) => {
                let d = self.st.opqs[o as usize].clone();
                self.check_sub(d.ctx, &sig, true)?;
                let ss: Vec<TmId> = sig.iter().map(|&x| self.st.strip_ev(x)).collect();
                Ok(self.st.inst_ty(d.ty, &ss))
            }
            Tm::Pi(b, m, g) => {
                self.check_brep(b)?;
                let o = self.st.tm(Tm::Obj(b));
                match self.st.breps.get(b).clone() {
                    Brep::Sig(..) => return Err("a signature of sheet §6 has its own formers (car, ups)".into()),
                    Brep::Mu(_) => {
                        let a = self.check_model(b, &m)?;
                        Ok(self.map_ty(o, a))
                    }
                    Brep::Lim(c, th) => {
                        if !m.is_empty() {
                            return Err("a limit's leg takes no model".into());
                        }
                        let es = self.st.ctxs.get(c).clone();
                        let e = es.get(g as usize).ok_or("leg index out of range")?;
                        match self.st.tyv(e.ty) {
                            Ty::Multi(..) | Ty::Eqv(..) | Ty::Gap(..) => return Err("a multimap entry: diagrams have none, and β, Λ on cells and the cone rule at a positive context's multimap operation are not in this slice (S77(p))".into()),
                            Ty::Star => Ok(self.map_ty(o, th[g as usize])),
                            Ty::Arr(a, u, v) if a != self.st.star => {
                                let x = match self.st.tyv(a) {
                                    Ty::Arr(_, x, _) => self.lvl_idx(x)?,
                                    _ => unreachable!(),
                                };
                                let legs: Vec<TmId> = (0..es.len() as u32).map(|i| self.st.tm(Tm::Pi(b, vec![], i))).collect();
                                self.cone_cell_ty(u, v, x, th[g as usize], &legs, &th)
                            }
                            Ty::Arr(_, x, y) => {
                                let (xi, yi) = (self.lvl_idx(x)?, self.lvl_idx(y)?);
                                let px = self.st.tm(Tm::Pi(b, vec![], xi));
                                let py = self.st.tm(Tm::Pi(b, vec![], yi));
                                let rhs = self.comp(px, th[g as usize])?;
                                let base = self.map_ty(o, th[yi as usize]);
                                Ok(self.st.arr(base, py, rhs))
                            }
                        }
                    }
                }
            }
            Tm::Lam(b, w, c) => {
                self.check_brep(b)?;
                self.check_apex(w)?;
                let o = self.st.tm(Tm::Obj(b));
                match self.st.breps.get(b).clone() {
                    Brep::Sig(..) => return Err("a signature of sheet §6 has its own formers (car, ups)".into()),
                    Brep::Mu(_) => {
                        if c.len() != 1 {
                            return Err("Λ over an initial model takes one body".into());
                        }
                        let gens = self.gens_tm(b)?;
                        let body = self.st.open_tm(c[0], &gens);
                        let tb = self.infer(body)?;
                        let exp = self.map_ty(w, gens[0]);
                        if tb != exp {
                            return Err(format!("Λ body has type {}, expected {}", self.pp_ty(tb), self.pp_ty(exp)));
                        }
                    }
                    Brep::Lim(..) => self.check_cone(b, w, &c)?,
                }
                Ok(self.map_ty(w, o))
            }
            Tm::Beta(b, inv, m, w, c, g) => {
                self.check_brep(b)?;
                if self.lim_dim2(b) {
                    return Err("β, η and Λ on cells over a limit with a 2-dimensional diagram are not in this slice (K8; formation, cones and legs are)".into());
                }
                let lam = self.st.tm(Tm::Lam(b, w, c.clone()));
                self.infer(lam)?;
                let (base, l, r) = match self.st.breps.get(b).clone() {
                    Brep::Sig(..) => return Err("a signature of sheet §6 has its own formers (car, ups)".into()),
                    Brep::Mu(_) => {
                        let a = self.check_model(b, &m)?;
                        let pi = self.st.tm(Tm::Pi(b, m.clone(), 0));
                        // S77(p): over a list apex Λc is a multimap, i.e. a
                        // map out of the list object (S1′)
                        let l = self.comp(lam, pi)?;
                        let r = self.st.open_tm(c[0], &m);
                        (self.map_ty(w, a), l, r)
                    }
                    Brep::Lim(ctx, th) => {
                        let es = self.st.ctxs.get(ctx).clone();
                        let e = es.get(g as usize).ok_or("β component out of range")?;
                        match self.st.tyv(e.ty) {
                            Ty::Multi(..) | Ty::Eqv(..) | Ty::Gap(..) => return Err("a multimap entry: diagrams have none, and β, Λ on cells and the cone rule at a positive context's multimap operation are not in this slice (S77(p))".into()),
                            Ty::Star => {
                                let px = self.st.tm(Tm::Pi(b, vec![], g));
                                let l = self.comp(lam, px)?;
                                (self.map_ty(w, th[g as usize]), l, c[g as usize])
                            }
                            Ty::Arr(_, x, y) => {
                                let (xi, yi) = (self.lvl_idx(x)?, self.lvl_idx(y)?);
                                let pf = self.st.tm(Tm::Pi(b, vec![], g));
                                let px = self.st.tm(Tm::Pi(b, vec![], xi));
                                let bx = self.st.tm(Tm::Beta(b, false, vec![], w, c.clone(), xi));
                                let by = self.st.tm(Tm::Beta(b, false, vec![], w, c.clone(), yi));
                                let s1 = self.whisk_l(lam, pf)?;
                                let s2 = self.assoc_r(lam, px, th[g as usize])?;
                                let s3 = self.whisk_r(bx, th[g as usize])?;
                                let l = self.comp3(s1, s2, s3)?;
                                let r = self.comp(by, c[g as usize])?;
                                let tl = self.infer(l)?;
                                let tr = self.infer(r)?;
                                if tl != tr {
                                    return Err("internal: β at an arrow is ill-typed".into());
                                }
                                (tl, l, r)
                            }
                        }
                    }
                };
                Ok(if inv { self.st.arr(base, r, l) } else { self.st.arr(base, l, r) })
            }
            Tm::BetaC(b, inv, m, w, gam) => {
                self.check_brep(b)?;
                if !matches!(self.st.breps.get(b), Brep::Mu(_)) {
                    return Err("β on cells is for initial models".into());
                }
                let (c1, c2) = self.body_cell_ends(b, w, gam)?;
                let lc = self.st.tm(Tm::LamC(b, w, vec![gam]));
                let pi = self.st.tm(Tm::Pi(b, m.clone(), 0));
                self.check_model(b, &m)?;
                let wr = self.whisk_r(lc, pi)?;
                let b2 = self.st.tm(Tm::Beta(b, false, m.clone(), w, vec![c2], 0));
                let b1 = self.st.tm(Tm::Beta(b, false, m.clone(), w, vec![c1], 0));
                let gs = self.st.open_tm(gam, &m);
                let l = self.comp(wr, b2)?;
                let r = self.comp(b1, gs)?;
                let tl = self.infer(l)?;
                let tr = self.infer(r)?;
                if tl != tr {
                    return Err("internal: β on cells is ill-typed".into());
                }
                Ok(if inv { self.st.arr(tl, r, l) } else { self.st.arr(tl, l, r) })
            }
            Tm::BetaCL(b, inv, w, c, g) if matches!(self.st.breps.get(b), Brep::Sig(true, _, ..)) => {
                // slice 2, gap (a): betaC at an arrow entry of a cone with
                // arrows, read: the old former's 4-cell path_B ⇛ path_A with
                // the cone formers in place of the old ones (acbca.rs)
                let n = self.sig_entries(b)?.1.len() - 1;
                if c.len() != 3 * n || inv {
                    return Err("betaC at an arrow entry: two cones and the components".into());
                }
                let g = g as usize;
                if g == 0 || g > n || self.cone_legs_at(b, g).is_some() {
                    return Err("betaC: the read is at an arrow entry only".into());
                }
                let ty = self.ac_bca_type(b, w, &c[..n], &c[n..2 * n], &c[2 * n..], g)?;
                let t = self.infer(ty.path_b)?;
                Ok(self.st.arr(t, ty.path_b, ty.path_a))
            }
            Tm::BetaCL(b, inv, w, c, g) => {
                // β on a 2-cell between cones of a limit, at an object entry g
                // (S74(a)): the cylinder of the component m_g along β,
                //   (Λm ▹ π_g) · β_{c'}(g)  ⇛  β_c(g) · m_g,
                // the J2 comparison of spec §6.2 at an object generator read
                // through β. Object entries only.
                let lc = self.st.tm(Tm::LamC(b, w, c.clone()));
                self.infer(lc)?;
                let (ctx, _) = match self.st.breps.get(b).clone() {
                    Brep::Lim(ctx, th) => (ctx, th),
                    _ => return Err("betaC with a cone triple is for limits".into()),
                };
                let es = self.st.ctxs.get(ctx).clone();
                let n = es.len();
                let e = es.get(g as usize).ok_or("β component out of range")?;
                if c.len() != 3 * n {
                    return Err("betaC over a limit takes the cones c, c' and one cell per diagram entry".into());
                }
                if let Ty::Arr(a0, x, y) = self.st.tyd(e.ty).clone() {
                    // S74(a′): at an arrow entry, the 4-cell of betacl.rs
                    if a0 != self.st.star {
                        return Err("β on cells over a limit at a cell entry of the diagram is not in this slice".into());
                    }
                    let (xi, yi) = (self.lvl_idx(x)?, self.lvl_idx(y)?);
                    let th = match self.st.breps.get(b).clone() {
                        Brep::Lim(_, th) => th,
                        _ => unreachable!(),
                    };
                    let (pb, pa) = self.betacl_arrow(b, w, &c, g, xi, yi, th[g as usize])?;
                    let t = self.infer(pb)?;
                    return Ok(if inv { self.st.arr(t, pa, pb) } else { self.st.arr(t, pb, pa) });
                }
                let (c1, c2) = (c[..n].to_vec(), c[n..2 * n].to_vec());
                let pg = self.st.tm(Tm::Pi(b, vec![], g));
                let wr = self.whisk_r(lc, pg)?;
                let b2 = self.st.tm(Tm::Beta(b, false, vec![], w, c2, g));
                let b1 = self.st.tm(Tm::Beta(b, false, vec![], w, c1, g));
                let l = self.comp(wr, b2)?;
                let r = self.comp(b1, c[2 * n + g as usize])?;
                let tl = self.infer(l)?;
                let tr = self.infer(r)?;
                if tl != tr {
                    return Err("internal: β on cells over a limit is ill-typed".into());
                }
                Ok(if inv { self.st.arr(tl, r, l) } else { self.st.arr(tl, l, r) })
            }
            Tm::Cone(b, inv, sg, ta, h, cells) => {
                self.check_brep(b)?;
                let delta = match self.st.breps.get(b).clone() {
                    Brep::Mu(d) => d,
                    _ => return Err("the cone rule is for initial models (Δ nonempty)".into()),
                };
                let a = self.check_model(b, &sg)?;
                let bb = self.check_model(b, &ta)?;
                let th = self.infer(h)?;
                if th != self.map_ty(a, bb) {
                    return Err("cone: h must be a map between the carriers".into());
                }
                if cells.len() + 1 != delta.len() {
                    return Err("cone: one structure cell per entry of Δ (operations and cell variables)".into());
                }
                let gt = self.gens_tm(b)?;
                // per operation: the action S(h) : S(A) → S(B) of its source on h,
                // when the source mentions X (K8: X, or finite limits of X and fixed objects)
                let mut src_x: Vec<Option<TmId>> = vec![None; delta.len()];
                let xv = self.brep_gens[&b][0];
                for j in 1..delta.len() {
                    let opened = self.st.open_ty(delta[j].ty, &gt);
                    let (ba, x, y) = match self.st.tyv(opened) {
                        Ty::Multi(ins, out) => {
                            // S77(p), spec §9.3 E2: a multimap operation
                            // m : (S₁, …, S_k ▸ X) has the structure cell
                            //   c_m : mcomp(h; σ_m) ⇒ mcomp(τ_m; S₁(h), …, S_k(h))
                            // (τ_m itself when k = 0), with S_i(h) the source
                            // action (id(S_i) when S_i is Δ-free).
                            if out != gt[0] {
                                return Err(format!("cone: operation {} must have target X", j));
                            }
                            let mut acts = vec![];
                            let mut ins_a = vec![];
                            for &si in &ins {
                                let mut ma = HashMap::new();
                                ma.insert(xv, a);
                                ins_a.push(self.st.subst_tm(si, &ma, &mut HashMap::new()));
                                acts.push(self.src_action(si, xv, a, bb, h)?);
                            }
                            let l = self.comp(sg[j], h)?;
                            let r = if acts.is_empty() {
                                ta[j]
                            } else {
                                let mut args = vec![ta[j]];
                                args.extend(acts);
                                self.mm(Mm::Comp, args)
                            };
                            let base = self.st.multi(ins_a, bb);
                            let exp = self.st.arr(base, l, r);
                            let got = self.infer(cells[j - 1])?;
                            if got != exp {
                                return Err(format!(
                                    "cone: structure cell {} has type {}, expected {}",
                                    j,
                                    self.pp_ty(got),
                                    self.pp_ty(exp)
                                ));
                            }
                            if !self.has_mark(cells[j - 1], MK::Inv)? {
                                return Err(format!("cone: structure cell {} must be inv (strong model morphism)", j));
                            }
                            continue;
                        }
                        Ty::Arr(ba, x, y) => (ba, x, y),
                        Ty::Star => return Err("cone: Δ has one sort".into()),
                        Ty::Eqv(..) | Ty::Gap(..) => return Err("cone: an ≡-type operation of Δ is not in this slice".into()),
                    };
                    let got = self.infer(cells[j - 1])?;
                    let exp = if ba == self.st.star {
                        // an operation o : S → X (or X → X): c_o : σ_o ; h ⇒ τ_o (or h ; τ_o)
                        let (_, src) = self.op_source(b, delta[j].ty)?;
                        if y != gt[0] {
                            return Err(format!("cone: operation {} must have target X", j));
                        }
                        let l = self.comp(sg[j], h)?;
                        let (base, r) = if self.st.mentions_var(src, &[xv]) {
                            let mut ma = HashMap::new();
                            ma.insert(xv, a);
                            let sa = self.st.subst_tm(src, &ma, &mut HashMap::new());
                            let sh = self.src_action(src, xv, a, bb, h)?;
                            src_x[j] = Some(sh);
                            (self.map_ty(sa, bb), self.comp(sh, ta[j])?)
                        } else {
                            (self.map_ty(src, bb), ta[j])
                        };
                        self.st.arr(base, l, r)
                    } else {
                        // a cell variable l : x ⇒ y between operations (K5):
                        // c_l : (σ_l ▹ h) ; c_y ⇛ c_x ; τ_l   (S(h) ◃ τ_l if the source mentions X).
                        // S74: an end may be a projection π_k of the source S;
                        // its structure cell is β⁻¹ of S(h) at k: π_k ; h ⇒ S(h) ; π_k
                        let src = match self.st.tyv(ba) {
                            Ty::Arr(a0, src, _) if a0 == self.st.star => src,
                            Ty::Multi(..) => return Err(format!(
                                "cone: cell variable {} lies over a multimap operation; its cone component needs the source action on a list (Agda's slotChain), not in this slice (O2)",
                                j
                            )),
                            _ => return Err(format!(
                                "cone: cell variable {} sits over cells; model morphisms at dimension ≥ 3 cell variables are not in this slice",
                                j
                            )),
                        };
                        let sh = if self.st.mentions_var(src, &[xv]) && src != gt[0] {
                            Some(self.src_action(src, xv, a, bb, h)?)
                        } else if src == gt[0] {
                            Some(h)
                        } else {
                            None
                        };
                        let gens = self.brep_gens[&b].clone();
                        let mut ends = vec![];
                        for e in [x, y] {
                            match self.cell_end(&gens, &gt, src, gt[0], e) {
                                Some(k) if k < usize::MAX / 2 => {
                                    if k >= j {
                                        return Err(format!("cone: cell variable {} must go between earlier operations of Δ", j));
                                    }
                                    ends.push(cells[k - 1]);
                                }
                                Some(k) => {
                                    let pk = (usize::MAX - k) as u32;
                                    if let Some(Tm::Sg(SgK::Lift(0), bbr, sg)) = sh.map(|t| self.st.tmd(t).clone()) {
                                        // β⁻¹ of the cone's (lift) at the leg
                                        let e = self.cone_beta_eq(bbr, &sg, pk as usize + 1)?;
                                        let e = self.esym1(e)?;
                                        ends.push(self.coh_abs(e)?);
                                        continue;
                                    }
                                    let (bbr, sa, comps) = match sh.map(|t| self.st.tmd(t).clone()) {
                                        Some(Tm::Lam(bbr, sa, comps)) => (bbr, sa, comps),
                                        _ => return Err("internal: no source action at a projection end".into()),
                                    };
                                    ends.push(self.des_if(true, Tm::Beta(bbr, false, vec![], sa, comps, pk)));
                                }
                                None => {
                                    let idx = gt.iter().position(|g| *g == e);
                                    match idx {
                                        Some(xi) if xi >= 1 && xi < j => {
                                            ends.push(cells[xi - 1]);
                                        }
                                        Some(_) => return Err(format!("cone: cell variable {} must go between earlier operations of Δ", j)),
                                        None => {
                                            // K-I24: a composite end (a boundary correction).
                                            // Its structure cell is the naturality cylinder
                                            // e↑ : e[σ] ; h ⇒ S(h) ; e[τ] of Agda's INIT
                                            // (`Cyl.cyl` with the filler K₁), built from h
                                            // and the earlier structure cells. Agda has
                                            // no cylinder of a source mentioning X other
                                            // than X itself, so neither does this rule.
                                            if src != gt[0] && self.st.mentions_var(src, &gens) {
                                                return Err(format!(
                                                    "cone: cell variable {} has a composite end over a source mentioning X; its cylinder is not defined (Agda's INIT has none either)",
                                                    j
                                                ));
                                            }
                                            let mut sgm = HashMap::new();
                                            let mut tam = HashMap::new();
                                            for (i, g) in gens.iter().enumerate() {
                                                sgm.insert(*g, sg[i]);
                                                tam.insert(*g, ta[i]);
                                            }
                                            let cs = cells.clone();
                                            let jj = j;
                                            let th = move |k: usize| -> R<TmId> {
                                                if k == 0 {
                                                    Ok(h)
                                                } else if k < jj {
                                                    Ok(cs[k - 1])
                                                } else {
                                                    Err(format!("cone: cell variable {} must go between earlier operations of Δ", jj))
                                                }
                                            };
                                            let c = self.cyl_tm(&gens, e, &sgm, &tam, &th)?;
                                            self.infer(c).map_err(|er| format!("cone: the cylinder of a composite end of cell variable {} is ill-typed: {}", j, er))?;
                                            ends.push(c);
                                        }
                                    }
                                }
                            }
                        }
                        let wr = self.whisk_r(sg[j], h)?;
                        let l = self.comp(wr, ends[1])?;
                        let tl = match sh { Some(sh) => self.whisk_l(sh, ta[j])?, None => ta[j] };
                        let r = self.comp(ends[0], tl)?;
                        let base = self.infer(l)?;
                        let tr = self.infer(r)?;
                        if base != tr {
                            return Err("internal: the cone component at a cell variable is ill-typed".into());
                        }
                        self.st.arr(base, l, r)
                    };
                    if got != exp {
                        return Err(format!(
                            "cone: structure cell {} has type {}, expected {}",
                            j,
                            self.pp_ty(got),
                            self.pp_ty(exp)
                        ));
                    }
                    if !self.has_mark(cells[j - 1], MK::Inv)? {
                        return Err(format!("cone: structure cell {} must be inv (strong model morphism)", j));
                    }
                }
                let o = self.st.tm(Tm::Obj(b));
                let pi = self.st.tm(Tm::Pi(b, sg.clone(), 0));
                let pt = self.st.tm(Tm::Pi(b, ta.clone(), 0));
                let l = self.comp(pi, h)?;
                let base = self.map_ty(o, bb);
                Ok(if inv { self.st.arr(base, pt, l) } else { self.st.arr(base, l, pt) })
            }
            Tm::LamCU(b, u, u2, m) => self.lamcu_ty(b, u, u2, &m),
            Tm::BetaCU(b, u, u2, m, sg, g) => self.betacu_ty(b, u, u2, &m, &sg, g),
            Tm::LamC(b, w, c) => {
                self.check_brep(b)?;
                if self.lim_dim2(b) {
                    return Err("β, η and Λ on cells over a limit with a 2-dimensional diagram are not in this slice (K8; formation, cones and legs are)".into());
                }
                self.check_apex(w)?;
                let o = self.st.tm(Tm::Obj(b));
                match self.st.breps.get(b).clone() {
                    Brep::Sig(..) => return Err("a signature of sheet §6 has its own formers (car, ups)".into()),
                    Brep::Mu(_) => {
                        if c.len() != 1 {
                            return Err("Λ on cells over an initial model takes one 2-cell body".into());
                        }
                        let (c1, c2) = self.body_cell_ends(b, w, c[0])?;
                        let l1 = self.st.tm(Tm::Lam(b, w, vec![c1]));
                        let l2 = self.st.tm(Tm::Lam(b, w, vec![c2]));
                        self.infer(l1)?;
                        self.infer(l2)?;
                        let base = self.map_ty(w, o);
                        Ok(self.st.arr(base, l1, l2))
                    }
                    Brep::Lim(ctx, th) => {
                        let es = self.st.ctxs.get(ctx).clone();
                        let n = es.len();
                        if c.len() != 3 * n {
                            return Err("Λ on cells over a limit takes the cones c, c' and one cell per diagram entry".into());
                        }
                        let (c1, rest) = c.split_at(n);
                        let (c2, m) = rest.split_at(n);
                        let l1 = self.st.tm(Tm::Lam(b, w, c1.to_vec()));
                        let l2 = self.st.tm(Tm::Lam(b, w, c2.to_vec()));
                        self.infer(l1)?;
                        self.infer(l2)?;
                        for (j, e) in es.iter().enumerate() {
                            let got = self.infer(m[j])?;
                            let exp = match self.st.tyv(e.ty) {
                                Ty::Multi(..) | Ty::Eqv(..) | Ty::Gap(..) => return Err("a multimap entry: diagrams have none, and β, Λ on cells and the cone rule at a positive context's multimap operation are not in this slice (S77(p))".into()),
                                Ty::Star => {
                                    let base = self.map_ty(w, th[j]);
                                    self.st.arr(base, c1[j], c2[j])
                                }
                                Ty::Arr(_, x, y) => {
                                    let (xi, yi) = (self.lvl_idx(x)?, self.lvl_idx(y)?);
                                    let wr = self.whisk_r(m[xi as usize], th[j])?;
                                    let l = self.comp(c1[j], wr)?;
                                    let r = self.comp(m[yi as usize], c2[j])?;
                                    let tl = self.infer(l)?;
                                    self.st.arr(tl, l, r)
                                }
                            };
                            if got != exp {
                                return Err(format!(
                                    "Λ on cells: component {} has type {}, expected {}",
                                    j,
                                    self.pp_ty(got),
                                    self.pp_ty(exp)
                                ));
                            }
                        }
                        let base = self.map_ty(w, o);
                        Ok(self.st.arr(base, l1, l2))
                    }
                }
            }
        }
    }

    pub(crate) fn lvl_idx(&self, t: TmId) -> R<u32> {
        match self.st.tmd(t) {
            Tm::Lvl(i) => Ok(*i),
            _ => Err("diagram boundary must be a variable".into()),
        }
    }

    /// K8: a 1-dimensional boundary term of a limit diagram: an arrow
    /// variable, an identity on an object variable, or a binary composite of
    /// such (spec §5.4.2 with boundaries composites of 1-cells, as Agda's
    /// ConeT.cone). Returns its source and target object indices.
    fn diag_path(&self, es: &[Entry], u: TmId) -> R<(u32, u32)> {
        match self.st.tmd(u).clone() {
            Tm::Lvl(i) => match self.st.tyv(es[i as usize].ty) {
                Ty::Arr(a, x, y) if a == self.st.star => Ok((self.lvl_idx(x)?, self.lvl_idx(y)?)),
                _ => Err("a 2-cell of a diagram must go between paths of arrows".into()),
            },
            Tm::Coh(h, sig) if h == self.canon["id0"] => {
                let x = self.lvl_idx(sig[0])?;
                Ok((x, x))
            }
            Tm::Coh(h, sig) if h == self.canon["comp0"] => {
                let (a, b) = self.diag_path(es, sig[2])?;
                let (b2, c) = self.diag_path(es, sig[4])?;
                if b != b2 {
                    return Err("internal: ill-typed diagram path".into());
                }
                Ok((a, c))
            }
            _ => Err("this checker's diagram 2-cells go between identities and composites of arrows (2-dimensional boundaries: ledger S77(r))".into()),
        }
    }

    /// P(u) of spec §5.4.2 for a path u of the diagram, given the cone's
    /// components c over the diagram θ: a 2-cell c_y ⇒ c_x ; θ(u).
    /// P(f) = c_f; P(id_x) = ru'(c_x); P(f ; g) = (P(g) · (P(f) ▹ θg)) · assoc,
    /// as `ConeT.P` in `Cones.agda`.
    fn cone_path(&mut self, u: TmId, c: &[TmId], th: &[TmId]) -> R<TmId> {
        match self.st.tmd(u).clone() {
            Tm::Lvl(i) => Ok(c[i as usize]),
            Tm::Coh(h, sig) if h == self.canon["id0"] => {
                let x = c[self.lvl_idx(sig[0])? as usize];
                let tx = self.infer(x)?;
                let (_, w, tgt) = self.arr_parts(tx, "cone")?;
                let r = self.canon["ru'"];
                Ok(self.st.tm(Tm::Coh(r, vec![w, tgt, x])))
            }
            Tm::Coh(h, sig) if h == self.canon["comp0"] => {
                let pf = self.cone_path(sig[2], c, th)?;
                let pg = self.cone_path(sig[4], c, th)?;
                let tg = self.st.inst_tm1(sig[4], th);
                let tf = self.st.inst_tm1(sig[2], th);
                let x = c[self.lvl_idx(sig[0])? as usize];
                let wr = self.whisk_r(pf, tg)?;
                let a = self.canon["assoc"];
                let (_, w, ox) = { let t = self.infer(x)?; self.arr_parts(t, "cone")? };
                let (_, _, oy) = { let t = self.infer(tf)?; self.arr_parts(t, "cone")? };
                let (_, _, oz) = { let t = self.infer(tg)?; self.arr_parts(t, "cone")? };
                let asc = self.st.tm(Tm::Coh(a, vec![w, ox, x, oy, tf, oz, tg]));
                // bracketed as Agda's ConeT.P (Cones.agda): (P g ∗₁ (P f ∗₀ g)) ∗₁ a1L
                let l = self.comp(pg, wr)?;
                self.comp(l, asc)
            }
            _ => Err("internal: not a diagram path".into()),
        }
    }

    /// The expected type of a cone component at a diagram 2-cell α : u ⇒ v
    /// over objects x → y (spec §5.4.1): c_α : P(v) ⇛ P(u) · (c_x ◃ θα).
    fn cone_cell_ty(&mut self, u: TmId, v: TmId, x: u32, theta_a: TmId, c: &[TmId], th: &[TmId]) -> R<TyId> {
        let pv = self.cone_path(v, c, th)?;
        let pu = self.cone_path(u, c, th)?;
        let wl = self.whisk_l(c[x as usize], theta_a)?;
        let r = self.comp(pu, wl)?;
        let base = self.infer(pv)?;
        let tr = self.infer(r)?;
        if base != tr {
            return Err(format!("internal: cone component at a 2-cell is ill-typed ({} vs {})", self.pp_ty(base), self.pp_ty(tr)));
        }
        Ok(self.st.arr(base, pv, r))
    }

    /// Q4.1 option C: report, never require, whether the first base rule of
    /// ⊢hpol (spec §4.4, positive path 2-polygraphs, `Lim/Hpol.agda`)
    /// accepts a 2-dimensional diagram context. Changes nothing accepted.
    fn hpol_report(&mut self, es: &[Entry]) {
        let mut n = [0usize; 3];
        let mut why: Option<String> = None;
        let has_id = |ck: &Checker, t: TmId| -> bool {
            let mut st = vec![t];
            while let Some(u) = st.pop() {
                if let Tm::Coh(h, sig) = ck.st.tmd(u) {
                    if *h == ck.canon["id0"] {
                        return true;
                    }
                    st.push(sig[2]);
                    st.push(sig[4]);
                }
            }
            false
        };
        for (j, e) in es.iter().enumerate() {
            match self.st.tyv(e.ty) {
                Ty::Multi(..) | Ty::Eqv(..) | Ty::Gap(..) => {}
                Ty::Star => n[0] += 1,
                Ty::Arr(a, u, v) => {
                    if a == self.st.star {
                        n[1] += 1;
                    } else {
                        n[2] += 1;
                        if why.is_none() && (has_id(self, u) || has_id(self, v)) {
                            why = Some(format!("2-cell #{} has an identity in its boundary", j));
                        }
                    }
                }
            }
        }
        if n[2] == 0 {
            return;
        }
        self.reports.push(match why {
            None => format!(
                "⊢hpol report: base ({} objects, {} arrows, {} 2-cells) is a positive path 2-polygraph; the fast path would present it by itself (rule not enabled: obligation open, B26)",
                n[0], n[1], n[2]
            ),
            Some(w) => format!(
                "⊢hpol report: base ({} objects, {} arrows, {} 2-cells) is not accepted by the one implemented ⊢hpol rule, positive path 2-polygraphs ({}); a fast-path checker would present it over a resolution (none is built here); verdicts are unaffected",
                n[0], n[1], n[2], w
            ),
        });
        self.cnt.reports = self.reports.len() as u64;
    }

    /// Whether a limit's diagram has a 2-cell (K8: formation, cones and legs
    /// only; β, η and Λ on cells at 2-cells are not in this slice).
    fn lim_dim2(&self, b: BrepId) -> bool {
        match self.st.breps.get(b) {
            Brep::Lim(c, _) => self.st.ctxs.get(*c).iter().any(|e| match self.st.tyd(e.ty) {
                Ty::Multi(..) | Ty::Eqv(..) | Ty::Gap(..) => false,
                Ty::Arr(a, _, _) => *a != self.st.star,
                Ty::Star => false,
            }),
            _ => false,
        }
    }

    fn check_apex(&mut self, w: TmId) -> R<()> {
        if self.st.has_dangling_bvar(w) {
            return Err("the apex W must be over the ambient context alone".into());
        }
        // S77(p): a list apex ⟪W₁, …, W_k⟫ (spec §9.3 E1)
        if let Tm::MM(Mm::Lst, ws) = self.st.tmd(w).clone() {
            if ws.len() == 1 {
                return Err("a list apex has k ≠ 1 items (write the object itself)".into());
            }
            for x in ws {
                if self.infer(x)? != self.st.star {
                    return Err("a list apex's items must be objects".into());
                }
            }
            return Ok(());
        }
        let tw = self.infer(w)?;
        if tw != self.st.star {
            return Err("the apex W must be an object".into());
        }
        Ok(())
    }

    /// Open a 2-cell body over a Mu and return its two ends, closed.
    /// The subject of an evidence node.
    fn ev_subject(&self, t: TmId) -> Option<TmId> {
        match self.st.tmd(t) {
            Tm::Ev(x, _, _) => Some(*x),
            _ => None,
        }
    }

    /// Γ ⊢ t inv by e (spec §3.7), structurally. Returns t's type.
    fn check_ev(&mut self, t: TmId, k: EvK, a: &[TmId]) -> R<TyId> {
        let ty = self.infer(t)?;
        let need = |n: usize, w: &str| -> R<()> {
            if a.len() != n { Err(format!("evidence {}: {} parts expected", w, n)) } else { Ok(()) }
        };
        match k {
            EvK::Bang => {
                need(0, "!")?;
                if !self.has_mark(t, MK::Inv)? {
                    return Err(format!("evidence !: {} is not inv by the judgment", self.pp(t)));
                }
            }
            EvK::Intro => {
                need(4, "inv(…)")?;
                let (b, u, v) = self.arr_parts(ty, "inv-intro's cell")?;
                let back = self.st.arr(b, v, u);
                for (x, w) in [(a[0], "s"), (a[1], "s′")] {
                    if self.infer(x)? != back {
                        return Err(format!("inv-intro: {} = {} must have type {}", w, self.pp(x), self.pp_ty(back)));
                    }
                }
                let (Some(l), Some(r)) = (self.ev_subject(a[2]), self.ev_subject(a[3])) else {
                    return Err("inv-intro: l and r come with their evidence".into());
                };
                self.infer(a[2])?;
                self.infer(a[3])?;
                let st = self.comp(a[0], t)?;
                let iv = self.id(v)?;
                let tst = self.infer(st)?;
                let wl = self.st.arr(tst, st, iv);
                if self.infer(l)? != wl {
                    return Err(format!("inv-intro: l must have type {}", self.pp_ty(wl)));
                }
                let ts = self.comp(t, a[1])?;
                let iu = self.id(u)?;
                let tts = self.infer(ts)?;
                let wr = self.st.arr(tts, ts, iu);
                if self.infer(r)? != wr {
                    return Err(format!("inv-intro: r must have type {}", self.pp_ty(wr)));
                }
            }
            EvK::Can => {
                let Tm::Coh(h, args) = self.st.tmd(t).clone() else {
                    return Err("evidence can(…) is for a coherence application".into());
                };
                need(args.len(), "can(…)")?;
                for (i, &x) in a.iter().enumerate() {
                    if x != args[i] && self.ev_subject(x) != Some(args[i]) {
                        return Err(format!("can(…): part {} is neither the argument nor evidence for it", i));
                    }
                    self.infer(x)?;
                }
                let up = self.st.tm(Tm::Coh(h, a.to_vec()));
                if self.infer(up)? != ty {
                    return Err("internal: can(…) changed the type".into());
                }
                if !self.has_mark(up, MK::Inv)? {
                    return Err(format!("evidence can(…): {} is not inv with the upgraded arguments", self.pp(t)));
                }
            }
            EvK::DInv | EvK::DLam | EvK::DRho => {
                need(1, "dinv/dλ/dρ")?;
                let x = a[0];
                if self.ev_subject(x).is_none() {
                    return Err("dinv/dλ/dρ take an evidenced cell".into());
                }
                self.infer(x)?;
                let mut ok: Vec<TmId> = vec![];
                if let Tm::Ev(_, EvK::Intro, p) = self.st.tmd(x).clone() {
                    match k {
                        EvK::DInv => ok.extend([p[0], p[1]]),
                        EvK::DLam => ok.extend(self.ev_subject(p[2])),
                        _ => ok.extend(self.ev_subject(p[3])),
                    }
                }
                let ks: &[DesKind] = match k {
                    EvK::DInv => &[DesKind::L, DesKind::R],
                    EvK::DLam => &[DesKind::Lam],
                    _ => &[DesKind::Rho],
                };
                for &d in ks {
                    ok.push(self.des(d, x)?);
                }
                if !ok.contains(&t) {
                    return Err(format!("dinv/dλ/dρ: {} is not the inverse datum of the evidenced cell", self.pp(t)));
                }
            }
        }
        Ok(ty)
    }

    /// κ_u,g : u;π_b ⇒ (u;π_a);θ_g, u's cone component at an arrow entry g.
    fn cone_at_arrow(&mut self, b: BrepId, u: TmId, g: u32, xi: u32, th: TmId) -> R<TmId> {
        let pg = self.st.tm(Tm::Pi(b, vec![], g));
        let px = self.st.tm(Tm::Pi(b, vec![], xi));
        let s1 = self.whisk_l(u, pg)?;
        let s2 = self.assoc_r(u, px, th)?;
        self.comp(s1, s2)
    }

    /// (Λ on cells) with arbitrary ends (S83, spec §9.3): u, u′ : W → B
    /// parallel, the components as in `Tm::LamCU`; type u ⇒ u′.
    fn lamcu_ty(&mut self, b: BrepId, u: TmId, u2: TmId, m: &[TmId]) -> R<TyId> {
        self.check_brep(b)?;
        if self.lim_dim2(b) {
            return Err("β, η and Λ on cells over a limit with a 2-dimensional diagram are not in this slice (K8; formation, cones and legs are)".into());
        }
        let tu = self.infer(u)?;
        let tu2 = self.infer(u2)?;
        if tu != tu2 {
            return Err("Λ on cells: the ends are not parallel".into());
        }
        let (b0, w, o) = self.arr_parts(tu, "Λ on cells' end")?;
        if b0 != self.st.star || o != self.st.tm(Tm::Obj(b)) {
            return Err("Λ on cells: the ends must be maps into the BREP object".into());
        }
        let _ = w;
        match self.st.breps.get(b).clone() {
            Brep::Sig(..) => return Err("a signature of sheet §6 has its own formers".into()),
            Brep::Mu(_) => {
                if m.len() != 1 {
                    return Err("Λ on cells over an initial model takes one 2-cell body".into());
                }
                let gt = self.gens_tm(b)?;
                let pv = self.st.tm(Tm::Pi(b, gt.clone(), 0));
                let g = self.st.open_tm(m[0], &gt);
                let tg = self.infer(g)?;
                let l = self.comp(u, pv)?;
                let r = self.comp(u2, pv)?;
                let tl = self.infer(l)?;
                let want = self.st.arr(tl, l, r);
                if tg != want {
                    return Err(format!("Λ on cells: the body has type {}, expected {}", self.pp_ty(tg), self.pp_ty(want)));
                }
            }
            Brep::Lim(ctx, th) => {
                let es = self.st.ctxs.get(ctx).clone();
                if m.len() != es.len() {
                    return Err("Λ on cells with given ends takes one cell per diagram entry".into());
                }
                for (j, e) in es.iter().enumerate() {
                    let exp = match self.st.tyv(e.ty) {
                        Ty::Multi(..) | Ty::Eqv(..) | Ty::Gap(..) => return Err("a multimap entry: diagrams have none (S77(p))".into()),
                        Ty::Star => {
                            let pj = self.st.tm(Tm::Pi(b, vec![], j as u32));
                            let l = self.comp(u, pj)?;
                            let r = self.comp(u2, pj)?;
                            let tl = self.infer(l)?;
                            self.st.arr(tl, l, r)
                        }
                        Ty::Arr(_, x, y) => {
                            let (xi, yi) = (self.lvl_idx(x)?, self.lvl_idx(y)?);
                            let pg = self.st.tm(Tm::Pi(b, vec![], j as u32));
                            let px = self.st.tm(Tm::Pi(b, vec![], xi));
                            let s1 = self.whisk_l(u, pg)?;
                            let s2 = self.assoc_r(u, px, th[j])?;
                            let s3 = self.whisk_r(m[xi as usize], th[j])?;
                            let l = self.comp3(s1, s2, s3)?;
                            let k2 = self.cone_at_arrow(b, u2, j as u32, xi, th[j])?;
                            let r = self.comp(m[yi as usize], k2)?;
                            let tl = self.infer(l)?;
                            self.st.arr(tl, l, r)
                        }
                    };
                    let got = self.infer(m[j])?;
                    if got != exp {
                        return Err(format!("Λ on cells: component {} has type {}, expected {}", j, self.pp_ty(got), self.pp_ty(exp)));
                    }
                }
            }
        }
        Ok(self.st.arr(tu, u, u2))
    }

    /// The comparison of Λ on cells with arbitrary ends (inv).
    fn betacu_ty(&mut self, b: BrepId, u: TmId, u2: TmId, m: &[TmId], sg: &[TmId], g: u32) -> R<TyId> {
        let lc = self.st.tm(Tm::LamCU(b, u, u2, m.to_vec()));
        self.infer(lc)?;
        let (pj, r) = match self.st.breps.get(b).clone() {
            Brep::Sig(..) => return Err("a signature of sheet §6 has its own formers".into()),
            Brep::Mu(_) => {
                self.check_model(b, sg)?;
                (self.st.tm(Tm::Pi(b, sg.to_vec(), 0)), self.st.open_tm(m[0], sg))
            }
            Brep::Lim(ctx, _) => {
                if !sg.is_empty() {
                    return Err("the comparison of Λ on cells over a limit takes no model".into());
                }
                let es = self.st.ctxs.get(ctx).clone();
                match es.get(g as usize).map(|e| self.st.tyv(e.ty)) {
                    Some(Ty::Star) => {}
                    _ => return Err("the comparison of Λ on cells is at an object entry in this slice".into()),
                }
                (self.st.tm(Tm::Pi(b, vec![], g)), m[g as usize])
            }
        };
        let l = self.whisk_r(lc, pj)?;
        let tl = self.infer(l)?;
        let tr = self.infer(r)?;
        if tl != tr {
            return Err(format!("internal: the comparison's ends differ ({} against {})", self.pp_ty(tl), self.pp_ty(tr)));
        }
        Ok(self.st.arr(tl, l, r))
    }

    /// A primitive comparison or (inv) its (DES) inverse inv_l (S83: the
    /// primitive inverses β⁻, η⁻, cone⁻ are gone).
    pub fn des_if(&mut self, inv: bool, t: Tm) -> TmId {
        let t = self.st.tm(t);
        if inv { self.des(DesKind::L, t).unwrap_or_else(|_| self.st.tm(Tm::Des(DesKind::L, t))) } else { t }
    }

    /// η_f, or (inv) its (DES) inverse.
    pub fn eta_s(&mut self, b: BrepId, inv: bool, f: TmId) -> R<TmId> {
        if let Brep::Sig(false, _, ..) = self.st.breps.get(b) {
            // item 4, slice 5: η over a first structure, by (unit)
            return self.mf_eta(b, f, inv);
        }
        if let Brep::Sig(true, _, ..) = self.st.breps.get(b) {
            // item 4: η of a cone, by (unit)
            let e = self.cone_eta_eq(b, f)?;
            let e = if inv { self.esym1(e)? } else { e };
            return self.coh_abs(e);
        }
        let e = self.brep_eta(b, f)?;
        Ok(if inv { self.des(DesKind::L, e)? } else { e })
    }

    /// η_f := Λ on cells from Λ(π ∘ f) to f, with the β cells of Λ(π ∘ f)
    /// as components (S83, spec §9.3). Its triangle is the comparison.
    pub fn brep_eta(&mut self, b: BrepId, f: TmId) -> R<TmId> {
        let tf = self.infer(f)?;
        let (_, w, _) = self.arr_parts(tf, "η's argument")?;
        match self.st.breps.get(b).clone() {
            Brep::Sig(..) => return Err("a signature of sheet §6 has its own formers".into()),
            Brep::Mu(_) => {
                let gens = self.brep_gens[&b].clone();
                let gt = self.gens_tm(b)?;
                let pv = self.st.tm(Tm::Pi(b, gt.clone(), 0));
                let c = self.comp(f, pv)?;
                let c = self.st.close_tm(c, &gens);
                let lam = self.st.tm(Tm::Lam(b, w, vec![c]));
                let be = self.st.tm(Tm::Beta(b, false, gt, w, vec![c], 0));
                let body = self.st.close_tm(be, &gens);
                Ok(self.st.tm(Tm::LamCU(b, lam, f, vec![body])))
            }
            Brep::Lim(ctx, th) => {
                let es = self.st.ctxs.get(ctx).clone();
                let mut cone = vec![];
                for (j, e) in es.iter().enumerate() {
                    let pj = self.st.tm(Tm::Pi(b, vec![], j as u32));
                    match self.st.tyv(e.ty) {
                        Ty::Multi(..) | Ty::Eqv(..) | Ty::Gap(..) => return Err("a multimap entry: diagrams have none (S77(p))".into()),
                        Ty::Star => cone.push(self.comp(f, pj)?),
                        Ty::Arr(_, x, _) => {
                            let xi = self.lvl_idx(x)?;
                            cone.push(self.cone_at_arrow(b, f, j as u32, xi, th[j])?);
                        }
                    }
                }
                let lam = self.st.tm(Tm::Lam(b, w, cone.clone()));
                let m: Vec<TmId> = (0..es.len()).map(|j| self.st.tm(Tm::Beta(b, false, vec![], w, cone.clone(), j as u32))).collect();
                Ok(self.st.tm(Tm::LamCU(b, lam, f, m)))
            }
        }
    }

    pub fn body_cell_ends(&mut self, b: BrepId, w: TmId, gam: TmId) -> R<(TmId, TmId)> {
        let gens = self.brep_gens[&b].clone();
        let gt = self.gens_tm(b)?;
        let g = self.st.open_tm(gam, &gt);
        let tg = self.infer(g)?;
        let (base, c1, c2) = self.arr_parts(tg, "Λ on cells")?;
        if base != self.map_ty(w, gt[0]) {
            return Err("Λ on cells: the body must be a 2-cell between maps W → X".into());
        }
        Ok((self.st.close_tm(c1, &gens), self.st.close_tm(c2, &gens)))
    }

    fn check_cone(&mut self, b: BrepId, w: TmId, c: &[TmId]) -> R<()> {
        let (ctx, th) = match self.st.breps.get(b).clone() {
            Brep::Lim(c, t) => (c, t),
            _ => unreachable!(),
        };
        let es = self.st.ctxs.get(ctx).clone();
        if c.len() != es.len() {
            return Err(format!("a cone over this diagram has {} components, got {}", es.len(), c.len()));
        }
        for (j, e) in es.iter().enumerate() {
            let exp = match self.st.tyv(e.ty) {
                Ty::Multi(..) | Ty::Eqv(..) | Ty::Gap(..) => return Err("a multimap entry: diagrams have none, and β, Λ on cells and the cone rule at a positive context's multimap operation are not in this slice (S77(p))".into()),
                Ty::Star => self.map_ty(w, th[j]),
                Ty::Arr(a, u, v) if a != self.st.star => {
                    let x = match self.st.tyv(a) {
                        Ty::Arr(_, x, _) => self.lvl_idx(x)?,
                        _ => unreachable!(),
                    };
                    self.cone_cell_ty(u, v, x, th[j], c, &th)?
                }
                Ty::Arr(_, x, y) => {
                    let (xi, yi) = (self.lvl_idx(x)?, self.lvl_idx(y)?);
                    let r = self.comp(c[xi as usize], th[j])?;
                    let base = self.map_ty(w, th[yi as usize]);
                    self.st.arr(base, c[yi as usize], r)
                }
            };
            let got = self.infer(c[j])?;
            if got != exp {
                return Err(format!("cone component {} has type {}, expected {}", j, self.pp_ty(got), self.pp_ty(exp)));
            }
            if e.marks.inv && !self.has_mark(c[j], MK::Inv)? {
                return Err(format!("cone component {} is over a marked arrow and must be inv", j));
            }
        }
        Ok(())
    }

    // ---------------------------------------------------------------
    // BREP objects and models.

    pub fn check_brep(&mut self, b: BrepId) -> R<()> {
        if self.brep_ok.contains_key(&b) {
            return Ok(());
        }
        match self.st.breps.get(b).clone() {
            Brep::Sig(last, es, ..) => self.check_sig(b, last, &es)?,
            Brep::Lim(c, th) => {
                let es = self.st.ctxs.get(c).clone();
                for e in &es {
                    match self.st.tyv(e.ty) {
                        Ty::Multi(..) | Ty::Eqv(..) | Ty::Gap(..) => return Err("multimap types are not entries of diagrams or positive contexts in this slice".into()),
                        Ty::Star => {
                            if !e.marks.is_empty() {
                                return Err("diagram objects carry no marks".into());
                            }
                        }
                        Ty::Arr(a, u, v) if a != self.st.star => {
                            let (x, y) = match self.st.tyv(a) {
                                Ty::Arr(a0, x, y) if a0 == self.st.star => (x, y),
                                _ => return Err("this checker's limits are over diagrams of dimension ≤ 2 (ledger S77(r))".into()),
                            };
                            let (xi, yi) = (self.lvl_idx(x)?, self.lvl_idx(y)?);
                            let (ux, uy) = self.diag_path(&es, u)?;
                            let (vx, vy) = self.diag_path(&es, v)?;
                            if (ux, uy) != (xi, yi) || (vx, vy) != (xi, yi) {
                                return Err("internal: ill-typed diagram 2-cell".into());
                            }
                            if e.marks.ps || !e.marks.obj_part().is_empty() {
                                return Err("a diagram 2-cell is marked by inv or not at all".into());
                            }
                        }
                        Ty::Arr(a, x, y) => {
                            if a != self.st.star {
                                return Err("this checker's limits are over diagrams of dimension ≤ 2 (ledger S77(r))".into());
                            }
                            self.lvl_idx(x)?;
                            self.lvl_idx(y)?;
                            if e.marks.ps || !e.marks.obj_part().is_empty() {
                                return Err("a diagram arrow is marked by inv (pseudo) or not at all".into());
                            }
                        }
                    }
                }
                self.check_sub(c, &th, false)?;
                self.hpol_report(&es);
            }
            Brep::Mu(es) => {
                if es.is_empty() || es[0].ty != self.st.star {
                    return Err("an initial model's bound context starts with its sort X : *".into());
                }
                if es[0].marks.inv || es[0].marks.ps {
                    return Err("the sort carries object marks only".into());
                }
                // S74: ‖A‖_n is μ(X : ⋆^{grpd}, g, sq : u₀ → v₀); the old
                // trunc half of (O-init) is gone
                if es[0].marks.trunc.is_some() {
                    return Err("the sort of μ carries no trunc mark: truncation is defined (S74), and ‖A‖_n is μ(X : *^{grpd}, …, sq : u₀ → v₀ over P_{n+2}(X)) with a recursive cell constructor".into());
                }
                let mut gens: Vec<VarId> = vec![];
                let mut gtm: Vec<TmId> = vec![];
                let names = self.st.brep_names.get(&b).cloned().unwrap_or_default();
                for (j, e) in es.iter().enumerate() {
                    let ty = self.st.open_ty(e.ty, &gtm);
                    if j > 0 {
                        self.check_ty(ty)?;
                        self.positive(&gens, &gtm, ty, e)?;
                    }
                    let nm = names.get(j).cloned().unwrap_or(format!("^{}", j));
                    let v = self.st.fresh_var(&nm, ty, e.marks);
                    gens.push(v);
                    gtm.push(self.st.var(v));
                }
                self.brep_gens.insert(b, gens);
            }
        }
        self.brep_ok.insert(b, ());
        Ok(())
    }

    /// Source condition of this slice (K8): X, a Δ-free object, or a finite
    /// limit whose object entries are such sources and whose arrows are Δ-free.
    fn positive_src(&mut self, gens: &[VarId], x: TmId, s: TmId) -> bool {
        if s == x || !self.st.mentions_var(s, gens) {
            return true;
        }
        if let Tm::Sg(SgK::Car(0), cb, a0) = self.st.tmd(s).clone() {
            // item 4, slice 1: a discrete cone, as the limit it stands for
            if let (true, true, Some(legs)) = (a0.is_empty(), crate::elab::lim_sheet(), self.cone_legs(cb)) {
                return legs.iter().all(|&l| self.positive_src(gens, x, l));
            }
            // slice 2: a cone with arrows, as the Lim{…} it stands for (an
            // arrow's θ fixed or an identity of X, S74)
            if a0.is_empty() && self.is_arrow_cone(cb) {
                let n = match self.st.breps.get(cb) { Brep::Sig(_, es, ..) => es.len(), _ => 0 };
                for j in 1..n {
                    if let Some(l) = self.cone_legs_at(cb, j) {
                        if !self.positive_src(gens, x, l) {
                            return false;
                        }
                    } else {
                        let Ok((_, _, th)) = self.ac_arrow_ends(cb, j) else { return false };
                        if self.st.mentions_var(th, gens) && !self.id_of_x(th, x) {
                            return false;
                        }
                    }
                }
                return true;
            }
            // slice 5: a first structure in a fresh sort Y with X a parameter,
            // as the colimit it stands for (S77(m))
            if let (true, Brep::Sig(false, es, _, st)) = (a0.is_empty(), self.st.breps.get(cb).clone()) {
                if !st.is_empty() {
                    return false;
                }
                let Ok(igt) = self.mf_gens_tm(cb) else { return false };
                return es.iter().skip(1).all(|e| {
                    let t = self.st.open_ty(e.ty, &igt);
                    match self.st.tyv(t) {
                        Ty::Arr(a0, src, tgt) if a0 == self.st.star && tgt == igt[0] => self.positive_src(gens, x, src),
                        _ => !self.ty_mentions(t, gens),
                    }
                });
            }
        }
        let lb = match self.st.tmd(s).clone() {
            Tm::Obj(lb) => lb,
            // S77(m), spec §9.3: ⊗ of positive sources (E2 allows X ⊗ X),
            // cotensors P\S and S/P by fixed objects P
            Tm::MM(Mm::Tensor, a) => return self.positive_src(gens, x, a[0]) && self.positive_src(gens, x, a[1]),
            Tm::MM(Mm::LRes, a) => return !self.st.mentions_var(a[0], gens) && self.positive_src(gens, x, a[1]),
            Tm::MM(Mm::RRes, a) => return !self.st.mentions_var(a[1], gens) && self.positive_src(gens, x, a[0]),
            // O2 (review of PR 1116): the list object ⟪S₁ … S_k⟫ of positive
            // sources, as in Agda's INIT positivity (S1′: a multimap operation
            // is a map out of it, so a cell variable may lie over one)
            Tm::MM(Mm::Lst, a) => return a.iter().all(|t| self.positive_src(gens, x, *t)),
            _ => return false,
        };
        match self.st.breps.get(lb).clone() {
            Brep::Sig(..) => return false,
            // S77(m): a colimit, i.e. an initial model M(X) whose bound sort Y
            // is the only sort, whose entries are operations into Y, and whose
            // sources are positive in X (and in Y, by M's own check)
            Brep::Mu(es) => {
                if self.check_brep(lb).is_err() {
                    return false;
                }
                let ig = match self.brep_gens.get(&lb).cloned() {
                    Some(g) => g,
                    None => return false,
                };
                let igt: Vec<TmId> = ig.iter().map(|v| self.st.var(*v)).collect();
                if es[0].ty != self.st.star {
                    return false;
                }
                es.iter().skip(1).all(|e| {
                    let t = self.st.open_ty(e.ty, &igt);
                    match self.st.tyv(t) {
                        Ty::Arr(a0, src, tgt) if a0 == self.st.star && tgt == igt[0] => self.positive_src(gens, x, src),
                        _ => !self.ty_mentions(t, gens),
                    }
                })
            }
            Brep::Lim(c, th) => {
                let es = self.st.ctxs.get(c).clone();
                es.iter().enumerate().all(|(j, e)| {
                    if e.ty == self.st.star {
                        self.positive_src(gens, x, th[j])
                    } else {
                        // S74: an identity arrow of X (P_m(X) = lim of const X)
                        !self.st.mentions_var(th[j], gens) || self.id_of_x(th[j], x)
                    }
                })
            }
        }
    }

    /// The extra condition on the source of an operation marked `inv` (spec
    /// §9.3): it must preserve limits in X, i.e. obey the target condition: X,
    /// ⊤, finite limits of such objects, and cotensors by fixed objects. A
    /// fixed source A is not allowed: (X, d : A → X inv, p : ⊤ → X) has no
    /// initial model, and joins any two points of A.
    fn limit_src(&mut self, gens: &[VarId], x: TmId, s: TmId) -> bool {
        if s == x {
            return true;
        }
        match self.st.tmd(s).clone() {
            Tm::MM(Mm::LRes, a) => !self.st.mentions_var(a[0], gens) && self.limit_src(gens, x, a[1]),
            Tm::MM(Mm::RRes, a) => !self.st.mentions_var(a[1], gens) && self.limit_src(gens, x, a[0]),
            Tm::Sg(SgK::Car(0), cb, a0) if a0.is_empty() && crate::elab::lim_sheet() && self.cone_legs(cb).is_some() => {
                let legs = self.cone_legs(cb).unwrap();
                legs.iter().all(|&l| self.limit_src(gens, x, l))
            }
            Tm::Sg(SgK::Car(0), cb, a0) if a0.is_empty() && self.is_arrow_cone(cb) => {
                let n = match self.st.breps.get(cb) { Brep::Sig(_, es, ..) => es.len(), _ => 0 };
                (1..n).all(|j| match self.cone_legs_at(cb, j) {
                    Some(l) => self.limit_src(gens, x, l),
                    None => true,
                })
            }
            Tm::Obj(lb) => match self.st.breps.get(lb).clone() {
                Brep::Sig(..) => return false,
                Brep::Lim(c, th) => {
                    let es = self.st.ctxs.get(c).clone();
                    es.iter().enumerate().all(|(j, e)| e.ty != self.st.star || self.limit_src(gens, x, th[j]))
                }
                Brep::Mu(_) => false,
            },
            _ => false,
        }
    }

    /// The positivity check for this slice: an operation S → X with S the sort
    /// or an object not mentioning Δ, or a 2-cell between two such operations
    /// with a Δ-free source.
    fn positive(&mut self, gens: &[VarId], gtm: &[TmId], ty: TyId, e: &Entry) -> R<()> {
        if !e.marks.obj_part().is_empty() || e.marks.ps {
            return Err("an operation of Δ may be marked inv only".into());
        }
        let x = gtm[0];
        match self.st.tyv(ty) {
            // S77(p), spec §9.3 E2: a multimap operation (S₁, …, S_k ▸ X)
            // with every S_i a source
            Ty::Multi(ins, out) => {
                if e.marks.inv {
                    return Err("a multimap operation of Δ may not be marked inv (spec §9.3)".into());
                }
                if out != x {
                    return Err("a multimap operation of Δ has target X in this slice (spec §9.3 E2)".into());
                }
                for s in ins {
                    if !self.positive_src(gens, x, s) {
                        return Err("a multimap operation's inputs must be sources (spec §9.3 E2)".into());
                    }
                }
                Ok(())
            }
            Ty::Arr(a, s, t) if a == self.st.star => {
                if t != x {
                    return Err("this checker's positive contexts have operations with target X (operations into homs and cotensors: ledger S77(q))".into());
                }
                if e.marks.inv && !self.limit_src(gens, x, s) {
                    return Err("the source of an operation marked inv must preserve limits in X: X, ⊤, finite limits of these and cotensors by fixed objects (spec §9.3)".into());
                }
                if !self.positive_src(gens, x, s) {
                    return Err("an operation's source must be built from X and objects not mentioning Δ by finite limits (fixed arrows), colimits (initial models in a fresh sort with X a parameter), ⊗, and cotensors P\\S, S/P by fixed P (spec §9.3)".into());
                }
                Ok(())
            }
            Ty::Arr(a, s, t) => {
                if let Ty::Arr(a0, src, tgt) = self.st.tyv(a) {
                    if a0 == self.st.star && tgt == x && !self.st.mentions_var(src, gens) && gtm.contains(&s) && gtm.contains(&t) {
                        return Ok(());
                    }
                    // S74: a recursive cell constructor over a K8 source S(X)
                    // whose ends are projections of S onto its X entries or
                    // operations with source S (‖A‖₋₁'s sq : π₁ ⇒ π₂ over X × X)
                    if a0 == self.st.star
                        && tgt == x
                        && src != x
                        && self.st.mentions_var(src, gens)
                        && self.positive_src(gens, x, src)
                        && self.cell_end(gens, gtm, src, x, s).is_some()
                        && self.cell_end(gens, gtm, src, x, t).is_some()
                    {
                        return Ok(());
                    }
                }
                // S74: a higher recursive cell constructor between two parallel
                // projections of a source S(X) at entries above the objects
                // (‖A‖₀'s sq : π_f ⇒ π_g over P₂(X), ‖A‖₁'s over P₃(X))
                if let (Tm::Pi(l1, m1, j1), Tm::Pi(l2, m2, j2)) = (self.st.tmd(s).clone(), self.st.tmd(t).clone()) {
                    if l1 == l2 && m1.is_empty() && m2.is_empty() && j1 != j2 {
                        let src = self.st.tm(Tm::Obj(l1));
                        if let Brep::Lim(c, _) = self.st.breps.get(l1).clone() {
                            let es = self.st.ctxs.get(c).clone();
                            let higher = es[j1 as usize].ty != self.st.star && es[j1 as usize].ty == es[j2 as usize].ty;
                            let mut b0 = a;
                            while let Ty::Arr(bb, _, _) = self.st.tyd(b0).clone() {
                                if bb == self.st.star {
                                    break;
                                }
                                b0 = bb;
                            }
                            let over = matches!(self.st.tyd(b0).clone(), Ty::Arr(a0, s0, t0) if a0 == self.st.star && s0 == src && t0 == x);
                            if higher && over && self.st.mentions_var(src, gens) && self.positive_src(gens, x, src) {
                                return Ok(());
                            }
                        }
                    }
                }
                // K-I24 (spec §9.3, boundary corrections): a cell of any
                // dimension whose underlying map type is S → X with S a
                // source, and whose ends are any terms of that type over
                // Γ, Δ (the telescope check typed them), as Agda's INIT
                // positivity has it
                let mut b0 = a;
                while let Ty::Arr(bb, _, _) = self.st.tyd(b0).clone() {
                    if bb == self.st.star {
                        break;
                    }
                    b0 = bb;
                }
                if let Ty::Arr(a0, src, tgt) = self.st.tyd(b0).clone() {
                    if a0 == self.st.star && tgt == x && (src == x || !self.st.mentions_var(src, gens) || self.positive_src(gens, x, src)) {
                        return Ok(());
                    }
                }
                Err("a cell variable of Δ must lie over a map S → X with S a source (spec §9.3)".into())
            }
            Ty::Eqv(..) | Ty::Gap(..) => Err("an ≡-type entry of Δ is not in this slice".into()),
            Ty::Star => Err("only the first entry of Δ is a sort in this slice".into()),
        }
    }

    /// Is t an identity (of any level) on X: id(X), id(id(X)), …?
    fn ty_mentions(&mut self, t: TyId, vs: &[VarId]) -> bool {
        match self.st.tyv(t) {
            Ty::Star => false,
            Ty::Arr(b, x, y) | Ty::Eqv(b, x, y) | Ty::Gap(_, b, x, y) => self.ty_mentions(b, vs) || self.st.mentions_var(x, vs) || self.st.mentions_var(y, vs),
            Ty::Multi(ins, out) => ins.iter().any(|&i| self.st.mentions_var(i, vs)) || self.st.mentions_var(out, vs),
        }
    }

    /// t is an iterated identity of x: id(x), id(id(x)), … up to t's own
    /// dimension (no fixed depth)
    fn id_of_x(&mut self, t: TmId, x: TmId) -> bool {
        let Ok(tt) = self.infer(t) else { return false };
        let d = self.st.ty_dim(tt);
        let mut cur = x;
        for _ in 0..=d {
            match self.id(cur) {
                Ok(i) if i == t => return true,
                Ok(i) => cur = i,
                Err(_) => return false,
            }
        }
        false
    }

    /// S74: an end of a recursive cell constructor over the source `src`
    /// (opened): an operation of Δ with source `src` (its index), or a
    /// projection of `src` onto an entry X (the projection's entry, as
    /// usize::MAX − entry).
    fn cell_end(&mut self, gens: &[VarId], gtm: &[TmId], src: TmId, x: TmId, e: TmId) -> Option<usize> {
        if let Some(k) = gtm.iter().position(|g| *g == e) {
            if k >= 1 {
                if let Ty::Arr(a0, s0, t0) = self.st.tyv(self.st.vars[gens[k] as usize].ty) {
                    if a0 == self.st.star && s0 == src && t0 == x {
                        return Some(k);
                    }
                }
            }
            return None;
        }
        if let Tm::Sg(SgK::Up(j), lb, a0) = self.st.tmd(e).clone() {
            // item 4, slice 1: a projection of a cone, as `usize::MAX - (j - 1)`
            if a0.is_empty() && j >= 1 && crate::elab::lim_sheet() && self.st.tm(Tm::Sg(SgK::Car(0), lb, vec![])) == src {
                if let Some(legs) = self.cone_legs(lb) {
                    if legs.get(j as usize - 1) == Some(&x) {
                        return Some(usize::MAX - (j as usize - 1));
                    }
                }
            }
        }
        if let Tm::Pi(lb, m, j) = self.st.tmd(e).clone() {
            if m.is_empty() && self.st.tm(Tm::Obj(lb)) == src {
                if let Brep::Lim(c, th) = self.st.breps.get(lb).clone() {
                    if self.st.ctxs.get(c)[j as usize].ty == self.st.star && th[j as usize] == x {
                        return Some(usize::MAX - j as usize);
                    }
                }
            }
        }
        None
    }

    pub fn gens_tm(&mut self, b: BrepId) -> R<Vec<TmId>> {
        self.check_brep(b)?;
        let g = self.brep_gens.get(&b).cloned().ok_or("this former is for initial models (μ), not limits")?;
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
            if let (true, true, Some(legs)) = (a0.is_empty(), crate::elab::lim_sheet(), self.cone_legs(cb)) {
                // item 4, slice 1: at a discrete cone, [π_j ; θ_j(h)]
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
            if a0.is_empty() && crate::elab::lim_sheet() && self.is_arrow_cone(cb) {
                // slice 2: a cone with arrows, as the Lim{…} it stands for:
                // [π_v ; S_v(h) at the legs, π_f at a fixed arrow, and at an
                // identity arrow of X ((π_f ▹ h) ; (ru(π_x) ▹ h)) ; ru′(π_x ; h)]
                let (mut ma, mut mb) = (HashMap::new(), HashMap::new());
                ma.insert(xv, a);
                mb.insert(xv, bb);
                let sa = self.st.subst_tm(s, &ma, &mut HashMap::new());
                let sb = self.st.subst_tm(s, &mb, &mut HashMap::new());
                let (Tm::Sg(_, ba, _), Tm::Sg(_, bbr, _)) = (self.st.tmd(sa).clone(), self.st.tmd(sb).clone()) else { unreachable!() };
                let n = match self.st.breps.get(cb) { Brep::Sig(_, es, ..) => es.len(), _ => 0 };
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
            if a0.is_empty() && matches!(self.st.breps.get(cb), Brep::Sig(false, _, ..)) {
                // slice 5: a colimit source that is a first structure
                return self.src_action_first(s, xv, a, bb, h);
            }
        }
        let lb = match self.st.tmd(s).clone() {
            Tm::Obj(lb) => lb,
            Tm::MM(k @ (Mm::Tensor | Mm::LRes | Mm::RRes), args) => return self.src_action_mm(k, &args, xv, a, bb, h),
            _ => return Err("cone: an operation's source must be built from X and fixed objects by finite limits, colimits, ⊗ and cotensors".into()),
        };
        let (c, th) = match self.st.breps.get(lb).clone() {
            Brep::Sig(..) => return Err("a signature of sheet §6 has its own formers".into()),
            Brep::Lim(c, th) => (c, th),
            Brep::Mu(es) => return self.src_action_mu(lb, &es, xv, a, bb, h),
        };
        let (mut ma, mut mb) = (HashMap::new(), HashMap::new());
        ma.insert(xv, a);
        mb.insert(xv, bb);
        let sa = self.st.subst_tm(s, &ma, &mut HashMap::new());
        let sb = self.st.subst_tm(s, &mb, &mut HashMap::new());
        let (ba, bbr) = match (self.st.tmd(sa).clone(), self.st.tmd(sb).clone()) {
            (Tm::Obj(x), Tm::Obj(y)) => (x, y),
            _ => unreachable!(),
        };
        let es = self.st.ctxs.get(c).clone();
        // S77(m): a diagram arrow f : x → y may be X's identity (the lax
        // arrow object, P₂(X)); diagram cells above dimension 1 that
        // mention X (P₃(X): ‖A‖₁) are not in this slice
        let star = self.st.star;
        let xt = self.st.var(xv);
        let idx = self.id(xt)?;
        for (j, e) in es.iter().enumerate() {
            if e.ty == star || !self.st.mentions_var(th[j], &[xv]) {
                continue;
            }
            let one = matches!(self.st.tyv(e.ty), Ty::Arr(a0, _, _) if a0 == star);
            if !one || th[j] != idx {
                return Err("cone: the action of a source whose diagram cells above dimension 1 mention X (P₃(X): ‖A‖₁), or whose arrows mention X other than as X's identity, is not in this slice".into());
            }
        }
        let mut comps = vec![];
        for (j, e) in es.iter().enumerate() {
            let pj = self.st.tm(Tm::Pi(ba, vec![], j as u32));
            if e.ty == star && self.st.mentions_var(th[j], &[xv]) {
                let sub = self.src_action(th[j], xv, a, bb, h)?;
                comps.push(self.comp(pj, sub)?);
            } else if e.ty != star && self.st.mentions_var(th[j], &[xv]) {
                // at an identity arrow f : x → y of X, with π_f : π_y ⇒ π_x ; id(A):
                //   c_f := ((π_f ▹ h) ; (ru(π_x) ▹ h)) ; ru'(π_x ; h)
                //        : π_y ; h ⇒ (π_x ; h) ; id(B)
                let xi = match self.st.tyv(e.ty) {
                    Ty::Arr(_, x, _) => self.lvl_idx(x)?,
                    _ => unreachable!(),
                };
                let px = self.st.tm(Tm::Pi(ba, vec![], xi));
                let s1 = self.whisk_r(pj, h)?;
                let r = self.ru(px)?;
                let s2 = self.whisk_r(r, h)?;
                let pxh = self.comp(px, h)?;
                let s3 = self.ru_inv(pxh)?;
                let s12 = self.comp(s1, s2)?;
                comps.push(self.comp(s12, s3)?);
            } else {
                comps.push(pj);
            }
        }
        let lam = self.st.tm(Tm::Lam(bbr, sa, comps));
        self.infer(lam)?;
        Ok(lam)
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
                let f1 = self.src_action(args[0], xv, a, bb, h)?;
                let f2 = self.src_action(args[1], xv, a, bb, h)?;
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

    /// S77(m): the action M(h) : M(A) → M(B) of a colimit source M(X) (an
    /// initial model in Y with X a parameter): rec(M(A); M(B), m₁, …) with
    /// mⱼ := S_j(h, M(B)) ; oⱼ, where oⱼ : S_j(B, M(B)) → M(B) is M(B)'s
    /// generic operation Λ(S_j(B, rec) ; gⱼ).
    fn src_action_mu(&mut self, lb: BrepId, es: &[Entry], xv: VarId, a: TmId, bb: TmId, h: TmId) -> R<TmId> {
        let s = self.st.tm(Tm::Obj(lb));
        let sub = |ck: &mut Checker, t: TmId, v: TmId| -> TmId {
            let mut m = HashMap::new();
            m.insert(xv, v);
            ck.st.subst_tm(t, &m, &mut HashMap::new())
        };
        let (ma, mbt) = (sub(self, s, a), sub(self, s, bb));
        let (Tm::Obj(lba), Tm::Obj(lbb)) = (self.st.tmd(ma).clone(), self.st.tmd(mbt).clone()) else { unreachable!() };
        self.check_brep(lbb)?;
        let gvb = self.brep_gens[&lbb].clone();
        let gtb: Vec<TmId> = gvb.iter().map(|v| self.st.var(*v)).collect();
        let esb = match self.st.breps.get(lbb).clone() {
            Brep::Mu(e) => e,
            _ => unreachable!(),
        };
        let mut model = vec![mbt];
        for j in 1..es.len() {
            // S_j(X, M(B)) with X still free
            let tj = self.st.open_ty(es[j].ty, &[mbt]);
            let (src_x, _) = match self.st.tyv(tj) {
                Ty::Arr(a0, sx, t0) if a0 == self.st.star => (sx, t0),
                _ => return Err("cone: a colimit source with cell constructors is not in this slice".into()),
            };
            // M(B)'s generic operation j
            let tjb = self.st.open_ty(esb[j].ty, &gtb);
            let sy = match self.st.tyv(tjb) {
                Ty::Arr(_, sy, _) => sy,
                _ => unreachable!(),
            };
            let body = if self.st.mentions_var(sy, &[gvb[0]]) {
                let rec = self.st.tm(Tm::Pi(lbb, gtb.clone(), 0));
                let act_y = self.src_action(sy, gvb[0], mbt, gtb[0], rec)?;
                self.comp(act_y, gtb[j])?
            } else {
                gtb[j]
            };
            let body = self.st.close_tm(body, &gvb);
            let wj = self.st.open_ty(esb[j].ty, &[mbt]);
            let w = match self.st.tyv(wj) {
                Ty::Arr(_, w, _) => w,
                _ => unreachable!(),
            };
            let oj = self.st.tm(Tm::Lam(lbb, w, vec![body]));
            if self.st.mentions_var(src_x, &[xv]) {
                let act_x = self.src_action(src_x, xv, a, bb, h)?;
                model.push(self.comp(act_x, oj)?);
            } else {
                model.push(oj);
            }
        }
        let r = self.st.tm(Tm::Pi(lba, model, 0));
        let ty = self.infer(r)?;
        let exp = self.map_ty(ma, mbt);
        if ty != exp {
            return Err(format!("internal: colimit source action has type {}, expected {}", self.pp_ty(ty), self.pp_ty(exp)));
        }
        Ok(r)
    }

    /// src_action_mu for a colimit source that is a first structure M(X)
    /// (slice 5): [M(B), m₁, …]_Y over M(A), mⱼ := S_j(h, M(B)) ; oⱼ with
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

    /// The source of an operation (opened): (is it X?, the object).
    pub(crate) fn op_source(&mut self, b: BrepId, ty: TyId) -> R<(bool, TmId)> {
        let gt = self.gens_tm(b)?;
        let t = self.st.open_ty(ty, &gt);
        match self.st.tyv(t) {
            Ty::Arr(a, s, _) if a == self.st.star => Ok((s == gt[0], s)),
            _ => Err("the cone rule is for Δ with operations only (cell variables: ledger S52(b3))".into()),
        }
    }

    /// Check a model σ : Δ[A/X]; returns the carrier A.
    pub fn check_model(&mut self, b: BrepId, m: &[TmId]) -> R<TmId> {
        let es = match self.st.breps.get(b).clone() {
            Brep::Mu(es) => es,
            _ => return Err("not an initial model".into()),
        };
        if m.len() != es.len() {
            return Err(format!("a model of this Δ has {} entries, got {}", es.len(), m.len()));
        }
        let names = self.st.brep_names.get(&b).cloned().unwrap_or_default();
        for (j, e) in es.iter().enumerate() {
            let exp = self.st.open_ty(e.ty, m);
            let got = self.infer(m[j])?;
            let nm = names.get(j).cloned().unwrap_or(format!("^{}", j));
            if got != exp {
                return Err(format!("model entry {} is {} : {}, expected {}", nm, self.pp(m[j]), self.pp_ty(got), self.pp_ty(exp)));
            }
            if e.marks.inv && !self.has_mark(m[j], MK::Inv)? {
                return Err(format!("model entry {} must be inv", nm));
            }
            let om = e.marks.obj_part();
            if !om.is_empty() {
                let have = self.obj_marks(m[j])?;
                if !have.entails_obj(&om) {
                    return Err(format!("the carrier must have marks [{}]", om.show()));
                }
                if let Some(n) = om.trunc {
                    self.trunc_witness(m[j], n)?;
                }
            }
        }
        Ok(m[0])
    }


    // ---------------------------------------------------------------
    // FULL and SUB (spec §6.8, §6.9; ledger S77(i)).

    /// The comprehension object F's data: (L, the former).
    pub(crate) fn cm_parts(&self, f: TmId) -> R<(TmId, Cmp, Option<TmId>)> {
        match self.st.tmd(f).clone() {
            Tm::Cm(k @ Cmp::Full(_), a, b) => Ok((a[0], k, b)),
            _ => Err(format!("{} is not a Full object", self.pp(f))),
        }
    }

    /// Does the term t carry every mark of ms (cell marks and object atoms)?
    fn has_marks(&mut self, t: TmId, ms: &Marks) -> R<bool> {
        if ms.inv && !self.has_mark(t, MK::Inv)? {
            return Ok(false);
        }
        if ms.ps && !self.has_mark(t, MK::Ps)? {
            return Ok(false);
        }
        let om = ms.obj_part();
        if !om.is_empty() {
            match self.obj_marks(t) {
                Ok(have) if !have.entails_obj(&om) => return Ok(false),
                Ok(_) => {
                    if let Some(n) = om.trunc {
                        if self.trunc_witness(t, n).is_err() {
                            return Ok(false);
                        }
                    }
                }
                Err(_) => return Ok(false),
            }
        }
        Ok(true)
    }

    /// FULL-uni's premise at a map h : W → L: Γ, w : ⊤ → W ⊢ c(w ; h) ms.
    /// FULL-uni's premise c(w ; h) ms at a generic point w. With `ev` (a
    /// term under the binder w), its inv part is met by evidence (spec
    /// §3.3 "Evidence at premises", §3.7): ev at w is an evidence node for
    /// c(w ; h), checked here; the other marks are read as before.
    fn full_premise(&mut self, c: TmId, ms: &Marks, h: TmId, ev: Option<TmId>) -> R<()> {
        let th = self.infer(h)?;
        let (a, w, _) = self.arr_parts(th, "⟨–⟩'s argument")?;
        if a != self.st.star {
            return Err("internal: FULL premise at a cell".into());
        }
        let top = self.top_obj();
        let wt = self.map_ty(top, w);
        let wv = self.st.fresh_var("w", wt, Marks::default());
        let wtm = self.st.var(wv);
        let p = self.comp(wtm, h)?;
        let cp = self.st.open_tm(c, &[p]);
        self.infer(cp)?;
        let mut ms = *ms;
        if let Some(e) = ev {
            let eo = self.st.open_tm(e, &[wtm]);
            match self.st.tmd(eo).clone() {
                Tm::Ev(x, _, _) if x == cp => {}
                _ => return Err(format!("FULL-uni by evidence: the evidence must be for {} at the generic point", self.pp(cp))),
            }
            self.infer(eo)?;
            if !ms.inv {
                return Err("FULL-uni by evidence: the premise has no inv to meet".into());
            }
            ms.inv = false;
        }
        let ms = &ms;
        if !self.has_marks(cp, ms)? {
            return Err(format!("FULL-uni: {} does not carry [{}] at the generic point w of {}", self.pp(cp), ms.show(), self.pp(w)));
        }
        Ok(())
    }

    fn cm_premise(&mut self, f: TmId, h: TmId, ev: Option<TmId>) -> R<()> {
        let (_, k, b) = self.cm_parts(f)?;
        match k {
            Cmp::Full(ms) => self.full_premise(b.ok_or("internal: Full without body")?, &ms, h, ev),
            _ => unreachable!(),
        }
    }

    fn infer_cm(&mut self, k: Cmp, a: &[TmId], b: Option<TmId>) -> R<TyId> {
        let arity = |n: usize| -> R<()> {
            if a.len() != n {
                Err(format!("this FULL/SUB former takes {} arguments", n))
            } else {
                Ok(())
            }
        };
        match k {
            Cmp::Full(ms) => {
                arity(1)?;
                self.obj(a[0])?;
                let c = b.ok_or("Full needs a body")?;
                if ms.is_empty() {
                    return Err("Full needs at least one mark".into());
                }
                let top = self.top_obj();
                let xt = self.map_ty(top, a[0]);
                let xv = self.st.fresh_var("x", xt, Marks::default());
                let x = self.st.var(xv);
                let co = self.st.open_tm(c, &[x]);
                if self.st.has_dangling_bvar(co) {
                    return Err("Full's body mentions binder variables other than its point".into());
                }
                self.infer(co)?;
                Ok(self.st.star)
            }
            Cmp::Iota => {
                arity(1)?;
                self.cm_used = true;
                let (l, _, _) = self.cm_parts(a[0])?;
                self.infer(a[0])?;
                Ok(self.map_ty(a[0], l))
            }
            Cmp::Uni => {
                arity(2)?;
                self.infer(a[0])?;
                let (l, _, _) = self.cm_parts(a[0])?;
                let th = self.infer(a[1])?;
                let (base, s, t) = self.arr_parts(th, "⟨–⟩'s argument")?;
                if base == self.st.star {
                    if t != l {
                        return Err(format!("⟨–⟩: {} is not a map into {}", self.pp(a[1]), self.pp(l)));
                    }
                    self.cm_premise(a[0], a[1], b)?;
                    return Ok(self.map_ty(s, a[0]));
                }
                // ⟨–⟩ on cells is derived (S83, spec §6.8): the elaborator
                // builds lift(⟨h⟩, ⟨h′⟩, ε_h ; α ; inv_l(ε_{h′}))
                Err("⟨–⟩ on cells is not a kernel rule (S83, spec §6.8): it is lift(⟨h⟩, ⟨h′⟩, ε_h ; α ; ε_{h′}⁻ˡ)".into())
            }
            Cmp::Eps(true) => Err("ε⁻ is not a kernel rule (S83, spec §6.8): it is (DES)'s inv_l(ε)".into()),
            Cmp::Lift | Cmp::LiftE => {
                arity(4)?;
                self.cm_used = true;
                let (l, _, _) = self.cm_parts(a[0])?;
                self.infer(a[0])?;
                let (u, u2, al) = (a[1], a[2], a[3]);
                let tu = self.infer(u)?;
                let tu2 = self.infer(u2)?;
                if tu != tu2 {
                    return Err("lift: the ends are not parallel".into());
                }
                let (b0, w, f) = self.arr_parts(tu, "lift's end")?;
                if b0 != self.st.star || f != a[0] {
                    return Err(format!("lift: {} is not a map into {} (higher cells are not in this slice)", self.pp(u), self.pp(a[0])));
                }
                let _ = (w, l);
                let io = self.st.tm(Tm::Cm(Cmp::Iota, vec![a[0]], None));
                let ui = self.comp(u, io)?;
                let ui2 = self.comp(u2, io)?;
                let tui = self.infer(ui)?;
                let want = self.st.arr(tui, ui, ui2);
                let ta = self.infer(al)?;
                if ta != want {
                    return Err(format!("lift: the cell has type {}, expected {}", self.pp_ty(ta), self.pp_ty(want)));
                }
                let lt = self.st.arr(tu, u, u2);
                if k == Cmp::Lift {
                    return Ok(lt);
                }
                let lf = self.st.tm(Tm::Cm(Cmp::Lift, a.to_vec(), None));
                let wl = self.whisk_r(lf, io)?;
                let twl = self.infer(wl)?;
                if twl != want {
                    return Err("internal: ι·lift has the wrong type".into());
                }
                Ok(self.st.arr(want, wl, al))
            }
            Cmp::Eps(inv) => {
                arity(2)?;
                let u = self.st.tm(Tm::Cm(Cmp::Uni, vec![a[0], a[1]], b));
                let ut = self.infer(u)?;
                let (base, _, _) = self.arr_parts(ut, "ε")?;
                if base != self.st.star {
                    return Err("ε on cells (the naturality cylinders) is not in this slice".into());
                }
                let io = self.st.tm(Tm::Cm(Cmp::Iota, vec![a[0]], None));
                let l = self.comp(u, io)?;
                let ty = self.infer(a[1])?;
                Ok(if inv { self.st.arr(ty, a[1], l) } else { self.st.arr(ty, l, a[1]) })
            }
        }
    }

    /// The FULL/SUB surface names (S83, spec §6.8–6.9). ι, ⟨h⟩ on maps, ε,
    /// lift and its comparison E are kernel terms. The rest is derived:
    /// η_f := lift(⟨f ; ι⟩, f, ε_{f;ι}) (its triangle ι·η_f ⇛ ε_{f;ι} is
    /// liftE at the same arguments), ⟨α⟩ on a cell α : h ⇒ h′ :=
    /// lift(⟨h⟩, ⟨h′⟩, ε_h ; α ; inv_l(ε_{h′})), and ε⁻, η⁻ are (DES)'s inv_l.
    pub fn cm_surface(&mut self, n: &str, a: Vec<TmId>) -> R<TmId> {
        let cm = |me: &mut Checker, k: Cmp, a: Vec<TmId>| me.st.tm(Tm::Cm(k, a, None));
        Ok(match n {
            "iota" => cm(self, Cmp::Iota, a),
            "eps" => cm(self, Cmp::Eps(false), a),
            "lift" => cm(self, Cmp::Lift, a),
            "liftE" => cm(self, Cmp::LiftE, a),
            "epsinv" => {
                let e = cm(self, Cmp::Eps(false), a);
                self.des(DesKind::L, e)?
            }
            "etaf" | "etafinv" => {
                let e = self.full_eta(a[0], a[1])?;
                if n == "etaf" { e } else { self.des(DesKind::L, e)? }
            }
            "uni" => {
                let th = self.infer(a[1])?;
                match self.st.tyv(th) {
                    Ty::Arr(b, h, h2) if b != self.st.star => {
                        let uh = cm(self, Cmp::Uni, vec![a[0], h]);
                        let uh2 = cm(self, Cmp::Uni, vec![a[0], h2]);
                        let e1 = cm(self, Cmp::Eps(false), vec![a[0], h]);
                        let e2 = cm(self, Cmp::Eps(false), vec![a[0], h2]);
                        self.infer(e1)?;
                        self.infer(e2)?;
                        let e2i = self.des(DesKind::L, e2)?;
                        let r = self.comp(a[1], e2i)?;
                        let al = self.comp(e1, r)?;
                        cm(self, Cmp::Lift, vec![a[0], uh, uh2, al])
                    }
                    _ => cm(self, Cmp::Uni, a),
                }
            }
            _ => return Err(format!("internal: unknown FULL/SUB name {}", n)),
        })
    }

    /// η_f := lift(⟨f ; ι⟩, f, ε_{f;ι}) : ⟨f ; ι⟩ ⇒ f (S83).
    pub fn full_eta(&mut self, fo: TmId, f: TmId) -> R<TmId> {
        let io = self.st.tm(Tm::Cm(Cmp::Iota, vec![fo], None));
        let fi = self.comp(f, io)?;
        let u = self.st.tm(Tm::Cm(Cmp::Uni, vec![fo, fi], None));
        let e = self.st.tm(Tm::Cm(Cmp::Eps(false), vec![fo, fi], None));
        Ok(self.st.tm(Tm::Cm(Cmp::Lift, vec![fo, u, f, e], None)))
    }

    /// (FULL-mark) as a term hook: t = c(p) for a Full object F occurring in
    /// t and a point p : ⊤ → L occurring in t that is a composite ending in
    /// ι_F (any bracketing). Returns F's marks.
    fn full_mark(&mut self, t: TmId) -> R<Option<Marks>> {
        let mut subs = vec![];
        let mut seen = std::collections::HashSet::new();
        let mut stack = vec![t];
        // through the entry types of signatures too: a cone's legs carry the
        // diagram's objects there (slice 2: a Lim{…} with arrows is a cone)
        let mut tstack: Vec<TyId> = vec![];
        let mut tseen = std::collections::HashSet::new();
        while !stack.is_empty() || !tstack.is_empty() {
            if let Some(x) = stack.pop() {
                if !seen.insert(x) {
                    continue;
                }
                subs.push(x);
                let (mut cs, mut ys) = (vec![], vec![]);
                crate::stats::children(&self.st, x, &mut cs, &mut ys);
                stack.extend(cs);
                if matches!(self.st.tmd(x), Tm::Sg(..)) {
                    tstack.extend(ys);
                }
            } else if let Some(y) = tstack.pop() {
                if tseen.insert(y) {
                    crate::stats::ty_children(&self.st, y, &mut stack, &mut tstack);
                }
            }
        }
        let top = self.top_obj();
        let mut found: Option<Marks> = None;
        for &p in &subs {
            // p = comp(u, v) with v = ι_F or itself such a composite
            let mut v = p;
            let mut iota_f = None;
            // the chain is finite: each step moves to a proper subterm
            loop {
                match self.st.tmd(v).clone() {
                    Tm::Cm(Cmp::Iota, a, None) => {
                        iota_f = Some(a[0]);
                        break;
                    }
                    Tm::Coh(h, g) if h == self.canon["comp0"] && v != t => v = g[4],
                    _ => break,
                }
            }
            let Some(f) = iota_f else { continue };
            if v == p {
                continue; // ι itself is not a point
            }
            let Tm::Cm(Cmp::Full(ms), _, Some(c)) = self.st.tmd(f).clone() else { continue };
            let Ok(tp) = self.infer(p) else { continue };
            if !matches!(self.st.tyv(tp), Ty::Arr(a0, s0, _) if a0 == self.st.star && s0 == top) {
                continue;
            }
            if self.st.open_tm(c, &[p]) == t {
                found = Some(match found { Some(m) => join_obj(m, ms), None => ms });
                if let Some(m) = found.as_mut() {
                    m.inv |= ms.inv;
                    m.ps |= ms.ps;
                }
            }
        }
        Ok(found)
    }

    // ---------------------------------------------------------------
    // Marks.

    pub fn obj_marks(&mut self, t: TmId) -> R<Marks> {
        if let Some(m) = self.obj_memo.get(&t) {
            return Ok(*m);
        }
        let r = match self.st.tmd(t).clone() {
            Tm::Var(v) => self.st.vars[v as usize].marks.obj_part().close_obj(),
            // (T-lim) at a cone (item 4, slice 1): as at the limit it stands
            // for, a decision only until slice 6 derives the datum
            // under KLIM_LEGACY a cone gains notation only: no object marks
            // (review K-1)
            Tm::Sg(SgK::Car(0), b, a) if a.is_empty() && !crate::elab::lim_sheet() && self.cone_legs(b).is_some() => Marks::default().close_obj(),
            Tm::Sg(SgK::Car(0), b, a) if a.is_empty() && crate::elab::lim_sheet() && self.cone_legs(b).is_some() => {
                let legs = self.cone_legs(b).unwrap();
                let mut acc = Marks { trunc: Some(-2), ..Marks::default() }.close_obj();
                for l in legs {
                    let mj = self.obj_marks(l)?.without_linv();
                    acc = Marks::meet_obj(acc, mj);
                }
                acc.close_obj()
            }
            // (T-lim) at a cone with arrows (slice 2): as at the Lim{…} it
            // stands for, the meet over the vertex entries; a decision only
            // until slice 6 derives the datum (gap (g), review G-2 of PR 4190)
            Tm::Sg(SgK::Car(0), b, a) if a.is_empty() && self.is_arrow_cone(b) => {
                let n = match self.st.breps.get(b) { Brep::Sig(_, es, ..) => es.len(), _ => 0 };
                let mut acc = Marks { trunc: Some(-2), ..Marks::default() }.close_obj();
                for j in 1..n {
                    if let Some(l) = self.cone_legs_at(b, j) {
                        let mj = self.obj_marks(l)?.without_linv();
                        acc = Marks::meet_obj(acc, mj);
                    }
                }
                acc.close_obj()
            }
            // a first structure's carrier (slice 5): no object marks (a
            // marked Δ stays on the old former)
            Tm::Sg(SgK::Car(_), b, a) if a.is_empty() && matches!(self.st.breps.get(b), Brep::Sig(false, _, ..)) => Marks::default().close_obj(),
            Tm::Obj(b) => {
                self.check_brep(b)?;
                match self.st.breps.get(b).clone() {
                    Brep::Sig(..) => return Err("a signature of sheet §6 has its own formers".into()),
                    // (T-lim) is derived (spec sheet §11): the mark is the
                    // decision only; `trunc_witness` must build the filler
                    // (built at n = −2, −1 for object-only diagrams, K24)
                    Brep::Lim(c, th) => {
                        let es = self.st.ctxs.get(c).clone();
                        let mut acc = Marks { trunc: Some(-2), ..Marks::default() }.close_obj();
                        for (j, e) in es.iter().enumerate() {
                            if e.ty == self.st.star {
                                let mj = self.obj_marks(th[j])?.without_linv();
                                acc = Marks::meet_obj(acc, mj);
                            }
                        }
                        acc.close_obj()
                    }
                    // (O-init)
                    Brep::Mu(es) => {
                        let mut m = es[0].marks.obj_part().without_linv().close_obj();
                        // (T-init) and the trunc of ‖A‖_n from its sq are derived
                        // (spec sheet §9, §11: "no rule concludes trunc n"; PR 2452);
                        // their fillers are not built, so μ gets no trunc mark here
                        m.trunc = None;
                        m.close_obj()
                    }
                }
            }
            // chapter 8's objects and DESC's glued object: no object marks
            // in this slice (none is derived for them)
            Tm::MM(Mm::Tensor | Mm::LRes | Mm::RRes | Mm::Glue, _) => Marks::default().close_obj(),
            // FULL: no object marks
            Tm::Cm(Cmp::Full(_), _, _) => Marks::default().close_obj(),
            // (opq-mark): the object marks stored when the definition was made opaque
            Tm::Opq(o, _) if self.st.opqs[o as usize].obj.is_some() => self.st.opqs[o as usize].obj.unwrap().close_obj(),
            _ => {
                // (FULL-mark) at object atoms: t = c(p) with c's marks
                if self.cm_used {
                    if let Some(m) = self.full_mark(t)? {
                        let om = m.obj_part();
                        if !om.is_empty() {
                            self.obj_memo.insert(t, om.close_obj());
                            return Ok(om.close_obj());
                        }
                    }
                }
                return Err(format!("{} is not an object term", self.pp(t)));
            }
        };
        // (FULL-mark) at object atoms, joined with the marks derived above
        let r = if self.cm_used {
            match self.full_mark(t)? {
                Some(m) if !m.obj_part().is_empty() => join_obj(r, m.obj_part()).close_obj(),
                _ => r,
            }
        } else {
            r
        };
        self.obj_memo.insert(t, r);
        Ok(r)
    }

    // ---------------------------------------------------------------
    // S74: truncation is defined. `C : ⋆^{≤n}` is the telescope
    // (C : ⋆)^{grpd_{max(n+1,1)}}, fill_C : u₀ → v₀ over P_{n+2}(C) (spec
    // §9.1), plus ctr_C : ⊤ → C at n = −2. The `trunc n` atom of `Marks` is
    // the surface shortcut: every claim the kernel accepts is backed by a
    // witness (`trunc_witness`), whose type is re-checked.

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
        let e0 = Entry { ty: star, marks: Marks::default() };
        let mut es = vec![e0.clone(), e0];
        let mut names: Vec<String> = vec!["x".into(), "y".into()];
        let mut th = vec![c, c];
        if m >= 2 {
            let (l0, l1) = (self.st.lvl(0), self.st.lvl(1));
            let a1 = self.st.arr(star, l0, l1);
            es.push(Entry { ty: a1, marks: Marks::default() });
            es.push(Entry { ty: a1, marks: Marks::default() });
            names.extend(["f".to_string(), "g".to_string()]);
            let idc = self.id(c)?;
            th.extend([idc, idc]);
            if m == 3 {
                let (l2, l3) = (self.st.lvl(2), self.st.lvl(3));
                let a2 = self.st.arr(a1, l2, l3);
                es.push(Entry { ty: a2, marks: Marks::default() });
                es.push(Entry { ty: a2, marks: Marks::default() });
                names.extend(["a".to_string(), "b".to_string()]);
                let i2 = self.id(idc)?;
                th.extend([i2, i2]);
            }
        }
        let k = th.len() as u32;
        if m == 1 && crate::elab::lim_sheet() {
            // item 4, slice 1: P₁(C) = C × C, a cone
            let b = self.cone_brep(&th, &names)?;
            let p = self.st.tm(Tm::Sg(SgK::Car(0), b, vec![]));
            let u = self.st.tm(Tm::Sg(SgK::Up(1), b, vec![]));
            let v = self.st.tm(Tm::Sg(SgK::Up(2), b, vec![]));
            return Ok((p, u, v));
        }
        if m == 2 && crate::elab::lim_sheet() {
            // item 4, slice 2: P₂(C) is the cone with arrows of its diagram,
            // as the surface's Lim{…} is
            let b = self.cone_brep_arrows(&es, &th, &names)?;
            let p = self.st.tm(Tm::Sg(SgK::Car(0), b, vec![]));
            let u = self.st.tm(Tm::Sg(SgK::Up(3), b, vec![]));
            let v = self.st.tm(Tm::Sg(SgK::Up(4), b, vec![]));
            return Ok((p, u, v));
        }
        let cx = self.st.ctxs.intern(es);
        self.st.name_ctx(cx, names);
        let b = self.st.breps.intern(Brep::Lim(cx, th));
        // P₃'s ⊢hpol report is about the checker's own construction, not
        // the item's diagrams: keep it out of the item's reports
        let nrep = self.reports.len();
        let r = self.check_brep(b);
        self.reports.truncate(nrep);
        self.cnt.reports = self.reports.len() as u64;
        r?;
        let p = self.st.tm(Tm::Obj(b));
        let u = self.st.tm(Tm::Pi(b, vec![], k - 2));
        let v = self.st.tm(Tm::Pi(b, vec![], k - 1));
        Ok((p, u, v))
    }

    /// The type of fill_C for `C : ⋆^{≤n}`: u₀ → v₀ over P_{max(n+2,1)}(C).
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

    /// S74: the least n (−1 ≤ n ≤ 1) such that μΔ has a sort marked
    /// grpd_{max(n+1,1)} and an entry of Δ that is a filler u₀ → v₀ over
    /// P_{n+2}(X) (spec §9.1: ‖A‖_n = μ(X : ⋆^{grpd}, g, sq)).
    pub fn sq_level(&mut self, b: BrepId) -> R<Option<i32>> {
        let es = match self.st.breps.get(b).clone() {
            Brep::Mu(es) => es,
            _ => return Ok(None),
        };
        let g = match es[0].marks.grpd {
            Some(g) => g,
            None => return Ok(None),
        };
        let gens = match self.brep_gens.get(&b) {
            Some(g) => g.clone(),
            None => return Ok(None),
        };
        let x = self.st.var(gens[0]);
        let mut best: Option<i32> = None;
        for v in gens.iter().skip(1) {
            // only a cell over a limit of 2m entries can be the filler over
            // P_m(X): build that P_m alone
            let ty = self.st.vars[*v as usize].ty;
            let m = match self.st.tyv(ty) {
                Ty::Arr(base, _, _) => {
                    let mut b0 = base;
                    while let Ty::Arr(bb, _, _) = self.st.tyv(b0) {
                        if bb == self.st.star {
                            break;
                        }
                        b0 = bb;
                    }
                    match self.st.tyv(b0) {
                        Ty::Arr(a0, s0, _) if a0 == self.st.star => match self.st.tmd(s0).clone() {
                            Tm::Obj(lb) => match self.st.breps.get(lb).clone() {
                                Brep::Lim(c, _) => self.st.ctxs.get(c).len() / 2,
                                _ => continue,
                            },
                            _ => continue,
                        },
                        _ => continue,
                    }
                }
                _ => continue,
            };
            if !(1..=3).contains(&m) {
                continue;
            }
            let n = m as i32 - 2;
            if g > std::cmp::max(n + 1, 1) as u32 {
                continue;
            }
            if self.fill_ty(x, n)? == ty {
                best = Some(best.map_or(n, |b: i32| b.min(n)));
            }
        }
        Ok(best)
    }

    /// The provenance of the witness of "C is n-truncated", once the
    /// decision procedure (`obj_marks`) has the claim. None: the declared
    /// filler variable of C itself.
    fn trunc_kind(&mut self, c: TmId, n: i32) -> R<Option<TrK>> {
        if !self.obj_marks(c)?.trunc.map_or(false, |m| m <= n) {
            return Err(format!("{} is not known to be {}-truncated", self.pp(c), n));
        }
        let same = |m: i32| m == n || (m == -2 && n == -1);
        Ok(match self.st.tmd(c).clone() {
            Tm::Var(v) => match self.trunc_fill.get(&v).copied() {
                Some((m, _, _)) if same(m) => None,
                Some(_) => Some(TrK::Cum),
                None => match self.st.vars[v as usize].marks.trunc {
                    Some(m) if same(m) => Some(TrK::Hyp),
                    _ => Some(TrK::Cum),
                },
            },
            Tm::Sg(SgK::Car(0), b, a) if a.is_empty() && self.cone_legs(b).is_some() => Some(TrK::Lim),
            Tm::Obj(b) => match self.st.breps.get(b) {
                Brep::Sig(..) => return Err("a signature of sheet §6 has its own formers".into()),
                Brep::Lim(..) => Some(TrK::Lim),
                Brep::Mu(..) => {
                    if self.sq_level(b)?.map_or(false, |k| k <= n) {
                        Some(TrK::Sq)
                    } else {
                        Some(TrK::Init)
                    }
                }
            },
            _ => return Err(format!("{} is not known to be {}-truncated", self.pp(c), n)),
        })
    }

    /// The truncation witnesses a checked term uses, by provenance:
    /// declared fillers (variables), and the witness atoms and head
    /// telescope parameters (checked at the head's use, not kept in the
    /// term: the counts are recomputed from its `trunc` entries), by
    /// `trunc_kind` of their object.
    pub fn trunc_provenance(&mut self, t: TmId) -> [u64; 6] {
        let mut out = [0u64; 6];
        let mut seen_t = std::collections::HashSet::new();
        let mut seen_y = std::collections::HashSet::new();
        let mut stack = vec![t];
        let mut ystack: Vec<TyId> = vec![];
        let idx = |k: Option<TrK>| match k { None => 0, Some(TrK::Hyp) => 1, Some(TrK::Cum) => 2, Some(TrK::Lim) => 3, Some(TrK::Init) => 4, Some(TrK::Sq) => 5 };
        loop {
            if let Some(x) = stack.pop() {
                if !seen_t.insert(x) {
                    continue;
                }
                match self.st.tmd(x).clone() {
                    Tm::Var(v) if self.fill_of.get(&v).map_or(false, |f| !f.2) => out[0] += 1,
                    Tm::Coh(h, sig) => {
                        let es = self.st.ctxs.get(self.st.heads.get(h).ctx).clone();
                        for (i, e) in es.iter().enumerate() {
                            if let (Some(n), Some(&o)) = (e.marks.trunc, sig.get(i)) {
                                if let Ok(k) = self.trunc_kind(o, n) {
                                    out[idx(k)] += 1;
                                    if k.is_some() && k != Some(TrK::Cum) && self.obj_marks(o).ok().and_then(|m| m.trunc).map_or(false, |d| d < n && !(d == -2 && n == -1)) {
                                        out[2] += 1;
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
                let (mut cs, mut ys) = (vec![], vec![]);
                crate::stats::children(&self.st, x, &mut cs, &mut ys);
                stack.extend(cs);
                ystack.extend(ys);
            } else if let Some(y) = ystack.pop() {
                if !seen_y.insert(y) {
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
                let (_, f, ct) = self.trunc_fill[&v];
                (f, if n == -2 { ct } else { None })
            }
            Some(TrK::Lim) if n <= -1 && self.lim_built(c, n).is_some() => self.lim_built(c, n).unwrap(),
            Some(k) if n >= 0 && k != TrK::Hyp && self.cum_built(c, n).is_some() => (self.cum_built(c, n).unwrap(), None),
            // S94 item 3: no witness atom. A derived trunc whose filler the
            // producer cannot build is refused; take the filler as a visible
            // assumption (a declared `trunc n` variable) instead
            Some(k) => {
                return Err(format!(
                    "{} is {}-truncated only by a derived rule ({}) whose filler is not built; declare the filler as a hypothesis (C : *)^{{trunc {}}} instead",
                    self.pp(c), n, match k { TrK::Hyp => "a hypothesis mark without its filler", TrK::Cum => "T-cum without a registered lemma", TrK::Lim => "T-lim above level −1", TrK::Init => "T-init", TrK::Sq => "the squash filler" }, n
                ));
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

    /// (T-cum) built: the declared filler of a variable C at level d < n,
    /// carried up level by level by the registered cumulativity lemmas
    /// (the checked J-replacement, `trunc-definable.md` §3). None when C has
    /// no declared filler or a level has no lemma (the witness atom stays).
    fn cum_built(&mut self, c: TmId, n: i32) -> Option<TmId> {
        let declared = match self.st.tmd(c) {
            Tm::Var(v) => self.trunc_fill.get(v).copied(),
            _ => None,
        };
        let (d, f) = match declared {
            Some((d, f, _)) => (d, f),
            None => {
                // a derived level below n (a clause, a lemma or a mark at
                // level d): its own witness at d, carried up
                let d = self.obj_marks(c).ok()?.trunc?;
                if d >= n || (d == -2 && n == -1) || self.trunc_cum.is_empty() {
                    return None;
                }
                (d, self.trunc_witness(c, d).ok()?.0)
            }
        };
        let mut w = f;
        for l in std::cmp::max(d, -1)..n {
            let (cv, fv, body, dat) = self.trunc_cum.get(&l).copied()?;
            let mut s = HashMap::new();
            s.insert(cv, c);
            s.insert(fv, w);
            if let Some((pc, pd)) = dat {
                // the lemma uses C's datum
                let (dc, dd) = self.grpd1_datum_of(c).ok()?;
                s.insert(pc, dc);
                s.insert(pd, dd);
            }
            let mut memo = HashMap::new();
            w = self.st.subst_tm(body, &s, &mut memo);
        }
        Some(w)
    }

    /// (T-lim) built at n = −2, −1 for a limit L of a diagram with object
    /// entries only (a product, ⊤): fill_L : π_x ⇒ π_y over P₁(L) is
    /// η⁻¹ ; Λ on cells (m_j) ; η with m_j := β⁻¹ ; (Λ_j ◃ fill_{L_j}) ; β,
    /// Λ_j := Λ(P₁(L_j); P₁(L); π_x ; π_j, π_y ; π_j), and ctr_L := Λ(ctr_{L_j})
    /// at n = −2. None (the witness atom stays) for a diagram with arrows,
    /// whose 3-cell components need fill-uniqueness one level up.
    fn lim_built(&mut self, c: TmId, n: i32) -> Option<(TmId, Option<TmId>)> {
        if let Tm::Sg(SgK::Car(0), b, a) = self.st.tmd(c).clone() {
            if a.is_empty() && self.cone_legs(b).is_some() {
                return self.cone_lim_built(b, c, n).ok();
            }
        }
        let b = match self.st.tmd(c) {
            Tm::Obj(b) => *b,
            _ => return None,
        };
        let (ctx, th) = match self.st.breps.get(b).clone() {
            Brep::Lim(ctx, th) => (ctx, th),
            _ => return None,
        };
        let es = self.st.ctxs.get(ctx).clone();
        if es.iter().any(|e| e.ty != self.st.star) {
            return None;
        }
        let (p1, u, v) = self.pn(c, 1).ok()?;
        let mut cu = vec![];
        let mut cv = vec![];
        let mut ms = vec![];
        let mut ctrs = vec![];
        for j in 0..es.len() {
            let (fj, ctj) = self.trunc_witness(th[j], n).ok()?;
            if n == -2 {
                ctrs.push(ctj?);
            }
            let pj = self.st.tm(Tm::Pi(b, vec![], j as u32));
            let uj = self.comp(u, pj).ok()?;
            let vj = self.comp(v, pj).ok()?;
            let (pj1, _, _) = self.pn(th[j], 1).ok()?;
            let bj = match self.st.tmd(pj1) {
                Tm::Obj(bj) => *bj,
                _ => return None,
            };
            let lamj = self.st.tm(Tm::Lam(bj, p1, vec![uj, vj]));
            let bx = self.des_if(true, Tm::Beta(bj, false, vec![], p1, vec![uj, vj], 0));
            let by = self.st.tm(Tm::Beta(bj, false, vec![], p1, vec![uj, vj], 1));
            let wf = self.whisk_l(lamj, fj).ok()?;
            let m1 = self.comp(wf, by).ok()?;
            let m = self.comp(bx, m1).ok()?;
            cu.push(uj);
            cv.push(vj);
            ms.push(m);
        }
        let mut args = cu.clone();
        args.extend(cv);
        args.extend(ms);
        let lc = self.st.tm(Tm::LamC(b, p1, args));
        let e0 = self.eta_s(b, true, u).ok()?;
        let e1 = self.eta_s(b, false, v).ok()?;
        let t1 = self.comp(lc, e1).ok()?;
        let f = self.comp(e0, t1).ok()?;
        let ct = if n == -2 {
            let t = self.top_obj();
            Some(self.st.tm(Tm::Lam(b, t, ctrs)))
        } else {
            None
        };
        Some((f, ct))
    }

    /// hd(t) = dim t − 1, and the 0-target of t.
    pub(crate) fn hd_and_target(&mut self, t: TmId) -> R<(u32, Option<TmId>)> {
        let ty = self.infer(t)?;
        let d = self.st.ty_dim(ty);
        let mut a = ty;
        let mut tgt = None;
        while let Ty::Arr(b, _, u) = self.st.tyv(a) {
            tgt = Some(u);
            a = b;
        }
        // a cell over a multimap type: its 0-target is the multimap's output
        if let Ty::Multi(_, out) = self.st.tyv(a) {
            tgt = Some(out);
        }
        Ok((d.saturating_sub(1), tgt))
    }

    pub fn has_mark(&mut self, t: TmId, k: MK) -> R<bool> {
        if let Some(&b) = self.mark_memo.get(&(t, k)) {
            return Ok(b);
        }
        self.cnt.mark_calls += 1;
        self.infer(t)?;
        let mut r = match k {
            // Inv(t) is built by the rule for invertible cells: variables
            // carry their entries, coherences get theirs by (coh) over a
            // mixed context. Only the formers the rebuild has not reached
            // keep their labels (legacy_inv).
            MK::Inv if !self.old_inv => match self.inv_coh(t) {
                Ok(_) => true,
                Err(e) => {
                    if std::env::var("KC_INVDBG").is_ok() {
                        eprintln!("inv {}: {}", self.pp(t), e);
                    }
                    false
                }
            },
            MK::Inv => self.inv_raw(t)?,
            MK::Ps => self.ps_raw(t)?,
        };
        if !r && self.cm_used {
            // (FULL-mark)
            let ms = self.full_mark(t)?.unwrap_or_default();
            r = match k {
                MK::Inv => ms.inv,
                MK::Ps => ms.ps,
            };
        }
        self.mark_memo.insert((t, k), r);
        if r && k == MK::Inv && self.cohinv_audit.is_some() {
            self.cohinv_audit(t);
        }
        Ok(r)
    }

    pub(crate) fn obj_k_pub(&mut self, t: TmId) -> R<bool> {
        self.obj_k(t)
    }

    /// (LAM-inv) at Λ on cells into a cone with arrows: every component inv
    pub(crate) fn ac_lamc_inv(&mut self, t: TmId) -> R<bool> {
        let Some(m) = self.ac_lamc_cyl.get(&t).cloned() else { return Ok(false) };
        for x in m {
            if !self.has_mark(x, MK::Inv)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(crate) fn inv_raw_pub(&mut self, t: TmId) -> R<bool> {
        self.inv_raw(t)
    }

    fn obj_k(&mut self, t: TmId) -> R<bool> {
        let (hd, tg) = self.hd_and_target(t)?;
        if let Some(c) = tg {
            if let Some(k) = self.obj_marks(c)?.grpd {
                return Ok(hd >= k);
            }
        }
        Ok(false)
    }

    fn inv_raw(&mut self, t: TmId) -> R<bool> {
        if self.obj_k(t)? {
            return Ok(true);
        }
        // (LAM-inv) at Λ on cells into a cone (item 4, slices 3 and 2):
        // every component inv (legs, and the arrow components of a cone with
        // arrows). A read until slice 6 derives it
        if self.lam_inv {
            if let Some(m) = self.cone_lamc_cyl(t).or_else(|| self.ac_lamc_cyl.get(&t).cloned()) {
                for x in m {
                    if !self.has_mark(x, MK::Inv)? {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
        }
        Ok(match self.st.tmd(t).clone() {
            Tm::Var(v) => self.st.vars[v as usize].marks.inv,
            Tm::Coh(h, g) => {
                let info = self.check_head(h)?;
                if info.coh_case {
                    true // (COH-inv)
                } else {
                    // (OP-inv): every top generator g[γ] inv
                    // over its one cell (coh!); a mixed head keeps the total chain
                    let hd = self.st.heads.get(h).clone();
                    let ci = self.gray.info(&self.st, hd.ctx);
                    let cell = self.op_cell(h, &ci)?;
                    let mut all = true;
                    for tup in cell.iter() {
                        if !self.gray_inv(&ci, info, &g, tup)? {
                            all = false;
                            break;
                        }
                    }
                    all
                }
            }
            Tm::Des(_, _) => true, // (DES-inv)
            // evidence (spec §3.7): checked when the node is typed
            Tm::Ev(..) => true,
            // (opq-mark): the marks stored when the definition was made opaque
            Tm::Opq(o, _) => self.st.opqs[o as usize].inv,
            Tm::Beta(..) | Tm::BetaC(..) | Tm::BetaCL(..) | Tm::Cone(..) => true, // head marks
            // ε of (GB-cut_{ρ,0}) at the pair and unit rows is invertible (chapter 8
            // §8.3); at the residual rows ε is |rescell|, refused as a primitive
            Tm::MM(Mm::CutE(_), _) => true,
            // DESC₀: the square is invertible
            Tm::MM(Mm::Gsq(_), _) => true,
            // FULL's ε/ε⁻ and η/η⁻ are invertible witnesses
            Tm::Cm(Cmp::Eps(_) | Cmp::LiftE, _, _) => true,
            // (LIFT-inv): the lift of an inv cell is inv
            Tm::Cm(Cmp::Lift, a, _) => self.has_mark(a[3], MK::Inv)?,
            Tm::Pi(b, _, g) => match self.st.breps.get(b).clone() {
                Brep::Lim(c, _) => self.st.ctxs.get(c)[g as usize].marks.inv,
                _ => false,
            },
            Tm::Lam(b, _, c) => {
                // DESC₀: the canonical comparison E_j → glue ×_S A_j is inv
                if let Some(Tm::MM(Mm::Gin(j), args)) = c.first().map(|x| self.st.tmd(*x).clone()) {
                    if self.desc_comparison(&args, j as usize).ok() == Some(t) {
                        return Ok(true);
                    }
                }
                self.generic_op_mark(b, &c)?
            }
            Tm::BetaCU(..) => true,
            // (LAM-inv) for Λ on cells with arbitrary ends: every component inv
            Tm::LamCU(b, _, _, m) if self.lam_inv => match self.st.breps.get(b).clone() {
                Brep::Sig(..) => return Err("a signature of sheet §6 has its own formers".into()),
                Brep::Mu(_) => {
                    let gt = self.gens_tm(b)?;
                    let g = self.st.open_tm(m[0], &gt);
                    self.has_mark(g, MK::Inv)?
                }
                Brep::Lim(..) => {
                    let mut all = true;
                    for &x in &m {
                        if !self.has_mark(x, MK::Inv)? {
                            all = false;
                            break;
                        }
                    }
                    all
                }
            },
            Tm::LamCU(..) => false,
            // (BREP-mark) at a generic cell Λ(l) for a cell variable l of Δ
            Tm::LamC(b, _, c) => match (self.st.breps.get(b).clone(), c.first().map(|x| self.st.tmd(*x).clone())) {
                (Brep::Mu(es), Some(Tm::BVar(0, j))) => es.get(j as usize).map_or(false, |e| e.marks.inv),
                // (LAM-inv) (spec §3.3, ledger S67(a)); off with --no-lam-inv:
                // Λ on cells with every body cell inv
                (Brep::Mu(_), Some(_)) if self.lam_inv => {
                    let gt = self.gens_tm(b)?;
                    let g = self.st.open_tm(c[0], &gt);
                    self.has_mark(g, MK::Inv)?
                }
                (Brep::Lim(ctx, _), _) if self.lam_inv => {
                    let n = self.st.ctxs.get(ctx).len();
                    let mut all = true;
                    for &m in &c[2 * n..] {
                        if !self.has_mark(m, MK::Inv)? {
                            all = false;
                            break;
                        }
                    }
                    all
                }
                _ => false,
            },
            _ => false,
        })
    }

    /// (BREP-mark): the generic model's operation o_L = Λ(π_{X,Δ} ; o) or Λ(o)
    /// carries o's mark.
    fn generic_op_mark(&mut self, b: BrepId, c: &[TmId]) -> R<bool> {
        let es = match self.st.breps.get(b).clone() {
            Brep::Mu(es) => es,
            _ => return Ok(false),
        };
        if c.len() != 1 {
            return Ok(false);
        }
        let gens = self.brep_gens[&b].clone();
        let gt = self.gens_tm(b)?;
        for j in 1..es.len() {
            if !es[j].marks.inv {
                continue;
            }
            let src_x = matches!(self.st.tyd(es[j].ty), Ty::Arr(a, s, _) if *a == self.st.star && matches!(self.st.tmd(*s), Tm::BVar(0, 0)));
            let cand = if src_x {
                let pv = self.st.tm(Tm::Pi(b, gt.clone(), 0));
                let c = self.comp(pv, gt[j])?;
                self.st.close_tm(c, &gens)
            } else {
                self.st.tm(Tm::BVar(0, j as u32))
            };
            if cand == c[0] {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn ps_raw(&mut self, t: TmId) -> R<bool> {
        let (hd, _) = self.hd_and_target(t)?;
        if hd >= 1 && self.has_mark(t, MK::Inv)? {
            return Ok(true); // (INV⇒PS)
        }
        Ok(match self.st.tmd(t).clone() {
            Tm::Var(v) => self.st.vars[v as usize].marks.ps,
            Tm::Opq(o, _) => self.st.opqs[o as usize].ps,
            Tm::Coh(h, g) if hd >= 1 => {
                let info = self.check_head(h)?;
                if info.coh_case {
                    false
                } else {
                    // (OP-ps)
                    let hdd = self.st.heads.get(h).clone();
                    let ci = self.gray.info(&self.st, hdd.ctx);
                    let cell = self.op_cell(h, &ci)?;
                    let mut all = true;
                    for tup in cell.iter() {
                        if self.gray_inv(&ci, info, &g, tup)? {
                            continue;
                        }
                        let mut some = false;
                        for &x in tup {
                            let d = ci.cells.iter().find(|c| c.lvl == x).map(|c| c.hdim).unwrap_or(0);
                            if d >= 1 && self.has_mark(g[x as usize], MK::Ps)? {
                                some = true;
                                break;
                            }
                        }
                        if !some {
                            all = false;
                            break;
                        }
                    }
                    all
                }
            }
            _ => false,
        })
    }

    /// Is the Gray cell g[γ] invertible, for a top generator g (a tuple)?
    /// (INV-fac), (INV-obj), (PS-fac), (OBJ-seg); restricted outside the
    /// all-`ord` fragment as described in checker/README.md.
    /// the cell an (OP-inv)/(OP-ps) test reads: the head's one cell (coh!);
    /// the total chain only for a head that gray.side did not decide
    /// (review B-2: mixed and (SLOT-coh) heads; over the corpus only mixed
    /// heads reach it)
    fn op_cell(&mut self, h: HeadId, ci: &crate::gray::CtxInfo) -> R<crate::gray::TSet> {
        match self.gray.witness.get(&h) {
            Some(w) => Ok((**w).clone()),
            None if self.st.mixed.contains_key(&h) || self.slot_heads.contains(&h) => Ok(ci.top.clone()),
            None => Err("internal: an operation-case head with no cell from (coh!)".into()),
        }
    }

    fn gray_inv(&mut self, ci: &crate::gray::CtxInfo, _info: HeadInfo, g: &[TmId], tup: &[u32]) -> R<bool> {
        let dims: Vec<u32> = tup.iter().map(|x| ci.cells.iter().find(|c| c.lvl == *x).map(|c| c.hdim).unwrap_or(0)).collect();
        // (INV-fac)
        for (i, &x) in tup.iter().enumerate() {
            if dims[i] >= 1 && self.has_mark(g[x as usize], MK::Inv)? {
                return Ok(true);
            }
        }
        // (INV-obj)
        if dims.iter().all(|&d| d == 0) {
            let mut all = true;
            for &x in tup {
                if !self.has_mark(g[x as usize], MK::Inv)? {
                    all = false;
                    break;
                }
            }
            if all {
                return Ok(true);
            }
        }
        if self.no_ps_obj {
            return Ok(false);
        }
        // (PS-fac)
        {
            for (j, &x) in tup.iter().enumerate() {
                if dims[j] >= 1 && dims[..j].iter().any(|&d| d >= 1) && self.has_mark(g[x as usize], MK::Ps)? {
                    return Ok(true);
                }
            }
        }
        // (OBJ-seg)
        {
            let mut sum = 0;
            for (m, _) in tup.iter().enumerate() {
                sum += dims[m];
                let obj = ci.objs[m + 1];
                if let Some(k) = self.obj_marks(g[obj as usize])?.grpd {
                    if sum >= k {
                        return Ok(true);
                    }
                }
            }
        }
        Ok(false)
    }
}

fn join_obj(a: Marks, b: Marks) -> Marks {
    Marks {
        inv: false,
        ps: false,
        linv: match (a.linv, b.linv) {
            (Some(x), Some(y)) => Some(x.max(y)),
            (x, None) => x,
            (None, y) => y,
        },
        grpd: match (a.grpd, b.grpd) {
            (Some(x), Some(y)) => Some(x.min(y)),
            (x, None) => x,
            (None, y) => y,
        },
        trunc: match (a.trunc, b.trunc) {
            (Some(x), Some(y)) => Some(x.min(y)),
            (x, None) => x,
            (None, y) => y,
        },
    }
}
