//! Export of accepted checks, binder terms included, to the integrated
//! Agda kernel `CaTTExp.Kernel` (ledger S75, review blind spot 5;
//! `notes/integrated-kernel.md`).
//!
//! For every accepted check `Γ ⊢ w : A` of a run, the context, the term
//! and this checker's type are translated into the Agda kernel's syntax
//! (binders locally nameless, free variables de Bruijn levels) and the
//! claim
//!
//!   `checks Γ w A ≡ true`
//!
//! is emitted, proved by `refl`: the certified checker of the integrated
//! kernel (`CaTTExp.Kernel.infer`, whose `just` carries a typing
//! derivation, `Kernel.sound`) assigns w exactly the type this checker
//! assigned. For every subterm of positive dimension the inv verdict is
//! claimed too: `mark Γ minv t ≡ i` (MarksBG with the kernel's former
//! clauses). Items whose syntax has no counterpart in the Agda kernel
//! are skipped with a reason, and the reasons are tallied: they are the
//! seams that are not yet bridged.
//!
//! Translation of the binder formers (the Agda layouts are those of
//! `Binder/Brep`, `Binder/Des`, `Binder/Desc0`):
//!   * Mu{Δ}: BREP at pt, telescope Δ ▸ tag ⋆ X; Lim{Θ | θ}: BREP at Θ
//!     with θ-tags (Θ must be unmarked: Agda's diagrams are pure);
//!   * Pi, Lam, Beta, BetaC, Eta, Cone, LamC: the BREP formers with the
//!     apex and bodies as tags, models as arguments;
//!   * Des: DES at the cell's dimension, arguments the boundary and the cell;
//!   * glue, gp, gin, gsq: DESC₀ with tag ⋆ S, then asc(A_j), E_j, p_j.
//! A term placed in a telescope moves under one more binder, so its
//! dangling bound variables are shifted (`sh`).

use crate::check::{Checker, MK};
use crate::syntax::*;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write;

type R<T> = Result<T, String>;

/// Negative controls that native rejects by a rule the Agda kernel does
/// not have (label suffix, reason). Claimed accepted in Agda.
/// Each pin is claimed `checks … ≡ true`, so it fails loudly once Agda
/// gains the rule and must then be removed.
const KNOWN_ACCEPTED: &[(&str, &str)] = &[
    // K-I33: Agda's freshness check for a companion's own variables
    // (freshC) is PR 1561; native rejects it for want of based sorts.
    ("27-inv-operations.ktt:40", "a self-mentioning companion: Agda's freshC is PR 1561 (K-I33)"),
];

pub struct KExport {
    defs: String,
    claims: String,
    heads: HashMap<(String, HeadId), String>,
    pub n_checks: usize,
    pub n_marks: usize,
    pub skipped: BTreeMap<String, usize>,
    pub skipped_items: Vec<(String, String)>,
    n: usize,
    /// shared nodes: (scope, term, shift, depth) ↦ name
    memo: HashMap<(usize, TmId, u32, u32), String>,
    n_nodes: usize,
    /// the generics of the initial-model bodies being exported (innermost
    /// last), to type a limit's Λ components that mention them
    binders: Vec<(Vec<VarId>, Vec<TmId>)>,
    open_memo: HashMap<TmId, bool>,
    n_claims: usize,
    /// negative controls claimed
    pub n_rejects: usize,
    /// (id, name, label) of the typing and the mark claims
    typing: Vec<(usize, String, String)>,
    markc: Vec<(usize, String, String)>,
}

pub struct Cx<'a> {
    map: &'a HashMap<VarId, u32>,
    prefix: String,
    /// the check's variables and its number (0: closed terms only)
    vs: Vec<VarId>,
    scope: usize,
}

impl KExport {
    pub fn new() -> KExport {
        KExport {
            defs: String::new(),
            claims: String::new(),
            heads: HashMap::new(),
            n_checks: 0,
            n_marks: 0,
            skipped: BTreeMap::new(),
            skipped_items: vec![],
            n: 0,
            memo: HashMap::new(),
            n_nodes: 0,
            binders: Vec::new(),
            open_memo: HashMap::new(),
            n_claims: 0,
            n_rejects: 0,
            typing: vec![],
            markc: vec![],
        }
    }

    fn skip(&mut self, label: &str, why: String) {
        *self.skipped.entry(why.clone()).or_default() += 1;
        self.skipped_items.push((label.to_string(), why));
    }

    // ---------------------------------------------------------------
    // Pure syntax (coherence heads, BREP diagrams): CaTTExp.Pure for
    // diagrams, the kernel's syntax for heads.

    fn p_tm(&mut self, ck: &mut Checker, t: TmId) -> R<String> {
        match ck.st.tmd(t).clone() {
            Tm::Lvl(i) => Ok(format!("(P.var {})", i)),
            Tm::Coh(h, args) => {
                let hd = ck.st.heads.get(h).clone();
                let es = ck.st.ctxs.get(hd.ctx).clone();
                let mut ctx = String::from("P.ε");
                for e in &es {
                    if !e.marks.is_empty() {
                        return Err("a marked coherence context inside a diagram".into());
                    }
                    let a = self.p_ty(ck, e.ty)?;
                    ctx = format!("({} P.▸ {})", ctx, a);
                }
                let a = self.p_ty(ck, hd.ty)?;
                let mut s = String::from("P.⟨⟩");
                for x in args {
                    let y = self.p_tm(ck, x)?;
                    s = format!("({} P.,ₛ {})", s, y);
                }
                Ok(format!("(P.coh {} {} {})", ctx, a, s))
            }
            _ => Err("a diagram mentions a non-pure term".into()),
        }
    }

    fn p_ty(&mut self, ck: &mut Checker, a: TyId) -> R<String> {
        match ck.st.tyv(a) {
            Ty::Star => Ok("P.⋆".into()),
            Ty::Arr(b, t, u) => Ok(format!("(P.arr {} {} {})", self.p_ty(ck, b)?, self.p_tm(ck, t)?, self.p_tm(ck, u)?)),
            Ty::Multi(..) => Err("multimap type in a diagram".into()),
        }
    }

    fn marks(m: &Marks) -> R<String> {
        let mut v = vec![];
        if m.inv { v.push("minv".to_string()); }
        if m.ps { v.push("mps".to_string()); }
        if let Some(k) = m.grpd { v.push(format!("mgrpd {}", k)); }
        if m.trunc.is_some() {
            return Err("a trunc n mark (truncation is defined, S74: not a kernel mark)".into());
        }
        if m.linv.is_some() {
            return Err("a linv_p mark (no linv in the Agda mark syntax)".into());
        }
        v.push("[]".into());
        Ok(v.join(" ∷ "))
    }

    /// A coherence head, as a closed `coh Θ A`, named once per file.
    fn head(&mut self, ck: &mut Checker, prefix: &str, h: HeadId) -> R<String> {
        if let Some(n) = self.heads.get(&(prefix.to_string(), h)) {
            return Ok(n.clone());
        }
        let hd = ck.st.heads.get(h).clone();
        let es = ck.st.ctxs.get(hd.ctx).clone();
        let empty = HashMap::new();
        let cx = Cx { map: &empty, prefix: prefix.to_string(), vs: vec![], scope: 0 };
        let mut ctx = String::from("ε");
        for e in &es {
            let a = self.ty(ck, &cx, e.ty, 0, 0)?;
            ctx = format!("({} ▸[ {} ] {})", ctx, Self::marks(&e.marks)?, a);
        }
        let ty = self.ty(ck, &cx, hd.ty, 0, 0)?;
        let n = format!("{}h{}", prefix, h);
        let label = ck.st.head_names.get(&h).cloned().unwrap_or_default();
        writeln!(self.defs, "-- head {label}\n{n}-Θ : Ctx\n{n}-Θ = {ctx}\n{n}-A : Ty\n{n}-A = {ty}\n").unwrap();
        self.heads.insert((prefix.to_string(), h), n.clone());
        Ok(n)
    }

    // ---------------------------------------------------------------
    // Terms. `sh` is added to every bound variable that points out of
    // the term (index ≥ `loc`, the binders entered so far).

    fn ty(&mut self, ck: &mut Checker, cx: &Cx, a: TyId, sh: u32, loc: u32) -> R<String> {
        match ck.st.tyv(a) {
            Ty::Star => Ok("⋆".into()),
            Ty::Arr(b, t, u) => Ok(format!(
                "(arr {} {} {})",
                self.ty(ck, cx, b, sh, loc)?,
                self.tm(ck, cx, t, sh, loc)?,
                self.tm(ck, cx, u, sh, loc)?
            )),
            // S1′: (X₁ … Xₙ ▸ Z) is read as ⟪X₁ … Xₙ⟫ → Z (BrepGB)
            Ty::Multi(xs, z) => {
                let l = self.lst(ck, cx, &xs, sh, loc)?;
                let z = self.tm(ck, cx, z, sh, loc)?;
                Ok(format!("(arr ⋆ {l} {z})"))
            }
        }
    }

    /// The boundary terms of a type, objects first; a multimap base
    /// (X₁ … Xₙ ▸ Z) contributes ⟪X₁ … Xₙ⟫ and Z (S1′).
    fn sphere(&mut self, ck: &mut Checker, cx: &Cx, a: TyId, sh: u32, loc: u32) -> R<Vec<String>> {
        match ck.st.tyv(a) {
            Ty::Star => Ok(vec![]),
            Ty::Arr(b, s, t) => {
                let mut v = self.sphere(ck, cx, b, sh, loc)?;
                v.push(self.tm(ck, cx, s, sh, loc)?);
                v.push(self.tm(ck, cx, t, sh, loc)?);
                Ok(v)
            }
            Ty::Multi(xs, z) => Ok(vec![self.lst(ck, cx, &xs, sh, loc)?, self.tm(ck, cx, z, sh, loc)?]),
        }
    }

    /// ⟪S₁ … S_k⟫ (BrepMM's lstT: a single object is itself).
    fn lst(&mut self, ck: &mut Checker, cx: &Cx, xs: &[TmId], sh: u32, loc: u32) -> R<String> {
        let ss: Vec<String> = xs.iter().map(|&x| self.tm(ck, cx, x, sh, loc)).collect::<R<_>>()?;
        Ok(Self::lst_s(&ss))
    }

    fn lst_s(ss: &[String]) -> String {
        if ss.len() == 1 {
            return ss[0].clone();
        }
        format!("(bnd (kl {}) 0 ε {})", ss.len(), Self::sub_s(ss))
    }

    fn sub_s(ss: &[String]) -> String {
        let mut s = String::from("⟨⟩");
        for y in ss {
            s = format!("({} ,ₛ {})", s, y);
        }
        s
    }

    /// The operation parts (inputs, output) of a map or multimap type.
    fn op_parts(ck: &mut Checker, ty: TyId) -> Option<(Vec<TmId>, TmId)> {
        match ck.st.tyv(ty) {
            Ty::Multi(xs, z) => Some((xs, z)),
            Ty::Arr(a, x, z) if a == ck.st.star => Some((vec![x], z)),
            _ => None,
        }
    }

    fn shape(row_left: bool) -> &'static str {
        if row_left { "((1 , 0) ∷ [])" } else { "((0 , 1) ∷ [])" }
    }

    /// TθH a c: the entry tags of A\C and C/A (L- or R-tag a, T-tag c),
    /// at depth sh + 1.
    fn tel_h(&mut self, ck: &mut Checker, cx: &Cx, a: TmId, c: TmId, sh: u32, loc: u32) -> R<String> {
        let star = ck.st.star;
        let ta = self.tag(ck, cx, star, a, Self::deeper(sh, loc)?, 0)?;
        let tc = self.tag(ck, cx, star, c, Self::deeper(sh, loc)?, 0)?;
        Ok(format!("((ε ▸ {ta}) ▸ {tc})"))
    }

    /// TθW W: (X : ⋆, m : W → X) ▸ tag ⋆ X, W given at depth sh + 1.
    fn tel_w(w: &str) -> String {
        format!("(((ε ▸ ⋆) ▸ (arr ⋆ {w} (bvar 0 0))) ▸ (arr ⋆ (bvar 0 0) (bvar 0 0)))")
    }

    /// Chapter 8's formers as BrepMM terms (S1′; the translation of
    /// CaTTExp.Binder.BrepGB, with ⊤ for the unit as the native checker
    /// has it).
    fn mm_tm(&mut self, ck: &mut Checker, cx: &Cx, k: Mm, a: &[TmId], sh: u32, loc: u32) -> R<String> {
        let star = ck.st.star;
        match k {
            Mm::Tensor => {
                let w = self.lst(ck, cx, a, Self::deeper(sh, loc)?, 0)?;
                Ok(Self::bnd("kAll", "pt", 0, &Self::tel_w(&w), "⟨⟩"))
            }
            Mm::LRes | Mm::RRes => {
                // A\C: args [A, C]; C/A: args [C, A]
                let (aa, cc) = if k == Mm::LRes { (a[0], a[1]) } else { (a[1], a[0]) };
                let tel = self.tel_h(ck, cx, aa, cc, sh, loc)?;
                Ok(format!("(bnd (kr rAll {} 0) 0 {tel} ⟨⟩)", Self::shape(k == Mm::LRes)))
            }
            Mm::EvL | Mm::EvR => {
                let tel = self.tel_h(ck, cx, a[0], a[1], sh, loc)?;
                Ok(format!("(bnd (kr rLeg {} 0) 0 {tel} ⟨⟩)", Self::shape(k == Mm::EvL)))
            }
            Mm::Pair => {
                let w = self.lst(ck, cx, a, Self::deeper(sh, loc)?, 0)?;
                let tel = format!("(({} ▸ (arr ⋆ {w} {w})) ▸ (arr (arr ⋆ {w} (bvar 0 0)) (bvar 0 1) (bvar 0 1)))", Self::tel_w(&w));
                Ok(Self::bnd("kLam", "pt", 0, &tel, "⟨⟩"))
            }
            Mm::Tt => {
                // ⟪⟫ → ⊤: Λ into lim_ε with no components
                let w = Self::lst_s(&[]);
                Ok(Self::bnd("kLam", "P.ε", 0, &format!("(ε ▸ (arr ⋆ {w} {w}))"), "⟨⟩"))
            }
            Mm::Comp => self.mcomp(ck, cx, a, sh, loc),
            Mm::Lst => self.lst(ck, cx, a, sh, loc),
            Mm::TrW(_, _) => Err("a truncation witness atom (fill_w/ctr_w of a derived trunc n: no Agda kernel term, K-I15)".into()),
            Mm::CutC(row) | Mm::CutE(row) => {
                let cut = matches!(k, Mm::CutC(_));
                let b = a[0];
                // a cut inside an initial model's body (a colimit source's
                // action at an operation source mentioning its own sort)
                let tb = self.infer_body(ck, b, "a cut")?;
                let (ins, z) = Self::op_parts(ck, tb).ok_or("a cut's ball is not an operation")?;
                let n = ins.len();
                match row {
                    Row::L | Row::R => {
                        let left = row == Row::L;
                        let (aa, phi): (TmId, Vec<TmId>) =
                            if left { (ins[0], ins[1..].to_vec()) } else { (ins[n - 1], ins[..n - 1].to_vec()) };
                        let mut tel = self.tel_h(ck, cx, aa, z, sh, loc)?;
                        for &x in &phi {
                            let t = self.tag(ck, cx, star, x, Self::deeper(sh, loc)?, 0)?;
                            tel = format!("({tel} ▸ {t})");
                        }
                        let src = self.lst(ck, cx, &ins, Self::deeper(sh, loc)?, 0)?;
                        let zs = self.tm(ck, cx, z, Self::deeper(sh, loc)?, 0)?;
                        let bs = self.tm(ck, cx, b, Self::deeper(sh, loc)?, 0)?;
                        tel = format!("({tel} ▸ (arr (arr ⋆ {src} {zs}) {bs} {bs}))");
                        let rk = if cut { "rLam" } else { "rBeta" };
                        Ok(format!("(bnd (kr {rk} {} {}) 0 {tel} ⟨⟩)", Self::shape(left), phi.len()))
                    }
                    Row::Pair(0) if n == 2 => {
                        let w = self.lst(ck, cx, &ins, Self::deeper(sh, loc)?, 0)?;
                        let zs = self.tm(ck, cx, z, sh, loc)?;
                        let bs = self.tm(ck, cx, b, sh, loc)?;
                        let args = Self::sub_s(&[zs, bs]);
                        if cut {
                            Ok(Self::bnd("kLeg", "pt", 0, &Self::tel_w(&w), &args))
                        } else {
                            let tel = format!("(({} ▸ (arr ⋆ {w} {w})) ▸ (arr (arr ⋆ {w} (bvar 0 0)) (bvar 0 1) (bvar 0 1)))", Self::tel_w(&w));
                            Ok(Self::bnd("kBeta", "pt", 0, &tel, &args))
                        }
                    }
                    // any other slot: CaTTExp.Kernel's cut-row formers (kc), args
                    // the inputs of b, then Z and b (S77(h), seam K-I10)
                    Row::Pair(i) | Row::Unit(i) => {
                        let i = i as usize;
                        let pair = matches!(row, Row::Pair(_));
                        let (a_n, b_n) = if pair { (i, n - i - 2) } else { (i, n - i) };
                        let kind = match (pair, cut) {
                            (true, true) => "cPair",
                            (true, false) => "cPairE",
                            (false, true) => "cUnit",
                            (false, false) => "cUnitE",
                        };
                        let mut args: Vec<String> = ins.iter().map(|&x| self.tm(ck, cx, x, sh, loc)).collect::<R<_>>()?;
                        args.push(self.tm(ck, cx, z, sh, loc)?);
                        args.push(self.tm(ck, cx, b, sh, loc)?);
                        Ok(format!("(bnd (kc {kind} {a_n} {b_n}) 0 ε {})", Self::sub_s(&args)))
                    }
                }
            }
            _ => unreachable!(),
        }
    }

    /// The type of a term that may sit inside an initial model's Λ body
    /// (dangling bvars of that one binder): opened at the body's generics,
    /// inferred, and closed again. Deeper nesting is not exported.
    fn infer_body(&mut self, ck: &mut Checker, x: TmId, what: &str) -> R<TyId> {
        if !ck.st.has_dangling_bvar(x) {
            return ck.infer(x);
        }
        let (gens, gt) = self.binders.last().cloned().ok_or_else(|| format!("{what} under a binder other than an initial model's body (its type is not computed here)"))?;
        let opened = ck.st.open_tm(x, &gt);
        if ck.st.has_dangling_bvar(opened) {
            return Err(format!("{what} under nested binders (its type is not computed here)"));
        }
        let ty = ck.infer(opened)?;
        Ok(ck.st.close_ty(ty, &gens))
    }

    /// Planar substitution f ∘ (g₁, …, gₙ), as one-slot actions left to
    /// right: ⟪L, g_j, R⟫ ; – at each slot whose argument is not an
    /// identity (BrepGB's f ∘ (1_L, g, 1_R) ↦ ⟪L, g, R⟫ ; f, iterated).
    fn mcomp(&mut self, ck: &mut Checker, cx: &Cx, a: &[TmId], sh: u32, loc: u32) -> R<String> {
        let id0 = ck.canon["id0"];
        let mut parts = vec![];
        for &x in a {
            let t = self.infer_body(ck, x, "a planar substitution")?;
            parts.push(Self::op_parts(ck, t).ok_or("the slot action on cells (BrepMM: not encoded)")?);
        }
        let (fins, z) = parts[0].clone();
        let zs = self.tm(ck, cx, z, sh, loc)?;
        let mut cur = self.tm(ck, cx, a[0], sh, loc)?;
        let mut done: Vec<String> = vec![];
        for j in 1..a.len() {
            let g = a[j];
            let (gins, gout) = parts[j].clone();
            let is_id = matches!(ck.st.tmd(g), Tm::Coh(h, _) if *h == id0);
            if is_id {
                done.push(self.tm(ck, cx, gout, sh, loc)?);
                continue;
            }
            let l = done.clone();
            let phi: Vec<String> = gins.iter().map(|&x| self.tm(ck, cx, x, sh, loc)).collect::<R<_>>()?;
            let s = self.tm(ck, cx, gout, sh, loc)?;
            let r: Vec<String> = fins[j..].iter().map(|&x| self.tm(ck, cx, x, sh, loc)).collect::<R<_>>()?;
            let gs = self.tm(ck, cx, g, sh, loc)?;
            let act = if l.is_empty() && r.is_empty() {
                gs
            } else {
                let mut all = l.clone();
                all.extend(phi.iter().cloned());
                all.push(s.clone());
                all.extend(r.iter().cloned());
                all.push(gs);
                format!("(bnd (ka {} {} {}) 0 ε {})", l.len(), phi.len(), r.len(), Self::sub_s(&all))
            };
            let mut src = l.clone();
            src.extend(phi.iter().cloned());
            src.extend(r.iter().cloned());
            let mut tgt = l.clone();
            tgt.push(s);
            tgt.extend(r.iter().cloned());
            cur = format!("(MMC.comp {act} (arr ⋆ {} {}) {zs} {cur})", Self::lst_s(&src), Self::lst_s(&tgt));
            done.extend(phi);
        }
        Ok(cur)
    }

    fn sub(&mut self, ck: &mut Checker, cx: &Cx, ts: &[TmId], sh: u32, loc: u32) -> R<String> {
        let mut s = String::from("⟨⟩");
        for &x in ts {
            let y = self.tm(ck, cx, x, sh, loc)?;
            s = format!("({} ,ₛ {})", s, y);
        }
        Ok(s)
    }

    fn tag(&mut self, ck: &mut Checker, cx: &Cx, a: TyId, t: TmId, sh: u32, loc: u32) -> R<String> {
        let a = self.ty(ck, cx, a, sh, loc)?;
        let t = self.tm(ck, cx, t, sh, loc)?;
        Ok(format!("(arr {a} {t} {t})"))
    }

    /// BREP's (former's) diagram and the telescope Tθ (Δ ⧺ θ-tags) of a
    /// BREP object, the telescope at depth loc + 1.
    fn brep_tel(&mut self, ck: &mut Checker, cx: &Cx, b: BrepId, sh: u32, loc: u32) -> R<(String, String, usize)> {
        // a closed object's telescope mentions only its own variables
        let obj = ck.st.tm(Tm::Obj(b));
        let (sh, loc) = if ck.st.has_dangling_bvar(obj) { (sh, loc) } else { (0, 0) };
        match ck.st.breps.get(b).clone() {
            Brep::Mu(es) => {
                let mut tel = String::from("ε");
                for e in &es {
                    // a source built from the sorts by finite limits,
                    // colimits, ⊗ and cotensors is Agda BREP's `srcK`
                    // (K-I16, S77(m))
                    let a = self.ty(ck, cx, e.ty, sh, loc + 1)?;
                    tel = format!("({} ▸[ {} ] {})", tel, Self::marks(&e.marks)?, a);
                }
                tel = format!("({} ▸ arr ⋆ (bvar 0 0) (bvar 0 0))", tel);
                Ok(("pt".into(), tel, es.len()))
            }
            Brep::Lim(c, th) => {
                let es = ck.st.ctxs.get(c).clone();
                let mut theta = String::from("P.ε");
                // a pseudo limit (S77(d)): inv on arrows only, over a
                // diagram of dimension ≤ 1 (CaTTExp.Binder.BrepPseudo)
                let marked = es.iter().any(|e| !e.marks.is_empty());
                for e in &es {
                    if !e.marks.is_empty() {
                        let m = &e.marks;
                        let only_inv = m.inv && !m.ps && m.grpd.is_none() && m.trunc.is_none() && m.linv.is_none();
                        let arrow = matches!(ck.st.tyv(e.ty), Ty::Arr(a, _, _) if a == ck.st.star);
                        if !only_inv || !arrow {
                            return Err("a pseudo limit marked other than inv on an arrow".into());
                        }
                    }
                    if marked && !matches!(ck.st.tyv(e.ty), Ty::Star) && !matches!(ck.st.tyv(e.ty), Ty::Arr(a, _, _) if a == ck.st.star) {
                        return Err("a pseudo limit over a diagram of dimension ≥ 2 (BrepPseudo is at dimension ≤ 1)".into());
                    }
                    // Agda's limit cones (LimHeadsExamples.coneShape) cover
                    // globular bases only; a cell with a composite boundary
                    // needs the polarity reading of spec §4.4
                    let mut ty = e.ty;
                    while let Ty::Arr(b, t, u) = ck.st.tyv(ty) {
                        if !matches!(ck.st.tmd(t), Tm::Lvl(_)) || !matches!(ck.st.tmd(u), Tm::Lvl(_)) {
                            return Err("a polarity diagram (a cell with a composite boundary; Agda's cone shape is globular only)".into());
                        }
                        ty = b;
                    }
                    let a = self.p_ty(ck, e.ty)?;
                    theta = format!("({} P.▸ {})", theta, a);
                }
                let mut tel = String::from("ε");
                for (i, e) in es.iter().enumerate() {
                    let a = ck.st.inst_ty(e.ty, &th);
                    let tg = self.tag(ck, cx, a, th[i], Self::deeper(sh, loc)?, 0)?;
                    tel = format!("({} ▸ {})", tel, tg);
                }
                Ok((theta, tel, 0))
            }
        }
    }

    /// FULL's and SUB's formers (CaTTExp.Kernel's kf, ks; ledger S77(i)).
    fn cm_tm(&mut self, ck: &mut Checker, cx: &Cx, t: TmId, k: Cmp, a: &[TmId]) -> R<String> {
        if ck.st.has_dangling_bvar(t) {
            return Err("a FULL/SUB comprehension under a binder (its type is not computed here)".into());
        }
        match k {
            Cmp::Full(_) | Cmp::Sub(..) => {
                let (tel, sub) = self.cm_tel(ck, cx, t)?;
                Ok(match sub {
                    None => format!("(bnd (kf Fu.kFull) 0 {tel} ⟨⟩)"),
                    Some(n) => format!("(bnd (ks Su.sSub) {n} {tel} ⟨⟩)"),
                })
            }
            Cmp::Iota => {
                let (tel, sub) = self.cm_tel(ck, cx, a[0])?;
                Ok(match sub {
                    None => format!("(bnd (kf Fu.kIota) 0 {tel} ⟨⟩)"),
                    Some(n) => format!("(bnd (ks Su.sIota) {n} {tel} ⟨⟩)"),
                })
            }
            Cmp::Lift | Cmp::LiftE => Err("a FULL/SUB lift (S83; the Agda Binder/Full lift is not in CaTTExp.Kernel's signature yet)".into()),
            Cmp::Uni | Cmp::Eps(_) | Cmp::Eta(_) => {
                let (tel, sub) = self.cm_tel(ck, cx, a[0])?;
                let h = a[1];
                let bty = ck.infer(h)?;
                // W: the source of the maps at the base of h's type
                let mut base = bty;
                let w = loop {
                    match ck.st.tyv(base) {
                        Ty::Arr(b, x, _) if b == ck.st.star => break x,
                        Ty::Arr(b, _, _) => base = b,
                        _ => return Err("internal: a FULL/SUB argument that is not a map or cell".into()),
                    }
                };
                let ws = self.tm(ck, cx, w, 0, 0)?;
                let bs = self.ty(ck, cx, bty, 0, 0)?;
                let hs = self.tm(ck, cx, h, 0, 0)?;
                let (fk, sk) = match k {
                    Cmp::Uni => ("Fu.kIntro", "Su.sIntro"),
                    Cmp::Eps(false) => ("Fu.kEps", "Su.sEps"),
                    Cmp::Eps(true) => ("Fu.kEpsI", "Su.sEpsI"),
                    Cmp::Eta(false) => ("Fu.kEta", "Su.sEta"),
                    _ => ("Fu.kEtaI", "Su.sEtaI"),
                };
                let eta = matches!(k, Cmp::Eta(_));
                // FULL has no primitive ε⁻, η, η⁻ in the Agda kernel (ledger
                // S83): η_f is the derived lift of ε (Kernel.fullEtaK, at
                // maps), and the inverses are (DES)'s, which this export
                // does not build.
                if sub.is_none() && matches!(k, Cmp::Eps(true) | Cmp::Eta(true)) {
                    return Err("FULL's ε⁻/η⁻ are (DES)'s in the Agda kernel (S83), not exported".into());
                }
                if sub.is_none() && eta && !matches!(ck.st.tyv(bty), Ty::Arr(b, _, _) if b == ck.st.star) {
                    return Err("FULL's η on cells is not encoded in the Agda kernel (S83)".into());
                }
                Ok(match (sub, eta) {
                    (None, false) => format!("(fullIntroK {fk} {tel} {ws} {bs} {hs})"),
                    (None, true) => format!("(fullEtaK {tel} {ws} {hs})"),
                    (Some(n), false) => format!("(subIntroK {sk} {n} {tel} {ws} {hs})"),
                    (Some(n), true) => format!("(subEtaK {sk} {n} {tel} {ws} {bs} {hs})"),
                })
            }
        }
    }

    /// The base telescope of a Full or Sub object, and SUB's level count.
    fn cm_tel(&mut self, ck: &mut Checker, cx: &Cx, f: TmId) -> R<(String, Option<u8>)> {
        match ck.st.tmd(f).clone() {
            Tm::Cm(Cmp::Full(_), _, _) => Ok((self.full_tel(ck, cx, f)?, None)),
            Tm::Cm(Cmp::Sub(n, ms, tail), a, _) => {
                if ck.st.has_dangling_bvar(f) {
                    return Err("a FULL/SUB comprehension under a binder (its type is not computed here)".into());
                }
                // SUB's base telescope (CaTTExp.Binder.Sub): tag ⋆ ⊤, tag ⋆ L,
                // ms_j on tag ⋆ ⊤ (j = 1 … n), then the tail τ on tag ⋆ L
                let ts = "(bnd (kb (brep kAll P.ε)) 0 ε ⟨⟩)";
                let ls = self.tm(ck, cx, a[0], 0, 0)?;
                let mut tel = format!("((ε ▸ (arr ⋆ {ts} {ts})) ▸ (arr ⋆ {ls} {ls}))");
                let m = Self::marks(&ms)?;
                for _ in 0..n {
                    tel = format!("({tel} ▸[ {m} ] (arr ⋆ {ts} {ts}))");
                }
                let tau = if tail { "minv ∷ []" } else { "[]" };
                tel = format!("({tel} ▸[ {tau} ] (arr ⋆ {ls} {ls}))");
                Ok((tel, Some(n)))
            }
            _ => Err("a FULL/SUB former whose object is not a Full or Sub term".into()),
        }
    }

    /// FULL's base telescope (CaTTExp.Binder.Full's base4): tag ⋆ ⊤,
    /// tag ⋆ L, x : ⊤ → L, and the property c(x) with its marks as the
    /// tag of its type; x is the telescope's entry 2.
    fn full_tel(&mut self, ck: &mut Checker, cx: &Cx, f: TmId) -> R<String> {
        if ck.st.has_dangling_bvar(f) {
            return Err("a FULL/SUB comprehension under a binder (its type is not computed here)".into());
        }
        let (l, ms, c) = match ck.st.tmd(f).clone() {
            Tm::Cm(Cmp::Full(ms), a, Some(c)) => (a[0], ms, c),
            _ => return Err("internal: not a Full object".into()),
        };
        let top = ck.top_obj();
        let xt = ck.map_ty(top, l);
        let xv = ck.st.fresh_var("x", xt, Marks::default());
        let x = ck.st.var(xv);
        let co = ck.st.open_tm(c, &[x]);
        let a = ck.infer(co)?;
        let a = ck.st.close_ty(a, &[xv]);
        // x is BVar(d, 0) in Full's body; the telescope's entry 2
        let mut memo = HashMap::new();
        let c2 = ck.st.map_tm(c, 0, &mut |st, n, d| if let Tm::BVar(k, 0) = n { if *k == d { Some(st.tm(Tm::BVar(d, 2))) } else { None } } else { None }, &mut memo);
        let mut memo = HashMap::new();
        let a2 = ck.st.map_ty(a, 0, &mut |st, n, d| if let Tm::BVar(k, 0) = n { if *k == d { Some(st.tm(Tm::BVar(d, 2))) } else { None } } else { None }, &mut memo);
        let ts = "(bnd (kb (brep kAll P.ε)) 0 ε ⟨⟩)";
        let ls = self.tm(ck, cx, l, 0, 0)?;
        let cs = self.tm(ck, cx, c2, 0, 0)?;
        let as_ = self.ty(ck, cx, a2, 0, 0)?;
        let m = Self::marks(&ms)?;
        Ok(format!("((((ε ▸ (arr ⋆ {ts} {ts})) ▸ (arr ⋆ {ls} {ls})) ▸ (arr ⋆ {ts} {ls})) ▸[ {m} ] (arr {as_} {cs} {cs}))"))
    }

    /// The shift for an Agda binder that the native term does not have
    /// (a limit's or Λ's telescope, BrepMM's, DESC₀'s): native depth e is
    /// exported as e (e < loc) or e + sh (e ≥ loc), and one binder deeper
    /// every native bvar is one more: (sh, loc) becomes (sh + 1, 0) when
    /// loc = 0, and (1, 0) when sh = 0. Both nonzero would need a shift
    /// per depth, which no supported term needs.
    fn deeper(sh: u32, loc: u32) -> R<u32> {
        if loc == 0 {
            Ok(sh + 1)
        } else if sh == 0 {
            Ok(1)
        } else {
            Err("a term under an Agda-only binder inside a shifted native binder (no export)".into())
        }
    }

    fn bnd(kind: &str, theta: &str, y: u32, tel: &str, args: &str) -> String {
        format!("(bnd (kb (brep {kind} {theta})) {y} {tel} {args})")
    }

    /// The marked entries of a limit's diagram (a pseudo limit, S77(d)),
    /// or None for a lax limit or an initial model.
    fn pseudo_ms(ck: &Checker, b: BrepId) -> Option<Vec<usize>> {
        match ck.st.breps.get(b) {
            Brep::Lim(c, _) => {
                let ms: Vec<usize> = ck.st.ctxs.get(*c).iter().enumerate().filter(|(_, e)| e.marks.inv).map(|(j, _)| j).collect();
                if ms.is_empty() { None } else { Some(ms) }
            }
            _ => None,
        }
    }

    /// A BREP occurrence over b's diagram: CaTTExp.Kernel's kb, or kp
    /// at a pseudo limit.
    fn bndb(ck: &Checker, b: BrepId, kind: &str, theta: &str, y: u32, tel: &str, args: &str) -> String {
        match Self::pseudo_ms(ck, b) {
            None => Self::bnd(kind, theta, y, tel, args),
            Some(ms) => {
                let l: Vec<String> = ms.iter().map(|j| j.to_string()).chain(std::iter::once("[]".to_string())).collect();
                format!("(bnd (kp ({}) (brep {kind} {theta})) {y} {tel} {args})", l.join(" ∷ "))
            }
        }
    }

    /// Λ's components at a pseudo limit: the unmarked ones (telescope
    /// tags) and the marked ones (arguments, BrepPseudo).
    fn split_comps(ck: &Checker, b: BrepId, c: &[TmId]) -> (Vec<TmId>, Vec<TmId>) {
        match Self::pseudo_ms(ck, b) {
            None => (c.to_vec(), vec![]),
            Some(ms) => {
                let (mut u, mut m) = (vec![], vec![]);
                for (j, &x) in c.iter().enumerate() {
                    if ms.contains(&j) { m.push(x) } else { u.push(x) }
                }
                (u, m)
            }
        }
    }

    /// A term, as a shared top-level node when it is not a variable.
    pub fn tm(&mut self, ck: &mut Checker, cx: &Cx, t: TmId, sh: u32, loc: u32) -> R<String> {
        if matches!(ck.st.tmd(t), Tm::Var(_) | Tm::Lvl(_) | Tm::BVar(..)) {
            return self.tm_raw(ck, cx, t, sh, loc);
        }
        // a term with no free bound variables exports the same at any
        // depth
        let (sh, loc) = if ck.st.has_dangling_bvar(t) { (sh, loc) } else { (0, 0) };
        let open = match self.open_memo.get(&t) {
            Some(&b) => b,
            None => {
                let mut found = false;
                let mut memo = HashMap::new();
                ck.st.map_tm(t, 0, &mut |_, n, _| {
                    if let Tm::Var(_) = n {
                        found = true;
                    }
                    None
                }, &mut memo);
                self.open_memo.insert(t, found);
                found
            }
        };
        let scope = if open { cx.scope } else { 0 };
        let key = (scope, t, sh, loc);
        if let Some(n) = self.memo.get(&key) {
            return Ok(n.clone());
        }
        let body = self.tm_raw(ck, cx, t, sh, loc)?;
        let n = format!("{}n{}", cx.prefix, self.n_nodes);
        self.n_nodes += 1;
        writeln!(self.defs, "{n} : Tm\n{n} = {body}").unwrap();
        self.memo.insert(key, n.clone());
        Ok(n)
    }

    fn tm_raw(&mut self, ck: &mut Checker, cx: &Cx, t: TmId, sh: u32, loc: u32) -> R<String> {
        match ck.st.tmd(t).clone() {
            Tm::Var(v) => cx.map.get(&v).map(|i| format!("(var {})", i)).ok_or_else(|| "a free variable outside the check's context".to_string()),
            Tm::Lvl(i) => Ok(format!("(var {})", i)),
            Tm::BVar(e, j) => Ok(format!("(bvar {} {})", if e >= loc { e + sh } else { e }, j)),
            Tm::Coh(h, args) => {
                if ck.slot_heads.contains(&h) {
                    return Err("a (SLOT-coh) head (Agda's pc is not in CaTTExp.Kernel's signature yet)".into());
                }
                let n = self.head(ck, &cx.prefix, h)?;
                let s = self.sub(ck, cx, &args, sh, loc)?;
                Ok(format!("(coh {n}-Θ {n}-A {s})"))
            }
            Tm::Ev(..) => Err("evidence (S85: no evidence layer in CaTTExp.Kernel yet)".into()),
            Tm::Des(k, x) => {
                if ck.st.has_dangling_bvar(x) {
                    return Err("a destructor under a binder (its type is not computed here)".into());
                }
                let tx = ck.infer(x)?;
                let n = ck.st.ty_dim(tx);
                let mut args = self.sphere(ck, cx, tx, sh, loc)?;
                args.push(self.tm(ck, cx, x, sh, loc)?);
                let k = match k {
                    DesKind::L => "linvK",
                    DesKind::R => "rinvK",
                    DesKind::Lam => "unitLK",
                    DesKind::Rho => "unitRK",
                };
                let s = Self::sub_s(&args);
                Ok(format!("(bnd (kd (des {k} {n})) 0 ε {s})"))
            }
            Tm::Obj(b) => {
                let (theta, tel, _) = self.brep_tel(ck, cx, b, sh, loc)?;
                Ok(Self::bndb(ck, b, "kAll", &theta, 0, &tel, "⟨⟩"))
            }
            Tm::Pi(b, m, g) => {
                let (theta, tel, _) = self.brep_tel(ck, cx, b, sh, loc)?;
                let s = self.sub(ck, cx, &m, sh, loc)?;
                Ok(Self::bndb(ck, b, "kLeg", &theta, g, &tel, &s))
            }
            Tm::Lam(b, w, c) => {
                // DESC₀'s comparison E_j → glue ×_S A_j into the pseudo
                // pullback is inv by DESC₀; the Agda kernel has no clause
                // for it (ledger S77(d))
                if let Some(Tm::MM(Mm::Gin(j), args)) = c.first().map(|x| ck.st.tmd(*x).clone()) {
                    if ck.desc_comparison(&args, j as usize).ok() == Some(t) {
                        return Err("DESC₀'s comparison into the pseudo pullback (inv by DESC₀: no Agda mark clause, S77(d))".into());
                    }
                }
                let (u, m) = Self::split_comps(ck, b, &c);
                let tel = self.body_tel(ck, cx, b, w, &u, false, sh, loc)?;
                let theta = self.brep_tel(ck, cx, b, sh, loc)?.0;
                let s = self.sub(ck, cx, &m, sh, loc)?;
                Ok(Self::bndb(ck, b, "kLam", &theta, 0, &tel, &s))
            }
            Tm::LamCU(..) | Tm::BetaCU(..) => Err("Λ on cells with arbitrary ends or its comparison (S83: derived η; Agda's Brep Λ on cells has cone ends only)".into()),
            Tm::LamC(b, w, c) => {
                if !matches!(ck.st.breps.get(b), Brep::Mu(_)) {
                    // Λ on cells over a limit (S77(e)): the two cones and
                    // the components, Brep's former kLamC
                    let (theta, _, _) = self.brep_tel(ck, cx, b, sh, loc)?;
                    if theta == "pt" {
                        return Err("Λ on cells over a one-object limit".into());
                    }
                    if Self::pseudo_ms(ck, b).is_some() {
                        return Err("Λ on cells over a pseudo limit (BrepPseudo gives maps only)".into());
                    }
                    let tel = self.body_tel(ck, cx, b, w, &c, false, sh, loc)?;
                    return Ok(Self::bnd("kLamC", &theta, 0, &tel, "⟨⟩"));
                }
                let tel = self.body_tel(ck, cx, b, w, &c, true, sh, loc)?;
                Ok(Self::bnd("kLam", "pt", 0, &tel, "⟨⟩"))
            }
            Tm::Beta(b, inv, m, w, c, g) => {
                let (theta, _, _) = self.brep_tel(ck, cx, b, sh, loc)?;
                if theta != "pt" {
                    // β over a limit (S77(e)): Λ's telescope, all bodies,
                    // the component as the binder's index (Brep `BetaLim`)
                    if !m.is_empty() {
                        return Err("β over a limit with a model argument".into());
                    }
                    let (u, mk) = Self::split_comps(ck, b, &c);
                    let tel = self.body_tel(ck, cx, b, w, &u, false, sh, loc)?;
                    let s = self.sub(ck, cx, &mk, sh, loc)?;
                    return Ok(Self::bndb(ck, b, if inv { "kBetaI" } else { "kBeta" }, &theta, g, &tel, &s));
                }
                let body: Vec<TmId> = if matches!(ck.st.breps.get(b), Brep::Mu(_)) { c.clone() } else { vec![c[g as usize]] };
                let tel = self.body_tel(ck, cx, b, w, &body, false, sh, loc)?;
                let s = self.sub(ck, cx, &m, sh, loc)?;
                Ok(Self::bnd(if inv { "kBetaI" } else { "kBeta" }, &theta, 0, &tel, &s))
            }
            Tm::BetaCL(b, inv, w, c, g) => {
                // β on cells over a limit at an object (S77(e)): Λ on
                // cells' telescope, the component as the index (Brep
                // `BetaCellLim`)
                let (theta, _, _) = self.brep_tel(ck, cx, b, sh, loc)?;
                if theta == "pt" {
                    return Err("β on cells over a one-object limit".into());
                }
                // S74(a′): at an arrow entry the native rule is K21's
                // 4-cell; its Agda half (BetaCellLim at arrows) is owned by
                // the integrated-kernel thread and not yet there
                if let Brep::Lim(ctx, _) = ck.st.breps.get(b).clone() {
                    let es = ck.st.ctxs.get(ctx).clone();
                    if let Some(e) = es.get(g as usize) {
                        if matches!(ck.st.tyd(e.ty), Ty::Arr(..)) {
                            return Err("β on cells at an arrow entry (S74(a′), K21: Agda half pending)".into());
                        }
                    }
                }
                if Self::pseudo_ms(ck, b).is_some() {
                    return Err("β on cells over a pseudo limit (BrepPseudo gives maps only)".into());
                }
                let tel = self.body_tel(ck, cx, b, w, &c, false, sh, loc)?;
                Ok(Self::bnd(if inv { "kBetaCI" } else { "kBetaC" }, &theta, g, &tel, "⟨⟩"))
            }
            Tm::Opq(..) => Err("an opaque head (S76: no opaque heads in the Agda kernel)".into()),
            Tm::BetaC(b, inv, m, w, gam) => {
                let tel = self.body_tel(ck, cx, b, w, &[gam], true, sh, loc)?;
                let s = self.sub(ck, cx, &m, sh, loc)?;
                Ok(Self::bnd(if inv { "kBetaI" } else { "kBeta" }, "pt", 0, &tel, &s))
            }
            Tm::Eta(b, inv, f) => {
                // η over a limit: Agda builds Λ of f's cone (Brep
                // `EtaLim`, seam K-I21)
                let (theta, tθ, _) = self.brep_tel(ck, cx, b, sh, loc)?;
                if ck.st.has_dangling_bvar(f) {
                    return Err("η under a binder (its type is not computed here)".into());
                }
                let tf = ck.infer(f)?;
                let star = ck.st.star;
                // S77(p): η of a multimap is η at the list apex ⟪W₁ … W_k⟫,
                // and the multimap type is read as ⟪W₁ … W_k⟫ → Z (S1′)
                let (w, fty) = match ck.st.tyv(tf) {
                    Ty::Arr(_, w, o) => (w, ck.st.arr(star, w, o)),
                    Ty::Multi(ins, _) if ins.len() != 1 => (ck.st.tm(Tm::MM(Mm::Lst, ins)), tf),
                    _ => return Err("η's argument is not a map".into()),
                };
                let wt = self.tag(ck, cx, star, w, Self::deeper(sh, loc)?, 0)?;
                let ft = self.tag(ck, cx, fty, f, Self::deeper(sh, loc)?, 0)?;
                let tel = format!("({tθ} ▸ {wt} ▸ {ft})");
                Ok(Self::bndb(ck, b, if inv { "kEtaI" } else { "kEta" }, &theta, 0, &tel, "⟨⟩"))
            }
            Tm::Cone(b, inv, sg, ta, h, cells) => {
                // the cone rule at a limit source: Agda builds the source
                // action (Brep `actTm`, seam K-I17)
                let (theta, tel, _) = self.brep_tel(ck, cx, b, sh, loc)?;
                if Self::pseudo_ms(ck, b).is_some() {
                    return Err("the cone rule at a pseudo limit".into());
                }
                let mut args = sg.clone();
                args.extend(ta.iter().copied());
                args.push(h);
                args.extend(cells.iter().copied());
                let s = self.sub(ck, cx, &args, sh, loc)?;
                Ok(Self::bnd(if inv { "kConeI" } else { "kCone" }, &theta, 0, &tel, &s))
            }
            // uniby/epsby carry their evidence in the slot; exporting them
            // without it would drop a premise (review of PR 1772)
            Tm::Cm(Cmp::Uni | Cmp::Eps(_), _, Some(_)) => Err("evidence (S85: no evidence layer in CaTTExp.Kernel yet)".into()),
            Tm::Cm(k, a, _) => self.cm_tm(ck, cx, t, k, &a),
            Tm::MM(k, a) => match k {
                Mm::Glue | Mm::Gp | Mm::Gin(_) | Mm::Gsq(_) => {
                    let tel = self.desc_tel(ck, cx, &a, sh, loc)?;
                    let f = match k {
                        Mm::Glue => "gGlue".to_string(),
                        Mm::Gp => "gGp".to_string(),
                        Mm::Gin(j) => format!("(gGin {})", j),
                        Mm::Gsq(j) => format!("(gGsq {})", j),
                        _ => unreachable!(),
                    };
                    Ok(format!("(bnd (kg {f}) 0 {tel} ⟨⟩)"))
                }
                _ => self.mm_tm(ck, cx, k, &a, sh, loc),
            },
        }
    }

    /// Λ's (and β's) telescope: Tθ ▸ tag ⋆ W ▸ body tags.
    fn body_tel(&mut self, ck: &mut Checker, cx: &Cx, b: BrepId, w: TmId, c: &[TmId], cell: bool, sh: u32, loc: u32) -> R<String> {
        let (_, tθ, _) = self.brep_tel(ck, cx, b, sh, loc)?;
        let star = ck.st.star;
        let wt = self.tag(ck, cx, star, w, Self::deeper(sh, loc)?, 0)?;
        let mut tel = format!("({tθ} ▸ {wt})");
        match ck.st.breps.get(b).clone() {
            Brep::Mu(_) => {
                if c.len() != 1 {
                    return Err("Λ over an initial model with other than one body".into());
                }
                let gens = ck.brep_gens.get(&b).cloned().ok_or("BREP object not checked")?;
                let gt = ck.gens_tm(b)?;
                let opened = ck.st.open_tm(c[0], &gt);
                if ck.st.has_dangling_bvar(opened) {
                    return Err("a body under nested binders (its type is not computed here)".into());
                }
                let ty = ck.infer(opened)?;
                if !cell && ck.st.ty_dim(ty) != 1 {
                    return Err("internal: a map body is not a map".into());
                }
                let ty = ck.st.close_ty(ty, &gens);
                self.binders.push((gens, gt));
                let bt = self.tag(ck, cx, ty, c[0], sh, loc + 1);
                self.binders.pop();
                let bt = bt?;
                tel = format!("({tel} ▸ {bt})");
            }
            Brep::Lim(..) => {
                for &x in c {
                    // a component inside an initial model's body (the
                    // action X × X → T × T in binary trees' node) is typed
                    // at that body's generics
                    let ty = if ck.st.has_dangling_bvar(x) {
                        let (gens, gt) = self.binders.last().cloned().ok_or("a cone component under a binder other than an initial model's body")?;
                        let opened = ck.st.open_tm(x, &gt);
                        if ck.st.has_dangling_bvar(opened) {
                            return Err("a cone component under nested binders (its type is not computed here)".into());
                        }
                        let ty = ck.infer(opened)?;
                        ck.st.close_ty(ty, &gens)
                    } else {
                        ck.infer(x)?
                    };
                    let bt = self.tag(ck, cx, ty, x, Self::deeper(sh, loc)?, 0)?;
                    tel = format!("({tel} ▸ {bt})");
                }
            }
        }
        Ok(tel)
    }

    /// DESC₀'s telescope: tag ⋆ S, then per piece tag ⋆ asc(A_j), tag ⋆ E_j,
    /// tag (E_j → A_j) p_j.
    fn desc_tel(&mut self, ck: &mut Checker, cx: &Cx, a: &[TmId], sh: u32, loc: u32) -> R<String> {
        let star = ck.st.star;
        let s = a[0];
        let st = self.tag(ck, cx, star, s, Self::deeper(sh, loc)?, 0)?;
        let mut tel = format!("(ε ▸ {st})");
        for j in 0..(a.len() - 1) / 2 {
            let (e, p) = (a[1 + 2 * j], a[2 + 2 * j]);
            if ck.st.has_dangling_bvar(p) {
                return Err("DESC₀ under a binder (its type is not computed here)".into());
            }
            let tp = ck.infer(p)?;
            let aj = match ck.st.tyv(tp) {
                Ty::Arr(_, _, aj) => aj,
                _ => return Err("DESC₀: a piece is not a map".into()),
            };
            let ajs = self.tm(ck, cx, aj, Self::deeper(sh, loc)?, 0)?;
            let asc = format!("(arr ⋆ (bnd (kg gAsc) 0 ε (⟨⟩ ,ₛ {ajs})) (bnd (kg gAsc) 0 ε (⟨⟩ ,ₛ {ajs})))");
            let et = self.tag(ck, cx, star, e, Self::deeper(sh, loc)?, 0)?;
            let pt = self.tag(ck, cx, tp, p, Self::deeper(sh, loc)?, 0)?;
            tel = format!("({tel} ▸ {asc} ▸ {et} ▸ {pt})");
        }
        Ok(tel)
    }

    // ---------------------------------------------------------------
    // One accepted check.

    /// Term ids are per file (each file has its own store): forget the
    /// shared nodes of the previous file.
    pub fn begin_file(&mut self) {
        self.memo.clear();
        self.open_memo.clear();
    }

    pub fn check(&mut self, ck: &mut Checker, prefix: &str, label: &str, vs: &[VarId], a: TyId, w: TmId) {
        match self.check_raw(ck, prefix, label, vs, a, w) {
            Ok(()) => {}
            Err(e) => self.skip(label, e),
        }
    }

    /// A negative control: a `fail` item the native checker rejected
    /// after elaborating its term (ledger S77(g)). The claim is that the
    /// certified checker rejects it too: `checks Γ t A ≡ false`. The term
    /// is the one recorded before native's gap closing (`close_gap`);
    /// Agda has no gap closing, so if native's inferred type was not A,
    /// Agda's checks must fail as well.
    pub fn reject(&mut self, ck: &mut Checker, prefix: &str, label: &str, vs: &[VarId], a: TyId, w: TmId) {
        match self.reject_raw(ck, prefix, label, vs, a, w) {
            Ok(()) => {}
            Err(e) => self.skip(label, format!("negative control: {}", e)),
        }
    }

    fn ctx_of(&mut self, ck: &mut Checker, prefix: &str, vs: &[VarId]) -> R<(HashMap<VarId, u32>, String)> {
        let mut map: HashMap<VarId, u32> = HashMap::new();
        let mut ctx = String::from("ε");
        for (i, v) in vs.iter().enumerate() {
            let vi = ck.st.vars[*v as usize].clone();
            let cx = Cx { map: &map, prefix: prefix.to_string(), vs: vs[..i].to_vec(), scope: self.n + 1 };
            let ty = self.ty(ck, &cx, vi.ty, 0, 0)?;
            ctx = format!("({} ▸[ {} ] {})", ctx, Self::marks(&vi.marks)?, ty);
            map.insert(*v, i as u32);
        }
        Ok((map, ctx))
    }

    fn reject_raw(&mut self, ck: &mut Checker, prefix: &str, label: &str, vs: &[VarId], a: TyId, w: TmId) -> R<()> {
        let (map, ctx) = self.ctx_of(ck, prefix, vs)?;
        let cx = Cx { map: &map, prefix: prefix.to_string(), vs: vs.to_vec(), scope: self.n + 1 };
        let ts = self.tm(ck, &cx, w, 0, 0)?;
        let tys = self.ty(ck, &cx, a, 0, 0)?;
        let n = format!("{}c{}", prefix, self.n);
        self.n += 1;
        self.defs.push_str(&format!("-- {label} (negative control)\n{n}-Γ : Ctx\n{n}-Γ = {ctx}\n{n}-t : Tm\n{n}-t = {ts}\n{n}-A : Ty\n{n}-A = {tys}\n\n"));
        let tag = self.n_claims;
        self.n_claims += 1;
        // Known divergences (integrated-kernel.md): items native rejects by
        // a rule the Agda kernel deliberately does not have. They are
        // claimed in the other direction, so a change on either side shows.
        let known = KNOWN_ACCEPTED.iter().find(|(l, _)| label.ends_with(l));
        match known {
            Some((_, why)) => {
                self.claims.push_str(&format!("-- rejected natively, accepted by the Agda kernel: {why}\n{n}-no : Bool\n{n}-no = checks {n}-Γ {n}-t {n}-A\n\n"));
                self.typing.push((tag, format!("{n}-no"), format!("{label}: rejected natively, accepted in Agda ({why})")));
            }
            None => {
                self.claims.push_str(&format!("{n}-no : Bool\n{n}-no = not (checks {n}-Γ {n}-t {n}-A)\n\n"));
                self.typing.push((tag, format!("{n}-no"), format!("{label}: rejected")));
            }
        }
        self.n_rejects += 1;
        Ok(())
    }

    fn check_raw(&mut self, ck: &mut Checker, prefix: &str, label: &str, vs: &[VarId], a: TyId, w: TmId) -> R<()> {
        let mut map: HashMap<VarId, u32> = HashMap::new();
        let mut ctx = String::from("ε");
        let mut defs = String::new();
        for (i, v) in vs.iter().enumerate() {
            let vi = ck.st.vars[*v as usize].clone();
            let cx = Cx { map: &map, prefix: prefix.to_string(), vs: vs[..i].to_vec(), scope: self.n + 1 };
            let ty = self.ty(ck, &cx, vi.ty, 0, 0)?;
            ctx = format!("({} ▸[ {} ] {})", ctx, Self::marks(&vi.marks)?, ty);
            map.insert(*v, i as u32);
        }
        let cx = Cx { map: &map, prefix: prefix.to_string(), vs: vs.to_vec(), scope: self.n + 1 };
        let ts = self.tm(ck, &cx, w, 0, 0)?;
        let tys = self.ty(ck, &cx, a, 0, 0)?;
        let n = format!("{}c{}", prefix, self.n);
        self.n += 1;
        writeln!(defs, "-- {label}\n{n}-Γ : Ctx\n{n}-Γ = {ctx}\n{n}-t : Tm\n{n}-t = {ts}\n{n}-A : Ty\n{n}-A = {tys}\n").unwrap();
        let mut claims = String::new();
        let tag_t = self.n_claims;
        self.n_claims += 1;
        writeln!(claims, "{n}-ok : Bool\n{n}-ok = checks {n}-Γ {n}-t {n}-A\n").unwrap();
        self.typing.push((tag_t, format!("{n}-ok"), label.to_string()));
        // inv verdicts on every subterm of positive dimension without
        // dangling bound variables
        let mut todo = vec![w];
        let mut seen = HashSet::new();
        let mut k = 0;
        while let Some(t) = todo.pop() {
            if !seen.insert(t) {
                continue;
            }
            match ck.st.tmd(t).clone() {
                Tm::Coh(_, args) => todo.extend(args),
                Tm::Des(_, x) => todo.push(x),
                Tm::Pi(_, m, _) | Tm::Beta(_, _, m, _, _, _) | Tm::BetaC(_, _, m, _, _) => todo.extend(m),
                Tm::Cone(_, _, sg, ta, h, cells) => {
                    todo.extend(sg);
                    todo.extend(ta);
                    todo.push(h);
                    todo.extend(cells);
                }
                Tm::Eta(_, _, f) => todo.push(f),
                Tm::MM(_, a) => todo.extend(a),
                _ => {}
            }
            if ck.st.has_dangling_bvar(t) {
                continue;
            }
            let ty = match ck.infer(t) { Ok(ty) => ty, Err(_) => continue };
            if ck.st.ty_dim(ty) == 0 {
                continue;
            }
            let i = match ck.has_mark(t, MK::Inv) { Ok(i) => i, Err(_) => continue };
            let s = match self.tm(ck, &cx, t, 0, 0) { Ok(s) => s, Err(_) => continue };
            let id = self.n_claims;
            self.n_claims += 1;
            writeln!(claims, "{n}-m{k} : Bool\n{n}-m{k} = mark {n}-Γ minv {s} ==B {i}\n").unwrap();
            let kind = format!("{:?}", ck.st.tmd(t)).split(|c: char| c == '(' || c == ' ').next().unwrap_or("").to_string();
            self.markc.push((id, format!("{n}-m{k}"), format!("{label}: inv {i} [{kind}]")));
            k += 1;
        }
        self.defs.push_str(&defs);
        self.claims.push_str(&claims);
        self.n_checks += 1;
        self.n_marks += k;
        Ok(())
    }

    pub fn module(&self, name: &str, sources: &[String]) -> String {
        let mut s = String::new();
        writeln!(s, "------------------------------------------------------------------------").unwrap();
        writeln!(s, "-- Generated by `kcheck --agda-kernel` from:").unwrap();
        for f in sources {
            writeln!(s, "--   {}", f).unwrap();
        }
        writeln!(s, "-- Cross-check of the native checker's accepted checks, binder terms").unwrap();
        writeln!(s, "-- included, against the integrated Agda kernel (CaTTExp.Kernel):").unwrap();
        writeln!(s, "-- {} checks (the certified checker infers the native type), {} inv claims,", self.n_checks, self.n_marks).unwrap();
        writeln!(s, "-- {} negative controls (rejected natively, rejected by the certified checker).", self.n_rejects).unwrap();
        writeln!(s, "-- Every claim is the native verdict, proved by evaluation. Do not edit.").unwrap();
        if !self.skipped.is_empty() {
            writeln!(s, "-- Not exported (no counterpart in the Agda kernel yet):").unwrap();
            for (why, n) in &self.skipped {
                writeln!(s, "--   {n} × {why}").unwrap();
            }
        }
        writeln!(s, "------------------------------------------------------------------------").unwrap();
        writeln!(s, "module {} where\n", name).unwrap();
        writeln!(s, "open import CaTTExp.Prelude").unwrap();
        writeln!(s, "import CaTTExp.Pure as P").unwrap();
        writeln!(s, "open import CaTTExp.Kernel\nimport CaTTExp.Binder.Full as Fu\nimport CaTTExp.Binder.Sub as Su").unwrap();
        writeln!(s, "open import CaTTExp.Binder.Syntax K KF").unwrap();
        writeln!(s, "open import CaTTExp.Binder.Brep using (brep; pt; kAll; kLeg; kLam; kBeta; kBetaI; kEta; kEtaI; kCone; kConeI; kLamC; kBetaC; kBetaCI)").unwrap();
        writeln!(s, "open import CaTTExp.Binder.Des using (des; linvK; rinvK; unitLK; unitRK)").unwrap();
        writeln!(s, "open import CaTTExp.Binder.Desc0 using (gGlue; gGp; gAsc; gGin; gGsq)\nopen import CaTTExp.Binder.BrepMM using (module RKind)\nopen RKind\n").unwrap();
        writeln!(s, "_==B_ : Bool → Bool → Bool\ntrue  ==B b = b\nfalse ==B b = not b\n").unwrap();
        s.push_str(&self.defs);
        s.push_str(&self.claims);
        // The claims, by number: every typing claim holds and every inv
        // verdict agrees. On a failure Agda prints the numbers that fail
        // (the index is in the comments below).
        writeln!(s, "-- Claim index:").unwrap();
        for (id, _, l) in self.typing.iter().chain(self.markc.iter()) {
            writeln!(s, "--   {id}: {}", l.replace('\n', " ")).unwrap();
        }
        writeln!(s, "\nfailing : List Bool → Nat → List Nat\nfailing []           i = []\nfailing (true ∷ bs)  i = failing bs (suc i)\nfailing (false ∷ bs) i = i ∷ failing bs (suc i)\n").unwrap();
        let mut all: Vec<&(usize, String, String)> = self.typing.iter().chain(self.markc.iter()).collect();
        all.sort_by_key(|x| x.0);
        writeln!(s, "claims : List Bool").unwrap();
        let mut list = String::from("[]");
        for (_, n, _) in all.iter().rev() {
            list = format!("{n} ∷ {list}");
        }
        writeln!(s, "claims = {list}\n").unwrap();
        writeln!(s, "-- Every claim holds.\nall-agree : failing claims 0 ≡ []\nall-agree = refl").unwrap();
        s
    }
}
