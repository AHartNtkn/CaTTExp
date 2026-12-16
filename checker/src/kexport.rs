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
    open_memo: HashMap<TmId, bool>,
    n_claims: usize,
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
            open_memo: HashMap::new(),
            n_claims: 0,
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
        match ck.st.tyd(a).clone() {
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
        match ck.st.tyd(a).clone() {
            Ty::Star => Ok("⋆".into()),
            Ty::Arr(b, t, u) => Ok(format!(
                "(arr {} {} {})",
                self.ty(ck, cx, b, sh, loc)?,
                self.tm(ck, cx, t, sh, loc)?,
                self.tm(ck, cx, u, sh, loc)?
            )),
            Ty::Multi(..) => Err("multimap types (S1′ export not yet written)".into()),
        }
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
        match ck.st.breps.get(b).clone() {
            Brep::Mu(es) => {
                let mut tel = String::from("ε");
                for e in &es {
                    let a = self.ty(ck, cx, e.ty, sh, loc + 1)?;
                    tel = format!("({} ▸[ {} ] {})", tel, Self::marks(&e.marks)?, a);
                }
                tel = format!("({} ▸ arr ⋆ (bvar 0 0) (bvar 0 0))", tel);
                Ok(("pt".into(), tel, es.len()))
            }
            Brep::Lim(c, th) => {
                let es = ck.st.ctxs.get(c).clone();
                let mut theta = String::from("P.ε");
                for e in &es {
                    if !e.marks.is_empty() {
                        return Err("a pseudo limit (marked diagram entry; Agda's BREP diagrams are unmarked)".into());
                    }
                    let a = self.p_ty(ck, e.ty)?;
                    theta = format!("({} P.▸ {})", theta, a);
                }
                let mut tel = String::from("ε");
                for (i, e) in es.iter().enumerate() {
                    let a = ck.st.inst_ty(e.ty, &th);
                    let tg = self.tag(ck, cx, a, th[i], sh + 1, loc)?;
                    tel = format!("({} ▸ {})", tel, tg);
                }
                Ok((theta, tel, 0))
            }
        }
    }

    fn bnd(kind: &str, theta: &str, y: u32, tel: &str, args: &str) -> String {
        format!("(bnd (kb (brep {kind} {theta})) {y} {tel} {args})")
    }

    /// A term, as a shared top-level node when it is not a variable.
    pub fn tm(&mut self, ck: &mut Checker, cx: &Cx, t: TmId, sh: u32, loc: u32) -> R<String> {
        if matches!(ck.st.tmd(t), Tm::Var(_) | Tm::Lvl(_) | Tm::BVar(..)) {
            return self.tm_raw(ck, cx, t, sh, loc);
        }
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
                let n = self.head(ck, &cx.prefix, h)?;
                let s = self.sub(ck, cx, &args, sh, loc)?;
                Ok(format!("(coh {n}-Θ {n}-A {s})"))
            }
            Tm::Des(k, x) => {
                if ck.st.has_dangling_bvar(x) {
                    return Err("a destructor under a binder (its type is not computed here)".into());
                }
                let tx = ck.infer(x)?;
                let n = ck.st.ty_dim(tx);
                let mut args = ck.sphere_args(tx);
                args.push(x);
                let k = match k {
                    DesKind::L => "linvK",
                    DesKind::R => "rinvK",
                    DesKind::Lam => "unitLK",
                    DesKind::Rho => "unitRK",
                };
                let s = self.sub(ck, cx, &args, sh, loc)?;
                Ok(format!("(bnd (kd (des {k} {n})) 0 ε {s})"))
            }
            Tm::Obj(b) => {
                let (theta, tel, _) = self.brep_tel(ck, cx, b, sh, loc)?;
                Ok(Self::bnd("kAll", &theta, 0, &tel, "⟨⟩"))
            }
            Tm::Pi(b, m, g) => {
                let (theta, tel, _) = self.brep_tel(ck, cx, b, sh, loc)?;
                let s = self.sub(ck, cx, &m, sh, loc)?;
                Ok(Self::bnd("kLeg", &theta, g, &tel, &s))
            }
            Tm::Lam(b, w, c) => {
                let tel = self.body_tel(ck, cx, b, w, &c, false, sh, loc)?;
                let theta = self.brep_tel(ck, cx, b, sh, loc)?.0;
                Ok(Self::bnd("kLam", &theta, 0, &tel, "⟨⟩"))
            }
            Tm::LamC(b, w, c) => {
                if !matches!(ck.st.breps.get(b), Brep::Mu(_)) {
                    return Err("Λ on cells over a limit (Agda's BREP has Λ on cells at pt only)".into());
                }
                let tel = self.body_tel(ck, cx, b, w, &c, true, sh, loc)?;
                Ok(Self::bnd("kLam", "pt", 0, &tel, "⟨⟩"))
            }
            Tm::Beta(b, inv, m, w, c, g) => {
                let (theta, _, _) = self.brep_tel(ck, cx, b, sh, loc)?;
                if theta != "pt" {
                    return Err("β over a limit (Agda's BREP has β at the one-object diagram pt only)".into());
                }
                let body: Vec<TmId> = if matches!(ck.st.breps.get(b), Brep::Mu(_)) { c.clone() } else { vec![c[g as usize]] };
                let tel = self.body_tel(ck, cx, b, w, &body, false, sh, loc)?;
                let s = self.sub(ck, cx, &m, sh, loc)?;
                Ok(Self::bnd(if inv { "kBetaI" } else { "kBeta" }, &theta, 0, &tel, &s))
            }
            Tm::BetaCL(..) => Err("β on 2-cells over a limit (Agda's BREP has β at pt only)".into()),
            Tm::Opq(..) => Err("a sealed head (S76: no sealed heads in the Agda kernel)".into()),
            Tm::BetaC(b, inv, m, w, gam) => {
                let tel = self.body_tel(ck, cx, b, w, &[gam], true, sh, loc)?;
                let s = self.sub(ck, cx, &m, sh, loc)?;
                Ok(Self::bnd(if inv { "kBetaI" } else { "kBeta" }, "pt", 0, &tel, &s))
            }
            Tm::Eta(b, inv, f) => {
                let (theta, tθ, _) = self.brep_tel(ck, cx, b, sh, loc)?;
                if theta != "pt" {
                    return Err("η over a limit (Agda's BREP has η at the one-object diagram pt only)".into());
                }
                if ck.st.has_dangling_bvar(f) {
                    return Err("η under a binder (its type is not computed here)".into());
                }
                let tf = ck.infer(f)?;
                let (w, o) = match ck.st.tyd(tf).clone() {
                    Ty::Arr(_, w, o) => (w, o),
                    _ => return Err("η's argument is not a map".into()),
                };
                let star = ck.st.star;
                let wt = self.tag(ck, cx, star, w, sh + 1, loc)?;
                let fty = ck.st.arr(star, w, o);
                let ft = self.tag(ck, cx, fty, f, sh + 1, loc)?;
                let tel = format!("({tθ} ▸ {wt} ▸ {ft})");
                Ok(Self::bnd(if inv { "kEtaI" } else { "kEta" }, &theta, 0, &tel, "⟨⟩"))
            }
            Tm::Cone(b, inv, sg, ta, h, cells) => {
                let (theta, tel, _) = self.brep_tel(ck, cx, b, sh, loc)?;
                let mut args = sg.clone();
                args.extend(ta.iter().copied());
                args.push(h);
                args.extend(cells.iter().copied());
                let s = self.sub(ck, cx, &args, sh, loc)?;
                Ok(Self::bnd(if inv { "kConeI" } else { "kCone" }, &theta, 0, &tel, &s))
            }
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
                _ => Err("chapter 8 terms (S1′ export not yet written)".into()),
            },
        }
    }

    /// Λ's (and β's) telescope: Tθ ▸ tag ⋆ W ▸ body tags.
    fn body_tel(&mut self, ck: &mut Checker, cx: &Cx, b: BrepId, w: TmId, c: &[TmId], cell: bool, sh: u32, loc: u32) -> R<String> {
        let (_, tθ, _) = self.brep_tel(ck, cx, b, sh, loc)?;
        let star = ck.st.star;
        let wt = self.tag(ck, cx, star, w, sh + 1, loc)?;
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
                let bt = self.tag(ck, cx, ty, c[0], sh, loc + 1)?;
                tel = format!("({tel} ▸ {bt})");
            }
            Brep::Lim(..) => {
                for &x in c {
                    if ck.st.has_dangling_bvar(x) {
                        return Err("a cone component under a binder (its type is not computed here)".into());
                    }
                    let ty = ck.infer(x)?;
                    let bt = self.tag(ck, cx, ty, x, sh + 1, loc)?;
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
        let st = self.tag(ck, cx, star, s, sh + 1, loc)?;
        let mut tel = format!("(ε ▸ {st})");
        for j in 0..(a.len() - 1) / 2 {
            let (e, p) = (a[1 + 2 * j], a[2 + 2 * j]);
            if ck.st.has_dangling_bvar(p) {
                return Err("DESC₀ under a binder (its type is not computed here)".into());
            }
            let tp = ck.infer(p)?;
            let aj = match ck.st.tyd(tp).clone() {
                Ty::Arr(_, _, aj) => aj,
                _ => return Err("DESC₀: a piece is not a map".into()),
            };
            let ajs = self.tm(ck, cx, aj, sh + 1, loc)?;
            let asc = format!("(arr ⋆ (bnd (kg gAsc) 0 ε (⟨⟩ ,ₛ {ajs})) (bnd (kg gAsc) 0 ε (⟨⟩ ,ₛ {ajs})))");
            let et = self.tag(ck, cx, star, e, sh + 1, loc)?;
            let pt = self.tag(ck, cx, tp, p, sh + 1, loc)?;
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
        writeln!(s, "-- {} checks (the certified checker infers the native type), {} inv claims.", self.n_checks, self.n_marks).unwrap();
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
        writeln!(s, "open import CaTTExp.Kernel").unwrap();
        writeln!(s, "open import CaTTExp.Binder.Syntax K KF").unwrap();
        writeln!(s, "open import CaTTExp.Binder.Brep using (brep; pt; kAll; kLeg; kLam; kBeta; kBetaI; kEta; kEtaI; kCone; kConeI)").unwrap();
        writeln!(s, "open import CaTTExp.Binder.Des using (des; linvK; rinvK; unitLK; unitRK)").unwrap();
        writeln!(s, "open import CaTTExp.Binder.Desc0 using (gGlue; gGp; gAsc; gGin; gGsq)\n").unwrap();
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
