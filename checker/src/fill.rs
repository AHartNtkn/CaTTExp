//! Hole filling (spec Q5.1 option C, Q9.4 option B, Q7.2 option B;
//! notes/surface-decisions.md §10 F1, ledger S73(a)): an UNTRUSTED producer
//! of kernel terms, beside T₁ (insert.rs). Everything `fill` returns is an
//! ordinary kernel term, and the elaborator re-checks it with `infer` and
//! the item's type comparison (notes/trust-policy.md): a wrong fill is
//! rejected by the kernel, never accepted.
//!
//! A hole `?` of type u → v is filled, in this order, by
//!  1. one coherence head over the generalisation of (u, v) (T₁'s
//!     `insert_head`): the globular filler's output when u and v have the
//!     same strict normal form (coherence case), and RC's one-head output
//!     when they are the two layerings of one Gray cell (operation case,
//!     e.g. a naturality cell at an element arrow). The kernel's side
//!     condition decides which, if either, holds;
//!  2. for 2-cell holes between maps, β inserted on paths (Q7.2): both
//!     sides are rewritten to β-normal form by contracting redexes
//!     Lam(B; W; c) ; π(B; …), each step a whiskered β (or β′) cell, the
//!     re-bracketings between steps by step 1;
//!  3. the inverse of a one-head fill of the reversed type, `inv_l(…)`,
//!     which is accepted only when Inv of the fill is built (a factor
//!     with Inv entries). This is a heuristic for the invertible filler
//!     (ledger F4c), not that filler.
//! A hole none of these fills is reported with the strict normal forms of
//! its two ends (labelled pasting trees over the atoms, definitions folded),
//! as Q9.4 asks.

use crate::check::Checker;
use crate::syntax::*;

type R<T> = Result<T, String>;

/// A cell of the free strict ω-category on the atoms (globular case): a
/// labelled pasting tree. At depth d, `objs` are d-dimensional atoms and
/// `kids[i]` is the part of the cell in the hom between objs[i] and objs[i+1].
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Pt {
    pub objs: Vec<TmId>,
    pub kids: Vec<Pt>,
}

impl Pt {
    fn leaf(a: TmId) -> Pt {
        Pt { objs: vec![a], kids: vec![] }
    }
}

/// Composition along the d-boundary: concatenation at depth d.
fn pt_comp(d: u32, a: &Pt, b: &Pt) -> Option<Pt> {
    if d == 0 {
        if a.objs.last() != b.objs.first() {
            return None;
        }
        let mut objs = a.objs.clone();
        objs.extend(b.objs[1..].iter().copied());
        let mut kids = a.kids.clone();
        kids.extend(b.kids.iter().cloned());
        Some(Pt { objs, kids })
    } else {
        if a.objs != b.objs {
            return None;
        }
        let kids = a.kids.iter().zip(&b.kids).map(|(x, y)| pt_comp(d - 1, x, y)).collect::<Option<Vec<_>>>()?;
        Some(Pt { objs: a.objs.clone(), kids })
    }
}

/// If the tree is one generator of dimension `d` (with its boundary atoms),
/// that generator.
fn pt_gen(t: &Pt, d: u32) -> Option<TmId> {
    if d == 0 {
        return if t.kids.is_empty() && t.objs.len() == 1 { Some(t.objs[0]) } else { None };
    }
    if t.objs.len() != 2 || t.kids.len() != 1 {
        return None;
    }
    pt_gen(&t.kids[0], d - 1)
}

/// The tree with its depth-d single leaf replaced by objs [s, t] and the kid [a].
fn pt_extend(t: &Pt, d: u32, tgt: &Pt, a: TmId) -> Option<Pt> {
    if d == 0 {
        let s = *t.objs.first()?;
        let u = *tgt.objs.first()?;
        return Some(Pt { objs: vec![s, u], kids: vec![Pt::leaf(a)] });
    }
    if t.objs != tgt.objs || t.kids.len() != 1 || tgt.kids.len() != 1 {
        return None;
    }
    Some(Pt { objs: t.objs.clone(), kids: vec![pt_extend(&t.kids[0], d - 1, &tgt.kids[0], a)?] })
}

#[derive(Default, Debug, Clone)]
pub struct FillStats {
    pub one_head: u64,
    pub beta_paths: u64,
    pub inverted: u64,
    pub beta_steps: u64,
    pub named: u64,
}

impl Checker {
    // ---------------------------------------------------------------
    // Strict normal forms (globular filler, spec §9.9).

    pub fn nf(&mut self, t: TmId) -> R<Pt> {
        if let Some(p) = self.nf_memo.get(&t) {
            return Ok(p.clone());
        }
        let p = self.nf_env(t, None)?;
        self.nf_memo.insert(t, p.clone());
        Ok(p)
    }

    fn nf_env(&mut self, t: TmId, env: Option<&[Pt]>) -> R<Pt> {
        match self.st.tmd(t).clone() {
            Tm::Lvl(i) => match env {
                Some(e) => e.get(i as usize).cloned().ok_or_else(|| "level out of range".to_string()),
                None => Err("a term under a binder has no normal form here".into()),
            },
            Tm::BVar(_, _) => Err("a term under a binder has no normal form here".into()),
            // a coherence over a context with ≡ entries (|c|, c⁻¹, λ, ρ of
            // an inverse) is an atom of the strict normal form: its value
            // depends on the ≡ cells it is given, which are not identities
            Tm::Coh(h, _) if self.is_mixed_head(h) => {
                if env.is_some() {
                    return Err("a coherence type mentions a coherence over ≡ entries".into());
                }
                self.nf_atom(t)
            }
            Tm::Coh(h, sig) => {
                let mut args = vec![];
                for &s in &sig {
                    args.push(match env {
                        None => self.nf(s)?,
                        Some(_) => self.nf_env(s, env)?,
                    });
                }
                self.nf_head(h, &args)
            }
            _ => {
                if env.is_some() {
                    return Err("a coherence type mentions a non-coherence term".into());
                }
                self.nf_atom(t)
            }
        }
    }

    fn nf_atom(&mut self, a: TmId) -> R<Pt> {
        let ty = self.infer(a)?;
        match self.st.tyv(ty) {
            Ty::Star | Ty::Multi(..) | Ty::Eqv(..) | Ty::Gap(..) => Ok(Pt::leaf(a)),
            Ty::Arr(b, s, u) => {
                let d = self.st.ty_dim(b);
                let ns = self.nf(s)?;
                let nu = self.nf(u)?;
                if pt_gen(&ns, d).is_none() || pt_gen(&nu, d).is_none() {
                    return Err(format!(
                        "{} : {} -> {} has a composite or identity boundary; the globular normal form covers generators whose boundaries are generators (a globular context)",
                        self.pp(a),
                        self.pp(s),
                        self.pp(u)
                    ));
                }
                pt_extend(&ns, d, &nu, a).ok_or_else(|| format!("{} is not globular", self.pp(a)))
            }
        }
    }

    /// The strict value of coh_{P,A}[σ] from the values of σ: the composite
    /// of P (operation case) or the identity on the source (coherence case).
    fn nf_head(&mut self, h: HeadId, args: &[Pt]) -> R<Pt> {
        let hd = self.st.heads.get(h).clone();
        let es = self.st.ctxs.get(hd.ctx).clone();
        let dims: Vec<u32> = es.iter().map(|e| self.st.ty_dim(e.ty)).collect();
        let dp = dims.iter().copied().max().unwrap_or(0);
        let da = self.st.ty_dim(hd.ty);
        if da > dp {
            match self.st.tyv(hd.ty) {
                Ty::Arr(_, s, _) => return self.nf_env(s, Some(args)),
                _ => return Err("a coherence of type ⋆".into()),
            }
        }
        // P's positions as a pasting tree, then its composite
        let mut bnd: Vec<Option<(usize, usize)>> = vec![None; es.len()];
        for (i, e) in es.iter().enumerate() {
            if let Ty::Arr(_, s, u) = self.st.tyv(e.ty) {
                if let (Tm::Lvl(a), Tm::Lvl(b)) = (self.st.tmd(s).clone(), self.st.tmd(u).clone()) {
                    bnd[i] = Some((a as usize, b as usize));
                } else {
                    return Err("a pasting context with a non-variable boundary".into());
                }
            }
        }
        let all: Vec<usize> = (0..es.len()).collect();
        self.pt_composite(&all, 0, &dims, &bnd, args)
    }

    fn pt_composite(&self, pos: &[usize], d: u32, dims: &[u32], bnd: &[Option<(usize, usize)>], args: &[Pt]) -> R<Pt> {
        let objs: Vec<usize> = pos.iter().copied().filter(|&p| dims[p] == d).collect();
        if objs.is_empty() {
            return Err("an empty pasting context".into());
        }
        if objs.len() == 1 {
            return Ok(args[objs[0]].clone());
        }
        // the d-boundary of a position of dimension > d
        let bd = |mut p: usize| -> (usize, usize) {
            while dims[p] > d + 1 {
                p = bnd[p].unwrap().0;
            }
            bnd[p].unwrap()
        };
        let mut acc: Option<Pt> = None;
        for w in objs.windows(2) {
            let sub: Vec<usize> = pos.iter().copied().filter(|&p| dims[p] > d && bd(p) == (w[0], w[1])).collect();
            let piece = self.pt_composite(&sub, d + 1, dims, bnd, args)?;
            acc = Some(match acc {
                None => piece,
                Some(a) => pt_comp(d, &a, &piece).ok_or("the pieces of a composite do not match")?,
            });
        }
        Ok(acc.unwrap())
    }

    pub fn pt_show(&self, t: &Pt) -> String {
        self.pt_show_d(t, 0)
    }
    fn pt_show_d(&self, t: &Pt, d: u32) -> String {
        if t.kids.is_empty() {
            return self.pp(t.objs[0]);
        }
        let parts: Vec<String> = t.kids.iter().map(|k| self.pt_show_d(k, d + 1)).collect();
        if parts.len() == 1 {
            parts[0].clone()
        } else {
            format!("[{}]", parts.join(&format!(" ;{} ", d)))
        }
    }

    // ---------------------------------------------------------------
    // β on paths (Q7.2).

    /// The atoms of a map, left to right (its strict normal form as a path).
    pub(crate) fn path_of(&mut self, t: TmId) -> R<Vec<TmId>> {
        let p = self.nf(t)?;
        Ok(p.kids.iter().map(|k| k.objs[0]).collect())
    }

    /// The leftmost β-redex Lam(B; W; c) ; π(B; …) of a path: its index and
    /// the β cell (forward, or β′ when `inv`).
    fn beta_redex(&mut self, path: &[TmId], inv: bool) -> Option<(usize, TmId)> {
        for i in 0..path.len().saturating_sub(1) {
            let (l, p) = (self.st.tmd(path[i]).clone(), self.st.tmd(path[i + 1]).clone());
            // a first structure: β at an entry, and G at the projection
            if let Some(e) = self.mf_path_redex(path[i], path[i + 1]) {
                let e = if inv { match self.esym1(e) { Ok(x) => x, Err(_) => continue } } else { e };
                if let Ok(cell) = self.coh_abs(e) {
                    if self.infer(cell).is_ok() {
                        return Some((i, cell));
                    }
                }
                continue;
            }
            // a cone: [σ]_W ; υ_j by β of the cone
            if let (Tm::Sg(SgK::Lift(0), b1, sg), Tm::Sg(SgK::Up(j), b2, _)) = (&l, &p) {
                if b1 == b2 && self.cone_legs(*b1).is_some() {
                    let Ok(e) = self.cone_beta_eq(*b1, sg, *j as usize) else { continue };
                    let e = if inv { match self.esym1(e) { Ok(x) => x, Err(_) => continue } } else { e };
                    if let Ok(cell) = self.coh_abs(e) {
                        if self.infer(cell).is_ok() {
                            return Some((i, cell));
                        }
                    }
                }
                continue;
            }
        }
        None
    }

    pub(crate) fn path_term(&mut self, p: &[TmId]) -> R<TmId> {
        let mut acc = p[0];
        for &f in &p[1..] {
            acc = self.comp(acc, f)?;
        }
        Ok(acc)
    }

    /// prefix ◃ cell ▹ suffix
    pub(crate) fn whisk_path(&mut self, pre: &[TmId], cell: TmId, suf: &[TmId]) -> R<TmId> {
        let mut c = cell;
        if !suf.is_empty() {
            let s = self.path_term(suf)?;
            c = self.whisk_r(c, s)?;
        }
        if !pre.is_empty() {
            let p = self.path_term(pre)?;
            c = self.whisk_l(p, c)?;
        }
        Ok(c)
    }

    /// The β-reduction sequence of a map: the paths visited and the redex
    /// contracted at each step.
    fn beta_steps(&mut self, t: TmId) -> R<(Vec<Vec<TmId>>, Vec<usize>)> {
        let mut path = self.path_of(t)?;
        let mut paths = vec![path.clone()];
        let mut at = vec![];
        // no step budget: the sequence terminates structurally. Cone β
        // [Λ, π_v] ⇒ c_v shrinks the term; G removes an atom; β at an entry
        // moves the lift one place left, and what it leaves on its right
        // comes from its σ, a subterm. Taking lifts left to right, each one
        // consumes finitely many atoms and any new lift is a smaller
        // subterm. A new redex kind must keep this argument, or this loop
        // can hang; `seen` only catches cycles.
        let mut seen = crate::fxmap::HashSet::default();
        seen.insert(path.clone());
        loop {
            match self.beta_redex(&path, false) {
                None => return Ok((paths, at)),
                Some((i, cell)) => {
                    let ct = self.infer(cell)?;
                    let tgt = match self.st.tyv(ct) {
                        Ty::Arr(_, _, u) => u,
                        _ => unreachable!(),
                    };
                    let mid = self.path_of(tgt)?;
                    let mut np = path[..i].to_vec();
                    np.extend(mid);
                    np.extend(path[i + 2..].iter().copied());
                    path = np;
                    if !seen.insert(path.clone()) {
                        return Err("β-normalisation revisits a path".into());
                    }
                    paths.push(path.clone());
                    at.push(i);
                }
            }
        }
    }

    /// A 2-cell u → v between maps, by β on paths and one-head
    /// re-bracketings.
    pub(crate) fn fill_beta(&mut self, b: TyId, u: TmId, v: TmId) -> R<TmId> {
        let (pu, iu) = self.beta_steps(u)?;
        let (pv, iv) = self.beta_steps(v)?;
        if iu.is_empty() && iv.is_empty() {
            return Err("no β-redex on either side".into());
        }
        let (nu, nv) = (pu.last().unwrap().clone(), pv.last().unwrap().clone());
        if nu != nv {
            let su: Vec<String> = nu.iter().map(|x| self.pp(*x)).collect();
            let sv: Vec<String> = nv.iter().map(|x| self.pp(*x)).collect();
            return Err(format!("the β-normal forms differ: [{}] and [{}]", su.join(" ; "), sv.join(" ; ")));
        }
        // the steps, as whiskered cells: forward on u's side, β′ backward on v's
        let mut cells: Vec<TmId> = vec![];
        for (k, &i) in iu.iter().enumerate() {
            let p = pu[k].clone();
            let (_, cell) = self.beta_redex(&p, false).ok_or("lost a redex")?;
            debug_assert!(self.beta_redex(&p, false).map(|x| x.0) == Some(i));
            cells.push(self.whisk_path(&p[..i], cell, &p[i + 2..])?);
        }
        for (k, &i) in iv.iter().enumerate().rev() {
            let p = pv[k].clone();
            let (_, cell) = self.beta_redex(&p, true).ok_or("lost a redex")?;
            cells.push(self.whisk_path(&p[..i], cell, &p[i + 2..])?);
        }
        // chain u → … → v, re-bracketing between the steps
        let mut cur = u;
        let mut acc: Option<TmId> = None;
        let push = |me: &mut Checker, c: TmId, acc: &mut Option<TmId>| -> R<()> {
            *acc = Some(match *acc {
                None => c,
                Some(a) => me.comp(a, c)?,
            });
            Ok(())
        };
        for c in cells {
            let ct = self.infer(c)?;
            let (s, t) = match self.st.tyv(ct) {
                Ty::Arr(_, s, t) => (s, t),
                _ => unreachable!(),
            };
            if s != cur {
                let r = self.insert_head(b, cur, s)?;
                push(self, r, &mut acc)?;
            }
            push(self, c, &mut acc)?;
            self.fill_stats.beta_steps += 1;
            cur = t;
        }
        if cur != v {
            let r = self.insert_head(b, cur, v)?;
            push(self, r, &mut acc)?;
        }
        Ok(acc.unwrap())
    }

    // ---------------------------------------------------------------
    // The filler.

    /// A kernel term of type `want`, or a report of why there is none of the
    /// shapes this producer tries. On the strict surface too a hole takes what
    /// is no identity there, such as an interchange or an inverse law: the user
    /// asks for it (spec §10.2). The gaps that nobody asks for do not.
    pub fn fill(&mut self, want: TyId) -> R<TmId> {
        let gate = std::mem::replace(&mut self.surface, false);
        let r = self.fill_ungated(want);
        self.surface = gate;
        r
    }

    fn fill_ungated(&mut self, want: TyId) -> R<TmId> {
        let (b, u, v) = match self.st.tyv(want) {
            Ty::Arr(b, u, v) if b != self.st.star || u == v => (b, u, v),
            Ty::Eqv(_, u, v) | Ty::Gap(_, _, u, v) => return self.fill_new(want, u, v),
            _ => return Err("a hole of an object or multimap type cannot be filled".into()),
        };
        if u == v {
            if let Ok(t) = self.id(u) {
                self.fill_stats.one_head += 1;
                return Ok(t);
            }
        }
        let e1 = match self.insert_head(b, u, v) {
            Ok(t) => {
                self.fill_stats.one_head += 1;
                return Ok(t);
            }
            Err(e) => e,
        };
        // over a context that `insert_head` does not generalise to: several
        // inputs, or coherences over ≡ entries
        if let Ok(t) = self.gap_at(want, &[]).or_else(|_| self.cong_at(want)) {
            self.fill_stats.one_head += 1;
            return Ok(t);
        }
        let mut e2 = String::new();
        if self.st.ty_dim(b) == 1 {
            match self.fill_beta(b, u, v) {
                Ok(t) => {
                    self.fill_stats.beta_paths += 1;
                    return Ok(t);
                }
                Err(e) => e2 = format!(" β on paths: {}.", e),
            }
        }
        if let Ok(r) = self.insert_head(b, v, u) {
            let t = self.des(DesKind::L, r)?;
            match self.infer(t) {
                Ok(_) => {
                    self.fill_stats.inverted += 1;
                    return Ok(t);
                }
                Err(_) => {
                    e2.push_str(" The reversed type has a one-head fill, but it is not invertible here (give a factor Inv entries).");
                }
            }
        }
        let nfs = match (self.nf(u), self.nf(v)) {
            (Ok(a), Ok(c)) => {
                let same = a == c;
                format!(
                    " Strict normal forms: {} and {}, {}.",
                    self.pt_show(&a),
                    self.pt_show(&c),
                    if same { "equal: the gap is coherence-shaped, so what failed is the one-head step above (its generalisation, or the side condition at a lax or Gray-directed step)" } else { "different (no coherence connects them)" }
                )
            }
            (Err(e), _) | (_, Err(e)) => format!(" No strict normal form: {}.", e),
        };
        Err(format!("cannot fill the hole {} -> {}: {}.{}{}", self.pp(u), self.pp(v), e1.trim_end_matches('.'), e2, nfs))
    }

    /// A hole u ≡ v, or u →[g] v between multimaps
    fn fill_new(&mut self, want: TyId, u: TmId, v: TmId) -> R<TmId> {
        if u == v && matches!(self.st.tyd(want), Ty::Eqv(..)) {
            if let Ok(t) = self.refl(u) {
                self.fill_stats.one_head += 1;
                return Ok(t);
            }
        }
        let e1 = match self.gap_at(want, &[]) {
            Ok(t) => {
                self.fill_stats.one_head += 1;
                return Ok(t);
            }
            Err(e) => e,
        };
        if let Ok(t) = self.cong_at(want) {
            self.fill_stats.one_head += 1;
            return Ok(t);
        }
        Err(format!("cannot fill the hole {}: {}.", self.pp_ty(want), e1.trim_end_matches('.')))
    }
}
