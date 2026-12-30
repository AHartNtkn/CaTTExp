//! Experimental (local branch cohinv-local): invertible cells by one
//! coherence rule (notes/invertible-cells-by-coherence.md §2). A head whose
//! context or type has ≡ is checked by *contraction*: each entry
//! c : u ≡ y (or y ≡ u), y a variable that u does not mention, is removed
//! with y := u, c := refl_u. The contracted type is read in 𝔉(Θ₀): a term
//! of type ≡ has the value of an identity, and a coherence over a mixed
//! context the value of its contraction. Then the present side condition is
//! asked of (Θ₀, A₀); for a type t ≡ u only its coherence case counts.
//! Only the usual case Γ₀ = Θ, ρ = id, and only step (E), are here.

use crate::check::{Checker, HeadInfo};
use crate::syntax::*;
use crate::fxmap::{HashMap, New};

type R<T> = Result<T, String>;

/// The contraction of a mixed head: its pure head h₀ over Θ₀, and for each
/// entry of Θ₀ the position in the mixed context it came from.
#[derive(Clone, Debug)]
pub struct Contracted {
    pub h0: HeadId,
    pub keep: Vec<usize>,
    /// each removed entry's value, over the head's generic variables
    pub sub: Vec<(usize, TmId)>,
}

impl Checker {
    pub fn is_mixed_head(&mut self, h: HeadId) -> bool {
        let hd = self.st.heads.get(h).clone();
        let es = self.st.ctxs.get(hd.ctx).clone();
        let mut seen = crate::fxmap::HashSet::new();
        es.iter().any(|e| self.ty_has_eqv(e.ty, &mut seen)) || self.ty_has_eqv(hd.ty, &mut seen)
    }

    fn ty_has_eqv(&mut self, t: TyId, seen: &mut crate::fxmap::HashSet<TmId>) -> bool {
        match self.st.tyd(t).clone() {
            Ty::Star | Ty::Multi(..) => false,
            Ty::Eqv(..) => true,
            Ty::Arr(b, s, u) | Ty::Gap(_, b, s, u) => self.ty_has_eqv(b, seen) || self.tm_has_eqv(s, seen) || self.tm_has_eqv(u, seen),
        }
    }

    fn tm_has_eqv(&mut self, t: TmId, seen: &mut crate::fxmap::HashSet<TmId>) -> bool {
        if !seen.insert(t) {
            return false;
        }
        match self.st.tmd(t).clone() {
            Tm::Coh(h, s) => {
                if self.is_mixed_head(h) {
                    return true;
                }
                s.iter().any(|&x| self.tm_has_eqv(x, seen))
            }
            _ => false,
        }
    }

    /// The type of each entry that is left, under the substitution so far, and
    /// the entries that it mentions. Computed once after each step: `step_ok`
    /// asks for all of them, for every pair of entries.
    fn types_now(&mut self, es: &[Entry], gens: &[TmId], vids: &[VarId], alive: &[bool], sub: &HashMap<VarId, TmId>) -> Vec<Option<(TyId, Vec<usize>)>> {
        let mut memo = HashMap::new();
        (0..es.len()).map(|k| {
            if !alive[k] {
                return None;
            }
            let t = self.st.inst_ty(es[k].ty, gens);
            let t = self.st.subst_ty(t, sub, &mut memo);
            let vs = self.st.facts_ty(t);
            Some((t, vs.iter().filter_map(|v| vids.iter().position(|w| w == v)).collect()))
        }).collect()
    }

    /// Is the step c := refl, y := (the other end of c) allowed, given the
    /// types of the entries now (`types_now`)? Returns the other end u. "u does not depend on
    /// y", transitively over the supports of u and B; c not in u or B.
    fn step_ok(&mut self, now: &[Option<(TyId, Vec<usize>)>], vids: &[VarId], alive: &[bool], j: usize, i: usize) -> Option<TmId> {
        let n = now.len();
        if j >= n || i >= n || i == j || !alive[i] || !alive[j] {
            return None;
        }
        let tyj = now[j].as_ref()?.0;
        let (bty, a, b) = match self.st.tyd(tyj).clone() { Ty::Eqv(b, x, y) => (b, x, y), _ => return None };
        let y = self.st.var(vids[i]);
        let u = if b == y { a } else if a == y { b } else { return None };
        let mut dep = vec![false; n];
        dep[i] = true;
        loop {
            let mut ch = false;
            for k in 0..n {
                if dep[k] || !alive[k] {
                    continue;
                }
                if now[k].as_ref().is_some_and(|x| x.1.iter().any(|&p| dep[p])) {
                    dep[k] = true;
                    ch = true;
                }
            }
            if !ch {
                break;
            }
        }
        let mut vs = vec![];
        self.st.vars_in(u, &mut vs);
        self.st.vars_in_ty(bty, &mut vs);
        let bad = vs.iter().any(|v| *v == vids[j] || vids.iter().position(|w| w == v).map_or(false, |p| dep[p]));
        if bad && std::env::var("KSTEP_DBG").map(|x| x == format!("{},{}", j, i)).unwrap_or(false) {
            let bv: Vec<usize> = vs.iter().filter_map(|v| vids.iter().position(|w| w == v)).filter(|p| *p == j || dep[*p]).collect();
            let dv: Vec<usize> = (0..n).filter(|k| dep[*k]).collect();
            eprintln!("STEPDBG {} removes {}: bad vars {:?}; dep {:?}", j, i, bv, dv);
        }
        if bad { None } else { Some(u) }
    }

    fn apply_step(&mut self, vids: &[VarId], alive: &mut [bool], sub: &mut HashMap<VarId, TmId>, j: usize, i: usize, u: TmId) -> R<()> {
        let mut memo = HashMap::new();
        let u = self.st.subst_tm(u, sub, &mut memo);
        // both removed entries are replaced in the earlier replacements:
        // an earlier one can mention the ≡-entry j itself (a variable m
        // removed by X : t ≡ m, where t mentions e, before e is contracted)
        // refl(u) is built from the declared type of u, which can mention an
        // entry removed by an earlier step (be : c ≡ e, then r : n ≡ n' with
        // n : e → e'), so the earlier replacements are applied to it too
        let r = self.refl(u)?;
        let mut memo = HashMap::new();
        let r = self.st.subst_tm(r, sub, &mut memo);
        let mut s1: HashMap<VarId, TmId> = HashMap::new();
        s1.insert(vids[i], u);
        s1.insert(vids[j], r);
        for v in sub.values_mut() {
            let mut m = HashMap::new();
            *v = self.st.subst_tm(*v, &s1, &mut m);
        }
        sub.insert(vids[i], u);
        sub.insert(vids[j], r);
        alive[i] = false;
        alive[j] = false;
        Ok(())
    }

    /// The elaborator's display for a head with ≡-entries (untrusted: the
    /// kernel verifies it in `contract_head`). Each ≡-entry in order; of
    /// the two ends, the later variable is removed. The entries left keep
    /// their order, or are put in dependency order when that breaks one.
    ///
    /// Three orders are tried: the greedy one, the reversed one, and the
    /// sheet's (spec/kernel-summary.md §4: always a ≡-entry of the highest
    /// dimension left). Every order that ends in a pasting context gives the
    /// same Θ₀ up to renaming (contraction-without-display.md §§2, 3: which
    /// end of a step survives depends on the order), so a success of any of
    /// them is ⊢ct, and the last one accepts every context the sheet's
    /// order contracts. The first two come first because producers
    /// (cohinv's inverses) build their arguments against the variables that
    /// the greedy order keeps; the kernel checks whichever display is used.
    pub fn plan_contraction(&mut self, h: HeadId) -> R<Disp> {
        match self.plan_contraction_dir(h, 0) {
            Ok(d) => Ok(d),
            // the greedy order can strand an entry (x ≡ y, x ≡ y, and a ≡
            // between them); the other order then contracts the top first
            Err(e) => self.plan_contraction_dir(h, 1).or_else(|e1| { if std::env::var("KPLAN_DBG").is_ok() { eprintln!("plan mode 1 failed: {}", e1); } self.plan_contraction_dir(h, 2) }).or_else(|e2| { if std::env::var("KPLAN_DBG").is_ok() { eprintln!("plan mode 2 failed: {}", e2); } self.plan_contraction_dir(h, 3) }).map_err(|e2| { if std::env::var("KPLAN_DBG").is_ok() { eprintln!("plan mode 3 failed: {}", e2); } e }),
        }
    }

    /// mode 0: greedy, 1: reversed, 2: the sheet's (highest dimension first)
    fn plan_contraction_dir(&mut self, h: HeadId, mode: u8) -> R<Disp> {
        let hd = self.st.heads.get(h).clone();
        let es = self.st.ctxs.get(hd.ctx).clone();
        let gens = self.head_gens_pub(h);
        let n = es.len();
        let vids: Vec<VarId> = gens.iter().map(|&g| match self.st.tmd(g) { Tm::Var(v) => *v, _ => unreachable!() }).collect();
        let mut alive = vec![true; n];
        let mut sub: HashMap<VarId, TmId> = HashMap::new();
        let mut steps = vec![];
        loop {
            let now = self.types_now(&es, &gens, &vids, &alive, &sub);
            let mut step = None;
            // mode 2: only the ≡-entries of the highest dimension left
            let top = (0..n).filter(|&j| alive[j] && matches!(self.st.tyd(es[j].ty), Ty::Eqv(..))).map(|j| self.st.ty_dim(es[j].ty)).max();
            let Some(top) = top else { break };
            let js: Vec<usize> = if mode == 1 { (0..n).rev().collect() } else { (0..n).collect() };
            // mode 3: a step that removes an ≡-entry first (an Ak-shaped cell
            // contracts the ≡ it solves for), else greedy
            if mode == 3 && std::env::var("KM3_DBG").is_ok() && steps.len() == 2 {
                for j in 0..n {
                    if !alive[j] { continue; }
                    let tyj = self.st.inst_ty(es[j].ty, &gens);
                    let mut memo = HashMap::new();
                    let tyj = self.st.subst_ty(tyj, &sub, &mut memo);
                    if let Ty::Eqv(b, x, y) = self.st.tyd(tyj).clone() {
                        if matches!(self.st.tyd(b), Ty::Eqv(..)) {
                            let pos = |t: TmId, ck: &Checker| match ck.st.tmd(t) { Tm::Var(v) => vids.iter().position(|w| w == v).map(|p| p as i64).unwrap_or(-2), _ => -1 };
                            eprintln!("M3 {}: ends {} {}  ({})", j, pos(x, self), pos(y, self), self.pp_ty(tyj).chars().take(150).collect::<String>());
                        }
                    }
                }
            }
            if mode == 3 {
                'outer: for j in 0..n {
                    if !alive[j] || !matches!(self.st.tyd(es[j].ty), Ty::Eqv(..)) { continue; }
                    for i in (0..n).rev() {
                        if i == j || !alive[i] || !matches!(self.st.tyd(es[i].ty), Ty::Eqv(..)) { continue; }
                        if let Some(u) = self.step_ok(&now, &vids, &alive, j, i) {
                            let (mut a2, mut s2) = (alive.clone(), sub.clone());
                            match self.apply_step(&vids, &mut a2, &mut s2, j, i, u) { Ok(()) => { step = Some((j, i, a2, s2)); break 'outer; }
                                Err(e) => if std::env::var("KM3_DBG").is_ok() { eprintln!("M3 step {} removes {} ill typed: {}", j, i, e.chars().take(700).collect::<String>()); } }
                        }
                    }
                }
            }
            if step.is_none() { for j in js {
                if !alive[j] || !matches!(self.st.tyd(es[j].ty), Ty::Eqv(..)) || (mode == 2 && self.st.ty_dim(es[j].ty) != top) {
                    continue;
                }
                let mut best: Option<(usize, Vec<bool>, HashMap<VarId, TmId>)> = None;
                for i in (0..n).rev() {
                    if let Some(u) = self.step_ok(&now, &vids, &alive, j, i) {
                        // a step whose substitution is ill typed is skipped
                        // (the kernel checks the display in any case)
                        let (mut a2, mut s2) = (alive.clone(), sub.clone());
                        match self.apply_step(&vids, &mut a2, &mut s2, j, i, u) {
                            Ok(()) => { best = Some((i, a2, s2)); break; }
                            Err(e) => { if std::env::var("KPLAN_DBG2").is_ok() { eprintln!("plan: step {} removes {} is ill typed: {}", j, i, e.chars().take(600).collect::<String>()); } }
                        }
                    }
                }
                if let Some((i, a2, s2)) = best {
                    step = Some((j, i, a2, s2));
                    break;
                }
            } }
            let Some((j, i, a2, s2)) = step else { break };
            alive = a2;
            sub = s2;
            if std::env::var("KPLAN_TRACE").is_ok() { eprintln!("plan1 step m{}: {} removes {}  [{}]  ({})", mode, j, i, self.pp_ty(es[j].ty).chars().take(160).collect::<String>(), self.pp_ty(es[i].ty).chars().take(80).collect::<String>()); }
            steps.push((j as u32, i as u32));
        }
        if (0..n).any(|j| alive[j] && matches!(self.st.tyd(es[j].ty), Ty::Eqv(..))) {
            let left: Vec<usize> = (0..n).filter(|&j| alive[j] && matches!(self.st.tyd(es[j].ty), Ty::Eqv(..))).collect();
            let alive_v: Vec<usize> = (0..n).filter(|&j| alive[j]).collect();
            return Err(format!("an entry of type ≡ is left uncontracted (mode {}: ≡'s left {:?}; alive {:?})", mode, left, alive_v));
        }
        // the order of what is left
        let kept: Vec<usize> = (0..n).filter(|&j| alive[j]).collect();
        let mut placed: Vec<usize> = vec![];
        let mut done: crate::fxmap::HashSet<VarId> = crate::fxmap::HashSet::new();
        while placed.len() < kept.len() {
            let mut next = None;
            for &j in &kept {
                if placed.contains(&j) {
                    continue;
                }
                let ty = self.st.inst_ty(es[j].ty, &gens);
                let mut memo = HashMap::new();
                let ty = self.st.subst_ty(ty, &sub, &mut memo);
                let mut ws = vec![];
                self.st.vars_in_ty(ty, &mut ws);
                if ws.iter().all(|w| !vids.contains(w) || done.contains(w)) {
                    next = Some(j);
                    break;
                }
            }
            let Some(j) = next else { return Err("after contraction the entries left form no context".into()) };
            placed.push(j);
            done.insert(vids[j]);
        }
        let order = if placed == kept { vec![] } else { placed.iter().map(|&j| j as u32).collect() };
        Ok(Disp { steps, order })
    }

    /// A head with ≡-entries, with the elaborator's display attached.
    pub fn displayed(&mut self, h: HeadId) -> HeadId {
        let hd = self.st.heads.get(h).clone();
        if hd.disp != 0 || !self.is_mixed_head(h) {
            return h;
        }
        let d = match self.plan_contraction(h) { Ok(d) => d, Err(e) => { if std::env::var("KPLAN_DBG").is_ok() { eprintln!("plan failed: {}", e); } return h } };
        if d == Disp::default() {
            return h;
        }
        let di = self.st.disps.intern(d);
        let h2 = self.st.heads.intern(Head { ctx: hd.ctx, ty: hd.ty, disp: di });
        if let Some(nm) = self.st.head_names.get(&h).cloned() {
            self.st.head_names.entry(h2).or_insert(nm);
        }
        for nm in self.st.gen_names.get(&h).cloned().unwrap_or_default() {
            self.st.add_gen_name(h2, &nm, false);
        }
        if let Some(ex) = self.head_explicit.get(&h).cloned() {
            self.head_explicit.entry(h2).or_insert(ex);
        }
        h2
    }

    /// Contract a head by its displayed steps, verifying each, and build
    /// its pure head h₀ over the entries left in the displayed order.
    pub fn contract_head(&mut self, h: HeadId) -> R<Contracted> {
        if let Some(c) = self.contracted.get(&h) {
            return Ok(c.clone());
        }
        let hd = self.st.heads.get(h).clone();
        let disp = self.st.disps.get(hd.disp).clone();
        let es = self.st.ctxs.get(hd.ctx).clone();
        let gens = self.head_gens_pub(h);
        let n = es.len();
        let vids: Vec<VarId> = gens.iter().map(|&g| match self.st.tmd(g) { Tm::Var(v) => *v, _ => unreachable!() }).collect();
        let mut alive = vec![true; n];
        let mut sub: HashMap<VarId, TmId> = HashMap::new();
        for (k, &(j, i)) in disp.steps.iter().enumerate() {
            let (j, i) = (j as usize, i as usize);
            let now = self.types_now(&es, &gens, &vids, &alive, &sub);
            let Some(u) = self.step_ok(&now, &vids, &alive, j, i) else {
                return Err(format!("displayed contraction step {}: entry {} cannot remove entry {}", k + 1, j, i));
            };
            self.apply_step(&vids, &mut alive, &mut sub, j, i, u)?;
        }
        // in a pattern every ≡-entry is contracted
        for j in 0..n {
            if alive[j] && matches!(self.st.tyd(es[j].ty), Ty::Eqv(..)) {
                if std::env::var("KUNC_DBG").is_ok() { eprintln!("UNCBEGIN"); for jj in 0..n { if true { let t = es[jj].ty; eprintln!("UNC {}{} {}: {}", jj, if alive[jj] {"*"} else {""}, self.st.vars[vids[jj] as usize].name, self.pp_ty(t).chars().take(700).collect::<String>()); } } }
                return Err(format!("entry {} of type ≡ is not contracted (its end is not a free variable, or it is not displayed)", j));
            }
        }
        let kept0: Vec<usize> = (0..n).filter(|&j| alive[j]).collect();
        let keep: Vec<usize> = if disp.order.is_empty() { kept0.clone() } else { disp.order.iter().map(|&j| j as usize).collect() };
        {
            let mut a = keep.clone();
            a.sort();
            if a != kept0 {
                return Err("the displayed order is not a permutation of the entries left".into());
            }
        }
        // Θ₀: the entries left, in the displayed order; each must be well
        // formed over the earlier ones
        let mut lv: HashMap<VarId, TmId> = HashMap::new();
        let mut es0 = vec![];
        for (k, &j) in keep.iter().enumerate() {
            let ty = self.st.inst_ty(es[j].ty, &gens);
            let mut memo = HashMap::new();
            let ty = self.st.subst_ty(ty, &sub, &mut memo);
            let mut ws = vec![];
            self.st.vars_in_ty(ty, &mut ws);
            if ws.iter().any(|w| vids.contains(w) && !lv.contains_key(w)) {
                return Err(format!("after contraction entry {} mentions a later entry: the entries left are not well formed in the displayed order", j));
            }
            let mut memo = HashMap::new();
            let lty = self.st.subst_ty(ty, &lv, &mut memo);
            es0.push(Entry { ty: lty });
            let l = self.st.lvl(k as u32);
            lv.insert(vids[j], l);
        }
        let ty = self.st.inst_ty(hd.ty, &gens);
        let mut memo = HashMap::new();
        let ty = self.st.subst_ty(ty, &sub, &mut memo);
        // the type as an arrow type for SC; ≡ inside is read by SC itself
        let ty = match self.st.tyd(ty).clone() {
            Ty::Eqv(b, x, y) => self.st.arr(b, x, y),
            _ => ty,
        };
        let mut memo = HashMap::new();
        let ty0 = self.st.subst_ty(ty, &lv, &mut memo);
        let c0 = self.st.ctxs.intern(es0);
        let h0 = self.st.heads.intern(Head { ctx: c0, ty: ty0, disp: 0 });
        if let Some(nm) = self.st.head_names.get(&h).cloned() {
            self.st.head_names.entry(h0).or_insert(format!("{}₀", nm));
        }
        let csub: Vec<(usize, TmId)> = (0..n).filter(|j| !alive[*j]).map(|j| (j, sub.get(&vids[j]).copied().unwrap_or(gens[j]))).collect();
        let c = Contracted { h0, keep, sub: csub };
        self.st.mixed.insert(h, (h0, c.keep.clone()));
        self.contracted.insert(h, c.clone());
        Ok(c)
    }

    /// a type with its mixed-head instances at refl read through their
    /// contraction (see `simp_refl_tm`)
    pub(crate) fn simp_refl_ty(&mut self, t: TyId, memo: &mut HashMap<TmId, TmId>) -> R<TyId> {
        Ok(match self.st.tyd(t).clone() {
            Ty::Star => t,
            Ty::Multi(ins, out) => {
                let ins2: Vec<TmId> = ins.iter().map(|&x| self.simp_refl_tm(x, memo)).collect::<R<_>>()?;
                let o2 = self.simp_refl_tm(out, memo)?;
                self.st.ty(Ty::Multi(ins2, o2))
            }
            Ty::Arr(b, x, y) => {
                let b2 = self.simp_refl_ty(b, memo)?;
                let x2 = self.simp_refl_tm(x, memo)?;
                let y2 = self.simp_refl_tm(y, memo)?;
                self.st.ty(Ty::Arr(b2, x2, y2))
            }
            Ty::Eqv(b, x, y) => {
                let b2 = self.simp_refl_ty(b, memo)?;
                let x2 = self.simp_refl_tm(x, memo)?;
                let y2 = self.simp_refl_tm(y, memo)?;
                self.st.ty(Ty::Eqv(b2, x2, y2))
            }
            Ty::Gap(g, b, x, y) => {
                let b2 = self.simp_refl_ty(b, memo)?;
                let x2 = self.simp_refl_tm(x, memo)?;
                let y2 = self.simp_refl_tm(y, memo)?;
                self.st.ty(Ty::Gap(g, b2, x2, y2))
            }
        })
    }

    /// An instance of a mixed head whose removed entries are at exactly
    /// the values its contraction gives them (ends identified, ≡ arguments
    /// refl) is the instance of the contracted head at the kept arguments;
    /// a contracted head over one top cell whose type is the head's type
    /// (a unary composite) is that cell. Used only on contracted heads'
    /// types, which SC reads in the free (strict) structure.
    pub(crate) fn simp_refl_tm(&mut self, t: TmId, memo: &mut HashMap<TmId, TmId>) -> R<TmId> {
        if let Some(&r) = memo.get(&t) {
            return Ok(r);
        }
        let r = match self.st.tmd(t).clone() {
            Tm::Coh(h, args) => {
                let a2: Vec<TmId> = args.iter().map(|&x| self.simp_refl_tm(x, memo)).collect::<R<_>>()?;
                let mut r = self.st.tm(Tm::Coh(h, a2.clone()));
                if self.is_mixed_head(h) {
                    if let Ok(c) = self.contract_head(h).map(|c| c).and_then(|c| if c.sub.is_empty() { Err(String::new()) } else { Ok(c) }) {
                        let gens = self.head_gens_pub(h);
                        let mut s1: HashMap<VarId, TmId> = HashMap::new();
                        for &k in &c.keep {
                            if let Tm::Var(v) = self.st.tmd(gens[k]).clone() {
                                s1.insert(v, a2[k]);
                            }
                        }
                        let mut ok = true;
                        for &(i, u) in &c.sub {
                            let mut m = HashMap::new();
                            let ui = self.st.subst_tm(u, &s1, &mut m);
                            let ui = self.simp_refl_tm(ui, memo)?;
                            if ui != a2[i] {
                                ok = false;
                                break;
                            }
                        }
                        if ok {
                            let kept: Vec<TmId> = c.keep.iter().map(|&k| a2[k]).collect();
                            let u = self.unary_or(c.h0, kept.clone())?;
                            // h0's type is the arrow form of an ≡ head's: only
                            // the unary case keeps the instance's type
                            let eqv = matches!(self.st.tyd(self.st.heads.get(h).ty), Ty::Eqv(..));
                            if !eqv || kept.contains(&u) {
                                r = u;
                            }
                        }
                    }
                }
                r
            }
            Tm::MM(k, a) => {
                let a2: Vec<TmId> = a.iter().map(|&x| self.simp_refl_tm(x, memo)).collect::<R<_>>()?;
                self.st.tm(Tm::MM(k, a2))
            }
            _ => t,
        };
        memo.insert(t, r);
        Ok(r)
    }

    /// h0 at args, or the argument itself when h0 is a unary composite: one
    /// entry of top dimension, whose type is h0's type
    pub(crate) fn unary_or(&mut self, h0: HeadId, args: Vec<TmId>) -> R<TmId> {
        let hd = self.st.heads.get(h0).clone();
        let es = self.st.ctxs.get(hd.ctx).clone();
        let top = es.iter().map(|e| self.st.ty_dim(e.ty)).max().unwrap_or(0);
        let tops: Vec<usize> = (0..es.len()).filter(|&i| self.st.ty_dim(es[i].ty) == top).collect();
        if tops.len() == 1 && es[tops[0]].ty == hd.ty && !matches!(self.st.tyd(hd.ty), Ty::Star) {
            return Ok(args[tops[0]]);
        }
        Ok(self.st.tm(Tm::Coh(h0, args)))
    }

    /// (coh) over a mixed context: contract, then the side condition on
    /// (Θ₀, A₀); for a type ≡ only the coherence case.
    pub fn check_mixed_head(&mut self, h: HeadId) -> R<HeadInfo> {
        self.op_free_head(h)?;
        let hd = self.st.heads.get(h).clone();
        let gens = self.head_gens_pub(h);
        let ty = self.st.inst_ty(hd.ty, &gens);
        self.check_ty(ty)?;
        let eqv = matches!(self.st.tyd(hd.ty), Ty::Eqv(..));
        if matches!(self.st.tyd(ty), Ty::Star) {
            return Err("a coherence's type must be a cell type".into());
        }
        let c = self.contract_head(h)?;
        // at objects, the coherence case of x → x over the point (the
        // checker's SC files 1-cells under the operation case)
        let h0 = self.st.heads.get(c.h0).clone();
        if eqv {
            if let Ty::Arr(b, t0, u0) = self.st.tyd(h0.ty).clone() {
                if b == self.st.star {
                    // (coh!): SC(t ≡ u) iff ⟦t⟧ = ⟦u⟧, at objects t = u
                    if t0 == u0 {
                        let info = HeadInfo { coh_case: true };
                        self.heads.insert(h, info);
                        return Ok(info);
                    }
                    return Err("after contraction the type is x ≡ y with x and y different objects".into());
                }
            }
        }
        if std::env::var("KDIFF_DBG").is_ok() {
            let es0 = self.st.ctxs.get(h0.ctx).clone();
            let g0 = self.head_gens_pub(c.h0);
            let t0 = self.st.inst_ty(h0.ty, &g0);
            eprintln!("KCONTR {} entries {}: {}", hd.disp, es0.len(), self.pp_ty(t0));
        }
        self.plain_heads.insert(c.h0);
        let info = match self.check_head_internal(c.h0) {
            Ok(i) => i,
            Err(e) => {
                if std::env::var("KPLAN_DBG").is_ok() {
                    let es0 = self.st.ctxs.get(h0.ctx).clone();
                    let g0 = self.head_gens_pub(c.h0);
                    for (i, en) in es0.iter().enumerate() {
                        let t = self.st.inst_ty(en.ty, &g0);
                        eprintln!("  h0 entry {}: {}", i, self.pp_ty(t));
                    }
                    eprintln!("  steps {:?}", self.st.disps.get(hd.disp).steps);
                }
                return Err(format!("after contraction: {}", e));
            }
        };
        if eqv && !info.coh_case {
            return Err("after contraction the type is accepted by the operation case only; a type ≡ needs the coherence case".into());
        }
        let info = HeadInfo { coh_case: eqv || info.coh_case };
        self.heads.insert(h, info);
        // a mixed head whose contraction is a (SLOT-coh) head is one too
        if self.slot_heads.contains(&c.h0) {
            self.slot_heads.insert(h);
        }
        Ok(info)
    }
}

impl Checker {
    /// |c| := coh over (x, y, c : x ≡ y) at x → y, at the dimension of B
    pub fn coh_abs(&mut self, c: TmId) -> R<TmId> {
        let tc = self.infer(c)?;
        let t = self.coh_abs_at(c, tc)?;
        self.infer(t)?;
        Ok(t)
    }

    /// |c| for c of the given type, built without inferring c
    pub fn coh_abs_at(&mut self, c: TmId, tc: TyId) -> R<TmId> {
        let (b, x, y) = match self.st.tyd(tc).clone() {
            Ty::Eqv(b, x, y) => (b, x, y),
            _ => return Err("|c|: not a cell of type ≡".into()),
        };
        let k = self.st.ty_dim(b);
        let name: &'static str = Box::leak(format!("abs{}", k).into_boxed_str());
        let h = match self.canon.get(name) {
            Some(&h) => h,
            None => {
                let mut es = self.sphere(k);
                let tk = self.kcell_ty(k);
                let (a, bb) = (self.st.lvl(2 * k), self.st.lvl(2 * k + 1));
                let e = self.st.ty(Ty::Eqv(tk, a, bb));
                es.push(Entry { ty: tk });
                es.push(Entry { ty: tk });
                es.push(Entry { ty: e });
                let ty = self.st.arr(tk, a, bb);
                let h = self.mk_head(es, ty, "abs");
                self.canon.insert(name, h);
                h
            }
        };
        let mut sig = self.sphere_args(b);
        sig.extend([x, y, c]);
        let t = self.st.tm(Tm::Coh(h, sig));
        Ok(t)
    }

    /// refl_a := the coherence over the generic cell x of a's shape, at
    /// x ≡ x (a definition, not a rule)
    pub fn refl(&mut self, a: TmId) -> R<TmId> {
        let ta = self.infer(a)?;
        // a of type x ≡ y over B (dim B = k): the coherence over
        // (S_k, x y : T_k, a : x ≡ y) at a ≡ a
        if let Ty::Eqv(b0, x0, y0) = self.st.tyd(ta).clone() {
            if matches!(self.st.tyd(b0), Ty::Multi(..)) {
                return Err("refl at a cell of type ≡ over a multimap type is not built".into());
            }
            if matches!(self.st.tyd(b0), Ty::Eqv(..)) {
                // a of type ≡ over ≡ … over B (m levels of ≡, dim B = k):
                // the coherence over (S_k, x₁ y₁ : T_k, x₂ y₂ : x₁ ≡ y₁, …,
                // a : x_m ≡ y_m) at a ≡ a
                let mut lv = vec![];
                let mut t = ta;
                while let Ty::Eqv(b, x, y) = self.st.tyd(t).clone() {
                    lv.push((x, y));
                    t = b;
                }
                if !matches!(self.st.tyd(t), Ty::Star | Ty::Arr(..) | Ty::Gap(..)) {
                    return Err("refl at a cell of this type is not built".into());
                }
                lv.reverse();
                let m = lv.len();
                let k = self.st.ty_dim(t);
                let name: &'static str = Box::leak(format!("refl_eqv{}_{}", k, m).into_boxed_str());
                let h = match self.canon.get(name) {
                    Some(&h) => h,
                    None => {
                        let mut es = self.sphere(k);
                        let mut cur = self.kcell_ty(k);
                        let mut pos = 2 * k;
                        for _ in 0..m {
                            es.push(Entry { ty: cur });
                            es.push(Entry { ty: cur });
                            let (x, y) = (self.st.lvl(pos), self.st.lvl(pos + 1));
                            cur = self.st.ty(Ty::Eqv(cur, x, y));
                            pos += 2;
                        }
                        es.push(Entry { ty: cur });
                        let c = self.st.lvl(pos);
                        let ty = self.st.ty(Ty::Eqv(cur, c, c));
                        let h = self.mk_head(es, ty, "refl");
                        self.canon.insert(name, h);
                        h
                    }
                };
                let mut sig = self.sphere_args(t);
                for (x, y) in lv {
                    sig.extend([x, y]);
                }
                sig.push(a);
                let r = self.st.tm(Tm::Coh(h, sig));
                self.infer(r)?;
                return Ok(r);
            }
            let k = self.st.ty_dim(b0);
            let name: &'static str = Box::leak(format!("refl_eqv{}", k).into_boxed_str());
            let h = match self.canon.get(name) {
                Some(&h) => h,
                None => {
                    let mut es = self.sphere(k);
                    let tk = self.kcell_ty(k);
                    let (x, y, c) = (self.st.lvl(2 * k), self.st.lvl(2 * k + 1), self.st.lvl(2 * k + 2));
                    let e = self.st.ty(Ty::Eqv(tk, x, y));
                    es.push(Entry { ty: tk });
                    es.push(Entry { ty: tk });
                    es.push(Entry { ty: e });
                    let ty = self.st.ty(Ty::Eqv(e, c, c));
                    let h = self.mk_head(es, ty, "refl");
                    self.canon.insert(name, h);
                    h
                }
            };
            let mut sig = self.sphere_args(b0);
            sig.extend([x0, y0, a]);
            let t = self.st.tm(Tm::Coh(h, sig));
            self.infer(t)?;
            return Ok(t);
        }
        let k = self.st.ty_dim(ta);
        let name: &'static str = Box::leak(format!("refl{}", k).into_boxed_str());
        let h = match self.canon.get(name) {
            Some(&h) => h,
            None => {
                let mut es = self.sphere(k);
                let tk = self.kcell_ty(k);
                let x = self.st.lvl(2 * k);
                es.push(Entry { ty: tk });
                let ty = self.st.ty(Ty::Eqv(tk, x, x));
                let h = self.mk_head(es, ty, "refl");
                self.canon.insert(name, h);
                h
            }
        };
        let mut sig = self.sphere_args(ta);
        sig.push(a);
        let t = self.st.tm(Tm::Coh(h, sig));
        self.infer(t)?;
        Ok(t)
    }

    /// Inv(t) under the coherence rule: each case one coherence over a
    /// mixed context.
    pub fn inv_coh(&mut self, t: TmId) -> R<(TmId, TmId)> {
        if self.st.tms.len() > self.eqv_budget {
            return Err("over the audit's node budget".into());
        }
        if let Some(&r) = self.invcoh_memo.get(&t) {
            return Ok(r);
        }
        let r = self.inv_coh_raw(t);
        if let Ok(x) = r {
            self.invcoh_memo.insert(t, x);
        }
        r
    }

    /// fresh entries c, d : |c| ≡ t for a cell whose Inv is given
    fn given_entries(&mut self, t: TmId) -> R<(TmId, TmId)> {
        let c = self.st.tm(Tm::Des(DesKind::GivC, t));
        let d = self.st.tm(Tm::Des(DesKind::GivD, t));
        Ok((c, d))
    }



    fn grpd1_try(&mut self, t: TmId) -> R<Option<(TmId, TmId)>> {
        if self.grpd_datum.is_empty() && self.trunc_datum.is_empty() && self.trunc_reg.is_empty() && self.trunc_schemes.is_empty() {
            return Ok(None);
        }
        let tt = self.infer(t)?;
        let Ty::Arr(b, _, _) = self.st.tyd(tt).clone() else { return Ok(None) };
        if b == self.st.star {
            return Ok(None);
        }
        let Some((ins, c)) = self.op_parts(b) else { return Ok(None) };
        let Some((cc, dc)) = self.grpd1_any(c) else { return Ok(None) };
        if ins.is_empty() {
            return Ok(None);
        }
        let r = self.grpd1_inv(t, cc, dc)?;
        self.cohinv_datum += 1;
        self.datum_entries(t, r).map(Some)
    }

    /// use₁ at level 2 and up, in the last gap into an object with the datum
    fn grpd_up_try(&mut self, t: TmId) -> R<Option<(TmId, TmId)>> {
        if !self.datum_target(t)? {
            return Ok(None);
        }
        let r = self.grpd_up_inv(t).map_err(|e| {
            if std::env::var("KINV_DBG").is_ok() {
                eprintln!("use₁ above level 1 failed at {}: {}", self.pp(t), e);
            }
            e
        })?;
        self.cohinv_datum += 1;
        self.datum_entries(t, r).map(Some)
    }

    /// level 2 by grpd2.rs, whose terms acbca.rs reads, and level 3 and up by
    /// the cube (grpd3.rs)
    fn grpd_up_inv(&mut self, t: TmId) -> R<(TmId, TmId)> {
        if self.sph(t)?.1.len() == 2 { self.grpd2_inv(t) } else { self.cube_inv(t) }
    }

    /// Inv(t) from the datum, built and not kept as names: what the export
    /// writes for the names c⟨t⟩, d⟨t⟩ of a variable (S176)
    pub(crate) fn datum_inv_built(&mut self, t: TmId) -> R<Option<(TmId, TmId)>> {
        if self.grpd_datum.is_empty() && self.trunc_datum.is_empty() && self.trunc_reg.is_empty() && self.trunc_schemes.is_empty() {
            return Ok(None);
        }
        if let Some(k) = self.grpdk_level(t)? {
            return self.grpdk_inv(t, k).map(Some);
        }
        let tt = self.infer(t)?;
        let Ty::Arr(b, _, _) = self.st.tyd(tt).clone() else { return Ok(None) };
        if b == self.st.star {
            return Ok(None);
        }
        if let Some((ins, c)) = self.op_parts(b) {
            let Some((cc, dc)) = self.grpd1_any(c) else { return Ok(None) };
            if ins.is_empty() {
                return Ok(None);
            }
            return self.grpd1_inv(t, cc, dc).map(Some);
        }
        if self.datum_target(t)? {
            return self.grpd_up_inv(t).map(Some);
        }
        self.trunc1_inv(t)
    }

    /// Inv(t) derived from the datum. At a variable the two entries are
    /// kept as the names c⟨t⟩, d⟨t⟩ of the derivation just checked, so that
    /// after a substitution t := s they are read again at s (`renorm`):
    /// Inv of a let's parameter, substituted, is then Inv of the argument,
    /// whichever route that one takes (the rule, when s is a coherence)
    pub(crate) fn datum_entries(&mut self, t: TmId, r: (TmId, TmId)) -> R<(TmId, TmId)> {
        if matches!(self.st.tmd(t), Tm::Var(_)) {
            self.datum_named.insert(t);
            return self.given_entries(t);
        }
        Ok(r)
    }

    /// t is a cell that the datum route covers: of any level in the last
    /// gap into an object with a grpd₁ datum in scope, or of level k into a
    /// variable with a grpd_k datum
    pub(crate) fn datum_target(&mut self, t: TmId) -> R<bool> {
        if self.grpd_datum.is_empty() && self.trunc_datum.is_empty() && self.trunc_reg.is_empty() && self.trunc_schemes.is_empty() {
            return Ok(false);
        }
        if self.grpdk_level(t)?.is_some() {
            return Ok(true);
        }
        let mut ty = self.infer(t)?;
        loop {
            let Ty::Arr(b, _, _) = self.st.tyd(ty).clone() else { return Ok(false) };
            if b == self.st.star {
                return Ok(false);
            }
            if let Some((ins, c)) = self.op_parts(b) {
                return Ok(!ins.is_empty() && self.grpd1_any(c).is_some());
            }
            ty = b;
        }
    }

    fn inv_coh_raw(&mut self, t: TmId) -> R<(TmId, TmId)> {
        self.inv_coh_raw0(t)
    }

    /// The rule for variables and coherences, then the datum routes.
    fn inv_coh_raw0(&mut self, t: TmId) -> R<(TmId, TmId)> {
        let vc = matches!(self.st.tmd(t), Tm::Var(_) | Tm::Coh(..));
        if vc && !self.invrule_fail.contains(&t) {
            match self.inv_coh_rule(t) {
                Ok(r) => return Ok(r),
                Err(e) => {
                    if std::env::var("KINV_DBG").is_ok() {
                        eprintln!("inv rule failed at {}: {}", self.pp(t), e);
                    }
                    self.invrule_fail.insert(t);
                }
            }
        }
        // item 2: a cell into an object with the grpd₁ datum, at level 1
        // in the last gap: use₁, derived from the datum (grpd.rs)
        if let Some(r) = self.grpd1_try(t)? {
            return Ok(r);
        }
        // a cell of level 1 into a cone of legs with grpd₁ data
        if let Some(r) = self.cone_grpd_try(t)? {
            return Ok(r);
        }
        // a cell of level k into an object with the grpd_k datum, k ≥ 2 (grpdk.rs);
        // before the next route, which takes every other cell of `datum_target`
        if let Some(r) = self.grpdk_try(t)? {
            return Ok(r);
        }
        // and above level 1, through the cells after I (grpd2.rs, grpd3.rs)
        if let Some(r) = self.grpd_up_try(t)? {
            return Ok(r);
        }
        // a 2-cell into an object with the datum of trunc 1
        if let Some(r) = self.trunc1_try(t)? {
            return Ok(r);
        }
        // a Gray cell whose later factor is pseudo, from Inv(□) (ps.rs)
        if let Some(r) = self.ps_try(t)? {
            return Ok(r);
        }
        if let Some(r) = self.psn_try(t)? {
            return Ok(r);
        }
        if let Some(r) = self.mix_try(t)? {
            return Ok(r);
        }
        self.inv_coh_rule(t)
    }

    /// The pairs (j, k) for which the entries k, k + 1 of Δ are the two
    /// entries of Inv of the entry j: c : u ≡ v and d : |c| ≡ x, for x : u → v
    pub(crate) fn sig_inv_entries(&mut self, b: BrepId) -> R<Vec<(usize, usize)>> {
        let (_, es) = self.sig_entries(b)?;
        let mut out = vec![];
        for k in 1..es.len().saturating_sub(1) {
            let (Ty::Eqv(_, u, v), Ty::Eqv(_, ac, x)) = (self.st.tyd(es[k].ty).clone(), self.st.tyd(es[k + 1].ty).clone()) else { continue };
            let Tm::BVar(0, j) = *self.st.tmd(x) else { continue };
            let Ty::Arr(_, u2, v2) = self.st.tyd(es[j as usize].ty).clone() else { continue };
            let is_c = match self.st.tmd(ac).clone() {
                Tm::Coh(h, a) => self.st.head_named(h, &|n| n == "abs") && a.last().is_some_and(|&c| *self.st.tmd(c) == Tm::BVar(0, k as u32)),
                _ => false,
            };
            if is_c && u == u2 && v == v2 {
                out.push((j as usize, k));
            }
        }
        Ok(out)
    }

    /// The data in Δ, as (j, k, l): the entries k, k + 1 are Inv of the entry j
    /// (l = 0, `sig_inv_entries`), or the grpd_l datum of the carrier j. The
    /// level l is read off the type of the entry k, u_l ≡ v_l for (l − 1)-cells
    pub(crate) fn sig_data(&mut self, b: BrepId) -> R<Vec<(usize, usize, u32)>> {
        let mut out: Vec<_> = self.sig_inv_entries(b)?.into_iter().map(|(j, k)| (j, k, 0)).collect();
        let (_, es) = self.sig_entries(b)?;
        let ups = self.sig_upsilon(b)?;
        for j in (0..es.len()).filter(|&j| es[j].ty == self.st.star).collect::<Vec<_>>() {
            for k in j + 1..es.len().saturating_sub(1) {
                let (Ty::Eqv(mut t, _, _), Ty::Eqv(..)) = (self.st.tyd(es[k].ty).clone(), self.st.tyd(es[k + 1].ty).clone()) else { continue };
                let mut l = 0;
                while let Ty::Arr(b, _, _) = *self.st.tyd(t) {
                    t = b;
                    l += 1;
                }
                if l == 0 || t != self.st.star || self.st.open_ty(es[k].ty, &ups) != self.grpdk_datum_ty(ups[j], l, None)? {
                    continue;
                }
                if self.st.open_ty(es[k + 1].ty, &ups) == self.grpdk_datum_ty(ups[j], l, Some(ups[k]))? {
                    out.push((j, k, l));
                }
            }
        }
        Ok(out)
    }

    /// Inv of a 2-cell between maps V → C, from the datum of `trunc 1` of C
    /// (trunc1.ktt, `use2c` and `use2d`)
    fn trunc1_try(&mut self, t: TmId) -> R<Option<(TmId, TmId)>> {
        let Some(r) = self.trunc1_inv(t)? else { return Ok(None) };
        self.cohinv_datum += 1;
        self.datum_entries(t, r).map(Some)
    }

    fn trunc1_inv(&mut self, t: TmId) -> R<Option<(TmId, TmId)>> {
        if self.trunc1.is_empty() {
            return Ok(None);
        }
        let ty = self.infer(t)?;
        let Ty::Arr(b, f, g) = self.st.tyd(ty).clone() else { return Ok(None) };
        let Ty::Arr(m, x, y) = self.st.tyd(b).clone() else { return Ok(None) };
        let Ty::Arr(z, v, c) = self.st.tyd(m).clone() else { return Ok(None) };
        if z != self.st.star {
            return Ok(None);
        }
        let Ok((s, e)) = self.trunc_datum_of(c, 1) else { return Ok(None) };
        let args = [c, s, e, v, x, y, f, g, t];
        let r = (self.trunc1_at("use2c", &args)?, self.trunc1_at("use2d", &args)?);
        self.infer(r.0)?;
        self.infer(r.1)?;
        Ok(Some(r))
    }

    /// (T-lim) at grpd₁, for a cone of legs L: Inv of a cell t : u → v into L.
    /// The legs t ▹ π_j have Inv, from the data of the A_j. So Λ(t ▹ π⃗) has Inv
    /// (`lamc_inv`), and it is ≡ t (`cu_eta`)
    fn cone_grpd_try(&mut self, t: TmId) -> R<Option<(TmId, TmId)>> {
        let Some(r) = self.cone_grpd_inv(t)? else { return Ok(None) };
        self.cohinv_datum += 1;
        self.datum_entries(t, r).map(Some)
    }

    fn cone_grpd_inv(&mut self, t: TmId) -> R<Option<(TmId, TmId)>> {
        let tt = self.infer(t)?;
        let Ty::Arr(m, _, _) = self.st.tyd(tt).clone() else { return Ok(None) };
        if m == self.st.star {
            return Ok(None);
        }
        let Some((ins, l)) = self.op_parts(m) else { return Ok(None) };
        let Tm::Sg(SgK::Car(0), b, a) = self.st.tmd(l).clone() else { return Ok(None) };
        if ins.is_empty() || !a.is_empty() || self.lamc_read(t).is_some() {
            return Ok(None);
        }
        let Some(legs) = self.cone_legs(b) else { return Ok(None) };
        let mut data = vec![];
        for &x in &legs {
            let Some(d) = self.grpd1_any(x) else { return Ok(None) };
            data.push(d);
        }
        for (j, (c, d)) in data.into_iter().enumerate() {
            let pi = self.st.tm(Tm::Sg(SgK::Up(j as u32 + 1), b, vec![]));
            let mj = self.whisk_r(t, pi)?;
            let r = self.grpd1_inv(mj, c, d)?;
            self.invcoh_memo.entry(mj).or_insert(r);
        }
        // LamCU(t ▹ π⃗) is the move of Λ(t ▹ π⃗) along η at u and v
        let (_, u, v) = self.arr_parts(tt, "a cell into a cone")?;
        let mut m = vec![];
        for j in 1..=legs.len() {
            let pi = self.st.tm(Tm::Sg(SgK::Up(j as u32), b, vec![]));
            m.push(self.whisk_r(t, pi)?);
        }
        let (phi, lp, ..) = self.cone_lamcu_parts(b, u, v, &m)?;
        let (eu, ev) = (self.cone_eta_eq(b, u)?, self.cone_eta_eq(b, v)?);
        let x = self.mv(lp.phi, eu, ev)?;
        let (c, d) = self.inv_coh_rule(x)?;
        let n = ins.len();
        let h = self.mf_head(&format!("mvmv{}", n), &mut |ck, g| {
            let ws = ck.objs_n(g, n, "W");
            let ll = g.v(ck, "L", ck.st.star);
            let mt = ck.st.multi(ws, ll);
            let (mut a, mut k, mut e) = (vec![], vec![], vec![]);
            for z in ["u", "v"] {
                let x: Vec<TmId> = (0..3).map(|i| g.v(ck, &format!("{}{}", z, i), mt)).collect();
                let t = ck.eqv_of(x[0], x[1])?;
                k.push(g.v(ck, &format!("k{}", z), t));
                let t = ck.eqv_of(x[1], x[2])?;
                e.push(g.v(ck, &format!("e{}", z), t));
                a.push(x[0]);
            }
            let t = ck.st.arr(mt, a[0], a[1]);
            let m = g.v(ck, "m", t);
            let l = ck.mv(m, k[0], k[1])?;
            let l = ck.mv(l, e[0], e[1])?;
            let (p, q) = (ck.etr_any(k[0], e[0])?, ck.etr_any(k[1], e[1])?);
            let r = ck.mv(m, p, q)?;
            ck.eqv_of(l, r)
        })?;
        let mut args = ins;
        args.push(l);
        for z in 0..2 {
            let ((_, x0, x1), (_, _, x2)) = (self.eq_ends(lp.kap[z])?, self.eq_ends([eu, ev][z])?);
            args.extend([x0, x1, x2, lp.kap[z], [eu, ev][z]]);
        }
        args.push(lp.ci);
        let h = self.coh_at(h, args)?;
        let e = self.cu_eta(b, t)?;
        if self.eq_ends(e)?.1 != phi {
            return Err("internal: Inv of a cell into a cone of legs".into());
        }
        let d = self.mf_chain(vec![d, h, e])?;
        Ok(Some((c, d)))
    }

    pub(crate) fn inv_coh_rule(&mut self, t: TmId) -> R<(TmId, TmId)> {
        match self.st.tmd(t).clone() {
            Tm::Var(v) => {
                if let Some(&el) = self.inv_hyp2.get(&v) {
                    return Ok(el);
                }
                Err("a variable without Inv entries".into())
            }
            // |e| for e of type ≡: Inv(|e|) = (e, refl_{|e|})
            Tm::Coh(h, sig) if self.st.head_named(h, &|n| n == "abs") => {
                let e = *sig.last().ok_or("abs: no argument")?;
                let r = self.refl(t)?;
                Ok((e, r))
            }
            // Λ on cells into a cone, from its legs' Inv (laminv.rs)
            Tm::Coh(..) if self.lamc_read(t).is_some() => self.lamc_inv(t),
            Tm::Coh(h, sig) => {
                let info = self.check_head(h)?;
                // an operation over a mixed context (a move mv(m, k₀, k₁),
                // say) is treated like any other: the heads c and d below
                // are over the mixed context and its two Inv entries, and
                // check_head contracts them
                let hd = self.st.heads.get(h).clone();
                let es = self.st.ctxs.get(hd.ctx).clone();
                let n = es.len();
                // the invertible top cells of the result's dimension
                let mut tops = vec![];
                if !info.coh_case {
                    let mut used = vec![false; n];
                    for e in &es {
                        let mut memo = HashMap::new();
                        let mut ls = vec![];
                        self.st.map_ty(e.ty, 0, &mut |_, nd, _| {
                            if let Tm::Lvl(i) = nd {
                                ls.push(*i);
                            }
                            None
                        }, &mut memo);
                        for i in ls {
                            if (i as usize) < n {
                                used[i as usize] = true;
                            }
                        }
                    }
                    let dim = self.st.ty_dim(hd.ty);
                    let mut all = vec![];
                    for i in 0..n {
                        // an entry of type ≡ is not a top cell
                        if matches!(self.st.tyd(es[i].ty), Ty::Eqv(..)) {
                            continue;
                        }
                        if !used[i] && self.st.ty_dim(es[i].ty) >= 1 {
                            if let Ok(el) = self.inv_coh(sig[i]) {
                                all.push((i, el));
                            }
                        }
                    }
                    if all.is_empty() {
                        return Err("op case with no invertible top cell".into());
                    }
                    // first the invertible top cells of the result's
                    // dimension; then every invertible locally maximal cell
                    let same: Vec<_> = all.iter().copied().filter(|(i, _)| self.st.ty_dim(es[*i].ty) == dim).collect();
                    if !same.is_empty() && same.len() < all.len() {
                        if let Ok(r) = self.inv_coh_with(t, h, &sig, &es, &same) {
                            return Ok(r);
                        }
                    }
                    tops = all;
                }
                self.inv_coh_with(t, h, &sig, &es, &tops)
            }
            // §5

            // §5: comparison cells and lifts are operations of type ≡, and
            // x⁻¹ is |c⁻¹|: each supplies its element of Inv directly, so
            // the audit takes it as given (fresh entries, as a hypothesis)
            _ if self.eqv_cmp_cell_pub(t) => self.given_entries(t),
            Tm::Opq(o, s) => match self.opq_inv.get(&o).copied() {
                Some((oc, od)) => {
                    let c = self.st.tm(Tm::Opq(oc, s.clone()));
                    let d = self.st.tm(Tm::Opq(od, s));
                    Ok((c, d))
                }
                None => Err("an opaque head whose body has no Inv".into()),
            },
            Tm::Des(..) => Err("an inverse projection (gone)".into()),
            // a universal cell whose signature has the two entries of its Inv
            Tm::Sg(SgK::Up(j), b, a) => match self.sig_inv_entries(b)?.iter().find(|x| x.0 == j as usize) {
                Some(&(_, k)) => {
                    let c = self.st.tm(Tm::Sg(SgK::Up(k as u32), b, a.clone()));
                    let d = self.st.tm(Tm::Sg(SgK::Up(k as u32 + 1), b, a));
                    Ok((c, d))
                }
                None => Err("a universal cell without Inv entries in its signature".into()),
            },
            // planar substitution of maps around a cell x
            Tm::MM(Mm::Comp, a) => self.mcomp_inv(t, &a),
            _ => Err(format!("no rule builds Inv of {} (not a variable with Inv entries, a coherence, or a cell into an object with a grpd₁ datum)", self.pp(t))),
        }
    }


    fn inv_coh_with(&mut self, _t: TmId, h: HeadId, sig: &[TmId], es: &[Entry], tops: &[(usize, (TmId, TmId))]) -> R<(TmId, TmId)> {
        let hd = self.st.heads.get(h).clone();
        let n = es.len();
                // Δ: h's context, and c_i, d_i for each invertible top cell
                let mut es2 = es.to_vec();
                let mut sig2 = sig.to_vec();
                for &(i, (c, d)) in tops {
                    let (b, gs, gt) = match self.st.tyd(es[i].ty).clone() {
                        Ty::Arr(b, a, bb) => (b, a, bb),
                        _ => return Err("a top cell that is not an arrow".into()),
                    };
                    let ce = self.st.ty(Ty::Eqv(b, gs, gt));
                    let ci = self.st.lvl(es2.len() as u32);
                    es2.push(Entry { ty: ce });
                    // |c_i| over the closed context
                    let k = self.st.ty_dim(b);
                    self.coh_abs_head(k)?;
                    let ha = self.canon[&*Box::leak(format!("abs{}", k).into_boxed_str())];
                    let mut sa = self.sphere_args(b);
                    sa.extend([gs, gt, ci]);
                    let ab = self.st.tm(Tm::Coh(ha, sa));
                    let xi = self.st.lvl(i as u32);
                    let de = self.st.ty(Ty::Eqv(es[i].ty, ab, xi));
                    es2.push(Entry { ty: de });
                    sig2.push(c);
                    sig2.push(d);
                }
                let ctx2 = self.st.ctxs.intern(es2.clone());
                if let Some(nm) = self.st.ctx_names.get(&hd.ctx).cloned() {
                    let mut nm = nm;
                    for &(i, _) in tops {
                        let x = nm.get(i).cloned().unwrap_or_default();
                        nm.push(format!("c_{}", x));
                        nm.push(format!("d_{}", x));
                    }
                    self.st.ctx_names.entry(ctx2).or_insert(nm);
                }
                let (bh, s, u) = self.arr_parts(hd.ty, "Inv")?;
                let cty = self.st.ty(Ty::Eqv(bh, s, u));
                let hc = self.st.heads.intern(Head { ctx: ctx2, ty: cty, disp: 0 });
                let hc = self.displayed(hc);
                self.check_head(hc).map_err(|e| format!("c: {}", e))?;
                let ct = self.st.tm(Tm::Coh(hc, sig2.clone()));
                self.infer(ct)?;
                // d : |c| ≡ h[…] over the same context
                let all: Vec<TmId> = (0..es2.len() as u32).map(|j| self.st.lvl(j)).collect();
                let cl = self.st.tm(Tm::Coh(hc, all.clone()));
                let k = self.st.ty_dim(bh);
                self.coh_abs_head(k)?;
                let ha = self.canon[&*Box::leak(format!("abs{}", k).into_boxed_str())];
                let mut sa = self.sphere_args(bh);
                sa.extend([s, u, cl]);
                let ab = self.st.tm(Tm::Coh(ha, sa));
                let hl = self.st.tm(Tm::Coh(h, all[..n].to_vec()));
                let dty = self.st.ty(Ty::Eqv(hd.ty, ab, hl));
                let hdd = self.st.heads.intern(Head { ctx: ctx2, ty: dty, disp: 0 });
                let hdd = self.displayed(hdd);
                self.check_head(hdd).map_err(|e| format!("d: {}", e))?;
                let dt = self.st.tm(Tm::Coh(hdd, sig2));
                self.infer(dt)?;
                Ok((ct, dt))
    }

    fn coh_abs_head(&mut self, k: u32) -> R<()> {
        let name: &'static str = Box::leak(format!("abs{}", k).into_boxed_str());
        if self.canon.contains_key(name) {
            return Ok(());
        }
        let mut es = self.sphere(k);
        let tk = self.kcell_ty(k);
        let (a, bb) = (self.st.lvl(2 * k), self.st.lvl(2 * k + 1));
        let e = self.st.ty(Ty::Eqv(tk, a, bb));
        es.push(Entry { ty: tk });
        es.push(Entry { ty: tk });
        es.push(Entry { ty: e });
        let ty = self.st.arr(tk, a, bb);
        let h = self.mk_head(es, ty, "abs");
        self.canon.insert(name, h);
        Ok(())
    }

    /// Audit hook for the coherence rule.
    pub fn cohinv_audit(&mut self, t: TmId) {
        let Some(mut a) = self.cohinv_audit.take() else { return };
        if self.eqv_cmp_cell_pub(t) || matches!(self.st.tmd(t), Tm::Des(..)) {
            self.cohinv_given += 1;
            a.0 += 1;
            self.cohinv_audit = Some(a);
            return;
        }
        self.eqv_budget = self.st.tms.len() + 200_000;
        let r = self.inv_coh(t);
        self.eqv_budget = usize::MAX;
        match r {
            Ok((c, d)) => {
                a.0 += 1;
                let sz = crate::stats::dag_size(&self.st, c) + crate::stats::dag_size(&self.st, d);
                a.3 = a.3.max(sz);
                a.4 += sz as u64;
            }
            Err(e) => {
                a.1 += 1;
                if std::env::var("KCHECK_EQV_DEBUG").is_ok() {
                    eprintln!("cohinv-audit: {}: {}", self.pp(t), e);
                }
                let key: String = e.chars().take(90).collect();
                *a.2.entry(key).or_insert(0) += 1;
            }
        }
        self.cohinv_audit = Some(a);
    }
}

impl Checker {
    /// §2.1 (eqv), with two inverses: for t : x → y over B, s, s′ : y → x,
    /// l : s ; t ≡ 1_y and r : t ; s′ ≡ 1_x, eqv : x ≡ y and
    /// eqv° : |eqv| ≡ t. One primitive head per dimension of B, and one more
    /// for t between maps x, y : V → W in the first gap (the rule is for t in
    /// any gap): its context and type are the same with `->[0]` for t, s, s′.
    pub fn eqv_op(&mut self, t: TmId, s: TmId, l: TmId, s2: TmId, r: TmId, second: bool) -> R<TmId> {
        let tt = self.infer(t)?;
        let (b, x, y) = self.cell_parts(tt, "(eqv)")?;
        if matches!(self.st.tyd(b), Ty::Multi(..)) {
            return Err("(eqv) at a multimap type is not in this slice".into());
        }
        let first = matches!(self.st.tyd(tt), Ty::Gap(..));
        if !first && self.ty_has_gap(b) {
            return Err("(eqv) for a cell over a cell in an inner gap is not in this slice".into());
        }
        let k = self.st.ty_dim(b);
        let o = self.eqv_prim(k, second, first)?;
        let mut args = self.sphere_args(b);
        args.extend([x, y, t, s, l, s2, r]);
        let e = self.st.tm(Tm::Opq(o, args));
        self.infer(e)?;
        Ok(e)
    }

    /// t ; s for cells between maps in the first gap: the composite over the
    /// globular context, whose instance stands in the gap of its arguments
    fn comp_first(&mut self, b: TyId, x: TmId, t: TmId, y: TmId, s: TmId, z: TmId) -> TmId {
        let h = self.canon["comp1"];
        let mut sig = self.sphere_args(b);
        sig.extend([x, y, t, z, s]);
        self.st.tm(Tm::Coh(h, sig))
    }

    /// 1_x in the first gap: the coherence over a map x at `x ->[0] x`
    fn id_first(&mut self, b: TyId, x: TmId) -> TmId {
        let mut es = self.sphere(1);
        let tk = self.kcell_ty(1);
        let a = self.st.lvl(2);
        es.push(Entry { ty: tk });
        let ty = self.st.ty(Ty::Gap(0, tk, a, a));
        let h = self.mk_head(es, ty, "id_first");
        let mut sig = self.sphere_args(b);
        sig.push(x);
        self.st.tm(Tm::Coh(h, sig))
    }

    /// |c| in the first gap, for c : x ≡ y between maps
    fn abs_first(&mut self, b: TyId, x: TmId, y: TmId, c: TmId) -> TmId {
        let mut es = self.sphere(1);
        let tk = self.kcell_ty(1);
        let (a, bb) = (self.st.lvl(2), self.st.lvl(3));
        let e = self.st.ty(Ty::Eqv(tk, a, bb));
        for t in [tk, tk, e] {
            es.push(Entry { ty: t });
        }
        let ty = self.st.ty(Ty::Gap(0, tk, a, bb));
        let h = self.mk_head(es, ty, "abs_first");
        let mut sig = self.sphere_args(b);
        sig.extend([x, y, c]);
        self.st.tm(Tm::Coh(h, sig))
    }

    fn eqv_prim(&mut self, k: u32, second: bool, first: bool) -> R<crate::syntax::OpqId> {
        if let Some(&o) = self.eqv_prims.get(&(k, second, first)) {
            return Ok(o);
        }
        if first && k != 1 {
            return Err("(eqv) in the first gap is for cells between maps".into());
        }
        let mut xs: Vec<VarId> = vec![];
        let mut b = self.st.star;
        for i in 0..k {
            let a = self.st.fresh_var(&format!("a{}", i), b);
            let a2 = self.st.fresh_var(&format!("b{}", i), b);
            xs.push(a);
            xs.push(a2);
            let (at, bt) = (self.st.var(a), self.st.var(a2));
            b = self.st.arr(b, at, bt);
        }
        let xv = self.st.fresh_var("x", b);
        let yv = self.st.fresh_var("y", b);
        let (x, y) = (self.st.var(xv), self.st.var(yv));
        let cell = |ck: &mut Checker, s: TmId, u: TmId| if first { ck.st.ty(Ty::Gap(0, b, s, u)) } else { ck.st.arr(b, s, u) };
        let txy = cell(self, x, y);
        let tyx = cell(self, y, x);
        let tv = self.st.fresh_var("t", txy);
        let sv = self.st.fresh_var("s", tyx);
        let (t, s) = (self.st.var(tv), self.st.var(sv));
        let st_ = if first { self.comp_first(b, y, s, x, t, y) } else { self.comp(s, t)? };
        let iy = if first { self.id_first(b, y) } else { self.id(y)? };
        let tyy = cell(self, y, y);
        let lty = self.st.ty(Ty::Eqv(tyy, st_, iy));
        let lv = self.st.fresh_var("l", lty);
        let s2v = self.st.fresh_var("s'", tyx);
        let s2 = self.st.var(s2v);
        let ts2 = if first { self.comp_first(b, x, t, y, s2, x) } else { self.comp(t, s2)? };
        let ix = if first { self.id_first(b, x) } else { self.id(x)? };
        let txx = cell(self, x, x);
        let rty = self.st.ty(Ty::Eqv(txx, ts2, ix));
        let rv = self.st.fresh_var("r", rty);
        xs.extend([xv, yv, tv, sv, lv, s2v, rv]);
        let eqv_ty = self.st.ty(Ty::Eqv(b, x, y));
        let mut lvm: HashMap<VarId, TmId> = HashMap::new();
        let mut es = vec![];
        for (i, v) in xs.iter().enumerate() {
            let ty = self.st.vars[*v as usize].ty;
            let mut memo = HashMap::new();
            let ty = self.st.subst_ty(ty, &lvm, &mut memo);
            es.push(Entry { ty });
            let li = self.st.lvl(i as u32);
            lvm.insert(*v, li);
        }
        let c = self.st.ctxs.intern(es);
        let names: Vec<String> = xs.iter().map(|v| self.st.vars[*v as usize].name.clone()).collect();
        self.st.ctx_names.entry(c).or_insert(names);
        let n = xs.len();
        let mut explicit = vec![false; n];
        for j in n - 5..n {
            explicit[j] = true;
        }
        let ty = if !second {
            eqv_ty
        } else {
            let e0 = self.eqv_prim(k, false, first)?;
            let args: Vec<TmId> = xs.iter().map(|v| self.st.var(*v)).collect();
            let e = self.st.tm(Tm::Opq(e0, args));
            let ae = if first { self.abs_first(b, x, y, e) } else { self.coh_abs(e)? };
            self.st.ty(Ty::Eqv(txy, ae, t))
        };
        let mut memo = HashMap::new();
        let tyl = self.st.subst_ty(ty, &lvm, &mut memo);
        let o = self.st.opqs.len() as crate::syntax::OpqId;
        let dummy = self.st.lvl(0);
        let nm = if second { "eqvo" } else { "eqv" };
        self.st.opqs.push(crate::syntax::OpqDef { name: nm.into(), ctx: c, ty: tyl, body: dummy, explicit, prim: true });
        self.eqv_prims.insert((k, second, first), o);
        Ok(o)
    }
}

impl Checker {
    /// c⁻¹ : v ≡ u for c : u ≡ v, the coherence over (u, v, c) at v ≡ u
    pub fn eqv_sym(&mut self, c: TmId) -> R<TmId> {
        let tc = self.infer(c)?;
        let (b, x, y) = match self.st.tyd(tc).clone() {
            Ty::Eqv(b, x, y) => (b, x, y),
            _ => return Err("c⁻¹: not a cell of type ≡".into()),
        };
        let k = self.st.ty_dim(b);
        let name: &'static str = Box::leak(format!("sym{}", k).into_boxed_str());
        let h = match self.canon.get(name) {
            Some(&h) => h,
            None => {
                let mut es = self.sphere(k);
                let tk = self.kcell_ty(k);
                let (a, bb) = (self.st.lvl(2 * k), self.st.lvl(2 * k + 1));
                let e = self.st.ty(Ty::Eqv(tk, a, bb));
                es.push(Entry { ty: tk });
                es.push(Entry { ty: tk });
                es.push(Entry { ty: e });
                let ty = self.st.ty(Ty::Eqv(tk, bb, a));
                let h = self.mk_head(es, ty, "sym");
                self.canon.insert(name, h);
                h
            }
        };
        let mut sig = self.sphere_args(b);
        sig.extend([x, y, c]);
        let t = self.st.tm(Tm::Coh(h, sig));
        self.infer(t)?;
        Ok(t)
    }

    /// The head of λ or ρ at dimension k: over the sphere, u, v : the k-cell
    /// type, x : u → v, c : u ≡ v, d : |c| ≡ x, at
    /// |c⁻¹| ; x → id(v) (λ) or x ; |c⁻¹| → id(u) (ρ).
    fn des_head(&mut self, k: u32, lam: bool) -> R<HeadId> {
        let name: &'static str = Box::leak(format!("{}{}", if lam { "inv_lam" } else { "inv_rho" }, k).into_boxed_str());
        if let Some(&h) = self.canon.get(name) {
            return Ok(h);
        }
        let mut es = self.sphere(k);
        let tk = self.kcell_ty(k);
        es.push(Entry { ty: tk });
        es.push(Entry { ty: tk });
        // generic variables for the sphere, u and v
        let mut vs: Vec<VarId> = vec![];
        let mut tms: Vec<TmId> = vec![];
        for (i, e) in es.iter().enumerate() {
            let ty = self.st.inst_ty(e.ty, &tms);
            let v = self.st.fresh_var(&format!("g{}", i), ty);
            vs.push(v);
            tms.push(self.st.var(v));
        }
        let n = tms.len();
        let (u, v) = (tms[n - 2], tms[n - 1]);
        let b = self.st.inst_ty(tk, &tms[..n - 2]);
        let xt = self.st.arr(b, u, v);
        let xv = self.st.fresh_var("x", xt);
        let x = self.st.var(xv);
        let ct = self.st.ty(Ty::Eqv(b, u, v));
        let cv = self.st.fresh_var("c", ct);
        let c = self.st.var(cv);
        let ac = self.coh_abs(c)?;
        let dt = self.st.ty(Ty::Eqv(xt, ac, x));
        let dv = self.st.fresh_var("d", dt);
        vs.extend([xv, cv, dv]);
        let ci = self.eqv_sym(c)?;
        let l = self.coh_abs(ci)?;
        let ty = if lam {
            let cmp = self.comp(l, x)?;
            let i = self.id(v)?;
            let vv = self.st.arr(b, v, v);
            self.st.arr(vv, cmp, i)
        } else {
            let cmp = self.comp(x, l)?;
            let i = self.id(u)?;
            let uu = self.st.arr(b, u, u);
            self.st.arr(uu, cmp, i)
        };
        let mut sub: HashMap<VarId, TmId> = HashMap::new();
        for (i, &w) in vs.iter().enumerate() {
            sub.insert(w, self.st.lvl(i as u32));
        }
        let mut entries = vec![];
        for &w in &vs {
            let wt = self.st.vars[w as usize].ty;
            let mut memo = HashMap::new();
            let lt = self.st.subst_ty(wt, &sub, &mut memo);
            entries.push(Entry { ty: lt });
        }
        let mut memo = HashMap::new();
        let lty = self.st.subst_ty(ty, &sub, &mut memo);
        let h = self.mk_head(entries, lty, if lam { "inv_lam" } else { "inv_rho" });
        self.check_head(h).map_err(|e| format!("{}: {}", name, e))?;
        self.canon.insert(name, h);
        Ok(h)
    }

    /// inv_l, inv_r, λ, ρ of x as definitions from Inv(x) = (c, d):
    /// inv_l(x) = inv_r(x) := |c⁻¹|, λ and ρ are coherences over (x, c, d).
    /// When Inv(x) is not built, or its entries are not in scope, the
    /// projection stays a (DES) node.
    pub fn des(&mut self, k: DesKind, x: TmId) -> R<TmId> {
        let raw = self.st.tm(Tm::Des(k, x));
        if matches!(k, DesKind::GivC | DesKind::GivD) {
            return Ok(raw);
        }
        let Ok((c, d)) = self.inv_coh(x) else { return Ok(raw) };
        let tx = self.infer(x)?;
        let (b, u, v) = self.arr_parts(tx, "a destructor's argument")?;
        match k {
            DesKind::L | DesKind::R => {
                let ci = self.eqv_sym(c)?;
                self.coh_abs(ci)
            }
            DesKind::Lam | DesKind::Rho => {
                let kd = self.st.ty_dim(b);
                let h = self.des_head(kd, k == DesKind::Lam)?;
                let mut sig = self.sphere_args(b);
                sig.extend([u, v, x, c, d]);
                let t = self.st.tm(Tm::Coh(h, sig));
                self.infer(t)?;
                Ok(t)
            }
            _ => Ok(raw),
        }
    }
}

impl Checker {
    /// After a substitution: the definitions that read Inv of their argument
    /// (inv_l, inv_r, λ, ρ, and c⟨t⟩, d⟨t⟩ of a pending former) are read
    /// again at the substituted argument, so that a definition used through
    /// a `let` and the same definition written directly are one term. Also
    /// among the arguments of a former: the cube of a cell has it there.
    pub fn renorm(&mut self, t: TmId) -> R<TmId> {
        let mut memo = std::mem::take(&mut self.renorm_memo);
        let r = self.renorm_inv(t, &mut memo);
        self.renorm_memo = memo;
        r
    }

    fn renorm_ty(&mut self, t: TyId, memo: &mut HashMap<TmId, TmId>) -> R<TyId> {
        let r = match self.st.tyd(t).clone() {
            Ty::Star => return Ok(t),
            Ty::Multi(ins, out) => {
                let ins = ins.iter().map(|&x| self.renorm_inv(x, memo)).collect::<R<Vec<_>>>()?;
                Ty::Multi(ins, self.renorm_inv(out, memo)?)
            }
            Ty::Arr(b, x, y) => Ty::Arr(self.renorm_ty(b, memo)?, self.renorm_inv(x, memo)?, self.renorm_inv(y, memo)?),
            Ty::Eqv(b, x, y) => Ty::Eqv(self.renorm_ty(b, memo)?, self.renorm_inv(x, memo)?, self.renorm_inv(y, memo)?),
            Ty::Gap(g, b, x, y) => Ty::Gap(g, self.renorm_ty(b, memo)?, self.renorm_inv(x, memo)?, self.renorm_inv(y, memo)?),
        };
        Ok(self.st.ty(r))
    }

    pub fn renorm_inv(&mut self, t: TmId, memo: &mut HashMap<TmId, TmId>) -> R<TmId> {
        if let Some(&r) = memo.get(&t) {
            return Ok(r);
        }
        let r = match self.st.tmd(t).clone() {
            Tm::Coh(_, s) | Tm::Opq(_, s) | Tm::MM(_, s) | Tm::Sg(_, _, s) | Tm::Res(_, s) => {
                let mut s2 = Vec::with_capacity(s.len());
                for &x in &s {
                    s2.push(self.renorm_inv(x, memo)?);
                }
                // and in the type C that a (con) displays
                let (mut sk, mut rk) = (SgK::ArrL, ResK::Cell(Row::R));
                let mut same = s2 == s;
                match self.st.tmd(t).clone() {
                    Tm::Sg(k, ..) => {
                        sk = match k {
                            SgK::Nat(c) => SgK::Nat(self.renorm_ty(c, memo)?),
                            SgK::NatB(c) => SgK::NatB(self.renorm_ty(c, memo)?),
                            SgK::NatV(c, w) => SgK::NatV(self.renorm_ty(c, memo)?, w),
                            SgK::NatVB(c, w) => SgK::NatVB(self.renorm_ty(c, memo)?, w),
                            SgK::Unit(c) => SgK::Unit(self.renorm_ty(c, memo)?),
                            SgK::UnitB(c) => SgK::UnitB(self.renorm_ty(c, memo)?),
                            SgK::ArrU(c) => SgK::ArrU(self.renorm_ty(c, memo)?),
                            SgK::ArrUB(c) => SgK::ArrUB(self.renorm_ty(c, memo)?),
                            k => k,
                        };
                        same &= sk == k;
                    }
                    Tm::Res(k, _) => {
                        rk = match k {
                            ResK::Cell(_) => k,
                            ResK::U(r, c) => ResK::U(r, self.renorm_ty(c, memo)?),
                            ResK::UB(r, c) => ResK::UB(r, self.renorm_ty(c, memo)?),
                            ResK::Pt(r, c) => ResK::Pt(r, self.renorm_ty(c, memo)?),
                            ResK::PtB(r, c) => ResK::PtB(r, self.renorm_ty(c, memo)?),
                        };
                        same &= rk == k;
                    }
                    _ => {}
                }
                if same {
                    t
                } else {
                    let n = match self.st.tmd(t).clone() {
                        Tm::Coh(h, _) => Tm::Coh(h, s2),
                        Tm::Opq(o, _) => Tm::Opq(o, s2),
                        Tm::MM(m, _) => Tm::MM(m, s2),
                        Tm::Sg(_, b, _) => Tm::Sg(sk, b, s2),
                        Tm::Res(_, _) => Tm::Res(rk, s2),
                        _ => return Err("internal: renorm".into()),
                    };
                    self.st.tm(n)
                }
            }
            Tm::Des(k, x) => {
                let x2 = self.renorm_inv(x, memo)?;
                match k {
                    // under the binder of a displayed type: no term of the context
                    _ if self.st.has_dangling_bvar(x2) => self.st.tm(Tm::Des(k, x2)),
                    DesKind::GivC | DesKind::GivD => match self.inv_coh(x2) {
                        Ok((c, d)) => if k == DesKind::GivC { c } else { d },
                        // review H-1: a name of a derivation is not kept
                        // when Inv of the argument cannot be built
                        Err(e) if self.datum_named.contains(&x) => return Err(format!("Inv of {} (for the parameter {}): {}", self.pp(x2), self.pp(x), e)),
                        Err(_) => self.st.tm(Tm::Des(k, x2)),
                    },
                    _ => self.des(k, x2)?,
                }
            }
            _ => t,
        };
        memo.insert(t, r);
        Ok(r)
    }
}
