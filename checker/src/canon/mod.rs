//! `kcheck --canon`: the canonicity evaluator of notes/canonicity-algorithm.md.
//!
//! An untrusted producer in the sense of notes/trust-policy.md. For a
//! checked term t it computes a value v and a witness w : t ≡ v, and hands
//! the witness to the kernel (`Checker::infer`), which must give it the
//! type t ≡ v. Nothing the evaluator computes is believed without that
//! check, and every auxiliary head it needs goes through the elaborator's
//! ordinary `coh` and `con` paths.
//!
//! Points, terms of type (⊤, …, ⊤ ▸ A) or ( ▸ A), are evaluated by `point`
//! (§8 of the note), with every former of the sheet but
//! (img) and (fill). `over` has the points of structures over ⋆ (§8.7). For any other term, this file does the steps that
//! (con-β) gives:
//! - a `con` head J applied at arguments whose last two are u, refl_u is
//!   a redex: J[τ, u, refl_u] ≡ p[τ] by J_beta[τ];
//! - arguments are evaluated first, at the locally maximal positions, and
//!   a step inside an argument is carried out by a congruence cell, a
//!   `con` head over the head's own context (p = refl);
//! - steps are composed by a transitivity coherence at the dimension of
//!   the term.
//!
//! In such a term everything else is a value as it is: variables, coherences
//! with no redex inside, opaque definitions, and every former that
//! `adapter::view` does not know.

pub mod adapter;
pub mod cell;
pub mod con;
pub mod over;
pub mod point;
pub mod prod;
pub mod word;

use crate::check::Checker;
use crate::elab::{Def, Elab};
use crate::syntax::{Entry, HeadId, OpqId, Tm, TmId, Ty, TyId};
use adapter::View;
use crate::fxmap::{HashMap, New};

type R<T> = Result<T, String>;

pub struct Canon<'a> {
    el: &'a mut Elab,
    /// transitivity heads by dimension
    cat: HashMap<u32, HeadId>,
    /// congruence heads by (head name, position); None: not available
    ap: HashMap<(String, usize), Option<String>>,
    /// coherence heads by id: (name, explicit positions)
    head_names: HashMap<HeadId, (String, Vec<usize>)>,
    memo: HashMap<TmId, (TmId, Option<TmId>)>,
    tmp: usize,
    /// (con-β) steps fired in the current item
    pub beta_steps: usize,
    /// congruence steps in the current item
    pub cong_steps: usize,
    /// arguments left unevaluated because no congruence cell exists
    pub stuck: Vec<String>,
}

impl<'a> Canon<'a> {
    pub fn new(el: &'a mut Elab) -> Self {
        let mut head_names = HashMap::new();
        for (n, d) in &el.defs {
            if let Def::Head { head, explicit } = d {
                head_names.insert(*head, (n.clone(), explicit.iter().map(|x| *x as usize).collect()));
            }
        }
        Canon { el, cat: HashMap::new(), ap: HashMap::new(), head_names, memo: HashMap::new(), tmp: 0, beta_steps: 0, cong_steps: 0, stuck: vec![] }
    }

    fn ck(&mut self) -> &mut Checker {
        &mut self.el.ck
    }

    // ---------------------------------------------------------------
    // Evaluation

    /// The value of t and a witness t ≡ v (None when v is t).
    pub fn eval(&mut self, t: TmId) -> R<(TmId, Option<TmId>)> {
        if let Some(r) = self.memo.get(&t) {
            return Ok(*r);
        }
        let r = self.eval_raw(t)?;
        self.memo.insert(t, r);
        Ok(r)
    }

    fn eval_raw(&mut self, t: TmId) -> R<(TmId, Option<TmId>)> {
        let (args, name, explicit, prim) = match adapter::view(&self.el.ck, t) {
            View::Var | View::Other => return Ok((t, None)),
            View::Coh(h, a) => match self.coh_name(h) {
                Some((n, ex)) => (a, n, ex, false),
                // a coherence with no surface name (refl, |c|, composites
                // the elaborator built): its arguments are still evaluated
                // only if it has a name, since the congruence cell is
                // written in surface syntax
                None => return Ok((t, None)),
            },
            View::Opq(o, a) => {
                let d = &self.el.ck.st.opqs[o as usize];
                if !d.prim {
                    return Ok((t, None));
                }
                let ex: Vec<usize> = d.explicit.iter().enumerate().filter(|(_, b)| **b).map(|(i, _)| i).collect();
                (a, d.name.clone(), ex, true)
            }
        };
        // 1. arguments, at the locally maximal positions
        let mut cur = t;
        let mut wit: Option<TmId> = None;
        let mut sig = args.clone();
        for &i in &explicit {
            let (v, w) = self.eval(sig[i])?;
            let Some(w) = w else { continue };
            match self.cong(&name, i, cur, &sig, v, w)? {
                Some(step) => {
                    sig[i] = v;
                    let next = adapter::rebuild(&mut self.el.ck, cur, sig.clone());
                    wit = self.compose(cur, wit, next, step)?;
                    // compose expects the source of the whole chain
                    cur = next;
                    self.cong_steps += 1;
                }
                None => {
                    let msg = format!("{} at argument {}", name, i);
                    if !self.stuck.contains(&msg) {
                        self.stuck.push(msg);
                    }
                }
            }
        }
        // 2. (con-β) at the head
        if prim {
            if let Some((rhs, b)) = self.beta(cur, &sig)? {
                self.beta_steps += 1;
                wit = self.compose(cur, wit, rhs, b)?;
                let (v, w2) = self.eval(rhs)?;
                if let Some(w2) = w2 {
                    wit = self.compose(rhs, wit, v, w2)?;
                }
                return Ok((v, wit));
            }
        }
        Ok((cur, wit))
    }

    /// The chain so far, `acc : t₀ ≡ mid` (None when mid is t₀), followed
    /// by `step : mid ≡ next`. Returns a witness t₀ ≡ next. `mid` is the
    /// source of `step`; t₀ is read off acc's type.
    fn compose(&mut self, mid: TmId, acc: Option<TmId>, next: TmId, step: TmId) -> R<Option<TmId>> {
        let Some(a) = acc else { return Ok(Some(step)) };
        let ta = self.ck().infer(a)?;
        let (b, t0, m) = match self.el.ck.st.tyd(ta).clone() {
            Ty::Eqv(b, x, y) => (b, x, y),
            _ => return Err("internal: a witness is not of type ≡".into()),
        };
        if m != mid {
            return Err("internal: the chain does not meet the step".into());
        }
        let mut s;
        let h = match self.el.ck.st.tyd(b).clone() {
            // witnesses between cells of type ≡: canon_cat_eK over
            // (S_K, a b : T_K, c d : a ≡ b, p : c ≡ d, e : a ≡ b, q : d ≡ e)
            Ty::Eqv(b0, x0, y0) => {
                if matches!(self.el.ck.st.tyd(b0), Ty::Eqv(..) | Ty::Multi(..)) {
                    return Err("transitivity between cells of type ≡ over ≡ is not built".into());
                }
                let k = self.el.ck.st.ty_dim(b0);
                let n = self.cat_eqv_head(k).ok_or("the transitivity head at a type ≡ was refused")?;
                s = self.el.ck.sphere_args(b0);
                s.extend([x0, y0]);
                match self.el.defs.get(&n) {
                    Some(Def::Head { head, .. }) => *head,
                    _ => return Err("internal: no head for transitivity".into()),
                }
            }
            _ => {
                s = self.el.ck.sphere_args(b);
                self.cat_head(b)?
            }
        };
        if matches!(self.el.ck.st.tyd(b), Ty::Eqv(..)) {
            s.extend([t0, mid, a, next, step]);
        } else {
            s.extend([t0, mid, a, next, step]);
        }
        let c = self.el.ck.st.tm(Tm::Coh(h, s));
        self.ck().infer(c)?;
        Ok(Some(c))
    }

    /// cat_k := coh over (sphere_k, x, y, c : x ≡ y, z, d : y ≡ z) : x ≡ z
    fn cat_head(&mut self, b: TyId) -> R<HeadId> {
        let k = self.el.ck.st.ty_dim(b);
        if let Some(h) = self.cat.get(&k) {
            return Ok(*h);
        }
        if matches!(self.el.ck.st.tyd(b), Ty::Eqv(..) | Ty::Multi(..)) {
            return Err("internal: cat_head at a type ≡".into());
        }
        let ck = &mut self.el.ck;
        let mut es = ck.sphere_pub(k);
        let tk = ck.kcell_ty_pub(k);
        let (x, y, z) = (ck.st.lvl(2 * k), ck.st.lvl(2 * k + 1), ck.st.lvl(2 * k + 3));
        let exy = ck.st.ty(Ty::Eqv(tk, x, y));
        let eyz = ck.st.ty(Ty::Eqv(tk, y, z));
        let exz = ck.st.ty(Ty::Eqv(tk, x, z));
        es.push(Entry { ty: tk });
        es.push(Entry { ty: tk });
        es.push(Entry { ty: exy });
        es.push(Entry { ty: tk });
        es.push(Entry { ty: eyz });
        let h = ck.mk_head(es, exz, "canon_cat");
        self.cat.insert(k, h);
        Ok(h)
    }

    /// The sphere S_k as surface binders, and the type T_k of its cells.
    fn sphere_text(k: u32) -> (String, String) {
        let mut b = String::new();
        let mut t = "*".to_string();
        for i in 0..k {
            b.push_str(&format!(" (canon_s{} canon_t{} : {})", i, i, t));
            t = format!("canon_s{} -> canon_t{}", i, i);
        }
        (b, t)
    }

    /// canon_cat_eK: transitivity between cells of type a ≡ b
    fn cat_eqv_head(&mut self, k: u32) -> Option<String> {
        let n = format!("canon_cat_e{}", k);
        if self.el.defs.contains_key(&n) {
            self.refresh_names();
            return Some(n);
        }
        let (b, t) = Self::sphere_text(k);
        let src = format!("coh {}{} (canon_a canon_b : {}) (canon_c canon_d : canon_a == canon_b) (canon_p : canon_c == canon_d) (canon_e : canon_a == canon_b) (canon_q : canon_d == canon_e) : canon_c == canon_e\n", n, b, t);
        let ok = self.run_src(&src) && self.el.defs.contains_key(&n);
        self.refresh_names();
        ok.then(|| n)
    }

    fn refresh_names(&mut self) {
        for (n, d) in &self.el.defs {
            if let Def::Head { head, explicit } = d {
                self.head_names.entry(*head).or_insert((n.clone(), explicit.iter().map(|x| *x as usize).collect()));
            }
        }
    }

    /// (con-β) at J[σ]: if σ ends with u[τ], refl_{u[τ]} (τ the rest), the
    /// cell J_beta[τ].
    fn beta(&mut self, t: TmId, sig: &[TmId]) -> R<Option<(TmId, TmId)>> {
        let o = match self.el.ck.st.tmd(t) {
            Tm::Opq(o, _) => *o,
            _ => return Ok(None),
        };
        let gname = self.el.ck.st.opqs[o as usize].name.clone();
        let Some(b) = self.opq_by_name(&format!("{}_beta", gname)) else { return Ok(None) };
        // J_beta : J[Γ, u, refl u] ≡ p over Γ (level form); an entry k of Γ
        // is the position j where the argument of the lhs is the level k,
        // so τ_k := σ_j
        let bty = self.el.ck.st.opqs[b as usize].ty;
        let kappa = match self.el.ck.st.tyd(bty).clone() {
            Ty::Eqv(_, l, _) => match self.el.ck.st.tmd(l).clone() {
                Tm::Opq(o2, k) if o2 == o => k,
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        let m = self.el.ck.st.ctxs.get(self.el.ck.st.opqs[b as usize].ctx).len();
        let mut tau = vec![None; m];
        for (j, kj) in kappa.iter().enumerate() {
            if let Tm::Lvl(k) = self.el.ck.st.tmd(*kj).clone() {
                tau[k as usize] = Some(sig[j]);
            }
        }
        let Some(tau) = tau.into_iter().collect::<Option<Vec<TmId>>>() else { return Ok(None) };
        let bt = self.el.ck.st.tm(Tm::Opq(b, tau));
        let Ok(ty) = self.ck().infer(bt) else { return Ok(None) };
        match self.el.ck.st.tyd(ty).clone() {
            Ty::Eqv(_, lhs, rhs) if lhs == t => Ok(Some((rhs, bt))),
            _ => Ok(None),
        }
    }

    fn opq_by_name(&self, n: &str) -> Option<OpqId> {
        self.el.ck.st.opqs.iter().rposition(|d| d.name == n).map(|i| i as OpqId)
    }

    fn coh_name(&self, h: HeadId) -> Option<(String, Vec<usize>)> {
        self.head_names.get(&h).cloned()
    }

    // ---------------------------------------------------------------
    // Congruence cells

    /// A cell F[σ] ≡ F[σ[i := v]] from w : σᵢ ≡ v, where F is the head of
    /// `cur`. The cell is the head
    ///   con canon_ap_F_i (Δ_F) (a′ : Tᵢ) (w : nᵢ == a′)
    ///     : F(…nᵢ…) == F(…a′…) := refl(F(…nᵢ…))
    /// declared through the elaborator, at σ, v, w.
    fn cong(&mut self, name: &str, i: usize, cur: TmId, sig: &[TmId], v: TmId, w: TmId) -> R<Option<TmId>> {
        let key = (name.to_string(), i);
        if !self.ap.contains_key(&key) {
            let made = self.declare_ap(name, i, cur);
            self.ap.insert(key.clone(), made);
        }
        let Some(apn) = self.ap[&key].clone() else { return Ok(None) };
        let Some(o) = self.opq_by_name(&apn) else { return Ok(None) };
        let mut args = sig.to_vec();
        args.push(v);
        args.push(w);
        let c = self.el.ck.st.tm(Tm::Opq(o, args));
        match self.ck().infer(c) {
            Ok(_) => Ok(Some(c)),
            Err(_) => Ok(None),
        }
    }

    fn declare_ap(&mut self, name: &str, i: usize, cur: TmId) -> Option<String> {
        let (ctx, explicit) = match adapter::view(&self.el.ck, cur) {
            View::Coh(h, _) => {
                let c = self.el.ck.st.heads.get(h).ctx;
                (c, self.coh_name(h)?.1)
            }
            View::Opq(o, _) => {
                let d = &self.el.ck.st.opqs[o as usize];
                (d.ctx, d.explicit.iter().enumerate().filter(|(_, b)| **b).map(|(i, _)| i).collect())
            }
            _ => return None,
        };
        let es = self.el.ck.st.ctxs.get(ctx).clone();
        let names = self.el.ck.st.ctx_names.get(&ctx).cloned()?;
        let mut src = String::new();
        let apn = format!("canon_ap_{}_{}", name, i);
        src.push_str(&format!("con {}", apn));
        for (j, e) in es.iter().enumerate() {
            src.push_str(&format!(" ({} : {})", names[j], self.pr_ty(e.ty, &names)?));
        }
        let a2 = "canon_a_";
        src.push_str(&format!(" ({} : {}) (canon_w : {} == {})", a2, self.pr_ty(es[i].ty, &names)?, names[i], a2));
        let call = |nm: &[String]| -> String {
            let xs: Vec<String> = explicit.iter().map(|&k| nm[k].clone()).collect();
            format!("{}({})", name, xs.join(", "))
        };
        let mut names2 = names.clone();
        names2[i] = a2.to_string();
        let refl = "refl";
        src.push_str(&format!(" : {} == {} := {}({})\n", call(&names), call(&names2), refl, call(&names)));
        if self.run_src(&src) && self.el.defs.contains_key(&apn) {
            Some(apn)
        } else {
            None
        }
    }

    /// Elaborate a piece of surface syntax (auxiliary heads) through the
    /// elaborator's ordinary path; its items are not reported as results.
    fn run_src(&mut self, src: &str) -> bool {
        self.tmp += 1;
        let p = std::env::temp_dir().join(format!("kcheck_canon_{}_{}.ktt", std::process::id(), self.tmp));
        if std::fs::write(&p, src).is_err() {
            return false;
        }
        let nres = self.el.results.len();
        let saved = self.el.file.clone();
        let ok = self.el.run_file(&p).is_ok();
        let accepted = ok && self.el.results[nres..].iter().all(|r| r.ok && !r.expect_fail);
        self.el.results.truncate(nres);
        self.el.file = saved;
        let _ = std::fs::remove_file(&p);
        accepted
    }

    /// Surface syntax of a level-form type over a named context.
    fn pr_ty(&self, t: TyId, names: &[String]) -> Option<String> {
        match self.el.ck.st.tyd(t).clone() {
            Ty::Star => Some("*".into()),
            Ty::Arr(_, s, u) => Some(format!("{} -> {}", self.pr_tm(s, names)?, self.pr_tm(u, names)?)),
            Ty::Eqv(_, s, u) => Some(format!("{} == {}", self.pr_tm(s, names)?, self.pr_tm(u, names)?)),
            Ty::Multi(..) | Ty::Gap(..) => None,
        }
    }

    fn pr_tm(&self, t: TmId, names: &[String]) -> Option<String> {
        match self.el.ck.st.tmd(t).clone() {
            Tm::Lvl(j) => names.get(j as usize).cloned(),
            Tm::Coh(h, a) => {
                if self.el.ck.canon.iter().any(|(k, v)| *v == h && k.starts_with("refl")) {
                    return Some(format!("refl({})", self.pr_tm(*a.last()?, names)?));
                }
                if self.el.ck.canon.iter().any(|(k, v)| *v == h && k.starts_with("abs")) {
                    return Some(format!("abs({})", self.pr_tm(*a.last()?, names)?));
                }
                let (n, ex) = self.head_names.get(&h)?.clone();
                let xs: Option<Vec<String>> = ex.iter().map(|&k| self.pr_tm(a[k], names)).collect();
                Some(format!("{}({})", n, xs?.join(", ")))
            }
            Tm::Opq(o, a) => {
                let d = &self.el.ck.st.opqs[o as usize];
                let xs: Option<Vec<String>> = d.explicit.iter().enumerate().filter(|(_, b)| **b).map(|(k, _)| self.pr_tm(a[k], names)).collect();
                Some(format!("{}({})", d.name, xs?.join(", ")))
            }
            _ => None,
        }
    }
}

/// `kcheck --canon`: evaluate every accepted `check` item, and have the
/// kernel check each witness. Returns false if a witness is refused.
pub fn run(el: &mut Elab) -> bool {
    // an imported file is evaluated in its own run
    let own = format!("{}:", el.file);
    let checks: Vec<_> = el.checks.iter().filter(|c| c.0.starts_with(&own)).cloned().collect();
    let stars = (0..el.ck.st.structures.items.len()).any(|b| !el.ck.sig_stars(b as _).is_empty());
    let cells = checks.iter().any(|c| c.1.is_empty() && over::is_cell_type(&el.ck, c.2));
    if stars || cells {
        if let Err(e) = el.over_lemmas() {
            println!("canon: the lemmas on families: {}", e);
            return false;
        }
    }
    if el.ck.core.keys().any(|k| !k.contains('.')) {
        if let Err(e) = el.canon_lemmas() {
            println!("canon: the lemmas on pairs: {}", e);
            return false;
        }
    }
    let mut cn = Canon::new(el);
    let mut ok = true;
    for (label, vs, ty, t) in checks {
        if point::is_point_type(cn.ck(), ty) {
            let (good, wit) = run_point(cn.ck(), &label, t, vs.is_empty());
            ok &= good;
            // with --rocq, the witness is exported next to the point
            if let Some((ty, w)) = wit {
                cn.el.checks.push((format!("{}+canon", label), vs, ty, w));
            }
            continue;
        }
        if vs.is_empty() && over::is_cell_type(cn.ck(), ty) {
            if let Some((good, wit)) = run_cell(cn.ck(), &label, ty, t) {
                ok &= good;
                if let Some((ty, w)) = wit {
                    cn.el.checks.push((format!("{}+canon", label), vs, ty, w));
                }
                continue;
            }
        }
        cn.beta_steps = 0;
        cn.cong_steps = 0;
        cn.stuck.clear();
        cn.memo.clear();
        let res = cn.eval(t);
        match res {
            Err(e) => {
                println!("canon {:<40} no value: {}", label, e);
                ok &= !e.contains("internal");
            }
            Ok((_, None)) => {
                let s = if cn.stuck.is_empty() { String::new() } else { format!("; kept unevaluated: {}", cn.stuck.join(", ")) };
                println!("canon {:<40} a value already{}", label, s);
            }
            Ok((v, Some(w))) => {
                let want = cn.el.ck.st.ty(Ty::Eqv(ty, t, v));
                let got = cn.el.ck.infer(w);
                let good = matches!(got, Ok(g) if g == want);
                if !good {
                    ok = false;
                }
                let s = if cn.stuck.is_empty() { String::new() } else { format!("; kept unevaluated: {}", cn.stuck.join(", ")) };
                println!(
                    "canon {:<40} value {}  ({} (con-β), {} congruence; witness {}){}",
                    label,
                    cn.el.ck.pp(v),
                    cn.beta_steps,
                    cn.cong_steps,
                    if good { "checked by the kernel" } else { "REFUSED by the kernel" },
                    s
                );
            }
        }
    }
    ok
}

/// A closed cell of type ≡ between maps, as a word of generators (cell.rs),
/// with the witness checked. None if there is no clause for it.
fn run_cell(ck: &mut Checker, label: &str, ty: TyId, t: TmId) -> Option<(bool, Option<(TyId, TmId)>)> {
    let u = ck.st.unfold_tm(t);
    let mut e = point::Pts::new(ck, true);
    let r = e.cell_word(u);
    let steps: Vec<String> = e.steps.iter().map(|(k, n)| format!("{} {}", n, k)).collect();
    match r {
        Err(m) if !m.contains("internal") => None,
        Err(m) => {
            println!("canon {:<40} no value: {}", label, m);
            Some((false, None))
        }
        Ok((word, v, w)) => {
            let uty = if u == t { Ok(ty) } else { ck.infer(u) };
            let g = match (ck.infer(w), uty) {
                (Ok(g), Ok(ty)) if g == ck.st.ty(Ty::Eqv(ty, u, v)) => Some(g),
                _ => None,
            };
            let good = g.is_some();
            println!("canon {:<40} the word {}  ({}; witness {})", label, word, if steps.is_empty() { "coherences".into() } else { steps.join(", ") }, if good { "checked by the kernel" } else { "REFUSED by the kernel" });
            Some((good, g.map(|g| (g, w))))
        }
    }
}

/// A point: its canonical value (point.rs), with the witness checked, and the
/// witness with its type.
/// Opaque definitions are unfolded first, which the report says (B4).
fn run_point(ck: &mut Checker, label: &str, t: TmId, closed: bool) -> (bool, Option<(TyId, TmId)>) {
    let u = ck.st.unfold_tm(t);
    let mut note = if u == t { String::new() } else { "; opaque definitions unfolded".to_string() };
    let mut e = point::Pts::new(ck, closed);
    let r = e.point(u);
    if matches!(&r, Ok(r) if r.of != u) {
        note.push_str("; at the point of ⊤ without inputs, since the input ⊤ is not used exactly once");
    }
    let steps: Vec<String> = e.steps.iter().map(|(k, n)| format!("{} {}", n, k)).collect();
    match r {
        Err(m) => {
            println!("canon {:<40} no value: {}", label, m);
            (!m.contains("internal"), None)
        }
        Ok(point::Point { of, value: v, wit: None }) => {
            println!("canon {:<40} a value already: {}{}", label, ck.pp(v), note);
            (v == of, None)
        }
        Ok(point::Point { of: u, value: v, wit: Some(w) }) => {
            let got = ck.infer(w);
            let ty = ck.infer(u);
            let ty = match (got, ty) {
                (Ok(g), Ok(ty)) if g == ck.st.ty(Ty::Eqv(ty, u, v)) => Some(g),
                _ => None,
            };
            let good = ty.is_some();
            println!("canon {:<40} value {}  ({}; witness {}){}", label, ck.pp(v), steps.join(", "), if good { "checked by the kernel" } else { "REFUSED by the kernel" }, note);
            (good, ty.map(|g| (g, w)))
        }
    }
}
