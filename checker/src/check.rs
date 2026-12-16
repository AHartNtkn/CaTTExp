//! The kernel's judgments: typing (with memoisation on the hash-consed DAG),
//! the side condition of `coh`, the mark judgment with (DES), and the BREP
//! formers in the slice described in `checker/README.md`.

use crate::gray::Gray;
use crate::pasting;
use crate::syntax::*;
use std::collections::HashMap;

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
}

pub struct Checker {
    pub st: Store,
    pub gray: Gray,
    pub heads: HashMap<HeadId, HeadInfo>,
    pub head_gens: HashMap<HeadId, Vec<TmId>>,
    pub ty_memo: HashMap<TmId, TyId>,
    pub mark_memo: HashMap<(TmId, MK), bool>,
    pub obj_memo: HashMap<TmId, Marks>,
    pub brep_gens: HashMap<BrepId, Vec<VarId>>,
    /// the proposed clause (LAM-inv), ledger S67(a)
    pub lam_inv: bool,
    pub brep_ok: HashMap<BrepId, ()>,
    pub canon: HashMap<&'static str, HeadId>,
    pub cnt: Counters,
    /// K6: the definition each node came from, with its explicit arguments,
    /// so that error messages print what the author wrote
    pub fold: HashMap<TmId, (String, Vec<TmId>)>,
    /// explicit (locally maximal) argument positions of each named head
    pub head_explicit: HashMap<HeadId, Vec<u32>>,
    /// print elaborated terms in full (no folding), as before K6
    pub raw_print: bool,
    /// strict normal forms (fill.rs)
    pub nf_memo: HashMap<TmId, crate::fill::Pt>,
    pub fill_stats: crate::fill::FillStats,
}

type R<T> = Result<T, String>;

impl Checker {
    pub fn new() -> Checker {
        let mut c = Checker {
            st: Store::new(),
            gray: Gray::new(),
            heads: HashMap::new(),
            head_gens: HashMap::new(),
            ty_memo: HashMap::new(),
            mark_memo: HashMap::new(),
            obj_memo: HashMap::new(),
            brep_gens: HashMap::new(),
            lam_inv: true,
            brep_ok: HashMap::new(),
            canon: HashMap::new(),
            cnt: Counters::default(),
            fold: HashMap::new(),
            head_explicit: HashMap::new(),
            raw_print: false,
            nf_memo: HashMap::new(),
            fill_stats: Default::default(),
        };
        c.build_canonical();
        c
    }

    // ---------------------------------------------------------------
    // Canonical coherence heads used in the types of DES and BREP.

    fn kcell_ty(&mut self, k: u32) -> TyId {
        if k == 0 {
            return self.st.star;
        }
        let lower = self.kcell_ty(k - 1);
        let a = self.st.lvl(2 * k - 2);
        let b = self.st.lvl(2 * k - 1);
        self.st.arr(lower, a, b)
    }
    fn sphere(&mut self, k: u32) -> Vec<Entry> {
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
        let h = self.st.heads.intern(Head { ctx: c, ty });
        self.st.head_names.entry(h).or_insert(name.to_string());
        h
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
        let l: Vec<TmId> = (0..7).map(|i| self.st.lvl(i)).collect();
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
        }
    }

    pub fn sphere_args(&self, t: TyId) -> Vec<TmId> {
        match self.st.tyd(t).clone() {
            Ty::Star => vec![],
            Ty::Arr(a, s, u) => {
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
    pub fn assoc_r(&mut self, f: TmId, g: TmId, h: TmId) -> R<TmId> {
        let (_, x, y) = { let t = self.infer(f)?; self.arr_parts(t, "assoc")? };
        let (_, _, z) = { let t = self.infer(g)?; self.arr_parts(t, "assoc")? };
        let (_, _, w) = { let t = self.infer(h)?; self.arr_parts(t, "assoc")? };
        let hd = self.canon["assoc'"];
        Ok(self.st.tm(Tm::Coh(hd, vec![x, y, f, z, g, w, h])))
    }

    fn arr_parts(&self, t: TyId, what: &str) -> R<(TyId, TmId, TmId)> {
        match self.st.tyd(t) {
            Ty::Arr(a, s, u) => Ok((*a, *s, *u)),
            Ty::Star => Err(format!("{}: expected an arrow type, got ⋆", what)),
        }
    }
    fn map_ty(&mut self, a: TmId, b: TmId) -> TyId {
        let s = self.st.star;
        self.st.arr(s, a, b)
    }

    // ---------------------------------------------------------------
    // Pretty printing (for errors).

    pub fn pp(&self, t: TmId) -> String {
        let mut s = String::new();
        self.pp_into(t, &mut s, 0);
        if s.chars().count() > 400 {
            let cut: String = s.chars().take(400).collect();
            format!("{}…", cut)
        } else {
            s
        }
    }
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
        match self.st.tmd(t) {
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
                out.push_str(match k { DesKind::L => "inv_l(", DesKind::R => "inv_r(", DesKind::Lam => "inv_lam(", DesKind::Rho => "inv_rho(" });
                self.pp_into(*x, out, depth + 1);
                out.push(')');
            }
            Tm::Obj(b) => out.push_str(&format!("B{}", b)),
            Tm::Pi(b, m, g) => {
                out.push_str(&format!("pi(B{}; ", b));
                join(self, m, out);
                out.push_str(&format!("; {})", g));
            }
            Tm::Lam(b, w, c) => {
                out.push_str(&format!("Lam(B{}; ", b));
                self.pp_into(*w, out, depth + 1);
                out.push_str("; ");
                join(self, c, out);
                out.push(')');
            }
            Tm::Beta(b, i, _, _, _, g) => out.push_str(&format!("beta{}(B{}, {})", if *i { "'" } else { "" }, b, g)),
            Tm::BetaC(b, i, _, _, _) => out.push_str(&format!("betaC{}(B{})", if *i { "'" } else { "" }, b)),
            Tm::Eta(b, i, f) => {
                out.push_str(&format!("eta{}(B{}; ", if *i { "'" } else { "" }, b));
                self.pp_into(*f, out, depth + 1);
                out.push(')');
            }
            Tm::Cone(b, i, _, _, _, _) => out.push_str(&format!("cone{}(B{})", if *i { "'" } else { "" }, b)),
            Tm::LamC(b, _, _) => out.push_str(&format!("LamC(B{})", b)),
        }
    }
    pub fn pp_ty(&self, t: TyId) -> String {
        match self.st.tyd(t) {
            Ty::Star => "*".into(),
            Ty::Arr(_, s, u) => format!("{} -> {}", self.pp(*s), self.pp(*u)),
        }
    }

    // ---------------------------------------------------------------
    // Coherence heads.

    pub fn check_head(&mut self, h: HeadId) -> R<HeadInfo> {
        if let Some(i) = self.heads.get(&h) {
            return Ok(*i);
        }
        let hd = self.st.heads.get(h).clone();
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
        if !self.pure_head(h) {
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
                if let Ty::Arr(a, t, u) = self.st.tyd(hd.ty).clone() {
                    let rty = self.st.arr(a, u, t);
                    let rh = self.st.heads.intern(Head { ctx: hd.ctx, ty: rty });
                    if let Ok(Some(_)) = self.gray.side(&self.st, rh) {
                        hint = " The reversed type is accepted.".into();
                    }
                }
                let mut tys = self.pp_ty(ty);
                if tys.chars().count() > 160 {
                    tys = tys.chars().take(160).collect::<String>() + "…";
                }
                Err(format!(
                    "side condition fails for the coherence of type {}: neither the coherence nor the operation clause holds in 𝔉.{}",
                    tys, hint
                ))
            }
        }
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
            Ty::Star => true,
            Ty::Arr(b, s, t) => {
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

    /// The head's context entries and type are well formed (no marks).
    pub fn head_type_wf(&mut self, h: HeadId) -> bool {
        let gens = self.head_gens(h);
        let hd = self.st.heads.get(h).clone();
        let es = self.st.ctxs.get(hd.ctx).clone();
        for (i, e) in es.iter().enumerate() {
            let ty = self.st.inst_ty(e.ty, &gens[..i]);
            if self.check_ty(ty).is_err() {
                return false;
            }
        }
        let ty = self.st.inst_ty(hd.ty, &gens);
        self.check_ty(ty).is_ok()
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

    pub fn check_ty(&mut self, t: TyId) -> R<()> {
        match self.st.tyd(t).clone() {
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
        }
    }

    /// Check a substitution into a closed context. With `marks`, it must
    /// preserve the context's marks (spec §3.2).
    pub fn check_sub(&mut self, c: CtxId, sig: &[TmId], marks: bool) -> R<()> {
        let es = self.st.ctxs.get(c).clone();
        if es.len() != sig.len() {
            return Err(format!("substitution has {} terms, context has {} entries", sig.len(), es.len()));
        }
        let names = self.st.ctx_names.get(&c).cloned().unwrap_or_default();
        for (i, e) in es.iter().enumerate() {
            let exp = self.st.inst_ty(e.ty, sig);
            let got = self.infer(sig[i])?;
            let nm = names.get(i).cloned().unwrap_or(format!("#{}", i));
            if got != exp {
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
        let r = self.infer_raw(t)?;
        self.ty_memo.insert(t, r);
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
                Ok(self.st.inst_ty(hd.ty, &sig))
            }
            Tm::Des(k, x) => {
                let tx = self.infer(x)?;
                let (b, u, v) = self.arr_parts(tx, "a destructor's argument")?;
                if !self.has_mark(x, MK::Inv)? {
                    return Err(format!("(DES) needs {} inv", self.pp(x)));
                }
                match k {
                    DesKind::L | DesKind::R => Ok(self.st.arr(b, v, u)),
                    DesKind::Lam => {
                        let l = self.st.tm(Tm::Des(DesKind::L, x));
                        let c = self.comp(l, x)?;
                        let i = self.id(v)?;
                        let vv = self.st.arr(b, v, v);
                        Ok(self.st.arr(vv, c, i))
                    }
                    DesKind::Rho => {
                        let r = self.st.tm(Tm::Des(DesKind::R, x));
                        let c = self.comp(x, r)?;
                        let i = self.id(u)?;
                        let uu = self.st.arr(b, u, u);
                        Ok(self.st.arr(uu, c, i))
                    }
                }
            }
            Tm::Obj(b) => {
                self.check_brep(b)?;
                Ok(self.st.star)
            }
            Tm::Pi(b, m, g) => {
                self.check_brep(b)?;
                let o = self.st.tm(Tm::Obj(b));
                match self.st.breps.get(b).clone() {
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
                        match self.st.tyd(e.ty).clone() {
                            Ty::Star => Ok(self.map_ty(o, th[g as usize])),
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
                let lam = self.st.tm(Tm::Lam(b, w, c.clone()));
                self.infer(lam)?;
                let (base, l, r) = match self.st.breps.get(b).clone() {
                    Brep::Mu(_) => {
                        let a = self.check_model(b, &m)?;
                        let pi = self.st.tm(Tm::Pi(b, m.clone(), 0));
                        let l = self.comp(lam, pi)?;
                        let r = self.st.open_tm(c[0], &m);
                        (self.map_ty(w, a), l, r)
                    }
                    Brep::Lim(ctx, th) => {
                        let es = self.st.ctxs.get(ctx).clone();
                        let e = es.get(g as usize).ok_or("β component out of range")?;
                        match self.st.tyd(e.ty).clone() {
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
            Tm::Eta(b, inv, f) => {
                self.check_brep(b)?;
                let tf = self.infer(f)?;
                let (_, w, o) = self.arr_parts(tf, "η's argument")?;
                if o != self.st.tm(Tm::Obj(b)) {
                    return Err("η's argument must be a map into the BREP object".into());
                }
                let lam = match self.st.breps.get(b).clone() {
                    Brep::Mu(_) => {
                        let gens = self.brep_gens[&b].clone();
                        let gt = self.gens_tm(b)?;
                        let pv = self.st.tm(Tm::Pi(b, gt, 0));
                        let c = self.comp(f, pv)?;
                        let c = self.st.close_tm(c, &gens);
                        self.st.tm(Tm::Lam(b, w, vec![c]))
                    }
                    Brep::Lim(ctx, th) => {
                        let es = self.st.ctxs.get(ctx).clone();
                        let mut cone = vec![];
                        for (j, e) in es.iter().enumerate() {
                            let pj = self.st.tm(Tm::Pi(b, vec![], j as u32));
                            match self.st.tyd(e.ty).clone() {
                                Ty::Star => cone.push(self.comp(f, pj)?),
                                Ty::Arr(_, x, _) => {
                                    let xi = self.lvl_idx(x)?;
                                    let px = self.st.tm(Tm::Pi(b, vec![], xi));
                                    let s1 = self.whisk_l(f, pj)?;
                                    let s2 = self.assoc_r(f, px, th[j])?;
                                    cone.push(self.comp(s1, s2)?);
                                }
                            }
                        }
                        self.st.tm(Tm::Lam(b, w, cone))
                    }
                };
                self.infer(lam)?;
                Ok(if inv { self.st.arr(tf, f, lam) } else { self.st.arr(tf, lam, f) })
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
                // per entry: is it an operation whose source is X (None for cells)
                let mut src_x: Vec<bool> = vec![false; delta.len()];
                for j in 1..delta.len() {
                    let opened = self.st.open_ty(delta[j].ty, &gt);
                    let (ba, x, y) = match self.st.tyd(opened).clone() {
                        Ty::Arr(ba, x, y) => (ba, x, y),
                        Ty::Star => return Err("cone: Δ has one sort".into()),
                    };
                    let got = self.infer(cells[j - 1])?;
                    let exp = if ba == self.st.star {
                        // an operation o : S → X (or X → X): c_o : σ_o ; h ⇒ τ_o (or h ; τ_o)
                        let (src_is_x, src) = self.op_source(b, delta[j].ty)?;
                        src_x[j] = src_is_x;
                        if y != gt[0] {
                            return Err(format!("cone: operation {} must have target X", j));
                        }
                        let l = self.comp(sg[j], h)?;
                        let (base, r) = if src_is_x {
                            (self.map_ty(a, bb), self.comp(h, ta[j])?)
                        } else {
                            (self.map_ty(src, bb), ta[j])
                        };
                        self.st.arr(base, l, r)
                    } else {
                        // a cell variable l : x ⇒ y between operations (K5):
                        // c_l : (σ_l ▹ h) ; c_y ⇛ c_x ; τ_l   (h ◃ τ_l if the source is X)
                        let idx = |v: TmId| gt.iter().position(|g| *g == v);
                        let (xi, yi) = match (idx(x), idx(y)) {
                            (Some(xi), Some(yi)) if xi >= 1 && yi >= 1 && xi < j && yi < j => (xi, yi),
                            _ => return Err(format!("cone: cell variable {} must go between earlier operations of Δ", j)),
                        };
                        match self.st.tyd(delta[xi].ty).clone() {
                            Ty::Arr(a0, _, _) if a0 == self.st.star => {}
                            _ => return Err(format!(
                                "cone: cell variable {} sits over cells; model morphisms at dimension ≥ 3 cell variables are not in this slice",
                                j
                            )),
                        }
                        let wr = self.whisk_r(sg[j], h)?;
                        let l = self.comp(wr, cells[yi - 1])?;
                        let tl = if src_x[xi] { self.whisk_l(h, ta[j])? } else { ta[j] };
                        let r = self.comp(cells[xi - 1], tl)?;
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
            Tm::LamC(b, w, c) => {
                self.check_brep(b)?;
                self.check_apex(w)?;
                let o = self.st.tm(Tm::Obj(b));
                match self.st.breps.get(b).clone() {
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
                            let exp = match self.st.tyd(e.ty).clone() {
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

    fn lvl_idx(&self, t: TmId) -> R<u32> {
        match self.st.tmd(t) {
            Tm::Lvl(i) => Ok(*i),
            _ => Err("diagram boundary must be a variable".into()),
        }
    }

    fn check_apex(&mut self, w: TmId) -> R<()> {
        if self.st.has_dangling_bvar(w) {
            return Err("the apex W must be over the ambient context alone".into());
        }
        let tw = self.infer(w)?;
        if tw != self.st.star {
            return Err("the apex W must be an object".into());
        }
        Ok(())
    }

    /// Open a 2-cell body over a Mu and return its two ends, closed.
    fn body_cell_ends(&mut self, b: BrepId, w: TmId, gam: TmId) -> R<(TmId, TmId)> {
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
            let exp = match self.st.tyd(e.ty).clone() {
                Ty::Star => self.map_ty(w, th[j]),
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
            Brep::Lim(c, th) => {
                let es = self.st.ctxs.get(c).clone();
                for e in &es {
                    match self.st.tyd(e.ty).clone() {
                        Ty::Star => {
                            if !e.marks.is_empty() {
                                return Err("diagram objects carry no marks".into());
                            }
                        }
                        Ty::Arr(a, x, y) => {
                            if a != self.st.star {
                                return Err("this checker's limits are over diagrams of dimension ≤ 1 (ledger B5, B22)".into());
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
            }
            Brep::Mu(es) => {
                if es.is_empty() || es[0].ty != self.st.star {
                    return Err("an initial model's bound context starts with its sort X : *".into());
                }
                if es[0].marks.inv || es[0].marks.ps {
                    return Err("the sort carries object marks only".into());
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

    /// The positivity check for this slice: an operation S → X with S the sort
    /// or an object not mentioning Δ, or a 2-cell between two such operations
    /// with a Δ-free source.
    fn positive(&mut self, gens: &[VarId], gtm: &[TmId], ty: TyId, e: &Entry) -> R<()> {
        if !e.marks.obj_part().is_empty() || e.marks.ps {
            return Err("an operation of Δ may be marked inv only".into());
        }
        let x = gtm[0];
        match self.st.tyd(ty).clone() {
            Ty::Arr(a, s, t) if a == self.st.star => {
                if t != x {
                    return Err("this checker's positive contexts have operations with target X (operations into homs and cotensors: ledger S52(b))".into());
                }
                if s != x && self.st.mentions_var(s, gens) {
                    return Err("an operation's source must be X or an object not mentioning Δ (products and coproducts in sources are not in this slice)".into());
                }
                Ok(())
            }
            Ty::Arr(a, s, t) => {
                if let Ty::Arr(a0, src, tgt) = self.st.tyd(a).clone() {
                    if a0 == self.st.star && tgt == x && !self.st.mentions_var(src, gens) && gtm.contains(&s) && gtm.contains(&t) {
                        return Ok(());
                    }
                }
                Err("a cell variable of Δ must be a 2-cell between two operations of Δ with the same Δ-free source (boundary corrections are not in this slice)".into())
            }
            Ty::Star => Err("only the first entry of Δ is a sort in this slice".into()),
        }
    }

    pub fn gens_tm(&mut self, b: BrepId) -> R<Vec<TmId>> {
        self.check_brep(b)?;
        let g = self.brep_gens[&b].clone();
        Ok(g.into_iter().map(|v| self.st.var(v)).collect())
    }

    /// The source of an operation (opened): (is it X?, the object).
    fn op_source(&mut self, b: BrepId, ty: TyId) -> R<(bool, TmId)> {
        let gt = self.gens_tm(b)?;
        let t = self.st.open_ty(ty, &gt);
        match self.st.tyd(t).clone() {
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
            }
        }
        Ok(m[0])
    }

    // ---------------------------------------------------------------
    // Marks.

    pub fn obj_marks(&mut self, t: TmId) -> R<Marks> {
        if let Some(m) = self.obj_memo.get(&t) {
            return Ok(*m);
        }
        let r = match self.st.tmd(t).clone() {
            Tm::Var(v) => self.st.vars[v as usize].marks.obj_part().close_obj(),
            Tm::Obj(b) => {
                self.check_brep(b)?;
                match self.st.breps.get(b).clone() {
                    // (T-lim): every object vertex has the mark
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
                    // (O-init) and (T-init)
                    Brep::Mu(es) => {
                        let mut m = es[0].marks.obj_part().without_linv().close_obj();
                        let mut n: i32 = 0;
                        let mut ok = true;
                        let gens = self.brep_gens[&b].clone();
                        for e in es.iter().skip(1) {
                            match self.st.tyd(e.ty).clone() {
                                Ty::Arr(a, s, _) if a == self.st.star => {
                                    if let Tm::BVar(0, 0) = self.st.tmd(s) {
                                        continue;
                                    }
                                    let so = self.st.open_tm(s, &gens.iter().map(|_| s).collect::<Vec<_>>());
                                    match self.obj_marks(so)?.trunc {
                                        Some(k) => n = n.max(k),
                                        None => ok = false,
                                    }
                                }
                                _ => ok = false,
                            }
                        }
                        if ok {
                            let tm = Marks { trunc: Some(n), ..Marks::default() };
                            m = join_obj(m, tm);
                        }
                        m.close_obj()
                    }
                }
            }
            _ => return Err(format!("{} is not an object term", self.pp(t))),
        };
        self.obj_memo.insert(t, r);
        Ok(r)
    }

    /// hd(t) = dim t − 1, and the 0-target of t.
    fn hd_and_target(&mut self, t: TmId) -> R<(u32, Option<TmId>)> {
        let ty = self.infer(t)?;
        let d = self.st.ty_dim(ty);
        let mut a = ty;
        let mut tgt = None;
        while let Ty::Arr(b, _, u) = self.st.tyd(a).clone() {
            tgt = Some(u);
            a = b;
        }
        Ok((d.saturating_sub(1), tgt))
    }

    pub fn has_mark(&mut self, t: TmId, k: MK) -> R<bool> {
        if let Some(&b) = self.mark_memo.get(&(t, k)) {
            return Ok(b);
        }
        self.cnt.mark_calls += 1;
        self.infer(t)?;
        let r = match k {
            MK::Inv => self.inv_raw(t)?,
            MK::Ps => self.ps_raw(t)?,
        };
        self.mark_memo.insert((t, k), r);
        Ok(r)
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
        Ok(match self.st.tmd(t).clone() {
            Tm::Var(v) => self.st.vars[v as usize].marks.inv,
            Tm::Coh(h, g) => {
                let info = self.check_head(h)?;
                if info.coh_case {
                    true // (COH-inv)
                } else {
                    // (OP-inv): every top generator g[γ] inv
                    let hd = self.st.heads.get(h).clone();
                    let ci = self.gray.info(&self.st, hd.ctx);
                    let mut all = true;
                    for tup in ci.top.clone().iter() {
                        if !self.gray_inv(&ci, info, &g, tup)? {
                            all = false;
                            break;
                        }
                    }
                    all
                }
            }
            Tm::Des(_, _) => true, // (DES-inv)
            Tm::Beta(..) | Tm::BetaC(..) | Tm::Eta(..) | Tm::Cone(..) => true, // head marks
            Tm::Pi(b, _, g) => match self.st.breps.get(b).clone() {
                Brep::Lim(c, _) => self.st.ctxs.get(c)[g as usize].marks.inv,
                _ => false,
            },
            Tm::Lam(b, _, c) => self.generic_op_mark(b, &c)?,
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
            Tm::Coh(h, g) if hd >= 1 => {
                let info = self.check_head(h)?;
                if info.coh_case {
                    false
                } else {
                    // (OP-ps)
                    let hdd = self.st.heads.get(h).clone();
                    let ci = self.gray.info(&self.st, hdd.ctx);
                    let mut all = true;
                    for tup in ci.top.clone().iter() {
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
