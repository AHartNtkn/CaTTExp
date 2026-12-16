//! The surface of directed rewriting (`rw`), the goal inspector (`--goals`)
//! and the rewrite sweep (`--rw-sweep`). The engine is `rewrite.rs`; like
//! every producer, what it returns is re-checked by the kernel.

use super::*;
use crate::check::MK;
use crate::rewrite::{Lemma, Try};

impl Elab {
    /// A cell given to `rw`: a `let` named without arguments has its
    /// parameters as pattern variables; anything else is elaborated as is.
    pub(super) fn lemma_of(&mut self, e: &Expr) -> R<Lemma> {
        // at(k; c): the k-th place; rev(c): backwards
        if let Expr::App(n, g, line) = e {
            if n == "at" && self.lookup("at").is_none() && !self.defs.contains_key("at") {
                let k = match (g.len(), g.first().and_then(|x| x.first())) {
                    (2, Some(Expr::Id(k, _))) if g[0].len() == 1 && g[1].len() == 1 => k.parse::<usize>().ok(),
                    _ => None,
                };
                let Some(k) = k else { return Err(format!("line {}: at(k; c) takes a number k ≥ 1 and a cell", line)) };
                let mut l = self.lemma_of(&g[1][0])?;
                l.nth = Some(k);
                return Ok(l);
            }
            if n == "rev" && self.lookup("rev").is_none() && !self.defs.contains_key("rev") {
                if g.len() != 1 || g[0].len() != 1 {
                    return Err(format!("line {}: rev(c) takes one cell", line));
                }
                let mut l = self.lemma_of(&g[0][0])?;
                l.rev = true;
                return Ok(l);
            }
        }
        if let Expr::Id(n, _) = e {
            if self.lookup(n).is_none() {
                match self.defs.get(n) {
                    Some(Def::Let { params, body, explicit }) if !params.is_empty() => {
                        let shown = params.iter().zip(explicit).filter(|(_, e)| **e).map(|(p, _)| *p).collect();
                        return Ok(Lemma { label: n.clone(), cell: *body, metas: params.clone(), shown, nth: None, rev: false });
                    }
                    Some(Def::Head { head, .. }) => {
                        // its whole context as pattern variables
                        let head = *head;
                        let hd = self.ck.st.heads.get(head).clone();
                        let es = self.ck.st.ctxs.get(hd.ctx).clone();
                        let names = self.ck.st.ctx_names.get(&hd.ctx).cloned().unwrap_or_default();
                        let mut vs: Vec<TmId> = vec![];
                        let mut metas = vec![];
                        for (i, e) in es.iter().enumerate() {
                            let ty = self.ck.st.inst_ty(e.ty, &vs);
                            let nm = names.get(i).cloned().unwrap_or_else(|| format!("#{}", i));
                            let v = self.ck.st.fresh_var(&nm, ty, Marks::default());
                            metas.push(v);
                            vs.push(self.ck.st.var(v));
                        }
                        let cell = self.ck.st.tm(Tm::Coh(head, vs));
                        return Ok(Lemma { label: n.clone(), cell, metas, shown: vec![], nth: None, rev: false });
                    }
                    _ => {}
                }
            }
        }
        let t = self.expr(e)?;
        self.ck.infer(t)?;
        Ok(Lemma { label: self.ck.pp(t), cell: t, metas: vec![], shown: vec![], nth: None, rev: false })
    }

    /// `rw(c₁, …, cₙ)` at the goal w.
    pub(super) fn rw_expr(&mut self, g: &[Vec<Expr>], line: usize, w: TyId) -> R<TmId> {
        let at = |e: String| if e.starts_with("line ") { e } else { format!("line {}: {}", line, e) };
        if g.len() != 1 || g[0].is_empty() {
            return Err(at("rw takes one group of cells: rw(c1, …, cn)".into()));
        }
        self.ck.check_ty(w).map_err(|x| at(format!("the goal of rw is ill formed: {}", x)))?;
        let mut lems = vec![];
        for e in &g[0] {
            lems.push(self.lemma_of(e).map_err(at)?);
        }
        // the search inserts heads speculatively: the item reports only
        // those in the final term
        let ins0 = self.ck.cnt.inserted;
        let before = self.ck.inserted_heads.clone();
        let res = self.ck.rewrite(w, &lems);
        self.ck.cnt.inserted = ins0 + res.as_ref().map(|r| self.ck.inserted_in(r.0, &before)).unwrap_or(0);
        let (t, trace) = match res {
            Ok(r) => r,
            Err(e) => {
                if self.goals {
                    let rep = self.goal_report(w, line, "rw");
                    self.push_report(rep);
                }
                return Err(at(e));
            }
        };
        self.ck.cnt.rewrites += lems.len() as u64;
        if self.goals {
            self.push_report(format!("rw at line {}, as a calc block:\n      {}", line, trace.join("\n      ")));
        }
        Ok(t)
    }

    /// `rw(…)` at an argument position whose type has its source fixed but
    /// not its target: rewrite forward from the source.
    pub(super) fn rw_end_hole(&mut self, e: &Expr, p: TyId, sig: &[Option<TmId>]) -> Option<TmId> {
        let Expr::App(n, g, line) = e else { return None };
        if n != "rw" || g.len() != 1 || g[0].is_empty() {
            return None;
        }
        let Ty::Arr(_, s, _) = self.ck.st.tyd(p).clone() else { return None };
        let Tm::Lvl(i) = self.ck.st.tmd(s).clone() else { return None };
        let src = sig.get(i as usize).copied().flatten()?;
        let mut lems = vec![];
        for x in &g[0] {
            lems.push(self.lemma_of(x).ok()?);
        }
        let ins0 = self.ck.cnt.inserted;
        let before = self.ck.inserted_heads.clone();
        let res = self.ck.rewrite_from(src, &lems);
        self.ck.cnt.inserted = ins0 + res.as_ref().map(|r| self.ck.inserted_in(r.0, &before)).unwrap_or(0);
        let (t, trace) = res.ok()?;
        self.ck.cnt.rewrites += lems.len() as u64;
        if self.goals {
            self.push_report(format!("rw at line {} (source only), as a calc block:\n      {}", line, trace.join("\n      ")));
        }
        Some(t)
    }

    pub(super) fn push_report(&mut self, s: String) {
        self.ck.reports.push(s);
        self.ck.cnt.reports = self.ck.reports.len() as u64;
    }

    /// The goal display of a hole (or of an `rw` that failed): its folded
    /// source and target, what is in scope with its marks, whether one
    /// coherence fills it or its reverse, and which cells in scope rewrite it.
    pub(super) fn goal_report(&mut self, w: TyId, line: usize, what: &str) -> String {
        // nothing the inspector tries may count as the item's own output
        let saved_cnt = self.ck.cnt.clone();
        let saved_fill = self.ck.fill_stats.clone();
        let mut out = vec![];
        let (b, u, v) = match self.ck.st.tyd(w).clone() {
            Ty::Arr(b, u, v) => (b, u, v),
            _ => return format!("goal ({} at line {}): {} (an object or multimap type)", what, line, self.ck.pp_ty(w)),
        };
        let d = self.ck.st.ty_dim(b);
        let kind = match d {
            0 => "a map".to_string(),
            1 => "a 2-cell between maps".to_string(),
            k => format!("a {}-cell between {}-cells", k + 1, k),
        };
        out.push(format!("goal ({} at line {}): {} -> {}", what, line, self.ck.pp(u), self.ck.pp(v)));
        out.push(format!("  kind:      {} of {}", kind, self.ck.pp_ty(b)));
        // the context, with marks
        let mut sc: Vec<(VarId, String)> = vec![];
        for s in &self.scopes {
            for (n, t) in s {
                if let Tm::Var(x) = self.ck.st.tmd(*t) {
                    sc.push((*x, n.clone()));
                }
            }
        }
        sc.sort();
        let mut ctx = vec![];
        for (x, n) in &sc {
            let vi = self.ck.st.vars[*x as usize].clone();
            let m = vi.marks.show();
            ctx.push(format!("{} : {}{}", n, self.ck.pp_ty(vi.ty), if m.is_empty() { String::new() } else { format!(" ^{{{}}}", m) }));
        }
        out.push(format!("  context:   {}", if ctx.is_empty() { "(empty)".to_string() } else { ctx.join(", ") }));
        // marks of the objects at the bottom of the goal, and what they give
        let mut objs = vec![];
        let mut t = w;
        while let Ty::Arr(bb, s, tt) = self.ck.st.tyd(t).clone() {
            if bb == self.ck.st.star {
                for o in [s, tt] {
                    if !objs.contains(&o) {
                        objs.push(o);
                    }
                }
            }
            t = bb;
        }
        let mut om = vec![];
        for o in objs {
            if let Ok(m) = self.ck.obj_marks(o) {
                let s = m.show();
                om.push(format!("{} {{{}}}", self.ck.pp(o), if s.is_empty() { "no marks".to_string() } else { s }));
            }
        }
        out.push(format!("  objects:   {}", om.join(", ")));
        let probe = self.ck.st.fresh_var("?", w, Marks::default());
        let pt = self.ck.st.var(probe);
        let inv = self.ck.has_mark(pt, MK::Inv).unwrap_or(false);
        out.push(format!(
            "  marks:     {}",
            if inv { "every cell of this type is inv (OBJ-k), so any fill can be reversed by inv_l" } else { "a cell of this type is inv only by its own form (no OBJ-k at this dimension)" }
        ));
        // normal forms
        match (self.ck.nf(u), self.ck.nf(v)) {
            (Ok(a), Ok(c)) => out.push(format!(
                "  strict nf: {}  /  {}  ({})",
                self.ck.pt_show(&a),
                self.ck.pt_show(&c),
                if a == c { "equal: coherence-shaped" } else { "different: needs a non-coherence cell" }
            )),
            (Err(e), _) | (_, Err(e)) => out.push(format!("  strict nf: none ({})", e)),
        }
        // one coherence, either way
        let fwd = self.ck.insert_head(b, u, v);
        let fwd_s = match &fwd {
            Ok(t) => {
                let case = match self.ck.st.tmd(*t) {
                    Tm::Coh(h, _) => self.ck.heads.get(h).map(|i| if i.coh_case { "coherence case" } else { "operation case" }).unwrap_or(""),
                    _ => "",
                };
                format!("yes, one head ({})", case)
            }
            Err(e) => format!("no ({})", short(e, 160)),
        };
        out.push(format!("  coh:       {}", fwd_s));
        let rev = self.ck.insert_head(b, v, u);
        let rev_s = match &rev {
            Ok(r) => {
                let dt = self.ck.st.tm(Tm::Des(DesKind::L, *r));
                match self.ck.infer(dt) {
                    Ok(_) => "yes, and its inverse inv_l(…) is accepted (the marks make it invertible)".to_string(),
                    Err(_) => "yes, but its inverse is refused: the reverse exists only as a lax cell (mark a factor inv or ps)".to_string(),
                }
            }
            Err(_) => "no".to_string(),
        };
        out.push(format!("  coh⁻¹:     {}", rev_s));
        if d == 1 {
            let bs = match self.ck.fill_beta(b, u, v) {
                Ok(_) => "yes: both ends reduce to one β-normal form".to_string(),
                Err(e) => format!("no ({})", short(&e, 200)),
            };
            out.push(format!("  β paths:   {}", bs));
        }
        // cells in scope that rewrite the goal
        let mut cands: Vec<Lemma> = vec![];
        for (x, n) in &sc {
            let ty = self.ck.st.vars[*x as usize].ty;
            if self.ck.st.ty_dim(ty) == d + 1 {
                let c = self.ck.st.var(*x);
                cands.push(Lemma { label: n.clone(), cell: c, metas: vec![], shown: vec![], nth: None, rev: false });
            }
        }
        let mut names: Vec<String> = self.defs.keys().cloned().collect();
        names.sort();
        for n in names {
            if let Some(Def::Let { params, body, explicit }) = self.defs.get(&n) {
                let shown: Vec<VarId> = params.iter().zip(explicit).filter(|(_, e)| **e).map(|(p, _)| *p).collect();
                let (params, body) = (params.clone(), *body);
                if let Ok(bt) = self.ck.infer(body) {
                    if self.ck.st.ty_dim(bt) == d + 1 {
                        cands.push(Lemma { label: n.clone(), cell: body, metas: params, shown, nth: None, rev: false });
                    }
                }
            }
        }
        let mut rw = vec![];
        for lem in cands {
            let mut found = vec![];
            for (ts, inv) in [(false, false), (true, false), (false, true), (true, true)] {
                let cur = if ts { v } else { u };
                match self.ck.rw_try(b, cur, &lem, ts, inv) {
                    Ok(Try::Done(st)) => found.push(format!("{} {}{}", self.ck.pp(st.inst), if ts { "into the target" } else { "at the source" }, if inv { " (inverse)" } else { "" })),
                    Ok(Try::NotInvertible(_)) => found.push(format!("{} only backwards: not invertible", if ts { "into the target" } else { "at the source" })),
                    Ok(Try::Refused(_)) => found.push(format!("{}{}: occurs, but the step is refused", if ts { "into the target" } else { "at the source" }, if inv { " (inverse)" } else { "" })),
                    _ => {}
                }
                if found.len() >= 2 {
                    break;
                }
            }
            if !found.is_empty() {
                rw.push(format!("{} ({})", lem.label, found.join("; ")));
            }
            if rw.len() >= 12 {
                rw.push("…".into());
                break;
            }
        }
        out.push(format!("  rw with:   {}", if rw.is_empty() { "nothing in scope rewrites either end".to_string() } else { rw.join(", ") }));
        // restore what the item reports as its own output (inserted heads,
        // holes, rewrites); work counters (heads checked, infer and mark
        // calls) keep the display's work, which the item column then shows
        let work = (self.ck.cnt.heads_checked, self.ck.cnt.infer_calls, self.ck.cnt.infer_hits, self.ck.cnt.mark_calls);
        self.ck.cnt = saved_cnt;
        (self.ck.cnt.heads_checked, self.ck.cnt.infer_calls, self.ck.cnt.infer_hits, self.ck.cnt.mark_calls) = work;
        self.ck.fill_stats = saved_fill;
        out.join("\n      ")
    }

    /// --rw-sweep: each typed item whose proof is a composite of
    /// non-coherence cells is re-proved by rw over those cells (as written,
    /// then by lemma name with the instances found by matching).
    pub(super) fn rw_sweep_item(&mut self, it: &Item, name: &str, line: usize) {
        let (body, typed) = match it {
            Item::Check { body, .. } => (body.clone(), true),
            Item::Let { body, ty, .. } => (body.clone(), ty.is_some()),
            _ => return,
        };
        // an untyped let is re-proved at the type its body had
        let known: Option<TyId> = match (typed, it) {
            (false, Item::Let { name: ln, .. }) => match self.defs.get(ln) {
                Some(Def::Let { body, .. }) => {
                    let b0 = *body;
                    self.ck.infer(b0).ok()
                }
                _ => None,
            },
            _ => None,
        };
        if !typed && known.is_none() {
            return;
        }
        let Expr::App(n0, _, l0) = &body else { return };
        match self.defs.get(n0) {
            // rw rewrites cells (dimension ≥ 2); a map's body is a path
            Some(Def::Head { head, .. }) if self.ck.st.ty_dim(self.ck.st.heads.get(*head).ty) >= 2 => {}
            _ => return,
        }
        let mut cells = vec![];
        self.content_cells(&body, &mut cells);
        if cells.is_empty() || cells.iter().any(needs_want) {
            // nothing to rewrite with, or a cell that is itself a hole
            return;
        }
        let named: Vec<Expr> = cells
            .iter()
            .map(|c| match c {
                Expr::App(n, g, l) if g.len() == 1 && matches!(self.defs.get(n), Some(Def::Let { params, .. }) if !params.is_empty()) => Expr::Id(n.clone(), *l),
                _ => c.clone(),
            })
            .collect();
        let saved_def = if let Item::Let { name: ln, .. } = it { self.defs.get(ln).map(|_| ln.clone()) } else { None };
        let saved = saved_def.as_ref().and_then(|ln| self.defs.remove(ln));
        let mut verdicts = vec![];
        for (k, args) in [("cells", cells.clone()), ("names", named.clone())] {
            if k == "names" && named.iter().zip(&cells).all(|(a, b)| format!("{:?}", a) == format!("{:?}", b)) {
                verdicts.push((k, "same as cells".to_string()));
                continue;
            }
            let b2 = Expr::App("rw".into(), vec![args], *l0);
            let it2 = match it {
                Item::Check { ctx, ty, line, label, .. } => Item::Check { ctx: ctx.clone(), ty: ty.clone(), body: b2, line: *line, expect_fail: false, label: label.clone() },
                Item::Let { name, ctx, ty, line, .. } => Item::Let { name: name.clone(), ctx: ctx.clone(), ty: ty.clone(), body: b2, line: *line },
                _ => unreachable!(),
            };
            let res = match (known, it) {
                (Some(tt), Item::Let { ctx, .. }) => {
                    let ctx = ctx.clone();
                    let b2 = match &it2 { Item::Let { body, .. } => body.clone(), _ => unreachable!() };
                    match self.open_ctx(&ctx) {
                        Ok(_) => {
                            let r = self.expr_want(&b2, Some(tt)).and_then(|t| {
                                let t2 = self.ck.infer(t)?;
                                if t2 == tt { Ok((Some(t), Some(t2))) } else { Err(format!("rw produced {}, expected {}", self.ck.pp_ty(t2), self.ck.pp_ty(tt))) }
                            });
                            self.scopes.pop();
                            r
                        }
                        Err(e) => Err(e),
                    }
                }
                _ => self.item_inner(&it2),
            };
            if let Some(ln) = &saved_def {
                self.defs.remove(ln);
            }
            verdicts.push((k, match res { Ok(_) => "ok".to_string(), Err(e) => format!("fails: {}", short(&e, 400)) }));
        }
        self.pending_check = None;
        if let (Some(ln), Some(d)) = (saved_def, saved) {
            self.defs.insert(ln, d);
        }
        self.rw_sweep_out.push((format!("{}:{} {}", self.file, line, name), cells.len(), verdicts.into_iter().map(|(k, v)| format!("{}: {}", k, v)).collect()));
    }

    /// The non-coherence cells of a proof at the item's dimension, left to
    /// right: arguments of named heads at positions of the head's own
    /// dimension (vcomp's factors, a whiskering's cell), recursively.
    fn content_cells(&self, e: &Expr, out: &mut Vec<Expr>) {
        if let Expr::App(n, g, _) = e {
            if let Some(Def::Head { head, explicit }) = self.defs.get(n) {
                let hd = self.ck.st.heads.get(*head).clone();
                let es = self.ck.st.ctxs.get(hd.ctx).clone();
                let dt = self.ck.st.ty_dim(hd.ty);
                if g.len() == 1 {
                    for (k, &p) in explicit.iter().enumerate() {
                        if self.ck.st.ty_dim(es[p as usize].ty) == dt {
                            if let Some(x) = g[0].get(k) {
                                self.content_cells(x, out);
                            }
                        }
                    }
                }
                return;
            }
        }
        out.push(e.clone());
    }
}

fn short(s: &str, n: usize) -> String {
    if s.chars().count() <= n {
        s.to_string()
    } else {
        format!("{}…", s.chars().take(n).collect::<String>())
    }
}
