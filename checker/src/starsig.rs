//! Entries over ⋆ in a signature: the conditions on them (sheet §§6, 8), the
//! components of a morphism, and (nat) at types between terms of ⋆.

use crate::check::{Checker, R};
use crate::syntax::*;

/// a component of a morphism: at the part j of the signature, or the
/// component k at the entry El that starts at the part `at`
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Comp {
    Part(usize),
    El(usize, usize),
}

/// the entry over ⋆ to which the part j belongs
pub(crate) fn star_at(st: &[Star], j: usize) -> Option<&Star> {
    st.iter().find(|s| s.at as usize <= j && j < s.at as usize + s.size())
}

/// n parts, rounded up to whole entries
pub(crate) fn whole(st: &[Star], n: usize) -> usize {
    match star_at(st, n) {
        Some(s) if (s.at as usize) < n => s.at as usize + s.size(),
        _ => n,
    }
}

pub(crate) fn comps(st: &[Star], n: usize) -> Vec<Comp> {
    let mut out = vec![];
    for j in 0..n {
        match star_at(st, j) {
            None => out.push(Comp::Part(j)),
            Some(s) if s.at as usize == j => {
                for k in 0..s.comps() {
                    out.push(if matches!(s.k, StarK::El(_)) { Comp::El(j, k) } else { Comp::Part(j + k) });
                }
            }
            _ => {}
        }
    }
    out
}

/// What the conditions look at: the variables of the signature that is read
pub(crate) struct Places<'a> {
    /// every variable of the signature
    pub all: &'a [VarId],
    /// the carriers and the total objects of their families
    pub places: &'a [VarId],
    /// the total objects
    pub totals: &'a [VarId],
}

impl Checker {
    pub(crate) fn sig_stars(&self, b: BrepId) -> Vec<Star> {
        match self.st.breps.get(b) {
            Brep::Sig(_, _, _, st) => st.clone(),
            _ => vec![],
        }
    }
    /// the components of a morphism over the signature
    pub(crate) fn sig_comps(&self, b: BrepId) -> Vec<Comp> {
        match self.st.breps.get(b) {
            Brep::Sig(_, es, _, st) => comps(st, es.len()),
            _ => vec![],
        }
    }
    /// the number of components at the entries before the part j
    pub(crate) fn sig_ncomps(&self, b: BrepId, j: usize) -> usize {
        self.sig_comps(b).iter().filter(|c| matches!(c, Comp::Part(k) | Comp::El(k, _) if *k < j)).count()
    }

    /// the maps between objects of a morphism with the components h: at each
    /// carrier, and at each total object of a family
    pub(crate) fn sig_maps(&self, b: BrepId, h: &[TmId]) -> Vec<Option<TmId>> {
        let Brep::Sig(_, es, _, _) = self.st.breps.get(b) else { return vec![] };
        let mut out = vec![None; es.len()];
        for (i, c) in self.sig_comps(b).iter().enumerate() {
            if let (Comp::Part(j) | Comp::El(j, 0), true) = (*c, i < h.len()) {
                if es[j].ty == self.st.star {
                    out[j] = Some(h[i]);
                }
            }
        }
        out
    }

    /// Record the families in a structure. `decl`: the values are the
    /// variables of a signature, and a carrier has the family declared with it
    pub(crate) fn note_els(&mut self, st: &[Star], vals: &[TmId], decl: bool) {
        for s in st {
            let at = s.at as usize;
            if let StarK::El(v) = s.k {
                if at + 8 <= vals.len() {
                    self.note_family(vals[at - 1], v, &vals[at..at + 8]);
                    if decl {
                        self.el_of.insert(vals[at - 1], (v, vals[at..at + 8].to_vec()));
                    }
                }
            }
        }
    }

    /// y is the total object of the family of one of the carriers `all`
    pub(crate) fn is_total(&mut self, y: TmId, all: &[VarId]) -> bool {
        all.iter().any(|&x| { let x = self.st.var(x); matches!(self.el_of.get(&x), Some((_, g)) if g[0] == y) })
    }

    /// A family that (nat) may look for by its total object. This is a list
    /// of candidates: whoever uses one checks it.
    pub(crate) fn note_family(&mut self, n: TmId, v: Vs, g: &[TmId]) {
        let e = self.families.entry(g[0]).or_default();
        let f = (n, Fam::Fib(v, g.to_vec()));
        if !e.contains(&f) {
            e.push(f);
        }
    }

    // ---------- terms of ⋆ ----------

    /// F is a family over n: the El of a carrier n, or over Γ, and then all
    /// its data are checked
    pub(crate) fn check_family(&mut self, n: TmId, f: &Fam, pl: &Places) -> R<()> {
        let Fam::Fib(v, g) = f else { return Err("a term of ⋆ inside another one belongs to a signature over Core(Z)".into()) };
        if g.len() != 8 {
            return Err(format!("a family is given by its eight entries, not {}", g.len()));
        }
        if let Tm::Var(x) = self.st.tmd(n) {
            if pl.all.contains(x) {
                return match self.el_of.get(&n) {
                    Some((v2, g2)) if v2 == v && g2 == g => Ok(()),
                    Some(_) => Err(format!("a family over the carrier {} is the family El declared with it", self.pp(n))),
                    None => Err(format!("the carrier {} is not declared over ⋆", self.pp(n))),
                };
            }
        }
        for &t in g.iter().chain(std::iter::once(&n)) {
            if self.st.mentions_var(t, pl.all) {
                return Err(format!("a term of ⋆ is a family over Γ, or the family of a carrier, maybe after a map: {} mentions the entries of the signature", self.pp(t)));
            }
        }
        self.fib_ok(*v, n, g)
    }

    /// the eight terms are a fibration over n
    pub(crate) fn fib_ok(&mut self, v: Vs, n: TmId, g: &[TmId]) -> R<()> {
        let key = (v, n, g.to_vec());
        if self.fib_checked.contains(&key) {
            return Ok(());
        }
        if self.infer(n)? != self.st.star {
            return Err(format!("{} is not an object", self.pp(n)));
        }
        for i in 0..8 {
            let want = self.fib_ty(v, n, g, i)?;
            let got = self.infer(g[i])?;
            if got != want {
                return Err(format!("a family over {}: its entry {} is {}, of type {}, expected {}", self.pp(n), ["E", "p", "α", "o", "ℓ", "c", "j₁", "j₂"][i], self.pp(g[i]), self.pp_ty(got), self.pp_ty(want)));
            }
        }
        self.fib_checked.insert(key);
        Ok(())
    }

    pub(crate) fn check_val(&mut self, w: &Val, pl: &Places) -> R<()> {
        match w {
            Val::Pull { s, t, n, f } => {
                let (a, b) = self.ends(*t)?;
                if a != *s || b != *n {
                    return Err(format!("a term of ⋆ over {}: the map {} goes from {} to {}, and the family is over {}", self.pp(*s), self.pp(*t), self.pp(a), self.pp(b), self.pp(*n)));
                }
                self.check_family(*n, f, pl)?;
            }
            Val::Itself { n, f } => self.check_family(*n, f, pl)?,
        }
        let (n, p) = match w {
            Val::Pull { n, f, .. } | Val::Itself { n, f } => (*n, self.fam_parts(f)?.1),
        };
        if self.ends(p)?.1 != n {
            return Err(format!("the family {} is not over {}", self.pp(p), self.pp(n)));
        }
        Ok(())
    }

    // ---------- the entries ----------

    /// The conditions on the entry `k` over ⋆ at the part `at`. `vals` are the
    /// variables of all parts, those of the entry included.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn check_star(&mut self, es: &[Entry], at: usize, k: &StarK, vals: &[TmId], pl: &Places, table: bool, last: bool) -> R<()> {
        let star = self.st.star;
        let mut el = None;
        if !matches!(k, StarK::El(_) | StarK::Cell(..) | StarK::Cell1(..)) {
            // the declaration d before the entry, into a carrier over ⋆
            let d = vals[at - 1];
            let td = self.infer(d)?;
            let (_, x) = self.sig_entry_parts(td)?;
            let Some((v, g)) = self.el_of.get(&x).cloned() else { return Err("a value over ⋆ belongs to an entry that ends in a carrier over ⋆".into()) };
            el = Some((v, x, g));
        }
        match k {
            StarK::El(_) => {
                if at == 0 || es[at - 1].ty != star {
                    return Err("Fib(X) comes right after its carrier X : *, and a carrier has at most one base".into());
                }
                if table && last {
                    return Err("a carrier over ⋆ belongs to a first signature".into());
                }
            }
            StarK::OverV(w) | StarK::OverV1(w) => {
                let (v, _, _) = el.clone().unwrap();
                let td = self.infer(vals[at - 1])?;
                self.check_val(w, pl)?;
                match self.op_parts(td) {
                    Some((ins, _)) if ins == vec![self.val_source(w)] => {}
                    Some((ins, _)) if ins.len() == 1 => return Err(format!("the entry starts from {}, and its value over ⋆ is over {}", self.pp(ins[0]), self.pp(self.val_source(w)))),
                    _ => return Err("the value of a cell is over the transport along the cell: write (w, c)".into()),
                }
                if self.val_sign(w) != v {
                    return Err("the value over ⋆ has another variance or side than the family of the carrier".into());
                }
            }
            StarK::OverC(..) | StarK::OverC1(_) => {
                let (v, _, g) = el.clone().unwrap();
                let r = vals[at - 1];
                let tr = self.infer(r)?;
                if self.op_parts(tr).is_some() {
                    return Err("the value of an operation over ⋆ is a term of ⋆".into());
                }
                self.star_cell_type(tr, v)?;
                if let StarK::OverC(w, c, inv) = k {
                    let maps = matches!(self.st.tyd(tr).clone(), Ty::Eqv(b, _, _) if self.op_parts(b).is_some());
                    if inv.len() != if maps { 2 } else { 0 } {
                        return Err(if maps { "the value of a cell u ≡ v over ⋆ is an equivalence: it takes inverse data for the map that it gives".into() } else { "only the value of a cell u ≡ v between maps takes inverse data".into() });
                    }
                    if maps {
                        let (p, q, m) = self.value_map(v, &g, r, *w, *c)?;
                        let (t1, t2) = (self.inv1(p, q), self.infer(inv[0])?);
                        if t1 != t2 {
                            return Err(format!("the inverse data of the value: {} has type {}, expected {}", self.pp(inv[0]), self.pp_ty(t2), self.pp_ty(t1)));
                        }
                        let (t1, t2) = (self.inv2(p, q, m, inv[0])?, self.infer(inv[1])?);
                        if t1 != t2 {
                            return Err(format!("the inverse data of the value: {} has type {}, expected {}", self.pp(inv[1]), self.pp_ty(t2), self.pp_ty(t1)));
                        }
                    }
                }
            }
            StarK::Cell(_, f, g, _) | StarK::Cell1(f, g, _) => {
                if table && !last {
                    return Err("a cell between families is an entry of a cone: it belongs to a last signature".into());
                }
                self.check_val(f, pl)?;
                self.check_val(g, pl)?;
                if self.val_source(f) != self.val_source(g) {
                    return Err(format!("a cell between families over different objects, {} and {}", self.pp(self.val_source(f)), self.pp(self.val_source(g))));
                }
                if self.val_sign(f) != self.val_sign(g) {
                    return Err("a cell between families of different variance or side".into());
                }
                if let StarK::Cell(eq, _, _, bs) = k {
                    if bs.len() % 2 != 0 || (!bs.is_empty() && !eq) {
                        return Err("a cell between cells of families is a ≡".into());
                    }
                }
                let s = self.val_source(f);
                self.star_place(s, pl, table).map_err(|m| format!("the cell is over {}: {}", self.pp(s), m))?;
            }
        }
        for j in 0..(Star { at: 0, k: k.clone() }).size() {
            let want = self.star_part_ty(at, k, el.as_ref(), &vals[..at + j], j)?;
            let got = self.st.open_ty(es[at + j].ty, &vals[..at + j]);
            if want != got {
                return Err(format!("part {} of an entry over ⋆ has type {}, expected {}", j + 1, self.pp_ty(got), self.pp_ty(want)));
            }
            self.check_ty(want)?;
        }
        Ok(())
    }

    /// over ⋆ an entry → goes between maps, in the gap of the side, and an
    /// entry ≡ between maps, arrows or cells ≡
    pub(crate) fn star_cell_type(&mut self, t: TyId, v: Vs) -> R<()> {
        let mut t = t;
        while let Ty::Eqv(b, _, _) = self.st.tyd(t).clone() {
            t = b;
        }
        if let Some((ins, _)) = self.op_parts(t) {
            if ins.len() != 1 {
                return Err("an entry over ⋆ has one source here (take the tensor of the sources)".into());
            }
            return Ok(());
        }
        let (b, before) = match self.st.tyd(t).clone() {
            Ty::Gap(_, b, _, _) => (b, true),
            Ty::Arr(b, _, _) => (b, false),
            _ => return Err("over ⋆ there are operations and cells between them".into()),
        };
        match self.op_parts(b) {
            Some((ins, _)) if ins.len() == 1 => {}
            Some(_) => return Err("an entry over ⋆ has one source here (take the tensor of the sources)".into()),
            None => return Err("over ⋆ a directed cell goes between maps: a 2-cell is an arrow with a further input ⟦D¹⟧".into()),
        }
        if before != v.before {
            return Err("over ⋆ a cell stands in the gap of the side of the family: after the source at ◁, before it at ▷".into());
        }
        Ok(())
    }

    /// the object over which a cone has a cell between families
    fn star_place(&mut self, s: TmId, pl: &Places, table: bool) -> R<()> {
        if let Tm::Var(v) = self.st.tmd(s) {
            if pl.places.contains(v) && !pl.totals.contains(v) {
                return Ok(());
            }
        }
        if self.extended_carrier(s, pl.places)? {
            return Ok(());
        }
        if !table && self.covariant(s, pl.places, pl.all) {
            return Ok(());
        }
        Err("an entry of a last signature starts from a carrier".into())
    }

    /// N ↓ X or X ↓ N over ⋆ (sheet §6): a last signature of W, maps to N and
    /// to X, and a cell between a family over N and a term x ; G of ⋆ over X
    pub(crate) fn extended_star(&mut self, b: BrepId, pl: &Places) -> R<bool> {
        let Brep::Sig(true, es, _, st) = self.st.breps.get(b).clone() else { return Ok(false) };
        let star = self.st.star;
        let [Star { at: 3, k: StarK::Cell(false, f, g, bs) }] = &st[..] else { return Ok(false) };
        if es[0].ty != star || es.len() != 5 || !bs.is_empty() {
            return Ok(false);
        }
        let w = self.st.fresh_var("W", star, Marks::default());
        let mut vals = vec![self.st.var(w)];
        let mut vs = vec![w];
        let mut to = vec![];
        for j in 1..3 {
            let t = self.st.open_ty(es[j].ty, &vals);
            match self.st.tyd(t).clone() {
                Ty::Arr(s0, a, c) if s0 == star && a == vals[0] => to.push(c),
                _ => return Ok(false),
            }
            let v = self.st.fresh_var("e", t, Marks::default());
            vals.push(self.st.var(v));
            vs.push(v);
        }
        let (f, g) = (self.st.open_val(f, &vals), self.st.open_val(g, &vals));
        let is_car = |ck: &Checker, c: TmId| matches!(ck.st.tmd(c), Tm::Var(v) if pl.places.contains(v) && !pl.totals.contains(v));
        // N ↓ X lists a : W → N first, and the family over N is the source
        let sides = [(0, 1, &f, &g), (1, 0, &g, &f)];
        for (n, x, vn, vx) in sides {
            if !is_car(self, to[x]) || self.st.mentions_var(to[n], pl.all) {
                continue;
            }
            let (a, bx) = (vals[1 + n], vals[1 + x]);
            let Val::Pull { t, n: nn, f: ff, .. } = vn else { continue };
            if *t != a || *nn != to[n] {
                continue;
            }
            let Fam::Fib(_, gg) = ff else { continue };
            if gg.iter().any(|&y| self.st.mentions_var(y, pl.all) || self.st.mentions_var(y, &vs)) {
                continue;
            }
            let Val::Pull { t, .. } = vx else { continue };
            if *t == bx {
                return Ok(true);
            }
            // b ; x with x over the entries around
            if let Tm::Coh(_, args) = self.st.tmd(*t).clone() {
                if args.len() == 5 && args[2] == bx && !self.st.mentions_var(args[4], &vs) && self.comp(bx, args[4]).ok() == Some(*t) {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// Entries over ⋆ of a signature Δ′ inside Δ: families in them are over Γ
    /// or belong to carriers of Δ, and the place over which a cone has a cell
    /// is covariant (fixed, if Δ′ is last and it is not the carrier of Δ′)
    pub(crate) fn nested_star(&mut self, k: &StarK, last: bool, car: &[VarId], all: &[VarId]) -> bool {
        let vals: Vec<&Val> = match k {
            StarK::OverV(w) | StarK::OverV1(w) => vec![w],
            StarK::Cell(_, f, g, _) | StarK::Cell1(f, g, _) => vec![f, g],
            _ => vec![],
        };
        for w in &vals {
            let (n, f) = match w { Val::Pull { n, f, .. } | Val::Itself { n, f } => (*n, f) };
            let Fam::Fib(v, g) = f else { return false };
            if g.iter().chain(std::iter::once(&n)).any(|&t| self.st.mentions_var(t, all)) {
                let own = matches!(self.st.tmd(n), Tm::Var(x) if car.contains(x));
                if !own || !matches!(self.el_of.get(&n), Some((v2, g2)) if v2 == v && g2 == g) {
                    return false;
                }
            }
        }
        if let StarK::Cell(_, f, _, _) | StarK::Cell1(f, _, _) = k {
            let s = self.val_source(f);
            return if last { !self.st.mentions_var(s, all) } else { self.covariant(s, car, all) };
        }
        true
    }

    // ---------- morphisms at El ----------

    /// The type of the component k at El: E_σ ≡ h_X ; E_τ over σ_X, as a map
    /// with its cell and inverse data
    pub(crate) fn el_comp_ty(&mut self, b: BrepId, sg: &[TmId], tau: &[TmId], h: &[TmId], at: usize, k: usize) -> R<TyId> {
        let (e, p) = (sg[at], sg[at + 1]);
        let (x2, e2, p2) = (tau[at - 1], tau[at], tau[at + 1]);
        let maps = self.sig_maps(b, h);
        let hx = maps[at - 1].ok_or("internal: no map at a carrier")?;
        let i = self.sig_ncomps(b, at);
        match k {
            0 => Ok(self.mapt(e, e2)),
            1 => {
                let (l, r) = (self.comp(h[i], p2)?, self.comp(p, hx)?);
                Ok(self.eqm(e, x2, l, r))
            }
            _ => {
                let pb = self.pull_sg(p2, hx)?;
                let t = self.uni(pb, 0);
                if k == 2 {
                    return Ok(self.inv1(e, t));
                }
                let m = self.lft(pb, vec![e, h[i], p, h[i + 1]], 0);
                self.inv2(e, t, m, h[i + 2])
            }
        }
    }

    pub(crate) fn el_id(&mut self, sg: &[TmId], at: usize) -> R<[TmId; 4]> {
        let (e, p) = (sg[at], sg[at + 1]);
        let one = self.id(e)?;
        let sw = self.swap_one(p)?;
        let (c, d) = self.self_pull(p)?;
        Ok([one, sw, c, d])
    }

    // ---------- (nat) at a type between terms of ⋆ ----------

    /// the total object of a term of ⋆, maybe after a map, and what it is over
    fn wit_total(&mut self, w: &(Val, Option<TmId>)) -> R<(TmId, TmId)> {
        match w.1 {
            None => Ok((self.val_total(&w.0)?, self.val_source(&w.0))),
            Some(f) => {
                let q = self.val_map(&w.0)?;
                let (s, _) = self.ends(f)?;
                Ok((self.pull(q, f)?, s))
            }
        }
    }

    /// The second half of the condition on C at (mor): C is w ≡ w′, or a type
    /// of cells ≡ over it, or of cells ≡ between maps W → W′ or W → S, for
    /// terms w and w′ of ⋆ over the same S over Γ. The two terms are given.
    /// `c` is over the variables `pl`.
    pub(crate) fn nat_values(&mut self, c: TyId, wit: &[(Val, Option<TmId>)], pl: &Places) -> R<()> {
        let star = self.st.star;
        let mut sources = vec![];
        for w in wit {
            self.check_val(&w.0, pl)?;
            let (t, s) = self.wit_total(w)?;
            if self.st.mentions_var(s, pl.all) {
                return Err(format!("(con) at (mor): the families in C are over {}, which is not over Γ", self.pp(s)));
            }
            sources.push((t, s));
        }
        if wit.is_empty() || wit.len() > 2 || (wit.len() == 2 && (sources[0].1 != sources[1].1 || self.val_sign(&wit[0].0) != self.val_sign(&wit[1].0))) {
            return Err("(con) at (mor): C is between two terms of ⋆ over one object, of one variance and side".into());
        }
        let mut t = c;
        while let Ty::Eqv(b, x, y) = self.st.tyd(t).clone() {
            if b == star {
                return if wit.len() == 2 && x == sources[0].0 && y == sources[1].0 { Ok(()) } else { Err("(con) at (mor): the ends of C are not the total objects of these terms of ⋆".into()) };
            }
            t = b;
        }
        match self.st.tyd(t).clone() {
            Ty::Arr(b, x, y) if b == star => {
                let to = if wit.len() == 2 { sources[1].0 } else { sources[0].1 };
                if x == sources[0].0 && y == to { Ok(()) } else { Err("(con) at (mor): the ends of C are not the total objects of these terms of ⋆".into()) }
            }
            _ => Err("(con) at (mor): a cell between two cells of families is a ≡".into()),
        }
    }

    /// Find terms of ⋆ for `nat_values`, among the families of the signature
    /// and those noted for the ambient context
    pub(crate) fn find_wit(&mut self, c: TyId, pl: &Places) -> Option<Vec<(Val, Option<TmId>)>> {
        let star = self.st.star;
        let mut t = c;
        let (x, y) = loop {
            match self.st.tyd(t).clone() {
                Ty::Eqv(b, x, y) if b == star => break (x, y),
                Ty::Eqv(b, _, _) => t = b,
                Ty::Arr(b, x, y) if b == star => break (x, y),
                _ => return None,
            }
        };
        let (a, b) = (self.val_candidates(x), self.val_candidates(y));
        for w in &a {
            for w2 in &b {
                let ws = vec![w.clone(), w2.clone()];
                if self.nat_values(c, &ws, pl).is_ok() {
                    return Some(ws);
                }
            }
        }
        for w in a {
            let ws = vec![w];
            if self.nat_values(c, &ws, pl).is_ok() {
                return Some(ws);
            }
        }
        None
    }

    fn val_candidates(&mut self, w: TmId) -> Vec<(Val, Option<TmId>)> {
        let mut out: Vec<(Val, Option<TmId>)> = vec![];
        for (n, f) in self.families_at(w) {
            out.push((Val::Itself { n, f }, None));
        }
        let Some((p, t)) = self.pull_args(w) else { return out };
        let Ok((s, n0)) = self.ends(t) else { return out };
        let Ok((e, _)) = self.ends(p) else { return out };
        for (n, f) in self.families_at(e) {
            if n == n0 && matches!(self.fam_parts(&f), Ok((_, q)) if q == p) {
                out.push((Val::Pull { s, t, n, f }, None));
            }
        }
        // a pullback of a pullback: a term of ⋆ after a map
        for (v, f) in self.val_candidates(e) {
            if f.is_none() && matches!(self.val_map(&v), Ok(q) if q == p) {
                out.push((v, Some(t)));
            }
        }
        out
    }

    fn families_at(&mut self, e: TmId) -> Vec<(TmId, Fam)> {
        // the total object of the universal structure of a first signature
        if let Tm::Sg(SgK::Car(j), b, a) = self.st.tmd(e).clone() {
            if a.is_empty() {
                if let Some(s) = self.sig_stars(b).iter().find(|s| s.at == j) {
                    if let (StarK::El(v), Ok(up)) = (&s.k, self.sig_upsilon(b)) {
                        let at = s.at as usize;
                        self.note_family(up[at - 1], *v, &up[at..at + 8]);
                    }
                }
            }
        }
        self.families.get(&e).cloned().unwrap_or_default()
    }

    /// p and f of a pullback E ×_X S
    pub(crate) fn pull_args(&mut self, w: TmId) -> Option<(TmId, TmId)> {
        let Tm::Sg(SgK::Car(0), b, a) = self.st.tmd(w).clone() else { return None };
        let Brep::Sig(true, es, _, st) = self.st.breps.get(b).clone() else { return None };
        if !a.is_empty() || !st.is_empty() || es.len() != 4 {
            return None;
        }
        let Ty::Eqv(_, x, y) = self.st.tyd(es[3].ty).clone() else { return None };
        let (Tm::Coh(_, x), Tm::Coh(_, y)) = (self.st.tmd(x).clone(), self.st.tmd(y).clone()) else { return None };
        if x.len() != 5 || y.len() != 5 || self.st.has_dangling_bvar(x[4]) || self.st.has_dangling_bvar(y[4]) {
            return None;
        }
        let q = self.pull_sg(x[4], y[4]).ok()?;
        if q == b { Some((x[4], y[4])) } else { None }
    }
}
