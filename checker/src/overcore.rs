//! Terms U(Ψ) of ⋆ over Core(Z) (sheet §8). Ψ is a first or last signature in
//! the objects over Core(Z): every carrier has its map to Core(Z), every
//! source is a fibre product over Core(Z) with its projection, and every map
//! lies over Core(Z), which the entry after it says. So a morphism, which
//! changes Z, changes U(Ψ) by pullback along Core(Z). The rules in the
//! relational form are in `rocq/Kernel/Places.v`, from `core_at` on.

use crate::check::{Checker, R};
use crate::star::Gen;
use crate::starsig::{star_at, Places};
use crate::syntax::*;

/// N ↓ X or X ↓ N, read off its signature: maps n : N → P and x : X → P, or
/// for P = ⋆ a family F over N and a term of ⋆ over X. `leg` is the part that
/// is the map to X
pub(crate) struct Comma {
    pub leg: u32,
    pub nn: TmId,
    pub xx: TmId,
    pub to: CommaTo,
}
pub(crate) enum CommaTo {
    /// P, n, x
    Obj(TmId, TmId, TmId),
    /// F over N, and x ; G for G over M
    Star(Fam, TmId, Fam),
}

impl Checker {
    /// Core(z), with the definition of `import "core"`
    pub(crate) fn core_of(&mut self, z: TmId) -> R<TmId> {
        self.core_def("Core", &[z])
    }
    fn core_def(&mut self, n: &str, a: &[TmId]) -> R<TmId> {
        let Some((vs, body)) = self.core.get(n).cloned() else { return Err("a term of ⋆ over Core(Z) needs `import \"core\"`".into()) };
        let map = vs.into_iter().zip(a.iter().copied()).collect();
        Ok(self.st.subst_tm(body, &map, &mut Default::default()))
    }
    /// ⟦Dᵏ⟧, the first X with a k-cell: k, if d is one
    fn disk(&mut self, d: TmId) -> Option<usize> {
        let Tm::Sg(SgK::Car(0), b, a) = self.st.tmd(d).clone() else { return None };
        let Structure::Sig(false, es, _, _) = self.st.structures.get(b).clone() else { return None };
        if !a.is_empty() || es.len() % 2 != 0 {
            return None;
        }
        let k = es.len() / 2 - 1;
        let x = self.st.tm(Tm::BVar(0, 0));
        let mut t = self.st.multi(vec![], x);
        let mut want = vec![self.st.star];
        for j in 0..k as u32 {
            want.extend([t, t]);
            let (x, y) = (self.st.tm(Tm::BVar(0, 2 * j + 1)), self.st.tm(Tm::BVar(0, 2 * j + 2)));
            t = self.st.arr(t, x, y);
        }
        want.push(t);
        if es.iter().map(|e| e.ty).eq(want) { Some(k) } else { None }
    }
    /// q : S → C after the projection of (S, ⟦Dᵏ⟧), or of (⟦Dᵏ⟧, S) if `flip`
    fn past_disk(&mut self, flip: bool, s: TmId, d: TmId, q: TmId) -> R<TmId> {
        let p = if flip { self.core_def("proj2", &[d, s])? } else { self.core_def("proj1", &[s, d])? };
        self.mcomp_canon(vec![q, p])
    }
    /// z, if y is Core(z)
    pub(crate) fn core_arg(&mut self, y: TmId) -> Option<TmId> {
        let Tm::Sg(SgK::Car(0), b, a) = self.st.tmd(y).clone() else { return None };
        let z = self.second_entry(b).filter(|_| a.is_empty())?;
        if self.core_of(z).ok()? == y { Some(z) } else { None }
    }
    /// (z, Core(z)), if b has a carrier over ⋆ with a map to its base Core(z).
    /// Only a signature over Core(z) has one, since Core(z) stands for ⊤ there
    pub(crate) fn two_bases(&mut self, b: StructureId, es: &[Entry]) -> Option<(TmId, TmId)> {
        let star = self.st.star;
        if !self.sig_stars(b).iter().any(|s| matches!(s.k, StarK::El(_)) && s.at > 0 && es[s.at as usize - 1].ty != star) {
            return None;
        }
        let y = self.second_entry(b)?;
        Some((self.core_arg(y)?, y))
    }
    /// B, if the signature b starts with X : ⋆, p : X → B for an object B that
    /// is not over X
    fn second_entry(&mut self, b: StructureId) -> Option<TmId> {
        let Structure::Sig(_, es, _, _) = self.st.structures.get(b).clone() else { return None };
        if es.len() < 2 || es[0].ty != self.st.star {
            return None;
        }
        match self.st.tyd(es[1].ty).clone() {
            Ty::Arr(s, x, y) if s == self.st.star && matches!(self.st.tmd(x), Tm::BVar(0, 0)) && !self.st.has_dangling_bvar(y) => Some(y),
            _ => None,
        }
    }
    /// U(Ψ) for the signature b, if it is one over some Core(z)
    pub(crate) fn struct_of(&mut self, b: StructureId) -> Option<Val> {
        let s = self.second_entry(b)?;
        Some(Val::Struct { z: self.core_arg(s)?, s, b })
    }
    pub(crate) fn struct_at(&mut self, w: TmId) -> Option<Val> {
        match self.st.tmd(w).clone() {
            Tm::Sg(SgK::Car(0), b, a) if a.is_empty() => self.struct_of(b),
            _ => None,
        }
    }

    pub(crate) fn struct_starts(&mut self, b: StructureId, s: TmId) -> R<()> {
        if self.second_entry(b) == Some(s) { Ok(()) } else { Err(format!("the first entries of a signature over Core(Z) are a carrier W : * and its map W -> {}", self.pp(s))) }
    }

    /// U(Ψ) : Core(z) → ⋆ is a term of ⋆ under the variables `pl`
    pub(crate) fn check_struct(&mut self, z: TmId, s: TmId, b: StructureId, pl: &Places) -> R<()> {
        if self.core_of(z)? != s {
            return Err(format!("a term U(Ψ) of ⋆ is over Core(Z), and {} is not Core({})", self.pp(s), self.pp(z)));
        }
        if !self.covariant(z, pl) && pl.core.map_or(true, |(z0, _)| z0 != z) {
            return Err(format!("a term of ⋆ over Core(Z), and Z = {} is not a covariant expression", self.pp(z)));
        }
        self.struct_starts(b, s)?;
        let w = self.uni(b, 0);
        self.infer(w)?;
        let mut hid = pl.all.clone();
        hid.extend(&pl.hid);
        self.check_over_core(b, &Places { hid, core: Some((z, s)), ..Places::default() })
    }

    /// Ψ under `pl`, which has Z and Core(Z): the table of places, and then
    /// the condition that everything in it lies over Core(Z)
    pub(crate) fn check_over_core(&mut self, b: StructureId, pl: &Places) -> R<()> {
        let Structure::Sig(last, es, ..) = self.st.structures.get(b).clone() else { return Err("internal: not a signature".into()) };
        self.check_sig_at(b, last, &es, Some(pl))?;
        self.sliced(b, last, &es, pl)
    }

    /// Every carrier has its map to Core(Z), and every map and cell in the
    /// signature is one over Core(Z)
    fn sliced(&mut self, b: StructureId, last: bool, es: &[Entry], pl: &Places) -> R<()> {
        let star = self.st.star;
        let (z, c) = pl.core.ok_or("internal: no Core(Z)")?;
        let names = self.st.structure_names.get(&b).cloned().unwrap_or_default();
        let nm = |j: usize| names.get(j).cloned().unwrap_or(format!("#{}", j + 1));
        let st = self.sig_stars(b);
        let mut pl = pl.clone();
        let mut vals: Vec<TmId> = vec![];
        let mut vs = vec![];
        for (j, e) in es.iter().enumerate() {
            let ty = self.st.open_ty(e.ty, &vals);
            let v = self.st.fresh_var(&nm(j), ty);
            vs.push(v);
            vals.push(self.st.var(v));
        }
        self.note_els(&st, &vals, true);
        let ty = |ck: &Checker, j: usize| ck.st.vars[vs[j] as usize].ty;
        let mut j = 0;
        while j < es.len() {
            let at = |m: String| format!("signature entry {}: {}", nm(j), m);
            let mut n = 1;
            if let Some(s) = star_at(&st, j) {
                n = s.size();
                match self.st.open_star(&s.k, &vals[..j]) {
                    StarK::El(_) => pl.places.push(vs[j]),
                    StarK::Cell(_, f, ..) => {
                        let s = self.val_source(&f);
                        if self.lies_over(s, &pl)?.is_empty() {
                            return Err(at(format!("the source {} is not a fibre product over Core({})", self.pp(s), self.pp(z))));
                        }
                    }
                    _ => {}
                }
            } else if ty(self, j) == star {
                let want = self.mapt(vals[j], c);
                if j + 1 >= es.len() || ty(self, j + 1) != want {
                    return Err(at(format!("a carrier of a signature over Core({}) is followed by its map to {}", self.pp(z), self.pp(c))));
                }
                pl.places.push(vs[j]);
                pl.proj.push((vals[j], vals[j + 1]));
                n = 2;
            } else {
                let a = ty(self, j);
                let (ins, out) = self.sig_entry_parts(a)?;
                let qs = self.list_over(&ins, &pl).map_err(&at)?;
                // a source over Γ has no projection here: its entry may only lie
                // over a map into Core(Z) over Γ (S177), see `right_base`
                let over_g = ins.iter().all(|&x| !self.st.mentions_var(x, &pl.all) && !self.st.mentions_var(x, &pl.hid));
                if qs.is_empty() && !over_g {
                    let l: Vec<String> = ins.iter().map(|&x| self.pp(x)).collect();
                    return Err(at(format!("the source ({}) is not a fibre product over Core({})", l.join(", "), self.pp(z))));
                }
                let mut ok = Err(format!("the target {} does not lie over Core({})", self.pp(out), self.pp(z)));
                if j + 1 < es.len() && star_at(&st, j + 1).is_none() {
                    if let Ty::Eqv(_, l, w) = self.st.tyd(ty(self, j + 1)).clone() {
                        for q2 in self.lies_over(out, &pl)? {
                            let f = self.over_lhs(vals[j], a, q2)?;
                            if f == l {
                                ok = self.right_base(a, &qs, w, vs[j], &pl);
                                n = 2;
                            } else if ok.is_err() {
                                ok = Err(format!("it is followed by the cell {} == w that says what it lies over", self.pp(f)));
                            }
                        }
                    } else if !self.lies_over(out, &pl)?.is_empty() {
                        ok = Err("it is followed by the cell that says that it lies over Core(Z)".into());
                    }
                } else if !self.lies_over(out, &pl)?.is_empty() {
                    ok = Err("it is followed by the cell that says that it lies over Core(Z)".into());
                }
                if ok.is_err() && last && !self.st.mentions_var(out, &pl.all) && !self.st.mentions_var(out, &pl.hid) {
                    (ok, n) = (Ok(()), 1);
                }
                ok.map_err(at)?;
            }
            pl.all.extend(&vs[j..j + n]);
            j += n;
        }
        Ok(())
    }

    /// What an entry d of type a lies over: the projection of its source if d
    /// is a map, and for a cell u → v any cell w, given with o : u ; q′ ≡ q, so
    /// that the boundary compares u with the projection and with nothing else
    fn right_base(&mut self, a: TyId, qs: &[TmId], w: TmId, d: VarId, pl: &Places) -> R<()> {
        if self.st.mentions_var(w, &[d]) {
            return Err(format!("the term {} that it lies over is over the entries before", self.pp(w)));
        }
        let want: Vec<String> = qs.iter().map(|&q| self.pp(q)).collect();
        if self.op_parts(a).is_some() {
            if qs.contains(&w) {
                return Ok(());
            }
            // S177: a map w : S → Core(Z) over Γ (it mentions no place, so Z
            // is fixed and no morphism moves it) is a projection of S: every
            // map into the groupoid Core(Z) is one up to ≡, with fibre over y
            // the w-fibre of y, and the map lies over it fibrewise
            if !self.st.mentions_var(w, &pl.all) && !self.st.mentions_var(w, &pl.hid) {
                return Ok(());
            }
            return Err(format!("a map of a signature over Core(Z) lies over the projection {} of its source, or over a map into Core(Z) that mentions no entry, not over {}", want.join(" or "), self.pp(w)));
        }
        if let Tm::Coh(_, args) = self.st.tmd(w).clone() {
            // S177: the end of o may also be a map into Core(Z) over Γ, which
            // is the projection of its source read as a fixed object
            let mut qs2: Vec<TmId> = qs.to_vec();
            for &x in &args {
                if !qs2.contains(&x) && !self.st.mentions_var(x, &pl.all) && !self.st.mentions_var(x, &pl.hid) && !self.st.mentions_var(x, &[d]) {
                    qs2.push(x);
                }
            }
            for &o in &args {
                for &w2 in &args {
                    for &q in &qs2 {
                        if args.contains(&q) && o != w2 && matches!(self.based(w2, q, o), Ok(t) if t == w) {
                            return Ok(());
                        }
                    }
                }
            }
        }
        Err(format!("a cell of a signature over Core(Z) lies over based(w; o) for a cell o from its lower end to the projection {} of its source or to a map into Core(Z) over Γ, and {} is not of this form", want.join(" or "), self.pp(w)))
    }

    /// w itself, for a cell w whose lowest source is a map f : S → C, given
    /// together with o : f ≡ q
    pub(crate) fn based(&mut self, w: TmId, q: TmId, o: TmId) -> R<TmId> {
        let star = self.st.star;
        let lowest = |ck: &Checker, mut t: TyId| -> Option<(TyId, TmId)> {
            let mut x = None;
            loop {
                match ck.st.tyd(t).clone() {
                    Ty::Arr(b, ..) if b == star => return x.map(|x| (t, x)),
                    Ty::Arr(b, y, _) | Ty::Eqv(b, y, _) | Ty::Gap(_, b, y, _) => (t, x) = (b, Some(y)),
                    _ => return None,
                }
            }
        };
        let tw = self.infer(w)?;
        let (m, f) = lowest(self, tw).ok_or("based(w; o) is for a cell w between maps with one source")?;
        let to = self.infer(o)?;
        if to != self.eqt(m, f, q) {
            return Err(format!("based(w; o): {} has type {}, and a cell from {} is needed", self.pp(o), self.pp_ty(to), self.pp(f)));
        }
        let mut g = Gen::default();
        let t2 = self.like(&mut g, tw, false, None)?;
        let (m2, f2) = lowest(self, t2).ok_or("internal: based")?;
        self.gv(&mut g, t2, w);
        let q2 = self.gv(&mut g, m2, q);
        let t = self.eqt(m2, f2, q2);
        self.gv(&mut g, t, o);
        let key = format!("based {}", self.shape(tw)?);
        match self.known(&key, &g.args)? {
            Some(r) => Ok(r),
            None => self.gen_coh("based", key, g, t2),
        }
    }

    /// The projections of a list of sources: one source, or one with a disk
    /// after or before it
    fn list_over(&mut self, ins: &[TmId], pl: &Places) -> R<Vec<TmId>> {
        match ins {
            [s] => self.lies_over(*s, pl),
            [a, b] => {
                let mut out = vec![];
                for (flip, s, d) in [(false, *a, *b), (true, *b, *a)] {
                    if self.disk(d).is_some() {
                        for q in self.lies_over(s, pl)? {
                            out.push(self.past_disk(flip, s, d, q)?);
                        }
                    }
                }
                Ok(out)
            }
            _ => Ok(vec![]),
        }
    }

    /// The projections q : S → Core(Z) that the source S has. S is Core(Z), a
    /// carrier, the total object of its family or of a term of ⋆ over Core(Z),
    /// a structure over Core(Z), or a fibre product of these with an object
    /// over Γ or with another one of them
    pub(crate) fn lies_over(&mut self, x: TmId, pl: &Places) -> R<Vec<TmId>> {
        let (_, c) = pl.core.ok_or("internal: no Core(Z)")?;
        if x == c {
            return Ok(vec![self.id(c)?]);
        }
        let mut out = vec![];
        for w in self.values_at(x, pl) {
            if self.val_source(&w) == c {
                out.push(self.val_map(&w)?);
            }
        }
        if let Some((_, p)) = pl.proj.iter().find(|(y, _)| *y == x) {
            out.push(*p);
        }
        for (y, p) in pl.proj.clone() {
            if let Some((_, g)) = self.el_of.get(&y).cloned() {
                if g[0] == x {
                    out.push(self.comp(g[1], p)?);
                }
            }
        }
        if let Tm::Sg(SgK::Car(0), b, a) = self.st.tmd(x).clone() {
            if a.is_empty() {
                for k in self.commas(b) {
                    let fixed = |ck: &mut Checker, t: TmId| !ck.st.mentions_var(t, &pl.all) && !ck.st.mentions_var(t, &pl.hid);
                    for q in self.lies_over(k.xx, pl)? {
                        let ok = match k.to {
                            CommaTo::Obj(p, n, x) => fixed(self, k.nn) && fixed(self, p) && fixed(self, n) || p == c && x == q && self.lies_over(k.nn, pl)?.contains(&n),
                            CommaTo::Star(..) => fixed(self, k.nn),
                        };
                        if ok {
                            let l = self.uni(b, k.leg);
                            out.push(if k.xx == c { l } else { self.comp(l, q)? });
                        }
                    }
                }
                // S ⊗ ⟦Dᵏ⟧ and ⟦Dᵏ⟧ ⊗ S, with the map that (lift) gives
                if let Some((s, d)) = self.tensor_args(x, b)? {
                    for (flip, s, d) in [(false, s, d), (true, d, s)] {
                        if self.disk(d).is_some() {
                            for q in self.lies_over(s, pl)? {
                                let m = self.past_disk(flip, s, d, q)?;
                                out.push(self.lft(b, vec![c, m], 0));
                            }
                        }
                    }
                }
                if self.second_entry(b) == Some(c) && self.check_over_core(b, pl).is_ok() {
                    out.push(self.uni(b, 1));
                }
            }
        }
        out.sort();
        out.dedup();
        Ok(out)
    }

    /// A and B, if x is A ⊗ B, with the signature b
    fn tensor_args(&mut self, x: TmId, b: StructureId) -> R<Option<(TmId, TmId)>> {
        let Structure::Sig(false, es, _, _) = self.st.structures.get(b).clone() else { return Ok(None) };
        if es.len() != 2 {
            return Ok(None);
        }
        let Some((ins, _)) = self.op_parts(es[1].ty) else { return Ok(None) };
        let [s, d] = ins[..] else { return Ok(None) };
        if self.st.has_dangling_bvar(s) || self.st.has_dangling_bvar(d) {
            return Ok(None);
        }
        Ok(if self.core_def("Tensor", &[s, d])? == x { Some((s, d)) } else { None })
    }

    /// The ways to read the last signature b as N ↓ X or X ↓ N: W, maps to N
    /// and to X, and a cell between the two maps W → P in either gap, or a
    /// cell between two families if P is ⋆
    pub(crate) fn commas(&mut self, b: StructureId) -> Vec<Comma> {
        let Structure::Sig(true, es, _, st) = self.st.structures.get(b).clone() else { return vec![] };
        let star = self.st.star;
        let cell = match &st[..] {
            [] if es.len() == 4 => None,
            [Star { at: 3, k: StarK::Cell(false, f, g, bs) }] if es.len() == 5 && bs.is_empty() => Some((f.clone(), g.clone())),
            _ => return vec![],
        };
        if es[0].ty != star {
            return vec![];
        }
        let w = self.st.fresh_var("W", star);
        let (mut vs, mut vals, mut to) = (vec![w], vec![self.st.var(w)], vec![]);
        for e in &es[1..3] {
            let t = self.st.open_ty(e.ty, &vals);
            match self.st.tyd(t).clone() {
                Ty::Arr(s0, a, c) if s0 == star && a == vals[0] && !self.st.mentions_var(c, &vs) => to.push(c),
                _ => return vec![],
            }
            let v = self.st.fresh_var("e", t);
            vals.push(self.st.var(v));
            vs.push(v);
        }
        let mut out = vec![];
        // N ↓ X lists W → N first, and its cell starts from N. X ↓ N is the
        // same with X first
        for (n, x) in [(0, 1), (1, 0)] {
            let (a, bx, nn, xx) = (vals[1 + n], vals[1 + x], to[n], to[x]);
            // g, for t = leg ; g
            let after = |ck: &mut Checker, t: TmId, leg: TmId| match ck.st.tmd(t).clone() {
                Tm::Coh(_, args) if args.len() == 5 && args[2] == leg && !ck.st.mentions_var(args[4], &vs) && ck.comp(leg, args[4]).ok() == Some(t) => Some(args[4]),
                _ => None,
            };
            let to = if let Some((f, g)) = &cell {
                let (f, g) = (self.st.open_val(f, &vals), self.st.open_val(g, &vals));
                let (vn, vx) = if n == 0 { (f, g) } else { (g, f) };
                let (Val::Pull { t, n: n2, f, .. }, Val::Pull { t: tx, n: m, f: g, .. }) = (vn, vx) else { continue };
                let own = [Val::Itself { n: n2, f: f.clone() }, Val::Itself { n: m, f: g.clone() }].iter().any(|v| self.st.val_mentions(v, &vs));
                if own || t != a || n2 != nn || !(tx == bx || after(self, tx, bx).is_some()) {
                    continue;
                }
                CommaTo::Star(f, m, g)
            } else {
                let r = self.st.open_ty(es[3].ty, &vals);
                let (Ty::Arr(base, u, v) | Ty::Gap(_, base, u, v)) = self.st.tyd(r).clone() else { continue };
                let p = match self.st.tyd(base) {
                    Ty::Arr(s0, y, p) if *s0 == star && *y == vals[0] => *p,
                    _ => continue,
                };
                let (un, ux) = if n == 0 { (u, v) } else { (v, u) };
                let (Some(tn), Some(tx)) = (after(self, un, a), after(self, ux, bx)) else { continue };
                CommaTo::Obj(p, tn, tx)
            };
            out.push(Comma { leg: 1 + x as u32, nn, xx, to });
        }
        out
    }

    /// X.N (sheet §6) for a carrier X in `own`: a term x : X → P over the
    /// earlier entries, and n : N → P fixed; or a family over a fixed N, and a
    /// term of ⋆ over X
    pub(crate) fn extended_carrier(&mut self, t: TmId, own: &[VarId], pl: &Places) -> R<bool> {
        let Tm::Sg(SgK::Car(0), b, a) = self.st.tmd(t).clone() else { return Ok(false) };
        if !a.is_empty() {
            return Ok(false);
        }
        for k in self.commas(b) {
            if !matches!(self.st.tmd(k.xx), Tm::Var(v) if own.contains(v)) || !self.fixed(k.nn, pl) {
                continue;
            }
            if match &k.to {
                CommaTo::Obj(p, n, _) => self.fixed(*p, pl) && self.fixed_map(*n, k.nn, pl),
                CommaTo::Star(f, m, g) => self.check_family(k.nn, f, pl).is_ok() && self.check_family(*m, g, pl).is_ok(),
            } {
                return Ok(true);
            }
        }
        Ok(false)
    }
}
