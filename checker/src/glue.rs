//! `glue S { a => EA | r => h, hc | s over (w, c) }`: a family over the first
//! structure S of a signature Δ, given clause by clause (S73,
//! notes/surface-producers.md §7). UNTRUSTED: what comes out is a signature
//! over ⋆ and terms, checked like a hand-written one.
//!
//! The signature is Δ with (F : Fib(X)) after its carrier and each entry e
//! followed by its value over_e. A map a : A → X has a family over A for its
//! value. The value of an arrow r : u → v between maps C → X is asked for by the
//! kernel over F, as a map C ×_u F.E → F.E over v; here it is given by a map
//! h : Tu → Tv over C between the values of u and v (backwards if the family
//! is cart), and families.ktt makes the one out of the other. A clause with
//! `over` gives the value as the kernel asks for it, over the entries before.
//! Rule (lift) of
//! Δ at this structure is the map S → glue S {…} (`gluemap`), and the family
//! over S is F along it (`fam`).

use super::*;

/// the value of an entry a : A → X: its place, A, the value, and its parts
#[derive(Clone)]
struct Point {
    a: TmId,
    src: TmId,
    val: Val,
    parts: Vec<TmId>,
}

/// an end u : C → X of an arrow, as a value: at a, or at f ; a
struct End {
    u: TmId,
    /// f, unless u is a itself
    f: Option<TmId>,
    /// u ≡ a, or u ≡ f ; a
    e: TmId,
    pt: Point,
    tot: TmId,
    map: TmId,
}

const PARTS: [&str; 8] = ["E", "p", "al", "o", "l", "c", "j", "k"];

impl Elab {
    /// The definitions of families.ktt. They are read before a file that uses
    /// `glue`, and nothing that the user has written is in scope there.
    pub(super) fn load_families(&mut self, dir: &std::path::Path) -> R<()> {
        if !self.fam_lib.is_empty() {
            return Ok(());
        }
        let n = self.results.len();
        let nc = self.checks.len();
        let file = self.file.clone();
        let mine = std::mem::take(&mut self.defs);
        let order = self.head_order.clone();
        let imported = self.imported.clone();
        let (sections, opaques) = (std::mem::take(&mut self.sections), std::mem::take(&mut self.opaques));
        let src = format!("{}\n{}", include_str!("../vignettes/prelude.ktt"), include_str!("families.ktt").replace("import \"prelude.ktt\"", ""));
        let r = self.run_source(&src, &dir.join("prelude.ktt"));
        let lib = std::mem::replace(&mut self.defs, mine);
        (self.sections, self.opaques, self.file, self.head_order, self.imported) = (sections, opaques, file, order, imported);
        r?;
        if let Some(e) = self.results[n..].iter().find(|r| !r.ok) {
            return Err(format!("families.ktt:{}: {}", e.line, e.msg));
        }
        self.results.truncate(n);
        self.checks.truncate(nc);
        for (n, d) in lib {
            if let Def::Let { params, body, .. } = d {
                self.fam_lib.insert(n, (params, body));
            }
        }
        Ok(())
    }

    fn lib(&mut self, n: &str, a: &[TmId]) -> R<TmId> {
        let (ps, body) = self.fam_lib.get(n).cloned().ok_or("internal: families.ktt is not loaded")?;
        if ps.len() != a.len() {
            return Err(format!("internal: {} of families.ktt takes {} terms", n, ps.len()));
        }
        let map = ps.into_iter().zip(a.iter().copied()).collect();
        let t = self.ck.st.subst_tm_kept(body, &map);
        let t = self.ck.renorm(t)?;
        self.ck.infer(t)?;
        Ok(t)
    }

    /// The maps that u is a composite of, in order
    fn factors(&mut self, u: TmId, out: &mut Vec<TmId>) -> R<()> {
        if let Tm::Coh(_, args) = self.st_tm(u) {
            for x in args {
                let t = self.ck.infer(x)?;
                if t != self.ck.st.star {
                    self.factors(x, out)?;
                }
            }
        } else {
            out.push(u);
        }
        Ok(())
    }
    fn st_tm(&self, t: TmId) -> Tm {
        self.ck.st.tmd(t).clone()
    }

    /// The end u of an arrow, read as f ; a for an entry a that has a value
    fn end(&mut self, u: TmId, pts: &[Point]) -> R<End> {
        let mut fs = vec![];
        self.factors(u, &mut fs)?;
        let last = fs.pop();
        let Some(pt) = pts.iter().find(|p| Some(p.a) == last).cloned() else {
            return Err(format!("the end {} of the arrow is not a composite that ends in an entry with a value; give the value with `over (w, c)`", self.ck.pp(u)));
        };
        let (tot, map) = (self.ck.val_total(&pt.val)?, self.ck.val_map(&pt.val)?);
        if u == pt.a {
            return Ok(End { u, f: None, e: self.ck.refl(u)?, pt, tot, map });
        }
        // u as it is written, if it is comp(f, a)
        let mut f = None;
        if let Tm::Coh(_, args) = self.st_tm(u) {
            if args.len() == 5 && args[4] == pt.a && self.ck.comp(args[2], pt.a).ok() == Some(u) {
                f = Some(args[2]);
            }
        }
        if f.is_none() {
            for x in fs {
                f = Some(match f {
                    None => x,
                    Some(f) => self.ck.comp(f, x)?,
                });
            }
        }
        let to = match f {
            None => pt.a,
            Some(f) => self.ck.comp(f, pt.a)?,
        };
        let tu = self.ck.infer(u)?;
        let e = if to == u { self.ck.refl(u)? } else {
            let want = self.ck.eqt(tu, u, to);
            self.ck.gap_at(want, &[])?
        };
        let (tot, map) = match f {
            None => (tot, map),
            Some(f) => {
                let b = self.ck.pull_sg(map, f)?;
                (self.ck.uni(b, 0), self.ck.uni(b, 2))
            }
        };
        Ok(End { u, f, e, pt, tot, map })
    }

    /// The terms (w, c) for the value of a cell from u to v (`u` is the end
    /// that the transport starts from), given h over C
    fn arrow_value(&mut self, x: TmId, g: &[TmId], u: &End, v: &End, h: TmId, hc: TmId) -> R<[TmId; 2]> {
        let (e, p) = (g[0], g[1]);
        let tu = self.ck.infer(u.u)?;
        let c = self.ck.sig_entry_parts(tu)?.0[0];
        let at = |ck: &mut Checker, y: &End| -> R<Vec<TmId>> {
            let q = ck.val_map(&y.pt.val)?;
            let t = ck.val_total(&y.pt.val)?;
            Ok(match y.f {
                None => vec![c, x, e, t, p, q, y.pt.a],
                Some(_) => vec![c, y.pt.src, x, e, t, p, q, y.pt.a],
            })
        };
        // from u
        let mut a = at(&mut self.ck, u)?;
        a.extend(&u.pt.parts);
        a.extend(u.f);
        a.extend([u.u, u.e]);
        let (k, ks) = if u.f.is_none() { ("from0", "from0s") } else { ("from1", "from1s") };
        let (k, ks) = (self.lib(k, &a)?, self.lib(ks, &a)?);
        // into v
        let mut a = at(&mut self.ck, v)?;
        a.extend(&v.pt.parts[..2]);
        a.extend(v.f);
        a.extend([v.u, v.e]);
        let (n, ns) = if v.f.is_none() { (v.pt.parts[0], self.lib("into0s", &a)?) } else { (self.lib("into1", &a)?, self.lib("into1s", &a)?) };
        let b = self.ck.pull_sg(p, u.u)?;
        let (pu, s) = (self.ck.uni(b, 0), self.ck.uni(b, 2));
        let w = self.lib("fval", &[pu, u.tot, v.tot, e, k, h, n])?;
        let c = self.lib("fvals", &[pu, u.tot, v.tot, e, c, x, k, h, n, p, s, u.map, v.map, v.u, ks, hc, ns])?;
        Ok([w, c])
    }

    /// The signature of `glue S { … }`: its entries, names, and values over ⋆
    pub(super) fn glue_entries(&mut self, s: &Expr, cl: &[(String, bool, Vec<Expr>)]) -> R<(Vec<Entry>, Vec<String>, Vec<Star>)> {
        let (b, wn) = self.sig_named(s)?;
        let names = self.names_or_only(b, wn)?;
        let (last, es) = self.ck.sig_entries(b)?;
        let star = self.ck.st.star;
        if last || es[0].ty != star || es[1..].iter().any(|e| e.ty == star) || !self.ck.sig_stars(b).is_empty() || names.len() != es.len() {
            return Err("glue S { … } is for the first structure S of a signature with one carrier, its first entry".into());
        }
        for (i, (n, ..)) in cl.iter().enumerate() {
            if !names[1..].contains(n) {
                return Err(format!("glue: S has no entry '{}'; its entries are {}", n, names[1..].join(", ")));
            }
            if cl[..i].iter().any(|c| &c.0 == n) {
                return Err(format!("glue: two clauses for '{}'", n));
            }
        }
        if let Some(n) = names.iter().find(|n| *n == "F" || n.starts_with("over_")) {
            return Err(format!("glue: the entry '{}' has a name that glue gives itself (F, and over_e for the value of e)", n));
        }
        // the values of the maps stand outside Δ
        let mut vals: HashMap<String, Val> = HashMap::new();
        for (n, raw, xs) in cl {
            let j = names.iter().position(|m| m == n).unwrap();
            if !raw && self.ck.op_parts(es[j].ty).is_some() {
                let [x] = &xs[..] else { return Err(format!("glue: the value of the map {} is one family", n)) };
                vals.insert(n.clone(), self.value(x).map_err(|e| format!("glue, clause {}: {}", n, e))?);
            }
        }
        let before = es.iter().any(|e| matches!(self.ck.st.tyd(e.ty), Ty::Gap(..)));
        let v = names.iter().filter_map(|n| vals.get(n)).find_map(|w| self.ck.val_sign(w)).unwrap_or(Vs { cart: false, before });

        self.scopes.push(HashMap::new());
        let r = self.glue_body(&es, &names, cl, &vals, v);
        self.scopes.pop();
        r
    }

    fn glue_body(&mut self, es: &[Entry], names: &[String], cl: &[(String, bool, Vec<Expr>)], vals: &HashMap<String, Val>, v: Vs) -> R<(Vec<Entry>, Vec<String>, Vec<Star>)> {
        let mut out = (vec![], vec![], vec![]);
        let mut vs: Vec<VarId> = vec![];
        // all parts so far, and those of Δ
        let mut all: Vec<TmId> = vec![];
        let mut own: Vec<TmId> = vec![];
        let mut pts: Vec<Point> = vec![];
        let push = |me: &mut Self, n: String, ty: TyId, out: &mut (Vec<Entry>, Vec<String>, Vec<Star>), vs: &mut Vec<VarId>, all: &mut Vec<TmId>| -> R<TmId> {
            let x = me.ck.st.fresh_var(&n, ty);
            let t = me.ck.st.var(x);
            me.bind(&n, t)?;
            out.0.push(Entry { ty: me.ck.st.close_ty(ty, vs) });
            out.1.push(n);
            vs.push(x);
            all.push(t);
            Ok(t)
        };
        let x = push(self, names[0].clone(), self.ck.st.star, &mut out, &mut vs, &mut all)?;
        own.push(x);
        self.fams.insert("F".into(), v);
        out.2.push(Star { at: 1, k: StarK::El(v) });
        for (i, s) in PARTS.iter().enumerate() {
            let ty = self.ck.star_part_ty(1, &StarK::El(v), None, &all, i)?;
            push(self, format!("F.{}", s), ty, &mut out, &mut vs, &mut all)?;
        }
        let g: Vec<TmId> = all[1..9].to_vec();
        let el = (v, x, g.clone());
        for (j, n) in names.iter().enumerate().skip(1) {
            let at = |e: String| format!("glue, clause {}: {}", n, e);
            let ty = self.ck.st.open_ty(es[j].ty, &own);
            let Some((_, raw, xs)) = cl.iter().find(|c| &c.0 == n) else {
                return Err(format!("glue: no clause for '{}' : {}", n, self.ck.pp_ty(ty)));
            };
            let t = push(self, n.clone(), ty, &mut out, &mut vs, &mut all)?;
            own.push(t);
            let k = if let Some((ins, tgt)) = self.ck.op_parts(ty) {
                if ins.len() != 1 || tgt != x {
                    return Err(at("an entry over ⋆ is a map with one source into the carrier (take the tensor of the sources)".into()));
                }
                let w = match (vals.get(n), &xs[..]) {
                    (Some(w), _) => w.clone(),
                    // over (pull(z; F)): a value that uses the entries before it
                    (None, [e]) => self.value(e).map_err(at)?,
                    _ => return Err(at("the value of a map is one family".into())),
                };
                let s = self.ck.val_source(&w);
                if s != ins[0] {
                    return Err(at(format!("a family over {} is needed, and this one is over {}", self.ck.pp(ins[0]), self.ck.pp(s))));
                }
                StarK::OverV(w)
            } else {
                self.ck.star_cell_type(ty, v).map_err(at)?;
                if *raw {
                    let ws = self.exprs(xs).map_err(at)?;
                    if ws.len() != 2 && ws.len() != 4 {
                        return Err(at("over (w, c), or over (w, c, i, j) for a cell u == v".into()));
                    }
                    StarK::OverC(ws[0], ws[1], ws[2..].to_vec())
                } else {
                    let (Ty::Arr(_, a, b) | Ty::Gap(_, _, a, b)) = self.ck.st.tyd(ty).clone() else {
                        return Err(at("the value of a cell == needs inverse data: write over (w, c, i, j)".into()));
                    };
                    let (a, b) = if v.cart { (b, a) } else { (a, b) };
                    let (u, w) = (self.end(a, &pts).map_err(at)?, self.end(b, &pts).map_err(at)?);
                    if xs.is_empty() || xs.len() > 2 {
                        return Err(at("h, hc: a map between the values of the two ends, and its cell".into()));
                    }
                    // these stand outside Δ too
                    let inner = self.scopes.pop().unwrap();
                    let r = self.glue_map(&u, &w, xs);
                    self.scopes.push(inner);
                    let (h, hc) = r.map_err(at)?;
                    let [m, c] = self.arrow_value(x, &g, &u, &w, h, hc).map_err(at)?;
                    StarK::OverC(m, c, vec![])
                }
            };
            let start = all.len();
            out.2.push(Star { at: start as u32, k: self.ck.st.close_star(&k, &vs) });
            let st = out.2.last().unwrap().size();
            for i in 0..st {
                let ty = self.ck.star_part_ty(start, &k, Some(&el), &all, i).map_err(at)?;
                push(self, format!("over_{}.{}", n, ["m", "c", "i", "j"][i]), ty, &mut out, &mut vs, &mut all)?;
            }
            if let StarK::OverV(w) = k {
                let src = self.ck.val_source(&w);
                pts.push(Point { a: t, src, val: w, parts: all[start..].to_vec() });
            }
        }
        Ok(out)
    }

    /// h : Tu → Tv and hc : h ; map_v ≡ map_u, elaborated at these types
    fn glue_map(&mut self, u: &End, v: &End, xs: &[Expr]) -> R<(TmId, TmId)> {
        let th = self.ck.mapt(u.tot, v.tot);
        let h = self.expr_want(&xs[0], Some(th))?;
        let got = self.ck.infer(h)?;
        if got != th {
            return Err(format!("the map between the values has type {}, expected {}", self.ck.pp_ty(got), self.ck.pp_ty(th)));
        }
        let tu = self.ck.infer(u.map)?;
        let hv = self.ck.comp(h, v.map)?;
        let tc = self.ck.eqt(tu, hv, u.map);
        let hc = match xs.get(1) {
            Some(e) => self.expr_want(e, Some(tc))?,
            None => self.expr_want(&Expr::Hole(0), Some(tc)).map_err(|_| format!("a map over the source is given with its cell: {}", self.ck.pp_ty(tc)))?,
        };
        let got = self.ck.infer(hc)?;
        let (hc, got) = self.close_gap(hc, got, tc)?;
        if got != tc {
            return Err(format!("the cell of the map has type {}, expected {}", self.ck.pp_ty(got), self.ck.pp_ty(tc)));
        }
        Ok((h, hc))
    }

    /// `gluemap(S; G)`: rule (lift) of S at the structure G := glue S {…}, as
    /// an expression; `fam(S; G)` is the family F of G along it
    pub(super) fn glue_map_expr(&mut self, s: &Expr, g: &Expr) -> R<Expr> {
        let (b, wn) = self.sig_named(s)?;
        let names = self.names_or_only(b, wn)?;
        if names.is_empty() {
            return Err("the entries of S have no names".into());
        }
        let id = |n: &String| Expr::Id(n.clone(), 0);
        let vals = names.iter().enumerate().map(|(i, n)| Expr::App(if i == 0 { "car" } else { "ups" }.into(), vec![vec![g.clone()], vec![id(n)]], 0)).collect();
        Ok(Expr::App("liftS".into(), vec![vec![s.clone()], vals, vec![id(&names[0])]], 0))
    }
}
