//! (arrow), sheet §6 "Inputs beside the carrier", case j = 0. Let
//! I := ⟦D¹⟧, the first structure of two points and an arrow i : 0 → 1.
//!
//! ```text
//! (lift)   p, q : (X⃗, Y⃗ ▸ A),  r : p → q in the gap after X⃗   ⟹  [p, q, r] : (X⃗, I, Y⃗ ▸ A)
//!          [p, q, r][0] ≡ p,   [p, q, r][1] ≡ q,   mv([p, q, r][i]; κ₀, κ₁) ≡ r
//! (unit)   c : (X⃗, I, Y⃗ ▸ A) with κ₀ : c[0] ≡ p, κ₁ : c[1] ≡ q, κᵢ : mv(c[i]; κ₀, κ₁) ≡ r:
//!          (c, κ₀, κ₁, κᵢ) contracted to [p, q, r] with the cells of (lift)
//! ```
//!
//! c[0], c[1], c[i] put x₀, x₁, i of I into the slot of I (an mcomp with
//! identities at the other inputs); c[i] is a cell in the gap after X⃗.
//! mv(m; k_a, k_b) : a′ → b′ is m : a → b moved along k_a : a ≡ a′ and
//! k_b : b ≡ b′: one coherence, which contracts along k_a and k_b.
//!
//! The residual case: σ : (A, W⃗ ▸ C) ⟹ [σ] : (W⃗ ▸ A\C) (the former
//! `CutC(L)`), with the cell [σ] ; υ ≡ σ, and (unit): f : (W⃗ ▸ A\C) with
//! κ : f ; υ ≡ σ, (f, κ) contracted to [σ] with that cell; C/A likewise.
//!
//! Not here: the case j ≥ 1 (cylinders between j-cells, with the displayed
//! ∂ᵢ).

use crate::check::Checker;
use crate::syntax::*;

type R<T> = Result<T, String>;

impl Checker {
    /// I := ⟦D¹⟧ = μ(X, x₀ : ( ▸ X), x₁ : ( ▸ X), i : x₀ → x₁)
    pub(crate) fn interval(&mut self) -> R<BrepId> {
        let star = self.st.star;
        let x = self.st.tm(Tm::BVar(0, 0));
        let pt = self.st.multi(vec![], x);
        let (x0, x1) = (self.st.tm(Tm::BVar(0, 1)), self.st.tm(Tm::BVar(0, 2)));
        let ity = self.st.arr(pt, x0, x1);
        let m = Marks::default();
        let es = vec![Entry { ty: star, marks: m }, Entry { ty: pt, marks: m }, Entry { ty: pt, marks: m }, Entry { ty: ity, marks: m }];
        let b = self.st.breps.intern(Brep::Sig(false, es));
        self.st.brep_names.entry(b).or_insert(vec!["X".into(), "x0".into(), "x1".into(), "i".into()]);
        self.check_brep(b)?;
        self.sig_table(b)?;
        Ok(b)
    }

    /// p, q : (X⃗, Y⃗ ▸ A) and r : p → q in gap k = |X⃗|: the inputs, A and k
    fn arrow_parts(&mut self, p: TmId, q: TmId, r: TmId) -> R<(Vec<TmId>, TmId, u32, TyId, TyId)> {
        let tp = self.infer(p)?;
        let (ins, out) = self.op_parts(tp).filter(|_| tp != self.st.star).ok_or("(arrow): p is a map or multimap")?;
        let tq = self.infer(q)?;
        if tq != tp {
            return Err(format!("(arrow): p has type {} and q has type {}", self.pp_ty(tp), self.pp_ty(tq)));
        }
        let tr = self.infer(r)?;
        let (b, s, u) = self.cell_parts(tr, "(arrow)")?;
        if b != tp || s != p || u != q {
            return Err(format!("(arrow): r has type {}, a cell p → q is expected", self.pp_ty(tr)));
        }
        let k = self.cell_gap(tr)?;
        Ok((ins, out, k, tp, tr))
    }

    /// c[x]: entry x (1 = x₀, 2 = x₁, 3 = i) of I put into the slot k of c
    fn arrow_end(&mut self, bi: BrepId, c: TmId, k: u32, x: u32) -> R<TmId> {
        let tc = self.infer(c)?;
        let (ins, _) = self.op_parts(tc).ok_or("(arrow): c is a multimap")?;
        let mut a = vec![c];
        for (j, &y) in ins.iter().enumerate() {
            if j as u32 == k {
                a.push(self.st.tm(Tm::Sg(SgK::Up(x), bi, vec![])));
            } else {
                a.push(self.id(y)?);
            }
        }
        // K-I23: a unary mcomp has the canonical spelling
        if a.len() == 2 {
            let star = self.st.star;
            let tu = self.infer(a[1])?;
            let is_map = |ck: &Checker, t: TyId| matches!(ck.st.tyd(t), Ty::Arr(b, _, _) if *b == star);
            if is_map(self, tc) && is_map(self, tu) {
                return self.comp(a[1], c);
            }
            if is_map(self, tc) && matches!(self.st.tyv(tu), Ty::Arr(b, _, _) if is_map(self, b)) {
                return self.whisk_r(a[1], c);
            }
        }
        let t = self.mm(Mm::Comp, a);
        self.infer(t)?;
        Ok(t)
    }

    /// mv(m; k_a, k_b) for a cell m : a → b between maps or multimaps, in
    /// any gap: one coherence over (S⃗, T, a, a′, k_a, b, b′, k_b, m)
    pub(crate) fn mv(&mut self, m: TmId, ka: TmId, kb: TmId) -> R<TmId> {
        let star = self.st.star;
        let tm = self.infer(m)?;
        let (base, a, b) = self.cell_parts(tm, "mv")?;
        let g = self.cell_gap(tm)?;
        let (ins, out) = self.op_parts(base).filter(|_| base != star).ok_or("mv: m is a cell between maps or multimaps")?;
        let tka = self.infer(ka)?;
        let tkb = self.infer(kb)?;
        let a2 = match self.st.tyd(tka).clone() {
            Ty::Eqv(t, x, y) if t == base && x == a => y,
            _ => return Err("mv: k_a is a cell a ≡ a′".into()),
        };
        let b2 = match self.st.tyd(tkb).clone() {
            Ty::Eqv(t, x, y) if t == base && x == b => y,
            _ => return Err("mv: k_b is a cell b ≡ b′".into()),
        };
        let n = ins.len() as u32;
        let m0 = Marks::default();
        let mut es: Vec<Entry> = (0..=n).map(|_| Entry { ty: star, marks: m0 }).collect();
        let lins: Vec<TmId> = (0..n).map(|i| self.st.lvl(i)).collect();
        let lout = self.st.lvl(n);
        let lb = self.st.multi(lins, lout);
        let l = |ck: &mut Checker, i: u32| ck.st.lvl(n + 1 + i);
        let (la, la2, lka, lbb, lb2, lkb) = (l(self, 0), l(self, 1), l(self, 2), l(self, 3), l(self, 4), l(self, 5));
        let _ = (lka, lkb);
        es.push(Entry { ty: lb, marks: m0 });
        es.push(Entry { ty: lb, marks: m0 });
        let e1 = self.st.ty(Ty::Eqv(lb, la, la2));
        es.push(Entry { ty: e1, marks: m0 });
        es.push(Entry { ty: lb, marks: m0 });
        es.push(Entry { ty: lb, marks: m0 });
        let e2 = self.st.ty(Ty::Eqv(lb, lbb, lb2));
        es.push(Entry { ty: e2, marks: m0 });
        let cell = |ck: &mut Checker, s: TmId, t: TmId| if g == n { ck.st.arr(lb, s, t) } else { ck.st.ty(Ty::Gap(g, lb, s, t)) };
        let mty = cell(self, la, lbb);
        es.push(Entry { ty: mty, marks: m0 });
        let ty = cell(self, la2, lb2);
        let h = self.mk_head(es, ty, "mv");
        let mut args = ins.clone();
        args.extend([out, a, a2, ka, b, b2, kb, m]);
        let t = self.st.tm(Tm::Coh(h, args));
        self.infer(t)?;
        Ok(t)
    }

    /// the arrow's three cells, for c with κ₀, κ₁: their types
    fn arrow_cells_ty(&mut self, bi: BrepId, c: TmId, k: u32, p: TmId, q: TmId, r: TmId, tp: TyId, tr: TyId, k0: TmId, k1: TmId) -> R<(TyId, TyId, TyId)> {
        let c0 = self.arrow_end(bi, c, k, 1)?;
        let c1 = self.arrow_end(bi, c, k, 2)?;
        let ci = self.arrow_end(bi, c, k, 3)?;
        let t0 = self.st.ty(Ty::Eqv(tp, c0, p));
        let t1 = self.st.ty(Ty::Eqv(tp, c1, q));
        let mv = self.mv(ci, k0, k1)?;
        let ti = self.st.ty(Ty::Eqv(tr, mv, r));
        Ok((t0, t1, ti))
    }

    /// generic (c, κ₀, κ₁, κᵢ) over p, q, r, for a displayed C
    pub(crate) fn arrow_generic(&mut self, p: TmId, q: TmId, r: TmId, names: &[String]) -> R<Vec<VarId>> {
        let bi = self.interval()?;
        let lift = self.st.tm(Tm::Sg(SgK::ArrL, bi, vec![p, q, r]));
        let cty = self.infer(lift)?;
        let (_, _, g, tp, tr) = self.arrow_parts(p, q, r)?;
        let m = Marks::default();
        let cv = self.st.fresh_var(&names[0], cty, m);
        let c = self.st.var(cv);
        let c0 = self.arrow_end(bi, c, g, 1)?;
        let c1 = self.arrow_end(bi, c, g, 2)?;
        let ci = self.arrow_end(bi, c, g, 3)?;
        let t0 = self.st.ty(Ty::Eqv(tp, c0, p));
        let t1 = self.st.ty(Ty::Eqv(tp, c1, q));
        let k0v = self.st.fresh_var(&names[1], t0, m);
        let k1v = self.st.fresh_var(&names[2], t1, m);
        let (k0, k1) = (self.st.var(k0v), self.st.var(k1v));
        let mv = self.mv(ci, k0, k1)?;
        let ti = self.st.ty(Ty::Eqv(tr, mv, r));
        let kiv = self.st.fresh_var(&names[3], ti, m);
        Ok(vec![cv, k0v, k1v, kiv])
    }

    pub(crate) fn infer_arrow(&mut self, k: SgK, b: BrepId, a: &[TmId]) -> R<TyId> {
        let bi = self.interval()?;
        if b != bi {
            return Err("(arrow) is over the interval I".into());
        }
        if a.len() < 3 {
            return Err("(arrow): p, q, r".into());
        }
        let (p, q, r) = (a[0], a[1], a[2]);
        let (ins, out, g, tp, tr) = self.arrow_parts(p, q, r)?;
        let u = self.st.tm(Tm::Sg(SgK::Car(0), bi, vec![]));
        let mut ins2 = ins[..g as usize].to_vec();
        ins2.push(u);
        ins2.extend_from_slice(&ins[g as usize..]);
        let cty = self.st.multi(ins2, out);
        let pqr = vec![p, q, r];
        let lift = self.st.tm(Tm::Sg(SgK::ArrL, bi, pqr.clone()));
        let kk0 = self.st.tm(Tm::Sg(SgK::ArrK0, bi, pqr.clone()));
        let kk1 = self.st.tm(Tm::Sg(SgK::ArrK1, bi, pqr.clone()));
        let kki = self.st.tm(Tm::Sg(SgK::ArrKi, bi, pqr.clone()));
        match k {
            SgK::ArrL => {
                if a.len() != 3 {
                    return Err("(arrow): [p, q, r] takes three arguments".into());
                }
                Ok(cty)
            }
            SgK::ArrK0 | SgK::ArrK1 | SgK::ArrKi => {
                if a.len() != 3 {
                    return Err("(arrow): its cells take three arguments".into());
                }
                // κ₀ and κ₁ first: κᵢ's type mentions them
                match k {
                    SgK::ArrK0 | SgK::ArrK1 => {
                        let x = if k == SgK::ArrK0 { 1 } else { 2 };
                        let cx = self.arrow_end(bi, lift, g, x)?;
                        Ok(self.st.ty(Ty::Eqv(tp, cx, if x == 1 { p } else { q })))
                    }
                    _ => Ok(self.arrow_cells_ty(bi, lift, g, p, q, r, tp, tr, kk0, kk1)?.2),
                }
            }
            SgK::ArrU(c) | SgK::ArrUB(c) => {
                let unit = matches!(k, SgK::ArrU(_));
                let want = if unit { 8 } else { 4 };
                if a.len() != want {
                    return Err(format!("(arrow)'s (unit): {} arguments, expected {}", a.len(), want));
                }
                let lc = vec![lift, kk0, kk1, kki];
                let exp = self.st.open_ty(c, &lc);
                self.check_ty(exp)?;
                let pc = a[a.len() - 1];
                let tpc = self.infer(pc)?;
                if tpc != exp {
                    return Err(format!("(arrow)'s (unit): p = {} has type {}, expected C at the lift = {}", self.pp(pc), self.pp_ty(tpc), self.pp_ty(exp)));
                }
                if unit {
                    let (c0, k0, k1, ki) = (a[3], a[4], a[5], a[6]);
                    let tc = self.infer(c0)?;
                    if tc != cty {
                        return Err(format!("(arrow)'s (unit): c has type {}, expected {}", self.pp_ty(tc), self.pp_ty(cty)));
                    }
                    let (t0, t1, ti) = self.arrow_cells_ty(bi, c0, g, p, q, r, tp, tr, k0, k1)?;
                    for (x, t, nm) in [(k0, t0, "κ₀"), (k1, t1, "κ₁"), (ki, ti, "κᵢ")] {
                        let tx = self.infer(x)?;
                        if tx != t {
                            return Err(format!("(arrow)'s (unit): {} = {} has type {}, expected {}", nm, self.pp(x), self.pp_ty(tx), self.pp_ty(t)));
                        }
                    }
                    Ok(self.st.open_ty(c, &[c0, k0, k1, ki]))
                } else {
                    let mut na = pqr.clone();
                    na.extend(lc);
                    na.push(pc);
                    let lhs = self.st.tm(Tm::Sg(SgK::ArrU(c), bi, na));
                    Ok(self.st.ty(Ty::Eqv(exp, lhs, pc)))
                }
            }
            _ => unreachable!(),
        }
    }

    /// σ's inputs, output, and the type (W⃗ ▸ A\C) of [σ]
    fn res_parts(&mut self, row: Row, s: TmId) -> R<(Vec<TmId>, TmId, TyId, TyId)> {
        let ts = self.infer(s)?;
        let (ins, z) = self.op_parts(ts).filter(|_| ts != self.st.star).ok_or("the residual case: σ is a map or multimap")?;
        if ins.is_empty() {
            return Err("the residual case: σ needs an input to curry".into());
        }
        let n = ins.len();
        let (h, o) = match row {
            Row::L => (ins[1..].to_vec(), self.mm(Mm::LRes, vec![ins[0], z])),
            Row::R => (ins[..n - 1].to_vec(), self.mm(Mm::RRes, vec![z, ins[n - 1]])),
            _ => return Err("the residual case is at A\\C or C/A".into()),
        };
        let fty = self.st.multi(h, o);
        Ok((ins, z, ts, fty))
    }

    /// κ's type f ; υ ≡ σ, for f : (W⃗ ▸ A\C)
    fn res_cell_ty(&mut self, row: Row, s: TmId, f: TmId) -> R<TyId> {
        let (ins, z, ts, fty) = self.res_parts(row, s)?;
        let (h, o) = self.op_parts(fty).unwrap();
        let fe = self.row_restrict(row, f, &h, o, &ins, z)?;
        self.infer(fe)?;
        Ok(self.st.ty(Ty::Eqv(ts, fe, s)))
    }

    /// generic (f, κ) over σ, for a displayed C
    pub(crate) fn res_generic(&mut self, row: Row, s: TmId, names: &[String]) -> R<Vec<VarId>> {
        let (_, _, _, fty) = self.res_parts(row, s)?;
        let m = Marks::default();
        let fv = self.st.fresh_var(&names[0], fty, m);
        let f = self.st.var(fv);
        let kt = self.res_cell_ty(row, s, f)?;
        let kv = self.st.fresh_var(&names[1], kt, m);
        Ok(vec![fv, kv])
    }

    pub(crate) fn infer_res(&mut self, k: ResK, a: &[TmId]) -> R<TyId> {
        let row = match k {
            ResK::Cell(r) | ResK::U(r, _) | ResK::UB(r, _) => r,
        };
        if a.is_empty() {
            return Err("the residual case: σ first".into());
        }
        let s = a[0];
        let (_, _, _, fty) = self.res_parts(row, s)?;
        let lift = self.mm(Mm::CutC(row), vec![s]);
        let tl = self.infer(lift)?;
        if tl != fty {
            return Err(format!("internal: [σ] has type {}, expected {}", self.pp_ty(tl), self.pp_ty(fty)));
        }
        let cell = self.st.tm(Tm::Res(ResK::Cell(row), vec![s]));
        match k {
            ResK::Cell(_) => {
                if a.len() != 1 {
                    return Err("the residual cell takes σ".into());
                }
                self.res_cell_ty(row, s, lift)
            }
            ResK::U(_, c) | ResK::UB(_, c) => {
                let unit = matches!(k, ResK::U(..));
                let want = if unit { 4 } else { 2 };
                if a.len() != want {
                    return Err(format!("the residual (unit): {} arguments, expected {}", a.len(), want));
                }
                let exp = self.st.open_ty(c, &[lift, cell]);
                self.check_ty(exp)?;
                let pc = a[a.len() - 1];
                let tpc = self.infer(pc)?;
                if tpc != exp {
                    return Err(format!("the residual (unit): p = {} has type {}, expected C at [σ] = {}", self.pp(pc), self.pp_ty(tpc), self.pp_ty(exp)));
                }
                if unit {
                    let (f, kap) = (a[1], a[2]);
                    let tf = self.infer(f)?;
                    if tf != fty {
                        return Err(format!("the residual (unit): f has type {}, expected {}", self.pp_ty(tf), self.pp_ty(fty)));
                    }
                    let kt = self.res_cell_ty(row, s, f)?;
                    let tk = self.infer(kap)?;
                    if tk != kt {
                        return Err(format!("the residual (unit): κ = {} has type {}, expected {}", self.pp(kap), self.pp_ty(tk), self.pp_ty(kt)));
                    }
                    Ok(self.st.open_ty(c, &[f, kap]))
                } else {
                    let lhs = self.st.tm(Tm::Res(ResK::U(row, c), vec![s, lift, cell, pc]));
                    Ok(self.st.ty(Ty::Eqv(exp, lhs, pc)))
                }
            }
        }
    }
}
