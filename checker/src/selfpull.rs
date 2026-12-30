//! 1_σ at the inverse data of El (sheet §6, over ⋆): for p : E → X, an
//! equivalence E ≡ E ×_X X along 1_X, whose map is ⟨1, p, i₀⟩.
//!
//! The rule for morphisms mentions these terms, so they follow
//! `rocq/Kernel/SelfPull.v` step by step; the argument is written there.
//! For the cone P = (B, u, q, i) of the pullback and m := ⟨1, p, i₀⟩:
//! m ; u ≡ 1 is the cell of the lift, and u ; m ≡ 1 holds since both are
//! joined to the lift [υ] by (unit).

use crate::check::{Checker, R};
use crate::star::ConePart;
use crate::syntax::*;

impl Checker {
    fn three(&mut self, x: [TmId; 4], l1: TmId, i: TmId, l2: TmId) -> R<TmId> {
        let t = self.infer(x[0])?;
        self.glue(t, &x, &[(0, 1, l1), (1, 2, i), (3, 2, l2)], 0, 3)
    }
    fn gluex(&mut self, xs: &[TmId], cs: &[(usize, usize, TmId)], i: usize, j: usize) -> R<TmId> {
        let t = self.infer(xs[0])?;
        self.glue(t, xs, cs, i, j)
    }
    /// 1 ; x at the source of x
    fn on1(&mut self, x: TmId) -> R<TmId> {
        let (w, _) = self.ends(x)?;
        let one = self.id(w)?;
        self.comp(one, x)
    }

    /// (u ; m) ; f ≡ u ; (m ; f)
    fn assoc3(&mut self, u: TmId, m: TmId, f: TmId) -> R<TmId> {
        let ((w, e), (uu, z)) = (self.ends(u)?, self.ends(f)?);
        self.coh_with("assoc≡", "sp assoc3".into(), &[w, e, uu, z, u, m, f], &mut |ck, v, i| {
            Ok(match i {
                0..=3 => ck.st.star,
                4 => ck.mapt(v[0], v[1]),
                5 => ck.mapt(v[1], v[2]),
                6 => ck.mapt(v[2], v[3]),
                _ => {
                    let a = ck.comp(v[4], v[5])?;
                    let a = ck.comp(a, v[6])?;
                    let b = ck.comp(v[5], v[6])?;
                    let b = ck.comp(v[4], b)?;
                    ck.eqm(v[0], v[3], a, b)
                }
            })
        })
    }

    /// k ; (t ; o) ≡ a ; o, from h : c ≡ k ; t and d : c ≡ a
    #[allow(clippy::too_many_arguments)]
    fn lc(&mut self, k: TmId, t: TmId, o: TmId, c: TmId, a: TmId, h: TmId, d: TmId) -> R<TmId> {
        let ((w, u), (y, z)) = (self.ends(k)?, self.ends(o)?);
        self.coh_with("Lc", "sp Lc".into(), &[w, u, y, z, k, t, o, c, a, h, d], &mut |ck, v, i| {
            Ok(match i {
                0..=3 => ck.st.star,
                4 => ck.mapt(v[0], v[1]),
                5 => ck.mapt(v[1], v[2]),
                6 => ck.mapt(v[2], v[3]),
                7 | 8 => ck.mapt(v[0], v[2]),
                9 => {
                    let kt = ck.comp(v[4], v[5])?;
                    ck.eqm(v[0], v[2], v[7], kt)
                }
                10 => ck.eqm(v[0], v[2], v[7], v[8]),
                _ => {
                    let l = ck.comp(v[5], v[6])?;
                    let l = ck.comp(v[4], l)?;
                    let r = ck.comp(v[8], v[6])?;
                    ck.eqm(v[0], v[3], l, r)
                }
            })
        })
    }

    /// u ; (g ; o) ≡ a ; o, from y : u ; g ≡ a
    fn wc(&mut self, u: TmId, g: TmId, o: TmId, a: TmId, y: TmId) -> R<TmId> {
        let ((w, e), (yy, z)) = (self.ends(u)?, self.ends(o)?);
        self.coh_with("Wc", "sp Wc".into(), &[w, e, yy, z, u, g, o, a, y], &mut |ck, v, i| {
            Ok(match i {
                0..=3 => ck.st.star,
                4 => ck.mapt(v[0], v[1]),
                5 => ck.mapt(v[1], v[2]),
                6 => ck.mapt(v[2], v[3]),
                7 => ck.mapt(v[0], v[2]),
                8 => {
                    let ug = ck.comp(v[4], v[5])?;
                    ck.eqm(v[0], v[2], ug, v[7])
                }
                _ => {
                    let l = ck.comp(v[5], v[6])?;
                    let l = ck.comp(v[4], l)?;
                    let r = ck.comp(v[7], v[6])?;
                    ck.eqm(v[0], v[3], l, r)
                }
            })
        })
    }

    /// z ≡ a, from l : x ≡ g, s : z ≡ u ; x and w : u ; g ≡ a
    #[allow(clippy::too_many_arguments)]
    fn psi(&mut self, u: TmId, x: TmId, g: TmId, l: TmId, z: TmId, s: TmId, a: TmId, w: TmId) -> R<TmId> {
        let ((w0, e), (_, zz)) = (self.ends(u)?, self.ends(x)?);
        self.coh_with("Psi", "sp Psi".into(), &[w0, e, zz, u, x, g, l, z, s, a, w], &mut |ck, v, i| {
            Ok(match i {
                0..=2 => ck.st.star,
                3 => ck.mapt(v[0], v[1]),
                4 | 5 => ck.mapt(v[1], v[2]),
                6 => ck.eqm(v[1], v[2], v[4], v[5]),
                7 | 9 => ck.mapt(v[0], v[2]),
                8 => {
                    let r = ck.comp(v[3], v[4])?;
                    ck.eqm(v[0], v[2], v[7], r)
                }
                10 => {
                    let l = ck.comp(v[3], v[5])?;
                    ck.eqm(v[0], v[2], l, v[9])
                }
                _ => ck.eqm(v[0], v[2], v[7], v[9]),
            })
        })
    }

    /// z ≡ z′, from l : x ≡ x′, s : z ≡ u ; x and s′ : z′ ≡ u ; x′
    #[allow(clippy::too_many_arguments)]
    fn fw(&mut self, u: TmId, x: TmId, x2: TmId, l: TmId, z: TmId, s: TmId, z2: TmId, s2: TmId) -> R<TmId> {
        let ((w0, e), (_, zz)) = (self.ends(u)?, self.ends(x)?);
        self.coh_with("Fw", "sp Fw".into(), &[w0, e, zz, u, x, x2, l, z, s, z2, s2], &mut |ck, v, i| {
            Ok(match i {
                0..=2 => ck.st.star,
                3 => ck.mapt(v[0], v[1]),
                4 | 5 => ck.mapt(v[1], v[2]),
                6 => ck.eqm(v[1], v[2], v[4], v[5]),
                7 | 9 => ck.mapt(v[0], v[2]),
                8 | 10 => {
                    let r = ck.comp(v[3], if i == 8 { v[4] } else { v[5] })?;
                    ck.eqm(v[0], v[2], v[i - 1], r)
                }
                _ => ck.eqm(v[0], v[2], v[7], v[9]),
            })
        })
    }

    /// c ≡ (u ; m) ; t, from b : m ; t ≡ g, y : u ; g ≡ a and d : c ≡ a
    #[allow(clippy::too_many_arguments)]
    fn hcom(&mut self, u: TmId, m: TmId, t: TmId, g: TmId, b: TmId, a: TmId, y: TmId, c: TmId, d: TmId) -> R<TmId> {
        let ((w, e), (uu, yy)) = (self.ends(u)?, self.ends(t)?);
        self.coh_with("Hc", "sp Hc".into(), &[w, e, uu, yy, u, m, t, g, b, a, y, c, d], &mut |ck, v, i| {
            Ok(match i {
                0..=3 => ck.st.star,
                4 => ck.mapt(v[0], v[1]),
                5 => ck.mapt(v[1], v[2]),
                6 => ck.mapt(v[2], v[3]),
                7 => ck.mapt(v[1], v[3]),
                8 => {
                    let mt = ck.comp(v[5], v[6])?;
                    ck.eqm(v[1], v[3], mt, v[7])
                }
                9 | 11 => ck.mapt(v[0], v[3]),
                10 => {
                    let ug = ck.comp(v[4], v[7])?;
                    ck.eqm(v[0], v[3], ug, v[9])
                }
                12 => ck.eqm(v[0], v[3], v[11], v[9]),
                _ => {
                    let r = ck.comp(v[4], v[5])?;
                    let r = ck.comp(r, v[6])?;
                    ck.eqm(v[0], v[3], v[11], r)
                }
            })
        })
    }

    fn span(&mut self, c: TmId, x: TmId, y: TmId, h: TmId, d: TmId) -> R<TmId> {
        self.gluex(&[c, x, y], &[(0, 1, h), (0, 2, d)], 1, 2)
    }

    /// `lc` for the map u ; m, with the cell `hc`, from `lc` for m
    #[allow(clippy::too_many_arguments)]
    fn l_comp(&mut self, u: TmId, m: TmId, t: TmId, o: TmId, g: TmId, c1: TmId, h1: TmId, d1: TmId, a: TmId, y: TmId, c: TmId, d: TmId) -> R<TmId> {
        let ((w, e), (uu, yy), (_, z)) = (self.ends(u)?, self.ends(t)?, self.ends(o)?);
        self.coh_with("L-comp", "sp L_comp".into(), &[w, e, uu, yy, z, u, m, t, o, g, c1, h1, d1, a, y, c, d], &mut |ck, v, i| {
            Ok(match i {
                0..=4 => ck.st.star,
                5 => ck.mapt(v[0], v[1]),
                6 => ck.mapt(v[1], v[2]),
                7 => ck.mapt(v[2], v[3]),
                8 => ck.mapt(v[3], v[4]),
                9 | 10 => ck.mapt(v[1], v[3]),
                11 => {
                    let mt = ck.comp(v[6], v[7])?;
                    ck.eqm(v[1], v[3], v[10], mt)
                }
                12 => ck.eqm(v[1], v[3], v[10], v[9]),
                13 | 15 => ck.mapt(v[0], v[3]),
                14 => {
                    let ug = ck.comp(v[5], v[9])?;
                    ck.eqm(v[0], v[3], ug, v[13])
                }
                16 => ck.eqm(v[0], v[3], v[15], v[13]),
                _ => {
                    let k = ck.comp(v[5], v[6])?;
                    let f = ck.comp(v[7], v[8])?;
                    let mt = ck.comp(v[6], v[7])?;
                    let (z, e) = (ck.comp(k, f)?, ck.comp(v[13], v[8])?);
                    let sp = ck.span(v[10], mt, v[9], v[11], v[12])?;
                    let h = ck.hcom(v[5], v[6], v[7], v[9], sp, v[13], v[14], v[15], v[16])?;
                    let l = ck.lc(k, v[7], v[8], v[15], v[13], h, v[16])?;
                    let (mf, go) = (ck.comp(v[6], f)?, ck.comp(v[9], v[8])?);
                    let l0 = ck.lc(v[6], v[7], v[8], v[10], v[9], v[11], v[12])?;
                    let s = ck.assoc3(v[5], v[6], f)?;
                    let wc = ck.wc(v[5], v[9], v[8], v[13], v[14])?;
                    let r = ck.psi(v[5], mf, go, l0, z, s, e, wc)?;
                    let ty = ck.infer(l)?;
                    ck.eqt(ty, l, r)
                }
            })
        })
    }

    /// `lc` for the map 1 is a unit, for h : c ≡ 1 ; a
    fn l_one(&mut self, a: TmId, o: TmId, c: TmId, h: TmId) -> R<TmId> {
        let ((w, y), (_, z)) = (self.ends(a)?, self.ends(o)?);
        self.coh_with("L-one", "sp L_one".into(), &[w, y, z, a, o, c, h], &mut |ck, v, i| {
            Ok(match i {
                0..=2 => ck.st.star,
                3 | 5 => ck.mapt(v[0], v[1]),
                4 => ck.mapt(v[1], v[2]),
                6 => {
                    let r = ck.on1(v[3])?;
                    ck.eqm(v[0], v[1], v[5], r)
                }
                _ => {
                    let one = ck.id(v[0])?;
                    let a1 = ck.comp(one, v[3])?;
                    let u = ck.unit_l(v[3])?;
                    let d = ck.gluex(&[v[5], a1, v[3]], &[(0, 1, v[6]), (1, 2, u)], 0, 2)?;
                    let l = ck.lc(one, v[3], v[4], v[5], v[3], v[6], d)?;
                    let ao = ck.comp(v[3], v[4])?;
                    let r = ck.unit_l(ao)?;
                    let ty = ck.infer(l)?;
                    ck.eqt(ty, l, r)
                }
            })
        })
    }

    /// 1 ◃ i ≡ the composite of i with the two units
    fn one_whisk(&mut self, i: TmId) -> R<TmId> {
        let ti = self.infer(i)?;
        let Ty::Eqv(_, f, g) = self.st.tyd(ti).clone() else { return Err("internal: one_whisk".into()) };
        let (w, z) = self.ends(f)?;
        self.coh_with("one◃≡", "sp one_whisk".into(), &[w, z, f, g, i], &mut |ck, v, i| {
            Ok(match i {
                0 | 1 => ck.st.star,
                2 | 3 => ck.mapt(v[0], v[1]),
                4 => ck.eqm(v[0], v[1], v[2], v[3]),
                _ => {
                    let one = ck.id(v[0])?;
                    let l = ck.whisk1(v[4], one, true)?;
                    let (a, b) = (ck.on1(v[2])?, ck.on1(v[3])?);
                    let (u1, u2) = (ck.unit_l(v[2])?, ck.unit_l(v[3])?);
                    let r = ck.three([a, v[2], v[3], b], u1, v[4], u2)?;
                    let ty = ck.infer(l)?;
                    ck.eqt(ty, l, r)
                }
            })
        })
    }

    /// for a cone σ = (W, a, b, i) and a morphism (U, t, s; k, h₁, h₂) from
    /// it: i with the two cells for its legs
    fn paste(&mut self, p: TmId, one: TmId, sg: &[TmId], d1: &ConePart, d2: &ConePart, tau: &[TmId], h: &[TmId]) -> R<TmId> {
        let (a, b, i) = (sg[1], sg[2], sg[3]);
        let (k, t, s) = (h[0], tau[1], tau[2]);
        let tp = self.comp(t, p)?;
        let x0 = self.comp(k, tp)?;
        let s1 = self.comp(s, one)?;
        let x3 = self.comp(k, s1)?;
        let (x1, x2) = (self.comp(a, p)?, self.comp(b, one)?);
        let c1 = d1.carried(self, &tau[..1], &h[..1]);
        let e1 = d1.drop(self, &tau[..1], &h[..1]);
        let l1 = self.lc(k, t, p, c1, a, h[1], e1)?;
        let c2 = d2.carried(self, &tau[..2], &h[..2]);
        let e2 = d2.drop(self, &tau[..2], &h[..2]);
        let l2 = self.lc(k, s, one, c2, b, h[2], e2)?;
        self.three([x0, x1, x2, x3], l1, i, l2)
    }

    /// (1 ◃ i)⟨h⟩ ≡ paste, by (nat)
    fn nat_paste(&mut self, pb: StructureId, p: TmId, one: TmId, sg: &[TmId], parts: &[ConePart; 3], tau: &[TmId], h: &[TmId]) -> R<TmId> {
        let (w, a, b, i) = (sg[0], sg[1], sg[2], sg[3]);
        let q = self.sig_prefix(pb, 3)?;
        let ones = self.sig_id_upto(pb, sg, 3)?;
        let (f, g) = (self.comp(a, p)?, self.comp(b, one)?);
        let (d1, d2, d3) = (&parts[0], &parts[1], &parts[2]);
        let (vs, tt) = self.sig_generic(pb, sg, 3)?;
        let ht: Vec<TmId> = vs[3..].iter().map(|&v| self.st.var(v)).collect();
        let l = d3.carried(self, &tt, &ht);
        let r = self.paste(p, one, sg, d1, d2, &tt, &ht)?;
        let ty = self.infer(r)?;
        let c = self.eqt(ty, l, r);
        let c = self.st.close_ty(c, &vs);
        // `lc` at 1 is a unit, for the leg x and the map o after it
        let idw = self.id(w)?;
        let mut lam = |ck: &mut Checker, x: TmId, o: TmId, d: &ConePart, tau: &[TmId], h: &[TmId]| -> R<(TmId, TmId)> {
            let c = d.carried(ck, tau, h);
            let dr = d.drop(ck, tau, h);
            let (dv, d1, co) = (d.drop_val(), d.drop_one(), d.carried_one);
            let la = ck.lc(idw, x, o, c, x, co, dr)?;
            let lb = ck.lc(idw, x, o, c, x, co, dv)?;
            let xo = ck.comp(x, o)?;
            let u = ck.unit_l(xo)?;
            let cg = ck.cong1(false, dr, dv, d1, &mut |ck, z| ck.lc(idw, x, o, c, x, co, z))?;
            let lo = ck.l_one(x, o, c, co)?;
            Ok((la, ck.gluex(&[la, lb, u], &[(0, 1, cg), (1, 2, lo)], 0, 2)?))
        };
        let (l1, e1) = lam(self, a, p, d1, &sg[..1], &ones[..1])?;
        let (l2, e2) = lam(self, b, one, d2, &sg[..2], &ones[..2])?;
        let (f1, g1) = (self.on1(f)?, self.on1(g)?);
        let (u1, u2) = (self.unit_l(f)?, self.unit_l(g)?);
        let x0 = d3.carried(self, &sg[..3], &ones);
        let x1 = self.whisk1(i, idw, true)?;
        let y1 = self.three([f1, f, g, g1], u1, i, u2)?;
        let y2 = self.three([f1, f, g, g1], l1, i, u2)?;
        let y3 = self.three([f1, f, g, g1], l1, i, l2)?;
        let ow = self.one_whisk(i)?;
        let c1 = self.cong1(true, u1, l1, e1, &mut |ck, z| ck.three([f1, f, g, g1], z, i, u2))?;
        let c2 = self.cong1(true, u2, l2, e2, &mut |ck, z| ck.three([f1, f, g, g1], l1, i, z))?;
        let pt = self.gluex(&[x0, x1, y1, y2, y3], &[(0, 1, d3.carried_one), (1, 2, ow), (2, 3, c1), (3, 4, c2)], 0, 4)?;
        let t = self.nat_at(q, c, &sg[..3], tau, h, pt);
        self.infer(t)?;
        Ok(t)
    }

    /// 1 ; p ≡ p ; 1, the second component of the identity at El
    pub(crate) fn swap_one(&mut self, p: TmId) -> R<TmId> {
        let (e, x) = self.ends(p)?;
        self.coh_with("swap1", "sp swap_one".into(), &[e, x, p], &mut |ck, v, i| {
            Ok(match i {
                0 | 1 => ck.st.star,
                2 => ck.mapt(v[0], v[1]),
                _ => {
                    let l = ck.on1(v[2])?;
                    let one = ck.id(v[1])?;
                    let r = ck.comp(v[2], one)?;
                    ck.eqm(v[0], v[1], l, r)
                }
            })
        })
    }

    fn then1(&mut self, q: TmId) -> R<TmId> {
        let (_, x) = self.ends(q)?;
        let one = self.id(x)?;
        self.comp(q, one)
    }
    /// f ≡ q from i : f ≡ q ; 1, and back
    fn strip(&mut self, f: TmId, q: TmId, i: TmId) -> R<TmId> {
        let (q1, u) = (self.then1(q)?, self.unit_r(q)?);
        self.gluex(&[f, q1, q], &[(0, 1, i), (1, 2, u)], 0, 2)
    }
    fn unstrip(&mut self, f: TmId, q: TmId, y: TmId) -> R<TmId> {
        let (q1, u) = (self.then1(q)?, self.unit_r(q)?);
        self.gluex(&[f, q, q1], &[(0, 1, y), (2, 1, u)], 0, 2)
    }
    /// u ; (1 ; p) ≡ u ; p
    fn w1(&mut self, u: TmId, p: TmId) -> R<TmId> {
        let (_, e) = self.ends(u)?;
        let (one, r) = (self.id(e)?, self.unit_r(u)?);
        self.wc(u, one, p, u, r)
    }
    /// u ; (p ; 1) ≡ q ; 1, from y : u ; p ≡ q
    fn w2(&mut self, u: TmId, p: TmId, q: TmId, y: TmId) -> R<TmId> {
        let (_, x) = self.ends(p)?;
        let one = self.id(x)?;
        self.wc(u, p, one, q, y)
    }
    fn around(&mut self, u: TmId, p: TmId, q: TmId, y: TmId) -> R<TmId> {
        let (g1, g2) = (self.on1(p)?, self.then1(p)?);
        let xs = [self.comp(u, p)?, self.comp(u, g1)?, self.comp(u, g2)?, self.then1(q)?];
        let (a, c) = (self.w1(u, p)?, self.w2(u, p, q, y)?);
        let s = self.swap_one(p)?;
        let b = self.whisk1(s, u, true)?;
        self.gluex(&xs, &[(1, 0, a), (1, 2, b), (2, 3, c)], 0, 3)
    }

    /// i : u ; p ≡ q ; 1 is the composite `around`
    fn around_eq(&mut self, u: TmId, p: TmId, q: TmId, i: TmId) -> R<TmId> {
        let f = self.comp(u, p)?;
        let y = self.strip(f, q, i)?;
        let (w, x) = self.ends(q)?;
        let (_, e) = self.ends(u)?;
        let a = self.coh_with("around₁", "sp around1".into(), &[w, x, f, q, i], &mut |ck, v, i| {
            Ok(match i {
                0 | 1 => ck.st.star,
                2 | 3 => ck.mapt(v[0], v[1]),
                4 => {
                    let r = ck.then1(v[3])?;
                    ck.eqm(v[0], v[1], v[2], r)
                }
                _ => {
                    let s = ck.strip(v[2], v[3], v[4])?;
                    let r = ck.unstrip(v[2], v[3], s)?;
                    let ty = ck.infer(v[4])?;
                    ck.eqt(ty, v[4], r)
                }
            })
        })?;
        let b = self.coh_with("around₂", "sp around2".into(), &[w, e, x, u, p, q, y], &mut |ck, v, i| {
            Ok(match i {
                0..=2 => ck.st.star,
                3 => ck.mapt(v[0], v[1]),
                4 => ck.mapt(v[1], v[2]),
                5 => ck.mapt(v[0], v[2]),
                6 => {
                    let l = ck.comp(v[3], v[4])?;
                    ck.eqm(v[0], v[2], l, v[5])
                }
                _ => {
                    let f = ck.comp(v[3], v[4])?;
                    let l = ck.unstrip(f, v[5], v[6])?;
                    let r = ck.around(v[3], v[4], v[5], v[6])?;
                    let ty = ck.infer(l)?;
                    ck.eqt(ty, l, r)
                }
            })
        })?;
        let (x1, x2) = (self.unstrip(f, q, y)?, self.around(u, p, q, y)?);
        self.gluex(&[i, x1, x2], &[(0, 1, a), (1, 2, b)], 0, 2)
    }

    /// the two composites of the cells u ◃ lᵢ and u ◃ i₀. The arguments are
    /// u, x₀, g₁, l₁, g₂, i₀, x₃, l₂, z₀, s₀, z₃, s₃, a₁, w₁, a₂, w₂
    fn push(&mut self, a: [TmId; 16]) -> R<TmId> {
        let ((w, e), (_, z)) = (self.ends(a[0])?, self.ends(a[1])?);
        let args = [&[w, e, z], &a[..]].concat();
        self.coh_with("push", "sp push".into(), &args, &mut |ck, v, i| {
            let ez = |ck: &mut Checker, a: TmId, b: TmId| ck.eqm(v[1], v[2], a, b);
            Ok(match i {
                0..=2 => ck.st.star,
                3 => ck.mapt(v[0], v[1]),
                4 | 5 | 7 | 9 => ck.mapt(v[1], v[2]),
                6 => ez(ck, v[4], v[5]),
                8 => ez(ck, v[5], v[7]),
                10 => ez(ck, v[9], v[7]),
                11 | 13 | 15 | 17 => ck.mapt(v[0], v[2]),
                12 | 14 => {
                    let r = ck.comp(v[3], if i == 12 { v[4] } else { v[9] })?;
                    ck.eqm(v[0], v[2], v[i - 1], r)
                }
                16 | 18 => {
                    let l = ck.comp(v[3], if i == 16 { v[5] } else { v[7] })?;
                    ck.eqm(v[0], v[2], l, v[i - 1])
                }
                _ => {
                    let p1 = ck.psi(v[3], v[4], v[5], v[6], v[11], v[12], v[15], v[16])?;
                    let p2 = ck.psi(v[3], v[9], v[7], v[10], v[13], v[14], v[17], v[18])?;
                    let (o5, o7) = (ck.comp(v[3], v[5])?, ck.comp(v[3], v[7])?);
                    let m = ck.whisk1(v[8], v[3], true)?;
                    let mid = ck.gluex(&[v[15], o5, o7, v[17]], &[(1, 0, v[16]), (1, 2, m), (2, 3, v[18])], 0, 3)?;
                    let l = ck.three([v[11], v[15], v[17], v[13]], p1, mid, p2)?;
                    let t = ck.three([v[4], v[5], v[7], v[9]], v[6], v[8], v[10])?;
                    let r = ck.fw(v[3], v[4], v[9], t, v[11], v[12], v[13], v[14])?;
                    let ty = ck.infer(l)?;
                    ck.eqt(ty, l, r)
                }
            })
        })
    }

    /// u ◃ (m ◃ z), moved along `assoc3`, is (u ; m) ◃ z
    fn whisk2(&mut self, u: TmId, m: TmId, z: TmId) -> R<TmId> {
        let tz = self.infer(z)?;
        let Ty::Eqv(_, f, g) = self.st.tyd(tz).clone() else { return Err("internal: whisk2".into()) };
        let ((w, e), (uu, zz)) = (self.ends(u)?, self.ends(f)?);
        self.coh_with("whisk2", "sp whisk2".into(), &[w, e, uu, zz, u, m, f, g, z], &mut |ck, v, i| {
            Ok(match i {
                0..=3 => ck.st.star,
                4 => ck.mapt(v[0], v[1]),
                5 => ck.mapt(v[1], v[2]),
                6 | 7 => ck.mapt(v[2], v[3]),
                8 => ck.eqm(v[2], v[3], v[6], v[7]),
                _ => {
                    let k = ck.comp(v[4], v[5])?;
                    let (m1, m2) = (ck.comp(v[5], v[6])?, ck.comp(v[5], v[7])?);
                    let (z1, z2) = (ck.comp(k, v[6])?, ck.comp(k, v[7])?);
                    let (s1, s2) = (ck.assoc3(v[4], v[5], v[6])?, ck.assoc3(v[4], v[5], v[7])?);
                    let mz = ck.whisk1(v[8], v[5], true)?;
                    let l = ck.fw(v[4], m1, m2, mz, z1, s1, z2, s2)?;
                    let r = ck.whisk1(v[8], k, true)?;
                    let ty = ck.infer(l)?;
                    ck.eqt(ty, l, r)
                }
            })
        })
    }

    /// For p : E → X, the inverse data c : E ≡ E ×_X X and |c| ≡ ⟨1, p, i₀⟩
    pub(crate) fn self_pull(&mut self, p: TmId) -> R<(TmId, TmId)> {
        if let Some(&r) = self.self_pull_memo.get(&p) {
            return Ok(r);
        }
        let (e, x) = self.ends(p)?;
        let one = self.id(x)?;
        let b = self.pull_sg(p, one)?;
        let ups: Vec<TmId> = (0..4).map(|j| self.uni(b, j)).collect();
        let (bb, u, q, i) = (ups[0], ups[1], ups[2], ups[3]);
        let i0 = self.swap_one(p)?;
        let e1 = self.id(e)?;
        let sg = vec![e, e1, p, i0];
        let l: Vec<TmId> = (0..4).map(|j| self.lft(b, sg.clone(), j)).collect();
        let m = l[0];
        self.infer(m)?;
        let k = self.comp(u, m)?;
        let (f, f2) = (self.comp(u, p)?, self.comp(q, one)?);
        let (mf, mf2) = (self.comp(m, f)?, self.comp(m, f2)?);
        let sp = [self.cone_part(b, &sg, 1)?, self.cone_part(b, &sg, 2)?, self.cone_part(b, &sg, 3)?];
        let up = [self.cone_part(b, &ups, 1)?, self.cone_part(b, &ups, 2)?, self.cone_part(b, &ups, 3)?];
        // the lift [σ] at its legs: l₁ : m ; (u ; p) ≡ 1 ; p, l₂ : m ; (q ; 1) ≡ p ; 1
        let (c1, d1) = (sp[0].carried(self, &ups[..1], &l[..1]), sp[0].drop(self, &ups[..1], &l[..1]));
        let (c2, d2) = (sp[1].carried(self, &ups[..2], &l[..2]), sp[1].drop(self, &ups[..2], &l[..2]));
        let l1 = self.lc(m, u, p, c1, e1, l[1], d1)?;
        let l2 = self.lc(m, q, one, c2, p, l[2], d2)?;
        let mi = self.whisk1(i, m, true)?;
        let c3 = sp[2].carried(self, &ups[..3], &l[..3]);
        let pa = self.paste(p, one, &sg, &sp[0], &sp[1], &ups[..3], &l[..3])?;
        let np = self.nat_paste(b, p, one, &sg, &sp, &ups[..3], &l[..3])?;
        let self_a = self.gluex(&[mi, c3, pa], &[(1, 0, l[3]), (1, 2, np)], 0, 2)?;
        // the components of u ; m : υ → υ
        let (k1, r1) = (up[0].carried(self, &ups[..1], &[k]), up[0].drop(self, &ups[..1], &[k]));
        let y1 = self.unit_r(u)?;
        let mu = self.comp(m, u)?;
        let s1 = self.span(c1, mu, e1, l[1], d1)?;
        let he = self.hcom(u, m, u, e1, s1, u, y1, k1, r1)?;
        let (k2, r2) = (up[1].carried(self, &ups[..2], &[k, he]), up[1].drop(self, &ups[..2], &[k, he]));
        let y2 = self.strip(f, q, i)?;
        let mq = self.comp(m, q)?;
        let s2 = self.span(c2, mq, p, l[2], d2)?;
        let hx = self.hcom(u, m, q, p, s2, q, y2, k2, r2)?;
        let hi = {
            let h = [k, he, hx];
            let (kf, kf2) = (self.comp(k, f)?, self.comp(k, f2)?);
            let (s, s_2) = (self.assoc3(u, m, f)?, self.assoc3(u, m, f2)?);
            let (g1, g2) = (self.on1(p)?, self.then1(p)?);
            let m1 = self.lc(k, u, p, k1, u, he, r1)?;
            let m2 = self.lc(k, q, one, k2, q, hx, r2)?;
            let (v1, v2) = (self.w1(u, p)?, self.w2(u, p, q, y2)?);
            let n1 = self.psi(u, mf, g1, l1, kf, s, f, v1)?;
            let n2 = self.psi(u, mf2, g2, l2, kf2, s_2, f2, v2)?;
            let j = self.around(u, p, q, y2)?;
            let xs = [kf, f, f2, kf2];
            let mid = self.three([mf, g1, g2, mf2], l1, i0, l2)?;
            let ends = [
                up[2].carried(self, &ups[..3], &h),
                self.three(xs, m1, i, m2)?,
                self.three(xs, n1, i, m2)?,
                self.three(xs, n1, i, n2)?,
                self.three(xs, n1, j, n2)?,
                self.fw(u, mf, mf2, mid, kf, s, kf2, s_2)?,
                self.fw(u, mf, mf2, mi, kf, s, kf2, s_2)?,
                self.whisk1(i, k, true)?,
            ];
            let e01 = self.nat_paste(b, p, one, &ups, &up, &ups[..3], &h)?;
            let lc1 = self.l_comp(u, m, u, p, e1, c1, l[1], d1, u, y1, k1, r1)?;
            let e12 = self.cong1(false, m1, n1, lc1, &mut |ck, z| ck.three(xs, z, i, m2))?;
            let lc2 = self.l_comp(u, m, q, one, p, c2, l[2], d2, q, y2, k2, r2)?;
            let e23 = self.cong1(false, m2, n2, lc2, &mut |ck, z| ck.three(xs, n1, i, z))?;
            let ae = self.around_eq(u, p, q, i)?;
            let e34 = self.cong1(false, i, j, ae, &mut |ck, z| ck.three(xs, n1, z, n2))?;
            let e45 = self.push([u, mf, g1, l1, g2, i0, mf2, l2, kf, s, kf2, s_2, f, v1, f2, v2])?;
            let e65 = self.cong1(false, mi, mid, self_a, &mut |ck, z| ck.fw(u, mf, mf2, z, kf, s, kf2, s_2))?;
            let e67 = self.whisk2(u, m, i)?;
            self.gluex(&ends, &[(0, 1, e01), (1, 2, e12), (2, 3, e23), (3, 4, e34), (4, 5, e45), (6, 5, e65), (6, 7, e67)], 0, 7)?
        };
        // u ; m ≡ 1: both are morphisms υ → υ, so (unit) joins them to [υ]
        let t = self.lft(b, ups.clone(), 0);
        let tt = self.mapt(bb, bb);
        let bv0 = self.st.tm(Tm::BVar(0, 0));
        let c = self.eqt(tt, t, bv0);
        let rt = self.refl(t)?;
        let unit = |ck: &mut Checker, h: &[TmId]| -> R<TmId> {
            let r = ck.st.tm(Tm::Sg(SgK::Unit(c), b, [&ups[..], h, &[rt]].concat()));
            ck.infer(r)?;
            Ok(r)
        };
        let ones = self.sig_id(b, &ups)?;
        let (j1, j2) = (unit(self, &[k, he, hx, hi])?, unit(self, &ones)?);
        let ib = self.id(bb)?;
        let lam = self.glue(tt, &[k, t, ib], &[(1, 0, j1), (1, 2, j2)], 0, 2)?;
        let rho = self.cone_beta1(b, &sg, 1)?;
        let r = (self.eqv_op(m, u, lam, u, rho, false)?, self.eqv_op(m, u, lam, u, rho, true)?);
        self.self_pull_memo.insert(p, r);
        Ok(r)
    }
}
