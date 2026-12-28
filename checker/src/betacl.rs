//! β on cells over a limit at an *arrow* entry (ledger S74(a′), S77(e);
//! `notes/kernel-checker.md` K21).
//!
//! At an arrow g : x → y of the diagram, with θ_g : θ_x → θ_y, cones
//! c, c′ : W → L and a 2-cell m : c ⇒ c′ between them (components m_x, m_y,
//! and the 3-cell m_g), β on cells is a 4-cell: the naturality of the 3-cell
//! β_c(g) along Λm. The principled form is the naturality cylinder of
//! β_c(g) (`Cy.cylTy` for 2-dimensional coherences), which needs Kω and is
//! conditional on RCq. This module fixes one bracketing instead (option
//! (ii) of `notes/archive/integrated-kernel.md` K-I29), the same in both checkers:
//!
//!   Z := ((Λc ◃ π_g) ; (Λm ▹ (π_x ; θ_g))) ; (assoc′(Λc′, π_x, θ_g) ; (β_{c′}(x) ▹ θ_g))
//!   Y := β_c(y) ; (m_y ; c′_g)
//!
//!   path_B : Z ⇛ Y   (Λm first):
//!     whiskR3(ich(Λm, π_g), rest) ; brk1 ; whiskL3(Λm ▹ π_y, β_{c′}(g))
//!       ; va ; whiskR3(βC(y), c′_g) ; va′
//!   path_A : Z ⇛ Y   (β_c first):
//!     brk2 ; mid3(anat(Λm, π_x, θ_g)) ; brk3
//!       ; lst3(wrv′ ; wr3(βC(x), θ_g) ; wrv) ; brk4
//!       ; whiskR3(β_c(g), m_x ▹ θ_g) ; va′ ; whiskL3(β_c(y), m_g)
//!
//!   βC(g) : path_B ⇛ path_A, marked inv (both directions are formers).
//!
//! Every 3-cell composite is right-nested (s₁ ; (s₂ ; (…))). The library
//! heads below are ordinary coherences; each is checked by the side
//! condition when first used, like any head.
use crate::check::{Checker, R};
use crate::syntax::*;
use std::collections::HashMap;

impl Checker {
    fn lib_var(&mut self, vs: &mut Vec<VarId>, n: &str, ty: TyId) -> TmId {
        let v = self.st.fresh_var(n, ty, Marks::default());
        vs.push(v);
        self.st.var(v)
    }

    /// A library head over the variables `vs` (in order) with type `ty`.
    fn lib_head(&mut self, name: &'static str, vs: &[VarId], ty: TyId) -> HeadId {
        let mut map = HashMap::new();
        for (i, v) in vs.iter().enumerate() {
            let l = self.st.lvl(i as u32);
            map.insert(*v, l);
        }
        let mut es = vec![];
        for v in vs {
            let t = self.st.vars[*v as usize].ty;
            let t = self.st.subst_ty(t, &map, &mut HashMap::new());
            es.push(Entry { ty: t, marks: Marks::default() });
        }
        let ty = self.st.subst_ty(ty, &map, &mut HashMap::new());
        let h = self.mk_head(es, ty, name);
        self.canon.insert(name, h);
        h
    }

    fn match_tm(&self, p: TmId, g: TmId, sub: &mut [Option<TmId>]) -> R<()> {
        match (self.st.tmd(p).clone(), self.st.tmd(g).clone()) {
            (Tm::Lvl(i), _) => match sub[i as usize] {
                Some(v) if v != g => Err(format!("library head: {} and {} both fill one slot", self.pp(v), self.pp(g))),
                _ => {
                    sub[i as usize] = Some(g);
                    Ok(())
                }
            },
            (Tm::Coh(h1, a1), Tm::Coh(h2, a2)) if h1 == h2 && a1.len() == a2.len() => {
                for (x, y) in a1.iter().zip(a2.iter()) {
                    self.match_tm(*x, *y, sub)?;
                }
                Ok(())
            }
            _ if p == g => Ok(()),
            _ => Err(format!("library head: {} does not match {}", self.pp(p), self.pp(g))),
        }
    }

    fn match_ty(&self, p: TyId, g: TyId, sub: &mut [Option<TmId>]) -> R<()> {
        match (self.st.tyd(p).clone(), self.st.tyd(g).clone()) {
            (Ty::Star, Ty::Star) => Ok(()),
            (Ty::Arr(a, s, t), Ty::Arr(a2, s2, t2)) => {
                self.match_ty(a, a2, sub)?;
                self.match_tm(s, s2, sub)?;
                self.match_tm(t, t2, sub)
            }
            _ => Err("library head: a type does not match".into()),
        }
    }

    /// Apply a library head to its locally maximal arguments (in context
    /// order); the others are read off their types.
    pub(crate) fn lib_app(&mut self, name: &'static str, ex: &[TmId]) -> R<TmId> {
        let h = self.canon[name];
        let hd = self.st.heads.get(h).clone();
        let es = self.st.ctxs.get(hd.ctx).clone();
        let n = es.len();
        let mut used = vec![false; n];
        for e in &es {
            let mut a = e.ty;
            while let Ty::Arr(b, s, t) = self.st.tyd(a).clone() {
                for x in [s, t] {
                    if let Tm::Lvl(i) = self.st.tmd(x) {
                        used[*i as usize] = true;
                    }
                }
                a = b;
            }
        }
        let maxl: Vec<usize> = (0..n).filter(|i| !used[*i]).collect();
        if maxl.len() != ex.len() {
            return Err(format!("internal: library head {} takes {} arguments", name, maxl.len()));
        }
        let mut sub: Vec<Option<TmId>> = vec![None; n];
        for (i, v) in maxl.iter().zip(ex) {
            sub[*i] = Some(*v);
        }
        for i in (0..n).rev() {
            if let Some(v) = sub[i] {
                let tv = self.infer(v)?;
                self.match_ty(es[i].ty, tv, &mut sub)?;
            }
        }
        let args: Vec<TmId> = sub.into_iter().map(|x| x.ok_or(format!("internal: library head {}: an argument is undetermined", name))).collect::<R<_>>()?;
        let t = self.st.tm(Tm::Coh(h, args));
        self.infer(t)?;
        Ok(t)
    }

    /// Build the library heads (once).
    pub(crate) fn betacl_lib(&mut self) -> R<()> {
        if self.canon.contains_key("bcl_ich") {
            return Ok(());
        }
        let s = self.st.star;
        // ich (x y)(f f' : x→y)(a : f→f')(z)(g g' : y→z)(b : g→g')
        {
            let mut vs = vec![];
            let x = self.lib_var(&mut vs, "x", s);
            let y = self.lib_var(&mut vs, "y", s);
            let xy = self.st.arr(s, x, y);
            let f = self.lib_var(&mut vs, "f", xy);
            let f2 = self.lib_var(&mut vs, "f'", xy);
            let fa = self.st.arr(xy, f, f2);
            let a = self.lib_var(&mut vs, "a", fa);
            let z = self.lib_var(&mut vs, "z", s);
            let yz = self.st.arr(s, y, z);
            let g = self.lib_var(&mut vs, "g", yz);
            let g2 = self.lib_var(&mut vs, "g'", yz);
            let gb = self.st.arr(yz, g, g2);
            let b = self.lib_var(&mut vs, "b", gb);
            let l1 = self.whisk_l(f, b)?;
            let l2 = self.whisk_r(a, g2)?;
            let r1 = self.whisk_r(a, g)?;
            let r2 = self.whisk_l(f2, b)?;
            let l = self.comp(l1, l2)?;
            let r = self.comp(r1, r2)?;
            let lt = self.infer(l)?;
            let ty = self.st.arr(lt, l, r);
            self.lib_head("bcl_ich", &vs, ty);
        }
        // anat (x y)(f f')(a)(z)(g : y→z)(w)(h : z→w)
        {
            let mut vs = vec![];
            let x = self.lib_var(&mut vs, "x", s);
            let y = self.lib_var(&mut vs, "y", s);
            let xy = self.st.arr(s, x, y);
            let f = self.lib_var(&mut vs, "f", xy);
            let f2 = self.lib_var(&mut vs, "f'", xy);
            let fa = self.st.arr(xy, f, f2);
            let a = self.lib_var(&mut vs, "a", fa);
            let z = self.lib_var(&mut vs, "z", s);
            let yz = self.st.arr(s, y, z);
            let g = self.lib_var(&mut vs, "g", yz);
            let w = self.lib_var(&mut vs, "w", s);
            let zw = self.st.arr(s, z, w);
            let h = self.lib_var(&mut vs, "h", zw);
            let gh = self.comp(g, h)?;
            let s1 = self.whisk_r(a, gh)?;
            let s2 = self.assoc_r(f2, g, h)?;
            let t1 = self.assoc_r(f, g, h)?;
            let ag = self.whisk_r(a, g)?;
            let t2 = self.whisk_r(ag, h)?;
            let l = self.comp(s1, s2)?;
            let r = self.comp(t1, t2)?;
            let lt = self.infer(l)?;
            let ty = self.st.arr(lt, l, r);
            self.lib_head("bcl_anat", &vs, ty);
        }
        // wr3 (x y)(f g)(a b : f→g)(m : a→b)(z)(h : y→z) : a ▹ h → b ▹ h
        // wrv / wrv′ (x y)(f g)(a : f→g)(k)(b : g→k)(z)(h)
        {
            let mut vs = vec![];
            let x = self.lib_var(&mut vs, "x", s);
            let y = self.lib_var(&mut vs, "y", s);
            let xy = self.st.arr(s, x, y);
            let f = self.lib_var(&mut vs, "f", xy);
            let g = self.lib_var(&mut vs, "g", xy);
            let fg = self.st.arr(xy, f, g);
            let a = self.lib_var(&mut vs, "a", fg);
            let b = self.lib_var(&mut vs, "b", fg);
            let ab = self.st.arr(fg, a, b);
            let _m = self.lib_var(&mut vs, "m", ab);
            let z = self.lib_var(&mut vs, "z", s);
            let yz = self.st.arr(s, y, z);
            let h = self.lib_var(&mut vs, "h", yz);
            let l = self.whisk_r(a, h)?;
            let r = self.whisk_r(b, h)?;
            let lt = self.infer(l)?;
            let ty = self.st.arr(lt, l, r);
            self.lib_head("bcl_wr3", &vs, ty);
        }
        for (name, rev) in [("bcl_wrv", false), ("bcl_wrv'", true)] {
            let mut vs = vec![];
            let x = self.lib_var(&mut vs, "x", s);
            let y = self.lib_var(&mut vs, "y", s);
            let xy = self.st.arr(s, x, y);
            let f = self.lib_var(&mut vs, "f", xy);
            let g = self.lib_var(&mut vs, "g", xy);
            let fg = self.st.arr(xy, f, g);
            let a = self.lib_var(&mut vs, "a", fg);
            let k = self.lib_var(&mut vs, "k", xy);
            let gk = self.st.arr(xy, g, k);
            let b = self.lib_var(&mut vs, "b", gk);
            let z = self.lib_var(&mut vs, "z", s);
            let yz = self.st.arr(s, y, z);
            let h = self.lib_var(&mut vs, "h", yz);
            let ab = self.comp(a, b)?;
            let l = self.whisk_r(ab, h)?;
            let ah = self.whisk_r(a, h)?;
            let bh = self.whisk_r(b, h)?;
            let r = self.comp(ah, bh)?;
            let lt = self.infer(l)?;
            let ty = if rev { self.st.arr(lt, r, l) } else { self.st.arr(lt, l, r) };
            self.lib_head(name, &vs, ty);
        }
        // the vertical bracketings: over 2-cells a : f→g, b : g→h, c : h→k,
        // d : k→l between maps x → y
        let quad = |ck: &mut Checker, vs: &mut Vec<VarId>, nd: usize| -> R<Vec<TmId>> {
            let x = ck.lib_var(vs, "x", s);
            let y = ck.lib_var(vs, "y", s);
            let xy = ck.st.arr(s, x, y);
            let mut cur = ck.lib_var(vs, "f", xy);
            let mut cells = vec![];
            for (i, (nm, cn)) in [("g", "a"), ("h", "b"), ("k", "c"), ("l", "d")].iter().enumerate() {
                if i >= nd {
                    break;
                }
                let nx = ck.lib_var(vs, nm, xy);
                let t = ck.st.arr(xy, cur, nx);
                cells.push(ck.lib_var(vs, cn, t));
                cur = nx;
            }
            Ok(cells)
        };
        for (name, rev) in [("bcl_va", false), ("bcl_va'", true)] {
            let mut vs = vec![];
            let c = quad(self, &mut vs, 3)?;
            let bc = self.comp(c[1], c[2])?;
            let l = self.comp(c[0], bc)?;
            let ab = self.comp(c[0], c[1])?;
            let r = self.comp(ab, c[2])?;
            let lt = self.infer(l)?;
            let ty = if rev { self.st.arr(lt, r, l) } else { self.st.arr(lt, l, r) };
            self.lib_head(name, &vs, ty);
        }
        for name in ["bcl_brk1", "bcl_brk2", "bcl_brk3", "bcl_brk4"] {
            let mut vs = vec![];
            let c = quad(self, &mut vs, 4)?;
            let (a, b, cc, d) = (c[0], c[1], c[2], c[3]);
            let ab = self.comp(a, b)?;
            let cd = self.comp(cc, d)?;
            let bc = self.comp(b, cc)?;
            let (l, r) = match name {
                "bcl_brk1" => (self.comp(ab, cd)?, { let t = self.comp3(b, cc, d)?; self.comp(a, t)? }),
                "bcl_brk2" => (self.comp(ab, cd)?, self.comp3(a, bc, d)?),
                "bcl_brk3" => (self.comp3(a, bc, d)?, self.comp3(a, b, cd)?),
                _ => (self.comp3(a, b, cd)?, { let t = self.comp3(a, b, cc)?; self.comp(t, d)? }),
            };
            let lt = self.infer(l)?;
            let ty = self.st.arr(lt, l, r);
            self.lib_head(name, &vs, ty);
        }
        // mid3 (a ; m : b → b′ ; c) and lst3 (a ; b ; m : c → c′) on vcomp3,
        // whiskL3 (a ; m : b → c) and whiskR3 (m : a → b ; c) on vcomp
        for name in ["bcl_mid3", "bcl_lst3", "bcl_wl3", "bcl_wr3v"] {
            let mut vs = vec![];
            let x = self.lib_var(&mut vs, "x", s);
            let y = self.lib_var(&mut vs, "y", s);
            let xy = self.st.arr(s, x, y);
            let f = self.lib_var(&mut vs, "f", xy);
            let g = self.lib_var(&mut vs, "g", xy);
            let fg = self.st.arr(xy, f, g);
            let (l, r) = match name {
                "bcl_mid3" => {
                    let a = self.lib_var(&mut vs, "a", fg);
                    let h = self.lib_var(&mut vs, "h", xy);
                    let gh = self.st.arr(xy, g, h);
                    let b = self.lib_var(&mut vs, "b", gh);
                    let b2 = self.lib_var(&mut vs, "b'", gh);
                    let bb = self.st.arr(gh, b, b2);
                    let _m = self.lib_var(&mut vs, "m", bb);
                    let k = self.lib_var(&mut vs, "k", xy);
                    let hk = self.st.arr(xy, h, k);
                    let c = self.lib_var(&mut vs, "c", hk);
                    (self.comp3(a, b, c)?, self.comp3(a, b2, c)?)
                }
                "bcl_lst3" => {
                    let a = self.lib_var(&mut vs, "a", fg);
                    let h = self.lib_var(&mut vs, "h", xy);
                    let gh = self.st.arr(xy, g, h);
                    let b = self.lib_var(&mut vs, "b", gh);
                    let k = self.lib_var(&mut vs, "k", xy);
                    let hk = self.st.arr(xy, h, k);
                    let c = self.lib_var(&mut vs, "c", hk);
                    let c2 = self.lib_var(&mut vs, "c'", hk);
                    let cc = self.st.arr(hk, c, c2);
                    let _m = self.lib_var(&mut vs, "m", cc);
                    (self.comp3(a, b, c)?, self.comp3(a, b, c2)?)
                }
                "bcl_wl3" => {
                    let a = self.lib_var(&mut vs, "a", fg);
                    let h = self.lib_var(&mut vs, "h", xy);
                    let gh = self.st.arr(xy, g, h);
                    let b = self.lib_var(&mut vs, "b", gh);
                    let c = self.lib_var(&mut vs, "c", gh);
                    let bc = self.st.arr(gh, b, c);
                    let _m = self.lib_var(&mut vs, "m", bc);
                    (self.comp(a, b)?, self.comp(a, c)?)
                }
                _ => {
                    let a = self.lib_var(&mut vs, "a", fg);
                    let b = self.lib_var(&mut vs, "b", fg);
                    let ab = self.st.arr(fg, a, b);
                    let _m = self.lib_var(&mut vs, "m", ab);
                    let h = self.lib_var(&mut vs, "h", xy);
                    let gh = self.st.arr(xy, g, h);
                    let c = self.lib_var(&mut vs, "c", gh);
                    (self.comp(a, c)?, self.comp(b, c)?)
                }
            };
            let lt = self.infer(l)?;
            let ty = self.st.arr(lt, l, r);
            self.lib_head(name, &vs, ty);
        }
        Ok(())
    }

    /// The type of βC at an arrow entry g (before orientation): (path_B, path_A).
    pub(crate) fn betacl_arrow(&mut self, b: BrepId, w: TmId, c: &[TmId], g: u32, xi: u32, yi: u32, theta: TmId) -> R<(TmId, TmId)> {
        self.betacl_lib()?;
        let n = c.len() / 3;
        let (c1, c2) = (c[..n].to_vec(), c[n..2 * n].to_vec());
        let (mx, my, mf) = (c[2 * n + xi as usize], c[2 * n + yi as usize], c[2 * n + g as usize]);
        let (c1f, c2f) = (c1[g as usize], c2[g as usize]);
        let l1 = self.st.tm(Tm::Lam(b, w, c1.clone()));
        let l2 = self.st.tm(Tm::Lam(b, w, c2.clone()));
        let aa = self.st.tm(Tm::LamC(b, w, c.to_vec()));
        let pif = self.st.tm(Tm::Pi(b, vec![], g));
        let pix = self.st.tm(Tm::Pi(b, vec![], xi));
        let piy = self.st.tm(Tm::Pi(b, vec![], yi));
        let b2x = self.st.tm(Tm::Beta(b, false, vec![], w, c2.clone(), xi));
        let b1x = self.st.tm(Tm::Beta(b, false, vec![], w, c1.clone(), xi));
        let b2y = self.st.tm(Tm::Beta(b, false, vec![], w, c2.clone(), yi));
        let b1y = self.st.tm(Tm::Beta(b, false, vec![], w, c1.clone(), yi));
        let b1f = self.st.tm(Tm::Beta(b, false, vec![], w, c1.clone(), g));
        let b2f = self.st.tm(Tm::Beta(b, false, vec![], w, c2.clone(), g));
        let bcx = self.st.tm(Tm::BetaCL(b, false, w, c.to_vec(), xi));
        let bcy = self.st.tm(Tm::BetaCL(b, false, w, c.to_vec(), yi));
        let v = |ck: &mut Checker, xs: &[TmId]| -> R<TmId> {
            // right-nested vertical composite of 3-cells
            let mut acc = *xs.last().unwrap();
            for x in xs[..xs.len() - 1].iter().rev() {
                acc = ck.comp(*x, acc)?;
            }
            Ok(acc)
        };
        let l1pif = self.whisk_l(l1, pif)?;
        let l2pif = self.whisk_l(l2, pif)?;
        let a2 = self.assoc_r(l2, pix, theta)?;
        let a1 = self.assoc_r(l1, pix, theta)?;
        let b2xt = self.whisk_r(b2x, theta)?;
        let b1xt = self.whisk_r(b1x, theta)?;
        let aapy = self.whisk_r(aa, piy)?;
        let mxt = self.whisk_r(mx, theta)?;
        let rest = self.comp(a2, b2xt)?;
        // path_B
        let ich = self.lib_app("bcl_ich", &[aa, pif])?;
        let p1 = self.lib_app("bcl_wr3v", &[ich, rest])?;
        let p2 = self.lib_app("bcl_brk1", &[aapy, l2pif, a2, b2xt])?;
        let p3 = self.lib_app("bcl_wl3", &[aapy, b2f])?;
        let p4 = self.lib_app("bcl_va", &[aapy, b2y, c2f])?;
        let p5 = self.lib_app("bcl_wr3v", &[bcy, c2f])?;
        let p6 = self.lib_app("bcl_va'", &[b1y, my, c2f])?;
        let path_b = v(self, &[p1, p2, p3, p4, p5, p6])?;
        // path_A
        let pxt = self.comp(pix, theta)?;
        let aapxt = self.whisk_r(aa, pxt)?;
        let q1 = self.lib_app("bcl_brk2", &[l1pif, aapxt, a2, b2xt])?;
        let an = self.lib_app("bcl_anat", &[aa, pix, theta])?;
        let q2 = self.lib_app("bcl_mid3", &[l1pif, an, b2xt])?;
        let aapx = self.whisk_r(aa, pix)?;
        let aapxt2 = self.whisk_r(aapx, theta)?;
        let q3 = self.lib_app("bcl_brk3", &[l1pif, a1, aapxt2, b2xt])?;
        let w1 = self.lib_app("bcl_wrv'", &[aapx, b2x, theta])?;
        let w2 = self.lib_app("bcl_wr3", &[bcx, theta])?;
        let w3 = self.lib_app("bcl_wrv", &[b1x, mx, theta])?;
        let ww = v(self, &[w1, w2, w3])?;
        let q4 = self.lib_app("bcl_lst3", &[l1pif, a1, ww])?;
        let q5 = self.lib_app("bcl_brk4", &[l1pif, a1, b1xt, mxt])?;
        let q6 = self.lib_app("bcl_wr3v", &[b1f, mxt])?;
        let q7 = self.lib_app("bcl_va'", &[b1y, c1f, mxt])?;
        let q8 = self.lib_app("bcl_wl3", &[b1y, mf])?;
        let path_a = v(self, &[q1, q2, q3, q4, q5, q6, q7, q8])?;
        let tb = self.infer(path_b)?;
        let ta = self.infer(path_a)?;
        if tb != ta {
            return Err(format!("internal: β on cells at an arrow: the two paths have types {} and {}", self.pp_ty(tb), self.pp_ty(ta)));
        }
        Ok((path_b, path_a))
    }
}
