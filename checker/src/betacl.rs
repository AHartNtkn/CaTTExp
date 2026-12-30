//! The library heads of β on cells at an arrow entry of a cone (ledger
//! S74(a′), S77(e); `notes/kernel-checker.md` K21): ordinary coherences,
//! each checked by the side condition when first used, like any head.
//! `acbca.rs` builds betaC at an arrow entry from them. (The old former
//! `BetaCL` that used them directly was removed on 2026-12-29.)
use crate::check::{Checker, R};
use crate::syntax::*;
use crate::fxmap::{HashMap, New};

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
}
