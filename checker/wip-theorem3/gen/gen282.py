# new gd, gd0, gdn : test file; then spliced into 272
import sys;sys.path.insert(0,'/mnt/project-files/checker-branches');import own,re
L=[];A=L.append
A('import "zz-281.ktt"\nimport "269-old-points-moved-to-the-new-end.ktt"\nimport "268-equal-points-over-the-start-come-from-equal-points.ktt"')
D="D_96"
Xa="(X : *) (z0 z1 : T0 -> X) (a : z0 ->[0] z1)"; xa="X, z0, z1, a"
u=f"Vm_94(T0, {xa})"; v0=f"v0_94(T0, {xa})"; v1=f"v1_94(T0, {xa})"
A(f"let du {Xa} : VI_94(T0) -> X := {u}")
U=f"du({xa})"
A(f"let dE {Xa} (V : *) (d : V -> {D}) : comp(comp(d, comp(bang({D}), j1)), {U}) == comp(bang(V), z1) := tr(wr(EP(eqT(V, comp(d, bang({D})), bang(V)), j1), {U}), tr(asE(bang(V), j1, {U}), wl(bang(V), {v1})))")
A(f"let gd {Xa} (V : *) (d : V -> {D}) : comp(d, {U}) ->[0] comp(bang(V), z1) := cj_94(wr(ruE(d), {U}), dE({xa}, V, d), whiskR(whiskL(d, nu1_281), {U}))")
Lb="tr(wr(tr(asE(b, j, m{k}), wl(b, q{k})), u), tr(asE(b, x{k}, u), wl(b, v{k})))"
Lk=lambda k: Lb.replace("{k}",str(k))
A(f"coh gz1 (v t d d' x : *) (b : v -> t) (j : t -> d) (m0 m1 : d -> d') (N : m0 ->[0] m1) (u : d' -> x) (x0 x1 : t -> d') (q0 : comp(j, m0) == x0) (q1 : comp(j, m1) == x1) (z0 z1 : t -> x) (v0 : comp(x0, u) == z0) (v1 : comp(x1, u) == z1) (y0 y1 : v -> x) (P : comp(comp(comp(b, j), m0), u) == y0) (E : comp(comp(comp(b, j), m1), u) == y1) : cj_94(P, E, whiskR(whiskL(comp(b, j), N), u)) == cj_94(tr(sy({Lk(0)}), P), tr(sy({Lk(1)}), E), whiskL(b, cj_94(v0, v1, whiskR(cj_94(q0, q1, whiskL(j, N)), u))))")
A("con gz2 (v t x : *) (b : v -> t) (z0 z1 : t -> x) (y0 y1 : v -> x) (P : comp(b, z0) == y0) (E : comp(b, z1) == y1) (M N : z0 ->[0] z1) (h : M == N) : cj_94(P, E, whiskL(b, M)) == cj_94(P, E, whiskL(b, N)) := rf2_94(cj_94(P, E, whiskL(b, M)))")
A("con gz2a (t d x : *) (x0 x1 : t -> d) (u : d -> x) (z0 z1 : t -> x) (v0 : comp(x0, u) == z0) (v1 : comp(x1, u) == z1) (M N : x0 ->[0] x1) (h : M == N) : cj_94(v0, v1, whiskR(M, u)) == cj_94(v0, v1, whiskR(N, u)) := rf2_94(cj_94(v0, v1, whiskR(M, u)))")
s0=Lk(0).replace("m0","id(d)").replace("q0","ruE(j)").replace("x0","j")
A(f"coh gz3 (v t d x : *) (b : v -> t) (j : t -> d) (u : d -> x) (z0 : t -> x) (v0 : comp(j, u) == z0) : tr(sy({s0}), wr(ruE(comp(b, j)), u)) == tr(wl(b, sy(v0)), sy(asE(b, j, u)))")
s1=Lk(1).replace("m1","comp(bd, j')").replace("q1","tr(EP(e, j'), luE(j'))").replace("x1","j'")
ll="tr(sy(ruE(b)), tr(wl(b, sy(e)), tr(sy(asE(b, j, bd)), o)))"
A(f"coh gz40 (v t d t' x : *) (b : v -> t) (j : t -> d) (bd : d -> t') (e' : t -> t') (e : comp(j, bd) == e') (j' : t' -> d) (u : d -> x) (z1 : t' -> x) (v1 : comp(j', u) == z1) (b' : v -> t') (o : comp(comp(b, j), bd) == b') : b == b") if 0 else None
A(f"coh gz40 (v t d x : *) (b : v -> t) (j : t -> d) (j' : t -> d) (u : d -> x) (z1 : t -> x) (v1 : comp(j', u) == z1) (b' : v -> t) (bd : d -> t) (e : comp(j, bd) == id(t)) (o : comp(comp(b, j), bd) == b') : b == b") if 0 else None
# e contracted: read bd after j as a map k1 with e1 : k1 == id by con
kk="tr(tr(sy(asE(j, bd, j')), wr(e, j')), nn)"
s1=Lk(1).replace("m1","comp(bd, j')").replace("q1",kk).replace("x1","j1")
A(f"coh gz4 (v t d t2 d2 x : *) (b : v -> t) (j : t -> d) (bd : d -> t2) (k : t -> t2) (e : comp(j, bd) == k) (j' : t2 -> d2) (j1 : t -> d2) (nn : comp(k, j') == j1) (u : d2 -> x) (z1 : t2 -> x) (v1 : comp(j', u) == z1) (z1' : t -> x) (v1' : comp(j1, u) == z1') (b' : v -> t2) (o : comp(comp(b, j), bd) == b') : tr(sy({s1.replace('v1','v1'+chr(39))}), tr(wr(tr(sy(asE(comp(b, j), bd, j')), wr(o, j')), u), tr(asE(b', j', u), wl(b', v1)))) == tr(wl(b, tr(sy(v1'), tr(wr(sy(nn), u), tr(asE(k, j', u), wl(k, v1))))), tr(sy(asE(b, k, z1)), wr(tr(tr(wl(b, sy(e)), sy(asE(b, j, bd))), o), z1)))")
A("coh gz5 (t d x : *) (j1 : t -> d) (u : d -> x) (z1 : t -> x) (v1 : comp(j1, u) == z1) : tr(sy(v1), tr(wr(sy(luE(j1)), u), tr(asE(id(t), j1, u), wl(id(t), v1)))) == sy(luE(z1))")
A("con gz6a (v t x : *) (b : v -> t) (z1 : t -> x) (z1' : t -> x) (y : v -> x) (R : comp(b, z1') == y) (m m' : z1 == z1') (h : m == m') : tr(wl(b, m), R) == tr(wl(b, m'), R) := rf3(tr(wl(b, m), R))")
A("con gz6b (v t x : *) (z1 : t -> x) (b b' : v -> t) (y : v -> x) (m : y == comp(b, z1)) (l l' : b == b') (h : l == l') : tr(m, wr(l, z1)) == tr(m, wr(l', z1)) := rf3(tr(m, wr(l, z1)))")
A("coh gz6c (x y : *) (p q r s : x -> y) (a : p == q) (b : q == r) (c : r == s) : tr(a, tr(b, c)) == tr(tr(a, b), c)")
A("coh gz6d (x y : *) (p q r s : x -> y) (a : p == q) (b : q == r) (c : r == s) : tr(tr(a, b), c) == tr(a, tr(b, c))")
A("coh gz7 (v t x : *) (b : v -> t) (z1 : t -> x) : tr(wl(b, sy(luE(z1))), tr(sy(asE(b, id(t), z1)), wr(ruE(b), z1))) == refl(comp(b, z1))")
e=f"eqT(T0, comp(j0, bang({D})), id(T0))"; q1=f"tr(tr(sy(asE(j0, bang({D}), j1)), wr({e}, j1)), luE(j1))"
b="bang(V)"; n=f"comp({b}, j0)"; o=f"eqT(V, comp({n}, bang({D})), {b})"
F=lambda s,k,m,q,x,v: s.replace("b",b).replace("u)","U_)")
def LL(k,m,q,x,v): return f"tr(wr(tr(asE({b}, j0, {m}), wl({b}, {q})), {U}), tr(asE({b}, {x}, {U}), wl({b}, {v})))"
L0=LL(0,f"id({D})","ruE(j0)","j0",v0); L1=LL(1,f"comp(bang({D}), j1)",q1,"j1",v1)
en=f"dE({xa}, V, {n})"
lp=f"tr(tr(wl({b}, sy({e})), sy(asE({b}, j0, bang({D})))), {o})"
A(f"let gd0 {Xa} (V : *) : gd({xa}, V, {n}) == cj_94(tr(wl({b}, sy({v0})), sy(asE({b}, j0, {U}))), refl(comp({b}, z1)), whiskL({b}, a)) := tr2_94(gz1(nu1_281, ruE(j0), {q1}, {v0}, {v1}, wr(ruE({n}), {U}), {en}), tr2_94(gz2(tr(sy({L0}), wr(ruE({n}), {U})), tr(sy({L1}), {en}), tr2_94(gz2a({v0}, {v1}, ONE(cj_94(ruE(j0), {q1}, whiskL(j0, nu1_281)), jy)), vy_94(T0, {xa}))), cjc_94(whiskL({b}, a), gz3({b}, {v0}), "
 f"tr3(gz4({e}, luE(j1), {v1}, {v1}, {o}), tr3(gz6a(tr(sy(asE({b}, id(T0), z1)), wr({lp}, z1)), gz5({v1})), tr3(gz6c(wl({b}, sy(luE(z1))), sy(asE({b}, id(T0), z1)), wr({lp}, z1)), tr3(gz6b(tr(wl({b}, sy(luE(z1))), sy(asE({b}, id(T0), z1))), keT(V, comp({b}, id(T0)), {b}, {lp}, ruE({b}))), tr3(gz6d(wl({b}, sy(luE(z1))), sy(asE({b}, id(T0), z1)), wr(ruE({b}), z1)), gz7({b}, z1)))))))))")
# naturality
A("coh hN0 (V W D D' X : *) (h : V -> W) (d : W -> D) (m0 m1 : D -> D') (n : m0 ->[0] m1) (u : D' -> X) (w0 w1 : W -> X) (P : comp(comp(d, m0), u) == w0) (E : comp(comp(d, m1), u) == w1) (d' : V -> D) (r : comp(h, d) == d') (y0 y1 : V -> X) (p : comp(h, w0) == y0) (e : comp(h, w1) == y1) : cj_94(p, e, whiskL(h, cj_94(P, E, whiskR(whiskL(d, n), u)))) == cj_94(hh0(r, m0, u, P, p), hh0(r, m1, u, E, e), whiskR(whiskL(d', n), u))")
L.insert(-1,"let hh0 {V W D D' X : *} {h : V -> W} {d : W -> D} {d' : V -> D} (r : comp(h, d) == d') (m : D -> D') (u : D' -> X) {w : W -> X} (P : comp(comp(d, m), u) == w) {y : V -> X} (p : comp(h, w) == y) : comp(comp(d', m), u) == y := tr(wr(sy(EP(r, m)), u), tr(asE(h, comp(d, m), u), tr(wl(h, P), p)))")
A("coh hN1 (V W D X : *) (h : V -> W) (d : W -> D) (d' : V -> D) (r : comp(h, d) == d') (u : D -> X) : hh0(r, id(D), u, wr(ruE(d), u), EP(r, u)) == wr(ruE(d'), u)")
A("coh hN2 (V W D T D' X : *) (h : V -> W) (d : W -> D) (d' : V -> D) (r : comp(h, d) == d') (bd : D -> T) (b : W -> T) (o : comp(d, bd) == b) (j : T -> D') (u : D' -> X) (z : T -> X) (v : comp(j, u) == z) (b' : V -> T) (t : comp(h, b) == b') : hh0(r, comp(bd, j), u, tr(wr(EP(o, j), u), tr(asE(b, j, u), wl(b, v))), EP(t, z)) == tr(wr(EP(tr(sy(EP(r, bd)), tr(wl(h, o), t)), j), u), tr(asE(b', j, u), wl(b', v)))")
A("con hN3 (V D T D' X : *) (d' : V -> D) (bd : D -> T) (j : T -> D') (u : D' -> X) (b' : V -> T) (y : V -> X) (k : comp(comp(b', j), u) == y) (o o' : comp(d', bd) == b') (e : o == o') : tr(wr(EP(o, j), u), k) == tr(wr(EP(o', j), u), k) := rf3(tr(wr(EP(o, j), u), k))")
oo=lambda V,d: f"eqT({V}, comp({d}, bang({D})), bang({V}))"
t="eqT(V, comp(h, bang(W)), bang(V))"; oc=f"tr(sy(EP(r, bang({D}))), tr(wl(h, {oo('W','d')}), {t}))"
A(f"let gdn {Xa} (V W : *) (h : V -> W) (d : W -> {D}) (d' : V -> {D}) (r : comp(h, d) == d') : cj_94(EP(r, {U}), EP({t}, z1), whiskL(h, gd({xa}, W, d))) == gd({xa}, V, d') := tr2_94(hN0(nu1_281, wr(ruE(d), {U}), dE({xa}, W, d), r, EP(r, {U}), EP({t}, z1)), cjc_94(whiskR(whiskL(d', nu1_281), {U}), hN1(r, {U}), tr3(hN2(r, {oo('W','d')}, {v1}, {t}), hN3(tr(asE(bang(V), j1, {U}), wl(bang(V), {v1})), keT(V, comp(d', bang({D})), bang(V), {oc}, {oo('V',chr(100)+chr(39))})))))")
own.write([l for l in L if l],282)
