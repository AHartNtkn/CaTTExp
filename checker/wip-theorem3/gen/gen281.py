# the route 0 -> d -> 1 in the free arrow (new vignette, imported by 272)
import sys;sys.path.insert(0,'/mnt/project-files/checker-branches');import own,re
L=[];A=L.append
A('import "173-the-free-arrow-has-one-arrow.ktt"')
T="TT_156";p0="p0_156";p1="p1_156";ps="ps_173";ph="ph_171";D="D_96"
am=lambda k: f"am{k}({D}, j0, j1, jy)"
o=f"eqT({D}, comp({ps}, bang({T})), bang({D}))"
C=lambda k,p: f"tr(wr(EP({o}, {p}), {ph}), tr(asE(bang({D}), {p}, {ph}), wl(bang({D}), {am(k)})))"
C0=C(0,p0);C1=C(1,p1)
R=f"tr(wr(ruE({ps}), {ph}), rti)"
A(f"let mu0 : comp(bang({D}), j0) ->[0] id({D}) := cj_94({C0}, {R}, whiskR(whiskL({ps}, MM), {ph}))")
A(f"let nu1 : id({D}) ->[0] comp(bang({D}), j1) := cj_94({R}, {C1}, whiskR(whiskL({ps}, NP), {ph}))")
A("coh mn1 (d t e : *) (s : d -> t) (r : t -> e) (a b c : t -> t) (M : a ->[0] b) (N : b ->[0] c) (x y z : d -> e) (X : comp(comp(s, a), r) == x) (Y : comp(comp(s, b), r) == y) (Z : comp(comp(s, c), r) == z) : vcomp(cj_94(X, Y, whiskR(whiskL(s, M), r)), cj_94(Y, Z, whiskR(whiskL(s, N), r))) == cj_94(X, Z, whiskR(whiskL(s, vcomp(M, N)), r))".replace("(a b c : t -> t)","(u : *) (a b c : t -> u)").replace("(d t e : *) (s : d -> t) (r : t -> e) (u : *)","(d t u e : *) (s : d -> t) (r : u -> e)"))
A("con mn2 (d t u e : *) (s : d -> t) (r : u -> e) (a c : t -> u) (x z : d -> e) (X : comp(comp(s, a), r) == x) (Z : comp(comp(s, c), r) == z) (M N : a ->[0] c) (h : M == N) : cj_94(X, Z, whiskR(whiskL(s, M), r)) == cj_94(X, Z, whiskR(whiskL(s, N), r)) := rf2_94(cj_94(X, Z, whiskR(whiskL(s, M), r)))")
A("coh mn3 (d t k u e : *) (s : d -> t) (r : u -> e) (b : t -> k) (b' : d -> k) (o : comp(s, b) == b') (p q : k -> u) (w : p ->[0] q) (p' q' : k -> e) (P : comp(p, r) == p') (Q : comp(q, r) == q') : cj_94(tr(wr(EP(o, p), r), tr(asE(b', p, r), wl(b', P))), tr(wr(EP(o, q), r), tr(asE(b', q, r), wl(b', Q))), whiskR(whiskL(s, whiskL(b, w)), r)) == whiskL(b', cj_94(P, Q, whiskR(w, r)))")
A("con mn4 (d k e : *) (b : d -> k) (p q : k -> e) (M N : p ->[0] q) (h : M == N) : whiskL(b, M) == whiskL(b, N) := rf2_94(whiskL(b, M))")
A(f"let munu : vcomp(mu0, nu1) == whiskL(bang({D}), jy) := tr2_94(mn1(MM, NP, {C0}, {R}, {C1}), tr2_94(mn2({C0}, {C1}, MNP), tr2_94(mn3({o}, pp, {am(0)}, {am(1)}), mn4(bang({D}), ami({D}, j0, j1, jy)))))")
# values at the two ends
A("coh mn5 (x y : *) (a b c d : x -> y) (P : a == b) (Q : c == d) (M : a ->[0] c) : M == cj_94(sy(P), sy(Q), cj_94(P, Q, M))")
A("con mn6 (x y : *) (f g c : x -> y) (P : f == c) (Q : g == c) (M : c ->[0] c) (h : M == id0(c)) : cj_94(sy(P), sy(Q), M) == cj_94(sy(P), sy(Q), id0(c)) := rf2_94(cj_94(sy(P), sy(Q), M))".replace("(P : f == c) (Q : g == c) (M : c ->[0] c) (h : M == id0(c)) : cj_94(sy(P), sy(Q), M) == cj_94(sy(P), sy(Q), id0(c))","(P : f == c) (Q : g == c) (M N : c ->[0] c) (h : M == N) : cj_94(sy(P), sy(Q), M) == cj_94(sy(P), sy(Q), N)"))
A("coh mn7 (x y : *) (f g c : x -> y) (P : f == c) (Q : g == c) : cj_94(sy(P), sy(Q), id0(c)) == ab0(tr(P, sy(Q)))")
A(f"let mm0 : whiskL({p0}, MM) == ab0(tr(cs0({T}, {p0}), sy(ruE({p0})))) := tr2_94(mn5(cs0({T}, {p0}), ruE({p0}), whiskL({p0}, MM)), tr2_94(mn6(cs0({T}, {p0}), ruE({p0}), Mv0), mn7(cs0({T}, {p0}), ruE({p0}))))")
A(f"let nn1 : whiskL({p1}, NP) == ab0(tr(ruE({p1}), sy(cs1'({T}, {p1})))) := tr2_94(mn5(ruE({p1}), cs1'({T}, {p1}), whiskL({p1}, NP)), tr2_94(mn6(ruE({p1}), cs1'({T}, {p1}), NP1), mn7(ruE({p1}), cs1'({T}, {p1}))))")
# at a constant map v -> k -> d, with (n;s) == (b;p)
A("coh mn8 (v k d t u e : *) (b : v -> k) (n : k -> d) (s : d -> t) (r : u -> e) (p : k -> t) (q : comp(n, s) == p) (a c : t -> u) (M : a ->[0] c) (x z : d -> e) (X : comp(comp(s, a), r) == x) (Z : comp(comp(s, c), r) == z) : whiskL(comp(b, n), cj_94(X, Z, whiskR(whiskL(s, M), r))) == cj_94(mk8(b, r, q, a, X), mk8(b, r, q, c, Z), whiskR(whiskL(b, whiskL(p, M)), r))")
L.insert(-1,"let mk8 {v k d t u e : *} (b : v -> k) {n : k -> d} {s : d -> t} (r : u -> e) {p : k -> t} (q : comp(n, s) == p) (a : t -> u) {x : d -> e} (X : comp(comp(s, a), r) == x) : comp(comp(b, comp(p, a)), r) == comp(comp(b, n), x) := tr(wr(wl(b, sy(EP(q, a))), r), tr(asE(b, comp(n, comp(s, a)), r), tr(wl(b, tr(asE(n, comp(s, a), r), wl(n, X))), sy(asE(b, n, x)))))")
A("con mn9 (v k u e : *) (b : v -> k) (r : u -> e) (a c : k -> u) (x z : v -> e) (X : comp(comp(b, a), r) == x) (Z : comp(comp(b, c), r) == z) (M N : a ->[0] c) (h : M == N) : cj_94(X, Z, whiskR(whiskL(b, M), r)) == cj_94(X, Z, whiskR(whiskL(b, N), r)) := rf2_94(cj_94(X, Z, whiskR(whiskL(b, M), r)))")
A("coh mna (v k u e : *) (b : v -> k) (r : u -> e) (a c : k -> u) (o : a == c) (x z : v -> e) (X : comp(comp(b, a), r) == x) (Z : comp(comp(b, c), r) == z) : cj_94(X, Z, whiskR(whiskL(b, ab0(o)), r)) == ab0(tr(sy(X), tr(wr(wl(b, o), r), Z)))")
v=lambda k: f"v{k}_94(T0, {T}, {p0}, {p1}, pp)"
def at(nm,k,p,j,M,mm,a,c,XX,ZZ,o):
    X=f"mk8(bang(V), {ph}, {v(k)}, {a}, {XX})"; Z=f"mk8(bang(V), {ph}, {v(k)}, {c}, {ZZ})"
    A(f"let {nm} (V : *) : whiskL(comp(bang(V), {j}), {'mu0' if k==0 else 'nu1'}) == ab0(tr(sy({X}), tr(wr(wl(bang(V), {o}), {ph}), {Z}))) := tr2_94(mn8(bang(V), {v(k)}, {M}, {XX}, {ZZ}), tr2_94(mn9({X}, {Z}, {mm}), mna({o}, {X}, {Z})))")
at("mu00",0,p0,"j0","MM","mm0",f"bT({T}, {p0})",f"id({T})",C0,R,f"tr(cs0({T}, {p0}), sy(ruE({p0})))")
at("nu11",1,p1,"j1","NP","nn1",f"id({T})",f"bT({T}, {p1})",R,C1,f"tr(ruE({p1}), sy(cs1'({T}, {p1})))")
own.write([l for l in L if l],281)
