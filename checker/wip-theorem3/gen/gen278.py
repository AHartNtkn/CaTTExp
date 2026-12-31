import sys;sys.path.insert(0,'/mnt/project-files/checker-branches');import own,re
L=[];A=L.append
A('import "277-the-degree-on-a-comma.ktt"')
B="(B C : *) (i : B -> C)"; b="B, C, i"
KE=f"kE({b})";KY=f"kY({b})";KP=f"kp_K({b})";U=f"kU({b})";M0=f"km0({b})";F=f"El(KG({b}); F)";OL=f"ool({b})"
D="D_96"; dD=f"comp(bang({D}), j0)"; aB="comp(bang(B), j0)"
PBk=f"{KE}, {D}, {KY}, {KP}, {U}"
A(f"let xi (B V : *) (z : V -> B) (d : V -> {D}) : comp(z, {aB}) == comp(d, {dD}) := tr(EP(eqT(V, comp(z, bang(B)), comp(d, bang({D}))), j0), asE(d, bang({D}), j0))")
X1=lambda V,z,d: f"tr(asE({z}, {M0}, {KP}), tr(wl({z}, {OL}), tr(sy(asE({z}, {aB}, {U})), wr(xi(B, {V}, {z}, {d}), {U}))))"
A(f"let gA {B} (V : *) (z : V -> B) (d : V -> {D}) : comp(comp(z, {M0}), {KP}) ->[0] comp(d, {U}) := cj_94(sy({X1('V','z','d')}), wr(ruE(d), {U}), whiskR(whiskL(d, mnn), {U}))")
DCb=f"DC(B, {D})"; kx=f"kx_275(B, {D})"; ky=f"ky_275(B, {D})"
A(f"let GG {B} : {DCb} -> kK({b}) := pkt({KY}, {F}, {D}, {U}, {DCb}, comp({kx}, {M0}), {ky}, gA({b}, {DCb}, {kx}, {ky}))")
A(f"let GGq {B} : comp(GG({b}), oq({b})) == {ky} := pkb({PBk}, {DCb}, TR({KY}, {F}, {DCb}, comp({kx}, {M0}), comp({ky}, {U}), gA({b}, {DCb}, {kx}, {ky})), {ky}, TRo({KY}, {F}, {DCb}, comp({kx}, {M0}), comp({ky}, {U}), gA({b}, {DCb}, {kx}, {ky})))")
A("coh t1 (v w d n x : *) (h : v -> w) (d' : w -> d) (d1 : v -> d) (q : comp(h, d') == d1) (m0 m1 : d -> n) (M : m0 ->[0] m1) (u : n -> x) (e0 : w -> x) (X : comp(comp(d', m0), u) == e0) (e1 : v -> x) (E : comp(h, e0) == e1) (y1 : w -> x) (Y : comp(comp(d', m1), u) == y1) (y2 : v -> x) (Q : comp(h, y1) == y2) : cj_94(E, Q, whiskL(h, cj_94(X, Y, whiskR(whiskL(d', M), u)))) == cj_94(tr(sy(EP(EP(q, m0), u)), tr(wl(h, X), E)), tr(sy(EP(EP(q, m1), u)), tr(wl(h, Y), Q)), whiskR(whiskL(d1, M), u))")
A("coh t4 (v w b e x : *) (h : v -> w) (z' : w -> b) (z : v -> b) (q : comp(h, z') == z) (m : b -> e) (p : e -> x) (g : b -> x) (c : comp(m, p) == g) (f0 : w -> x) (T : comp(z', g) == f0) (f1 : v -> x) (F0 : comp(h, f0) == f1) (k : v -> x) (K : f1 == k) : tr(sy(tr(sy(F0), tr(wl(h, sy(tr(asE(z', m, p), tr(wl(z', c), T)))), EP(EP(q, m), p)))), K) == tr(asE(z, m, p), tr(wl(z, c), tr(sy(EP(q, g)), tr(wl(h, T), tr(F0, K)))))")
A("coh t5a (v w b d x : *) (h : v -> w) (z' : w -> b) (z : v -> b) (q : comp(h, z') == z) (a : b -> d) (u : d -> x) (n0' : w -> d) (xi : comp(z', a) == n0') (n0 : v -> d) (J0 : comp(h, n0') == n0) : tr(sy(EP(q, comp(a, u))), tr(wl(h, tr(sy(asE(z', a, u)), wr(xi, u))), EP(J0, u))) == tr(sy(asE(z, a, u)), wr(tr(sy(EP(q, a)), tr(wl(h, xi), J0)), u))")
A("coh t5b (v w d x : *) (h : v -> w) (u : d -> x) (n1' : w -> d) (n1 : v -> d) (J1 : comp(h, n1') == n1) (d2 : w -> d) (r : n1' == d2) (dd : v -> d) (q2 : comp(h, d2) == dd) : tr(sy(EP(J1, u)), tr(wl(h, wr(r, u)), EP(q2, u))) == wr(tr(sy(J1), tr(wl(h, r), q2)), u)")
A("coh t5c (v d x : *) (u : d -> x) (s0 : v -> x) (a b c e : v -> d) (s : s0 == comp(a, u)) (f : a == b) (g : b == c) (k : c == e) : tr(tr(s, wr(f, u)), tr(wr(g, u), wr(k, u))) == tr(s, wr(tr(f, tr(g, k)), u))")
A("coh t5d (x y : *) (a b c d e f : x -> y) (p : a == b) (q : b == c) (r : c == d) (s : d == e) (t : e == f) : tr(p, tr(q, tr(r, tr(s, t)))) == tr(tr(p, tr(q, r)), tr(s, t))")
A("con t5e (x y : *) (a b c d : x -> y) (s : b == c) (l : a == b) (r r' : c == d) (e : r == r') : tr(l, tr(s, r)) == tr(l, tr(s, r')) := rf3(tr(l, tr(s, r)))")
A("con t5f (x y : *) (a b c : x -> y) (r : b == c) (l l' : a == b) (e : l == l') : tr(l, r) == tr(l', r) := rf3(tr(l, r))")
def t5(q,u,xi,J0,om,J1,r,q2,h,a,zz):
    l=f"tr(sy(EP({q}, comp({a}, {u}))), tr(wl({h}, tr(sy(asE({zz}, {a}, {u})), wr({xi}, {u}))), EP({J0}, {u})))"
    R=f"tr(sy(EP({J1}, {u})), tr(wl({h}, wr({r}, {u})), EP({q2}, {u})))"
    p1=f"tr(sy(EP({q}, {a})), tr(wl({h}, {xi}), {J0}))"; p2=f"tr(sy({J1}), tr(wl({h}, {r}), {q2}))"
    s=f"sy(asE(z, {a}, {u}))"
    return f"tr3(t5d(sy(EP({q}, comp({a}, {u}))), wl({h}, tr(sy(asE({zz}, {a}, {u})), wr({xi}, {u}))), EP({J0}, {u}), wr({om}, {u}), {R}), tr3(t5f(tr(wr({om}, {u}), {R}), t5a({q}, {u}, {xi}, {J0})), tr3(t5e(wr({om}, {u}), tr({s}, wr({p1}, {u})), t5b({u}, {J1}, {r}, {q2})), t5c({s}, {p1}, {om}, {p2}))))"
bj="comp(bang(V), j0)"
OZ=f"cpt(z, {M0}, {OL}, EP(EP(eqT(V, comp(z, bang(B)), bang(V)), j0), {U}))"
hz=f"kp2(B, {D}, V, z, {bj})"
A(f"con t6 (x y w z : *) (g : x -> y) (u : y -> w) (a b : x -> y) (l : comp(a, u) == comp(a, u)) (r r' : a == b) (e : r == r') : tr(l, wr(r, u)) == tr(l, wr(r', u)) := rf3(tr(l, wr(r, u)))") if 0 else None
A("con t6 (x y w : *) (u : y -> w) (a b : x -> y) (s : x -> w) (l : s == comp(a, u)) (r r' : a == b) (e : r == r') : tr(l, wr(r, u)) == tr(l, wr(r', u)) := rf3(tr(l, wr(r, u)))")
kpX=f"kpx(B, {D}, V, z, {bj})"; kpY=f"kpy(B, {D}, V, z, {bj})"
om=f"tr(sy(sy(asE(bang(V), j0, comp(bang(D_96), j0)))), tr(wl(bang(V), tr(sy(sy(okE0(D_96, j0))), sy(ruE(j0)))), sy(asE(bang(V), j0, id(D_96)))))"
X=X1(DCb,kx,ky)
P_=f"tr(sy(EP(EP({kpY}, {dD}), {U})), tr(wl({hz}, sy({X})), EP(EP({kpX}, {M0}), {KP})))"
Q_=f"tr(sy(EP(EP({kpY}, id({D})), {U})), tr(wl({hz}, wr(ruE({ky}), {U})), EP({kpY}, {U})))"
Xi=f"tr(tr(sy(EP({kpX}, {aB})), tr(wl({hz}, xi(B, {DCb}, {kx}, {ky})), EP({kpY}, {dD}))), tr({om}, tr(sy(EP({kpY}, id({D}))), tr(wl({hz}, ruE({ky})), {kpY}))))"
rr=f"EP(eqT(V, comp(z, bang(B)), bang(V)), j0)"
A(f"let gS {B} (V : *) (z : V -> B) : mfw(EP({kpX}, {M0}), {kpY}, gA({b}, {DCb}, {kx}, {ky})) == ab0({OZ}) := tr2_94(t1({kpY}, mnn, sy({X}), EP(EP({kpX}, {M0}), {KP}), wr(ruE({ky}), {U}), EP({kpY}, {U})), tr2_94(l3_277({P_}, {Q_}, oaM(V)), tr2_94(i1_277({om}, {P_}, {Q_}), i2(tr3(t4({kpX}, {OL}, tr(sy(asE({kx}, {aB}, {U})), wr(xi(B, {DCb}, {kx}, {ky}), {U})), EP(EP({kpY}, {dD}), {U}), tr(wr({om}, {U}), {Q_})), t7({OL}, tr3({t5(kpX,U,f'xi(B, {DCb}, {kx}, {ky})',f'EP({kpY}, {dD})',om,f'EP({kpY}, id({D}))',f'ruE({ky})',kpY,hz,aB,kx)}, t6(sy(asE(z, {aB}, {U})), lo(V, comp(z, {aB}), {Xi}, {rr})))))))))")
L.insert(-1,"con t7 (v b e x : *) (z : v -> b) (m : b -> e) (p : e -> x) (g : b -> x) (c : comp(m, p) == g) (k : v -> x) (r r' : comp(z, g) == k) (e' : r == r') : tr(asE(z, m, p), tr(wl(z, c), r)) == tr(asE(z, m, p), tr(wl(z, c), r')) := rf3(tr(asE(z, m, p), tr(wl(z, c), r)))")
# a transport along a cell
A(f"let pktc (X : *) (F : Fib(X; before)) (W : *) (x : W -> X) (V : *) (e : V -> F.E) (q : V -> W) (o : comp(e, F.p) == comp(q, x)) : pkt(X, F, W, x, V, e, q, ab0(o)) == pk(F.E, W, X, F.p, x, V, e, q, o) := pkE(F.E, W, X, F.p, x, V, q, e, o, TR(X, F, V, e, comp(q, x), ab0(o)), ZTs(X, F, V, e, comp(q, x), o), TRo(X, F, V, e, comp(q, x), ab0(o)), ZTsx(X, F, V, e, comp(q, x), o))")
A(f"let GG0 {B} (V : *) (z : V -> B) : comp({hz}, GG({b})) == comp(z, ol({b})) := tr(ptn({KY}, {F}, {D}, {U}, V, comp(z, {M0}), {bj}, ab0({OZ}), {DCb}, {hz}, comp({kx}, {M0}), {ky}, gA({b}, {DCb}, {kx}, {ky}), EP({kpX}, {M0}), {kpY}, gS({b}, V, z)), tr(pktc({KY}, {F}, {D}, {U}, V, comp(z, {M0}), {bj}, {OZ}), sy(pkn({PBk}, V, B, z, {M0}, {aB}, {OL}, comp(z, {M0}), {bj}, {OZ}, refl(comp(z, {M0})), {rr}, zpf({OL}, EP({rr}, {U}))))))")
# points of K over the end 1
v1=f"v1_94(T0, {KY}, ky0({b}), ky1({b}), kya({b}))"
FB=f"{KE}, T0, {KY}, {KP}, ky1({b})"
A(f"let ewo {B} : comp(pe({FB}), {KP}) == comp(comp(pb({FB}), j1), {U}) := tr(po({FB}), sy(tr(asE(pb({FB}), j1, {U}), wl(pb({FB}), {v1}))))")
A(f"let ewi {B} : PB({FB}) -> kK({b}) := pk({PBk}, PB({FB}), pe({FB}), comp(pb({FB}), j1), ewo({b}))")
A("coh ew1 (v k e d x t : *) (h : v -> k) (pe0 : k -> e) (p : e -> x) (pd : k -> d) (u : d -> x) (f : comp(pe0, p) == comp(pd, u)) (b1 : v -> t) (z : t -> d) (m : comp(h, pd) == comp(b1, z)) (y : t -> x) (vv : comp(z, u) == y) (P : *) (g : v -> P) (qe : P -> e) (qb : P -> t) (F : comp(qe, p) == comp(qb, y)) : m == m") if 0 else None
ku=f"comp(k, pe({PBk}))"; kd=f"comp(k, oq({b}))"
wo=f"tr(EP(refl({ku}), {KP}), tr(wl(k, po({PBk})), tr(sy(EP(refl({kd}), {U})), tr(wr(m, {U}), tr(asE(bang(V), j1, {U}), wl(bang(V), {v1}))))))"
wo=wo.replace("tr(EP(refl(","tr(sy(EP(refl(",1).replace(f"), {KP}), tr(wl(k",f"), {KP})), tr(wl(k",1).replace(f"tr(sy(EP(refl({kd}), {U})), tr(wr",f"tr(EP(refl({kd}), {U}), tr(wr")
K0=f"(V : *) (k : V -> kK({b})) (m : comp(k, oq({b})) == comp(bang(V), j1))"
A(f"let ewg {B} {K0} : V -> PB({FB}) := pk({FB}, V, {ku}, bang(V), {wo})")
gk=f"ewg({b}, V, k, m)"
qe=f"pke({FB}, V, {ku}, bang(V), {wo})"; qb=f"pkb({FB}, V, {ku}, bang(V), {wo})"
rb=f"tr(EP({qb}, j1), sy(m))"
# pfw(qe, rb, ewo) == pfw(refl, refl, po)
A("coh ew2 (v P e x : *) (g : v -> P) (qe : P -> e) (e1 : v -> e) (q : comp(g, qe) == e1) (p : e -> x) (t : *) (qb : P -> t) (b1 : v -> t) (r : comp(g, qb) == b1) (z : t -> x) (f : comp(qe, p) == comp(qb, z)) : cje(EP(q, p), EP(r, z), wl(g, f)) == cje(EP(q, p), EP(r, z), wl(g, f))") if 0 else None
A("coh ew3a (v P x : *) (g : v -> P) (a b c : P -> x) (f : a == b) (k : b == c) (a1 b1 c1 : v -> x) (Q : comp(g, a) == a1) (R : comp(g, b) == b1) (S : comp(g, c) == c1) : cje(Q, S, wl(g, tr(f, k))) == tr(cje(Q, R, wl(g, f)), cje(R, S, wl(g, k)))")
A("coh ew3b (v P x : *) (g : v -> P) (b c : P -> x) (f : c == b) (b1 c1 : v -> x) (R : comp(g, b) == b1) (S : comp(g, c) == c1) : cje(R, S, wl(g, sy(f))) == sy(cje(S, R, wl(g, f)))")
A("con ew3c (x y : *) (a b c : x -> y) (l : a == b) (n n' : b == c) (e : n == n') : tr(l, n) == tr(l, n') := rf3(tr(l, n))")
A("coh ew4 (v P t d x : *) (g : v -> P) (qb : P -> t) (b1 : v -> t) (r : comp(g, qb) == b1) (z : t -> d) (d1 : v -> d) (m : d1 == comp(b1, z)) (u : d -> x) (y : t -> x) (vv : comp(z, u) == y) : cje(EP(tr(EP(r, z), sy(m)), u), EP(r, y), wl(g, tr(asE(qb, z, u), wl(qb, vv)))) == tr(wr(m, u), tr(asE(b1, z, u), wl(b1, vv)))")
A("coh ew5 (x y : *) (a a1 b b1 c : x -> y) (E1 : a1 == a) (f : a1 == b1) (E2 : b1 == b) (n : b == c) : tr(tr(sy(E1), tr(f, tr(E2, n))), sy(n)) == cje(E1, E2, f)")
A("con ew6 (x y : *) (a b c : x -> y) (l : a == b) (n : c == b) (l' : a == b) (e : l == l') : tr(l, sy(n)) == tr(l', sy(n)) := rf3(tr(l, sy(n)))")
A("con ew7 (x y : *) (a b c : x -> y) (l : a == b) (n n' : c == b) (e : n == n') : tr(l, sy(n)) == tr(l, sy(n')) := rf3(tr(l, sy(n)))")
nn=f"tr(wr(m, {U}), tr(asE(bang(V), j1, {U}), wl(bang(V), {v1})))"
ld=f"tr(asE(pb({FB}), j1, {U}), wl(pb({FB}), {v1}))"
y1=f"ky1({b})"
c1=f"cje(EP({qe}, {KP}), EP({qb}, {y1}), wl({gk}, po({FB})))"; c2=f"cje(EP({rb}, {U}), EP({qb}, {y1}), wl({gk}, {ld}))"
A(f"let ews {B} {K0} : pfw({qe}, {rb}, ewo({b})) == pfw(refl({ku}), refl({kd}), po({PBk})) := tr3(tr3(ew3a(po({FB}), sy({ld}), EP({qe}, {KP}), EP({qb}, {y1}), EP({rb}, {U})), ew3c({c1}, ew3b({ld}, EP({qb}, {y1}), EP({rb}, {U})))), tr3(ew6({c2}, pko({FB}, V, {ku}, bang(V), {wo})), tr3(ew7({wo}, ew4({qb}, m, {v1})), ew5(EP(refl({ku}), {KP}), wl(k, po({PBk})), EP(refl({kd}), {U}), {nn}))))")
A(f"let ewk {B} {K0} : comp({gk}, ewi({b})) == k := tr(pkn({PBk}, V, PB({FB}), {gk}, pe({FB}), comp(pb({FB}), j1), ewo({b}), {ku}, {kd}, pfw(refl({ku}), refl({kd}), po({PBk})), {qe}, {rb}, ews({b}, V, k, m)), pku({PBk}, V, {ku}, {kd}, pfw(refl({ku}), refl({kd}), po({PBk})), k, refl({ku}), refl({kd}), rf3(pfw(refl({ku}), refl({kd}), po({PBk})))))")
T="TWO, T0, bang(TWO)"
A(f"coh bkf (V A Q : *) (u : V -> Q) (i : A == Q) : comp(comp(u, back(i)), abs(i)) == u")
FT=FB.replace(b,T)
A(f"let ewT (V : *) (g g' : V -> PB({FT})) : g == g' := tr(sy(bkf(g, ki1({T}))), tr(wr(eqT(V, comp(g, back(ki1({T}))), comp(g', back(ki1({T})))), abs(ki1({T}))), bkf(g', ki1({T}))))")
A(f"let ewu (V : *) (k k' : V -> kK({T})) (m : comp(k, oq({T})) == comp(bang(V), j1)) (m' : comp(k', oq({T})) == comp(bang(V), j1)) : k == k' := tr(sy(ewk({T}, V, k, m)), tr(wr(ewT(V, ewg({T}, V, k, m), ewg({T}, V, k', m')), ewi({T})), ewk({T}, V, k', m')))")
# a point of Two whose image in D is 0 is 0
A("let tu : TWO -> D_96 := cs(T0, D_96, j0, j1)")
kk=lambda th: f"kp2(TWO, D_96, TWO, {th}, tu)"
g=lambda th: f"comp({kk(th)}, GG({T}))"
A(f"let dgu (V : *) (d : V -> TWO) (th : TWO -> TWO) (e : V -> D_96) (c : comp(d, tu) == e) : comp(d, {g('th')}) == comp(kp2(TWO, D_96, V, comp(d, th), e), GG({T})) := tr(sy(asE(d, {kk('th')}, GG({T}))), wr(sy(kpu(TWO, D_96, V, comp(d, th), e, comp(d, {kk('th')}), cpt(d, {kk('th')}, kpx(TWO, D_96, TWO, th, tu), refl(comp(d, th))), cpt(d, {kk('th')}, kpy(TWO, D_96, TWO, th, tu), c))), GG({T})))")
con="comp(bang(TWO), tw0)"
A(f"let dgt (V : *) (d : V -> TWO) : comp(d, {con}) == comp(bang(V), tw0) := EP(eqT(V, comp(d, bang(TWO)), bang(V)), tw0)")
A("con kpc (B V : *) (z z' : V -> B) (e : z == z') : z == z' := refl(z)") if 0 else None
j=lambda th,z: f"tr(dgu(T0, tw0, {th}, j0, cs0(T0, D_96, j0, j1)), wr(kpu(TWO, D_96, T0, comp(tw0, {th}), j0, kp2(TWO, D_96, T0, tw0, j0), tr(kpx(TWO, D_96, T0, tw0, j0), sy({z})), kpy(TWO, D_96, T0, tw0, j0)), GG({T})))"
z0=f"tr(dgt(T0, tw0), tr(wr(eqT(T0, bang(T0), id(T0)), tw0), luE(tw0)))"
def e1(th): return f"tr(cpt(tw1, {g(th)}, tr(cpt({kk(th)}, GG({T}), GGq({T}), kpy(TWO, D_96, TWO, {th}, tu)), refl(tu)), cs1(T0, D_96, j0, j1)), sy(tr(wr(eqT(T0, bang(T0), id(T0)), j1), luE(j1))))"
A(f"let dgE : {g('id(TWO)')} == {g(con)} := cse(T0, kK({T}), {g('id(TWO)')}, {g(con)}, tr({j('id(TWO)','ruE(tw0)')}, sy({j(con,z0)})), ewu(T0, comp(tw1, {g('id(TWO)')}), comp(tw1, {g(con)}), {e1('id(TWO)')}, {e1(con)}))")
l0f=lambda z: f"comp({z}, ol({T}))"
def nd(th,x,zc): return f"tr(dgu(V, d, {th}, comp(bang(V), j0), c), tr(GG0({T}, V, comp(d, {th})), wr({zc}, ol({T}))))"
A(f"let deg0 (V : *) (d : V -> TWO) (c : comp(d, tu) == comp(bang(V), j0)) : d == comp(bang(V), tw0) := oldp({T}, V, d, comp(bang(V), tw0), tr(ols({T}, V, d), tr(tr(sy({nd('id(TWO)','d','ruE(d)')}), tr(wl(d, dgE), {nd(con,'','dgt(V, d)')})), sy(ols({T}, V, comp(bang(V), tw0))))))")
OS=f"oS({b})"; PF=f"kK({b}), T0, VI_94(T0), oq({b}), ups(VI_94(T0); y0)"
L.insert(-1,f"let ols {B} (V : *) (x : V -> B) : comp(comp(x, {OS}), pe({PF})) == comp(x, ol({b})) := tr(asE(x, {OS}, pe({PF})), wl(x, pke({PF}, B, ol({b}), bang(B), pkb({PBk}, B, {M0}, comp(bang(B), ups(VI_94(T0); y0)), {OL}))))")
own.write([l for l in L if l],278)
