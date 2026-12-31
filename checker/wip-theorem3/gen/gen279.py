import sys;sys.path.insert(0,'/mnt/project-files/checker-branches');import own,re
L=[];A=L.append
A('import "zz-278.ktt"')
B="(B C : *) (i : B -> C)"; b="B, C, i"
KE=f"kE({b})";KY=f"kY({b})";KP=f"kp_K({b})";U=f"kU({b})";M0=f"km0({b})";F=f"El(KG({b}); F)";OL=f"ool({b})"
Y=f"{KY}, ky0({b}), ky1({b}), kya({b})"; y0=f"ky0({b})"; y1=f"ky1({b})"
D="D_96"; dD=f"comp(bang({D}), j0)"; aB="comp(bang(B), j0)"
FB1=f"{KE}, T0, {KY}, {KP}, {y1}"
X1=lambda V,z,d: f"tr(asE({z}, {M0}, {KP}), tr(wl({z}, {OL}), tr(sy(asE({z}, {aB}, {U})), wr(xi(B, {V}, {z}, {d}), {U}))))"
VZD="(V : *) (z : V -> B) (d : V -> D_96)"
n0=f"comp(d, {dD})"
# interchange
A("coh v1 (v d e x : *) (d0 : v -> d) (m0 m1 : d -> e) (M : m0 ->[0] m1) (d1 : v -> e) (q : comp(d0, m1) == d1) (u w : e -> x) (G : u ->[0] w) (a : v -> x) (P : comp(comp(d0, m0), u) == a) (b : v -> x) (E : comp(d1, w) == b) : vcomp(cj_94(P, wr(q, u), whiskR(whiskL(d0, M), u)), cj_94(refl(comp(d1, u)), E, whiskL(d1, G))) == cj_94(P, tr(wr(q, w), E), vcomp(whiskL(comp(d0, m0), G), whiskR(whiskL(d0, M), w)))")
A("coh v2a (v d t x : *) (p0 p1 : v -> d) (N : p0 ->[0] p1) (s : d -> t) (z : t -> x) : whiskR(N, comp(s, z)) == cj_94(asE(p0, s, z), asE(p1, s, z), whiskR(whiskR(N, s), z))")
A("con v2b (x y : *) (g0 g1 g2 : x -> y) (G : g0 ->[0] g1) (N N' : g1 ->[0] g2) (e : N == N') (a b : x -> y) (P : g0 == a) (E : g2 == b) : cj_94(P, E, vcomp(G, N)) == cj_94(P, E, vcomp(G, N')) := rf2_94(cj_94(P, E, vcomp(G, N)))")
A("coh v2d (x y : *) (g0 g1 g2 : x -> y) (G : g0 ->[0] g1) (o : g1 == g2) (a b : x -> y) (P : g0 == a) (E : g2 == b) (R : g0 ->[0] g1) : cj_94(P, E, vcomp(G, ab0(o))) == cj_94(P, tr(o, E), G)".replace(" (R : g0 ->[0] g1)",""))
A("coh v2e (v d t x : *) (p0 p1 : v -> d) (s : d -> t) (o : comp(p0, s) == comp(p1, s)) (z : t -> x) (d1 : v -> d) (q : p1 == d1) (k : v -> t) (g : comp(d1, s) == k) : tr(tr(sy(asE(p0, s, z)), tr(wr(o, z), asE(p1, s, z))), tr(wr(q, comp(s, z)), tr(sy(asE(d1, s, z)), wr(g, z)))) == tr(sy(asE(p0, s, z)), wr(tr(o, tr(wr(q, s), g)), z))")
A("con v2f (x y : *) (g0 g1 a b : x -> y) (G : g0 ->[0] g1) (P : g0 == a) (E E' : g1 == b) (e : E == E') : cj_94(P, E, G) == cj_94(P, refl(b), cj_94(refl(g0), E', G)) := v2g(G, P, E)")
L.insert(-1,"coh v2g (x y : *) (g0 g1 a b : x -> y) (G : g0 ->[0] g1) (P : g0 == a) (E : g1 == b) : cj_94(P, E, G) == cj_94(P, refl(b), cj_94(refl(g0), E, G))")
gdd=lambda V,d: f"gd({Y}, {V}, {d})"
A(f"let gC {B} {VZD} : vcomp(gA_278({b}, V, z, d), {gdd('V','d')}) == kF({b}, V, comp(z, {M0}), {n0}, {X1('V','z','d')}) := " )
P=f"sy({X1('V','z','d')})"; n1="comp(d, id(D_96))"; w=f"comp(pr(T0), {y1})"; G=f"dG({Y})"; bD=f"comp(bang(D_96), j0)"
N="whiskL(d, mnn)"; Es=f"tr(wr(ruE(d), {w}), dE({KY}, {y1}, V, d))"
o=f"eqT(V, comp({n0}, pr(T0)), comp({n1}, pr(T0)))"
a0=f"asE({n0}, pr(T0), {y1})"; a1=f"asE({n1}, pr(T0), {y1})"
o2=f"tr(sy({a0}), tr(wr({o}, {y1}), {a1}))"
g=f"eqT(V, comp(d, pr(T0)), bang(V))"
L[-1]+=(f"tr2_94(v1(mnn, ruE(d), {G}, {P}, dE({KY}, {y1}, V, d)), tr2_94(v2b(whiskL({n0}, {G}), whiskR({N}, {w}), ab0({o2}), "
 f"tr2_94(v2a({N}, pr(T0), {y1}), tr2_94(l3_277({y1}, {a0}, {a1}, whiskR({N}, pr(T0)), ab0({o}), eqA_94(V, comp({n0}, pr(T0)), comp({n1}, pr(T0)), whiskR({N}, pr(T0)), ab0({o}))), i1_277({o}, {y1}, {a0}, {a1}))), {P}, {Es}), "
 f"tr2_94(v2d(whiskL({n0}, {G}), {o2}, {P}, {Es}), v2f(whiskL({n0}, {G}), {P}, tr({o2}, {Es}), dE({KY}, {y1}, V, {n0}), "
 f"tr3(v2e(pr(T0), {o}, {y1}, ruE(d), {g}), kpc({n0}, pr(T0), tr({o}, tr(wr(ruE(d), pr(T0)), {g})), eqT(V, comp({n0}, pr(T0)), bang(V)), eT3(V, comp({n0}, pr(T0)), bang(V), tr({o}, tr(wr(ruE(d), pr(T0)), {g})), eqT(V, comp({n0}, pr(T0)), bang(V))), {y1}))))))")
own.write([l for l in L if l],279)
