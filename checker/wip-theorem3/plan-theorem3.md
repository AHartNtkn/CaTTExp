# Theorem 3, new plan (no family of arrows out of a point)
C=AT. E={(x,y,c : i x == i y)}, p : E->C (= x;i).
1. Family G over AT, fibre D over B, r |-> const j1. deg f := transport of j0 along f : a map CC(E,B,AT,p,b) -> D. deg(id)=j0; deg(f;r)=j1; deg(c)=j0 for a cell c (0 -> T_c 0, apply T_{c^-1}).
2. K := Last{(W)(t:W->D)(c:W->C)(b:PB(W,T0,D,t,j0)->B)(beta: b;i == pe;c)}. l0:B->K, l1:C->K, lam:l0->i;l1, q:K->C, VI(B)->K.
3. rel(p, q:K->C) with vB(e,z,f):=lam^{deg f}(z), over r: d->1 then l1(r). relc at (x,refl) and (y,c): l0 x == l0 y over c.
4. A cell l0 x == l0 y in K gives x == y (loops at j0 in D are trivial, with parameter: naturality of bang;j0 -> id), beta gives i u == c.
UPDATE. The Last object K is refused by the checker (Pi along a sieve inclusion is contravariant in the base; only commas p e -> x w are allowed). Use instead
K := total of a family over D with fibres B over j0, C over j1, h = i.  q : K -> C := transport to j1.
vB(e,z,f) := transport of l0 z along j0 -> deg f.  gen270.py = `lo`: loops at j0 in D are trivial, with parameter (checked).
DONE and merged (PR 4733): step 3 for K = kK(B,C,i): oldp, oldpx (vignette 273); kt : K->C natural.
Idea for 1+2: H = family over AT, fibre D over B, r |-> const j1. old x = (0 over i x). c : i x == i y transports 0 to T_c 0 with arrows 0 -> T_c 0, so = 0. Map Phi : H.E -> K over C with (delta,z) |-> lam^delta z, r |-> lam^delta(s) -> l1(i s) -> l1(i t). Needs Phi over C (tPhi == H.p).
CAUTION: rel's v0' lives on CC(E,VI(P),pr;x), not on VI(CC(E,P,x)) (Gray cylinder): an arrow of maps is not enough. Split the arrow in Pq instead.
Names: use remap.py (old name -> new name after PR 4698).
REVISED STEPS 1+2 (simplest so far): degree in Two (NF(Two,1), map dgr of vignette 245), NOT in D (max : D x D -> D is not constructible from Pi).
 l0 = old, l1 = new : maps B -> K, C -> K.  rho : l0(s) ->[0] l1(i t) = lam(s) ; l1(r), with kt-image r.
 vB(w,z,f) = cases(deg f ; l0 z , l1(i z)).   v0'(w,(a,tau),f) = cases(deg f ; Vm(rho)(a,tau), l1(Vm(r)(a,tau))).
 k0 : same cases at tau=0.  k1 : deg(f;r)=1.  deg c = 0 comes for free: rel;(K->D) at (x,refl) and (y,c).
 cases(W; dl : W -> Two; a : W -> A; m0 m1 : A -> Z) := Two -> Pi(bang_A, Z) by points, evaluated at (a, dl). Image under q by uniqueness of maps out of Two.
CASES (gen274): M := ZZ = PB(K,K,C,q,q) universal pairs; ck : Two -> Pi(bang ZZ, K) by points; U : CC(ZZ,Two,T0) -> K; ev(V,e,d) := kmk(e,d);U.
 image cell U;q == cce;pi0;q by: two maps out of CC(M,Two,T0) that agree after cm(l), cm(r) are equal. Its values at l, r are NOT needed:
 K1 is repaired by changing k1 by wr(loop, l1) (q after l1 is id); the start discrepancy is removed in the last step (loops natural in x).
REVISION 2 (after compaction). deg c = 0 is NOT free. Fix: vB(w,z,f) := T(u(deg f), z), T(d,z) = transport of l0 z along alpha_d : 0 -> d in K, u : Two -> D=(y0,y1).
 At (y,c): oq of relc gives u(deg c) == 0, so vB == T(0,y) == l0 y, discrepancy natural in y only.
 v0' := cases of Vm(rho), Vm(l1 r) on D2(VI P), D2(M) := CC(M,Two,T0,bang,bang). k0: compare cases with T on D2(P), over C.
 Needs X1 (cases with values at jl,jr : M -> D2(M)), X2 (cell from cells at jl,jr WITH its values), X3 (2-cells agree if they do at jl,jr; via the object of loops, no values needed).
METHOD for X1-X3: O2(M) := First{Y; y0 y1 : M -> Y} has cases with values by Unit (as mpq0/mp20 in 249); c := [jl,jr] : O2(M) -> D2(M) is an equivalence
 (inverse chi by pl from Two; no values needed); wl(c,-) is then bijective on cells == (zigzag repair of eps). X3 on O2: con: alpha == mp2(wl(l,alpha),wl(r,alpha)).
 All of vB, v0', k0, k1 are cases on D2(B), D2(VI P), D2(P), over C. T is compared with cases on D2(B) only in the last step.
DONE in kcheck: gen274 (O2 cases cs/cse/cse0/cse1/cse2, eqL/eqV/eqM) and gen275 (DUP(M)=M x TWO: tp2 tpx tpd tpun tpeq dupj; ded ded0 ded1 ded2 = X2,X3; tdj, du0). own.py renames clashes.
NEXT gen276: degree D(A,x',hx) : CC(E,A,C,p,x') -> TWO for any p : E->C with hp : p;dc == bang;z0 and x' with hx. Facts: Dcm (cm natural), Dcr (after cr of r : 1), D1 (at refl : 0).
 dgv(V,phi) := fibre value of TR(NF(TWO,tw1), bang;tw0;nm, phi). fvI from atI/fwd; dg0 by ZTs/ZTsx; dg1 by TRc/TRcx + tm_245/tmx.
DONE in kcheck: gen276 (degree dgv: dgn dg0 dg1), gen277 (degree on commas: dl dln dcm dcg dci). final.py gives them titles 274-277; cross-check started.
MIDDLE STEP: Z := Cyl := First{X; l0:B->X, l1:C->X, lam: l0 ->[0] ib;l1}; q := [ib,id,id] : Z -> C trivially. rho := s*lam ; r*l1 has q-image r.
 kappa : Cyl -> kK from kE-part [km0,km1,LAM] and D-part [y0,y1,y] + Unit. Then compare q with kappa;oT: need oT(lam)=id: interchange of lam with F.l gives LAM.id == LAM.T(lam), cancel by uniqueness of factors (123).
Question: is there a library theorem that the total object of a family over the free arrow is the cylinder (maps out by l0,l1,lam)? then q : kK -> C directly with q(lam)=id, no omega.
THOUGHTS on q(lam)=id: (1) Z need only be: comma CC(kK,C,C,oT,id), q := ccb, l0(z) = (l0 z, i z, omega_z := oT(lam_z)); then q(rho)=r on the nose, detection gives omega_x.i(u) == omega_x.c'. Needs only: omega_x can be cancelled (ab0 injective by g0mK).
(2) omega cancellable: T(LAM).. LAM.T(LAM) == LAM.id (interchange) + uniqueness of factors (kcan/fcan of 123, needs coherence d over the base). Looking whether 151/184 already have "value on the lift".
FINAL DESIGN OF THE MIDDLE STEP (no T(lam), no oT). F' := family KG pulled back along kU to D=VI(T0); total kK, projection oq.
 Z := CC(kK, C, kK, id, l1) : (k ; c ; g : k ->[0] l1 c).  q := ccb.  l0^(z) = (l0 z, i z, lam_z), l1^(c) = (l1 c, c, id), rho comps (lam_s . l1 r , r).
 Detection: w : l0^x == l0^y in Z over c'. kK part = l0(u). Square: lam_x . l1(i u) == lam_x . l1(c'). Cancel lam_x by kcan/fcan (123); its coherence d is an equality of
 2-cells between arrows of maps V -> D, unique (163-like). Then g0mK, and l1 faithful on cells (loops at j1 trivial, like 267/268).
 deg c = 0: lemma deg0: dl : V -> TWO, (y0,y1)(dl) == 0 in D => dl == tw0. Proof in kK(TWO,T0): T(u dl, dl) == T(u dl, tw0) by cases on TWO (du0 with M=T0 or cse), then oldp.
 vB = cases(deg; l0^ z, l1^(i z)), v0' = cases(deg; rho, l1^ r), everything over C by ded with values.
MERGED PR 4739 (274-277). gen278 passes kcheck: GG : D x B -> K transport of old points along 0 -> d (GG0), ewk (points of K over j1 come from the fibre), deg0 (u dl == 0 => dl == tw0).
NEXT gen279: family K -> D as a pulled back Fib F'; lam : ol -> i;l1 in K; Z = CC(K,C,K,id,l1); detection.
SIMPLER AGAIN (supersedes comma Z): Z := K, q := oT, because oT(lam)=id IS cheap: GG ; oT == kx ; j as MAPS D x B -> C (TRc at the generic V := DC(B,D); the composite arrow 0->d->1 is constant in d
 by interchange with mnn). lam := y-arrow of VI(B) under P := <pr, D-coordinate>;GG, so oT(lam) is whiskR(y, pr;j) = id up to cells. m0 : l0;oT == i is DEFINED from it so that oT(lam) is id0 exactly.
 l1 := pk(km1,bang;j1,..), m1 : l1;oT == id by gd at y1 (pSQ1), ZTs, and ohi for end 1. End of lam == i;l1 by ewk + oT.
 gen279 = this data: K, oT, l0, l1, lam, m0, m1 with cj(m0, m1', whiskR(lam,oT)) == id0(i).
INTERCHANGE IS LAX: vcomp((d.mnn).U, dG) vs const is only a directed cell. FIX: use MM, NP of 163/170 (T = I(x)T0) with MNP : MM;NP == const pp, moved to D=VI(T0) by the retraction ps_173, ph_171, rti:
 mu0 : bang;j0 -> id(D), nu1 : id(D) -> bang;j1, mu0;nu1 == bang.jy. New vignette (gen278a); 272 changed so that gd is built from nu1 (kF etc. unchanged); gen278 with mnn -> mu0.
PAUSED 2026-12-31 by Anthony (only kernel work and formal verification go on). State and next steps: checker/wip-theorem3/README.md on branch claude/project-thread-pid0zp.
