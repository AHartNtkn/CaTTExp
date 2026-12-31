# zz-N.ktt -> N-title.ktt with a header
import sys
V='/home/user/CaTTExp/checker/vignettes/'
T={274:("maps-out-of-two-copies","""Vignette 274 (S200). The object O2(M), two copies of M, and cancelling an equivalence.
  cs, cs0, cs1     : a map out of O2(M) from its values f, g on the two copies.
  cse, cse0, cse1  : a cell between two maps out of O2(M) from cells on the two copies, with its values.
  cse2             : two such cells are equal when their values are.
  eqL, eqV, eqM    : for c : A -> D with inverse k, restriction along c is a bijection on the cells
                     between two maps out of D. The inverse need not be coherent."""),
275:("maps-out-of-a-product-with-two-points","""Vignette 275 (S200). DUP(M) is the product of M with the object Two of two points. A map into it is a
map b into M with a map d into Two (tp2). Maps out of it are given by cases, although it is defined by
maps into it:
  ch, chi, che, chp give DUP(M) = O2(M) (vignette 274).
  ded, ded0, ded1 : a cell between maps out of DUP(M) from cells on the two copies, with its values.
  ded2            : two such cells are equal when their values are.
Proof: a map out of DUP(M) is a map from Two to the object Pi(bang M, Z) of maps out of M."""),
276:("the-degree-of-an-arrow","""Vignette 276 (S200). NX is an object with a point NZ, an arrow NA : NZ -> NZ and a family whose fibre at
NZ is Two and that moves both points of Two to the second point along NA (vignette 245). An arrow f from
NZ to NZ over V has a degree dgv(V, f) : V -> Two, the point to which f moves the first point.
  dgn : it respects restriction.
  dg0 : the identity has degree tw0.
  dg1 : f followed by NA has degree tw1, for every f."""),
277:("the-degree-on-a-comma","""Vignette 277 (S200). For p : E -> C, x : A -> C and dc : C -> NX that sends both to the point NZ, the
degree of an arrow e;p -> b;x is that of its image in NX (vignette 276).
  dln : it respects restriction.        dcm : it does not change along a cell x == h;x'.
  dcg : after an arrow x -> h;x' that dc sends to NA it is tw1.
  dci : it is tw0 for a cell e;p == b;x that dc sends to the identity.""")}
for n in map(int,sys.argv[1:]):
    t,h=T[n]; s=open(V+f'zz-{n}.ktt').read()
    for m in T: s=s.replace(f'"zz-{m}.ktt"',f'"{m}-{T[m][0]}.ktt"')
    open(V+f'{n}-{t}.ktt','w').write('\n'.join('-- '+l for l in h.split('\n'))+'\n'+s)
    print(f'vignettes/{n}-{t}.ktt')
