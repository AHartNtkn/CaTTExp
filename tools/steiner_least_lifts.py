"""Second, independent check for notes/strict-equals-weak-steiner.md, Theorem 6 (written by the reader).

Lists all decompositions of a cell as Theta-subcategories and tests, for every l >= k-1 and r <= l,
that forgetting the cuts along l has least lifts (cocartesian fibration of posets), and that Sd(x) has
Euler characteristic 1 when x is not an atom.  Also tests, as printed, Campion 2311.00200, 4.13(1)-(3),
and Lemma 4.14 at the trivial decomposition.  Uses only the complexes and composition of steiner_layer_cells.
"""
import itertools, sys
from functools import lru_cache
from steiner_layer_cells import *

def analyse(name, K, capcells, capsd):
    C = cells(K, 3000); N = K.top + 1
    if len(C) > capcells: print(name, 'skipped,', len(C), 'cells'); return [0]*8
    def bd(x, j, s): return pad(x[:j] + ((x[j][s], x[j][s]),), N)
    # two-piece cuts along j
    bys = {}
    for y in C:
        for j in range(cdim(y)): bys.setdefault((j, bd(y, j, 0)), []).append(y)
    @lru_cache(None)
    def cuts(x, j):                                   # all chains x = x1 *_j ... *_j xm, m >= 1
        out = [(x,)]
        for y in bys.get((j, bd(x, j, 0)), []):
            if y == x or not (y[j+1][1] < x[j+1][1] if cdim(x) == j+1 else all(a <= b for p, q in zip(y[j+1:], x[j+1:]) for a, b in zip(p, q))): continue
            for z in bys.get((j, bd(y, j, 1)), []):
                if z != x and comp(y, z, j) == x: out += [(y,) + t for t in cuts(z, j)]
        return out
    @lru_cache(None)
    def trees(x, r, l):                               # tree: (cell, r, tuple of subtrees)
        if r > l or r >= cdim(x): return [(x, ())]
        return [(x, t) for c in cuts(x, r) for t in itertools.product(*[trees(p, r+1, l) for p in c])]
    def flat(t):
        return [t[0]] if not t[1] else [p for s in t[1] for p in flat(s)]
    @lru_cache(None)
    def cat(t):                                       # all cells of the Theta-subcategory
        S = set()
        for p in flat(t):
            S.add(p)
            for j in range(cdim(p)): S |= {bd(p, j, 0), bd(p, j, 1)}
        new = set(S)
        while new:
            nx = set()
            for a in new:
                for b in list(S):
                    for j in range(N-1):
                        for p, q in ((a, b), (b, a)):
                            if cdim(p) > j and cdim(q) > j:
                                z = comp(p, q, j)
                                if z is not None and z not in S: nx.add(z)
            S |= nx; new = nx
        return frozenset(S)
    n = dict(cells=0, maps=0, lifts=0, bad_lift=0, bad_euler=0, skipped=0, c1=0, c2=0, c3=0, c14=0)
    for x in C:
        m = cdim(x)
        if m == 0: continue
        lev = {k: preorder(K, x, k) for k in range(1, m+1)}
        noneq = [k for k in lev if not is_eq(lev[k][1])]
        low = max(noneq) if noneq else 0              # hypothesis of 4.13 at k: k >= low
        for k in range(max(low, 1), m):
            for i in range(k+1, m+1):
                A = sorted(x[i][1], key=repr)
                for a, b in itertools.combinations(A, 2): n['c1'] += bool(K.atom(a)[k][1] & K.atom(b)[k][1])
                for a in A:
                    n['c3'] += not K.atom(a)[k][1] <= x[k][1]
                    for i2 in range(k+1, i):
                        n['c2'] += K.atom(a)[k][1] != frozenset().union(*[K.atom(b)[k][1] for b in K.atom(a)[i2][1]])
        for l in range(max(low, 2), m):               # 4.14, k = l-1 >= 1: trivial decomposition is in the image
            n['c14'] += any(not K.atom(a)[l][1] <= x[l][1] for i in range(l+1, m+1) for a in x[i][1])
        T = trees(x, 0, m-1)
        if len(T) > capsd: n['skipped'] += 1; continue
        n['cells'] += 1
        assert len({cat(t) for t in T}) == len(T)
        if len(T) > 1:                                # Euler characteristic of Sd(x)
            P = sorted((cat(t) for t in T), key=len)[1:]
            h = []
            for i, a in enumerate(P): h.append(1 - sum(h[j] for j in range(i) if P[j] < a))
            n['bad_euler'] += sum(h) != 1
        assert (len(T) > 1) == bool(noneq)            # Corollary 5
        if not noneq: continue
        for l in range(low-1, m):
            for r in range(l+1):
                up, dn = [cat(t) for t in trees(x, r, l)], [cat(t) for t in trees(x, r, l-1)]
                U = {u: max((d for d in dn if d <= u), key=len) for u in up}
                assert all(d <= U[u] for u in up for d in dn if d <= u)
                n['maps'] += 1
                for u in up:
                    for v in dn:
                        if U[u] <= v:
                            c = [w for w in up if u <= w and v <= U[w]]
                            n['lifts'] += 1
                            w = min(c, key=len) if c else None
                            n['bad_lift'] += not (c and all(w <= z for z in c) and U[w] == v)
    print(name, n); sys.stdout.flush()
    return n

I = simplex(1); G2 = susp(I); O2, O3, O4 = simplex(2), simplex(3), simplex(4)
S2 = Cx({0:0,1:0,2:0,'a':1,'b':1}, {0:(frozenset(),)*2,1:(frozenset(),)*2,2:(frozenset(),)*2,
    'a':(frozenset([0]),frozenset([1])),'b':(frozenset([1]),frozenset([2]))})
def wedge(A, B, a, b):                                # glue object a of A to object b of B
    r = lambda t, e: 'pt' if (t, e) in ((0, a), (1, b)) else (t, e)
    dim, d = {}, {}
    for t, X in enumerate((A, B)):
        for e in X.dim:
            dim[r(t, e)] = X.dim[e]; d[r(t, e)] = tuple(frozenset(r(t, g) for g in s) for s in X.d[e])
    return Cx(dim, d)
Q2 = tensor(I, I)
L = [('S(O2)', susp(O2)), ('SS(O2)', susp(susp(O2))), ('G2 v G2', wedge(G2, G2, 'S', 'N')),
     ('S(G2 v G2)', susp(wedge(G2, G2, 'S', 'N'))), ('S(O2) v G2', wedge(susp(O2), G2, 'S', 'N')),
     ('S(O2) v S(O2)', wedge(susp(O2), susp(O2), 'S', 'N')), ('S(O2 v O2)', susp(wedge(O2, O2, (2,), (0,)))),
     ('O3', O3), ('S(O3)', susp(O3)), ('I2', Q2), ('I3', tensor(I, Q2)), ('S(I3)', susp(tensor(I, Q2))),
     ('I x G2', tensor(I, G2)), ('G2 x G2', tensor(G2, G2)), ('[2] x I', tensor(S2, I)),
     ('[2] x G2', tensor(S2, G2)), ('[2] x [2]', tensor(S2, S2)), ('O4', O4)]
tot = {}
for nm, K in L:
    r = analyse(nm, K, 200, 150)
    for k in r: tot[k] = tot.get(k, 0) + r[k]
print('total', tot)
sys.exit(bool(tot['bad_lift'] or tot['bad_euler']))
