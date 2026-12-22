#!/usr/bin/env python3
"""Combinatorics of the pseudo cylinder over a pasting context.

For notes/reviews/hss-quotient-cylinders-2026-12-22.md section 3.  Q runs over the
pasting contexts with at most N edges.  L is the hom of Q (x) D^1 from (a_0,0) to
(a_m,1).  Checked:
  1. L is covered by the face-closed pieces C_i (words with a letter over the i-th
     block or an object leg e_{i-1}, e_i); C_i meets C_{i+1} in A_i, the words through
     e_i, and C_i meets C_j in nothing for |i-j| > 1;
  2. forgetting the leg is an isomorphism of complexes A_i -> T_1 (x) ... (x) T_m;
  3. every word outside the A_i has exactly one letter theta (x) e, so it is inverted;
     the map L -> T sending those words to 0 and A_i to T is a chain map;
  4. it is a quasi-isomorphism (homology of both sides is that of a point).
Then the quotients of the square D^1 (x) D^1 by sets of its edges: which of them keep
an acyclic endpoint graph, and which have a 2-cell between identities.
Run: python3 -I tools/pseudo_cylinder_homs.py [N]
"""
import itertools, os, sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from double_cone_top_cells import cells, add
from hss_pasting_inputs import Cyl, trees


def words(R):
    m = len(R)
    s = lambda i, j, e: [tuple(t) for t in itertools.product(
        *[[('s', k, a, e) for a, _ in cells(R[k - 1])] for k in range(i + 1, j + 1)])]
    A = {i: {u + (('E', i, None),) + v for u in s(0, i, 0) for v in s(i, m, 1)}
         for i in range(m + 1)}
    B = {i: {u + (('E', i, a),) + v for a, _ in cells(R[i - 1])
             for u in s(0, i - 1, 0) for v in s(i, m, 1)} for i in range(1, m + 1)}
    return A, B


def rank(rows):
    """rank over the rationals, by exact elimination mod a large prime"""
    p, piv = 1000003, {}
    for r in rows:
        r = {k: v % p for k, v in r.items() if v % p}
        while r:
            k = min(r, key=repr)
            if k not in piv:
                inv = pow(r[k], -1, p)
                piv[k] = {a: b * inv % p for a, b in r.items()}
                break
            c = r[k]
            r = {a: x for a in set(r) | set(piv[k])
                 if (x := (r.get(a, 0) - c * piv[k].get(a, 0)) % p)}
    return len(piv)


def betti(basis, d, dim):
    by = Counter(dim(w) for w in basis)
    rk = {k: rank([d(w) for w in basis if dim(w) == k]) for k in by}
    return {k: by[k] - rk.get(k, 0) - rk.get(k + 1, 0) for k in by}


def run(N):
    cnt = Counter()
    for n in range(N + 1):
        for R in trees(n):
            S, m = Cyl(R), len(R)
            A, B = words(R)
            C = {i: A[i - 1] | A[i] | B[i] for i in B}
            L = set().union(*A.values(), *B.values())
            assert len(L) == sum(map(len, A.values())) + sum(map(len, B.values()))
            strip = lambda w: tuple(x[:3] for x in w if x[0] == 's')
            T = {strip(w) for w in A[0]}
            for i, X in C.items():
                assert all(set(S.d(w)) <= X for w in X)
                for j in C:
                    want = X if i == j else A[min(i, j)] if abs(i - j) == 1 else set()
                    assert X & C[j] == want
            f = lambda v: add(*[(c, {strip(w): 1}) for w, c in v.items()
                                if any(x[0] == 'E' and x[2] is None for x in w)] or [(1, {})])
            dT = {strip(w): f(S.d(w)) for w in A[0]}
            for X in A.values():
                assert {strip(w) for w in X} == T and len(X) == len(T)
                assert all(f(S.d(w)) == dT[strip(w)] for w in X)
            for X in B.values():
                assert all(f(S.d(w)) == {} for w in X)
                assert all(sum(x[0] == 'E' for x in w) == 1 for w in X)
            bL = betti(L, S.d, S.dim)
            bT = betti(T, dT.get, lambda t: S.dim(tuple(x + (0,) for x in t)))
            assert {k: v for k, v in bL.items() if v} == {k: v for k, v in bT.items() if v} == {0: 1}
            cnt['contexts'] += 1; cnt['words'] += len(L); cnt['inverted'] += sum(map(len, B.values()))
    print('pseudo cylinder homs', dict(cnt))


def square():
    """collapse a set of edges of the square; objects are identified accordingly"""
    E = {'f0': ('x0', 'y0'), 'f1': ('x1', 'y1'), 'ex': ('x0', 'x1'), 'ey': ('y0', 'y1')}
    for r in range(5):
        for K in itertools.combinations(E, r):
            rep = {o: o for o in ('x0', 'x1', 'y0', 'y1')}
            for k in K:
                a, b = (rep[o] for o in E[k])
                rep = {o: (a if v == b else v) for o, v in rep.items()}
            left = {k: tuple(rep[o] for o in E[k]) for k in E if k not in K}
            reach = {o: {o} for o in rep.values()}
            for _ in range(4):
                for a, b in left.values():
                    for o in reach:
                        if a in reach[o]: reach[o] |= reach[b]
            loop = any(a in reach[b] for a, b in left.values())
            faces = [[k for k in p if k not in K] for p in (('ex', 'f1'), ('f0', 'ey'))]
            kind = 'scalar 1 => 1' if faces == [[], []] else 'loop' if loop else 'acyclic'
            print('  collapse', ','.join(K) or 'nothing', '->', kind,
                  ' ;'.join(['.'.join(faces[0]) or '1', ' ' + ('.'.join(faces[1]) or '1')]))


if __name__ == '__main__':
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 5)
    square()
