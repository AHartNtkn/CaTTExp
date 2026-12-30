"""Checks for notes/strict-equals-weak-steiner.md on small loop-free Steiner complexes.

For every cell x of each complex, and every level k such that At_i(x) is an equivalence
relation for all i > k:
  (R) refuted form (Campion 2311.00200, Lemma 4.13(3)): every a in x_i, i > k, has <a>+_k inside x_k
  (C) corrected form (Lemma 3): the sets <a>+_k, a maximal in x, dim a > k, are disjoint and inside x_k
  (P) single-cut decompositions of x along k-1 correspond to chains of proper At_k-downsets (Prop. 4)
and for every cell of dimension >= 1:
  (E) g in x+_i iff no (i+1)-element of the closure of x consumes g (Lemma 2)
  (V) valid layerings = layerings separating every pair e < e' (Lemma 5(i))
"""
import itertools, sys
from functools import lru_cache

class Cx:
    def __init__(s, dim, d):            # d[e] = (minus set, plus set), empty for dim 0
        s.dim, s.d = dim, d
        s.top = max(dim.values())
    def bd(s, S, sg):                   # part of the boundary of a set S, as a dict
        c = {}
        for e in S:
            for g in s.d[e][1]: c[g] = c.get(g, 0) + 1
            for g in s.d[e][0]: c[g] = c.get(g, 0) - 1
        if sg > 0: return frozenset(g for g, v in c.items() if v > 0)
        return frozenset(g for g, v in c.items() if v < 0)
    def atom(s, e):
        n = s.dim[e]; m = p = frozenset([e]); t = [(m, p)]
        for _ in range(n):
            m, p = s.bd(m, -1), s.bd(p, +1); t.append((m, p))
        return tuple(reversed(t))
    def closure(s, S):
        out, st = set(), list(S)
        while st:
            e = st.pop()
            if e in out: continue
            out.add(e); st += list(s.d[e][0]) + list(s.d[e][1])
        return out

def simplex(n):
    dim, d = {}, {}
    for r in range(1, n + 2):
        for f in itertools.combinations(range(n + 1), r):
            dim[f] = r - 1
            F = [f[:i] + f[i+1:] for i in range(r)] if r > 1 else []
            d[f] = (frozenset(F[1::2]), frozenset(F[0::2]))
    return Cx(dim, d)
def susp(K):
    dim = {('s', e): v + 1 for e, v in K.dim.items()}; dim.update({'N': 0, 'S': 0})
    d = {('s', e): (frozenset(('s', g) for g in a), frozenset(('s', g) for g in b)) if K.dim[e]
         else (frozenset(['N']), frozenset(['S'])) for e, (a, b) in K.d.items()}
    d['N'] = d['S'] = (frozenset(), frozenset())
    return Cx(dim, d)
def tensor(K, L):
    dim, d = {}, {}
    for a in K.dim:
        for b in L.dim:
            dim[a, b] = K.dim[a] + L.dim[b]; f = K.dim[a] % 2
            d[a, b] = tuple(frozenset([(g, b) for g in K.d[a][s]] + [(a, h) for h in L.d[b][s ^ f]]) for s in (0, 1))
    return Cx(dim, d)

def pad(t, n):
    return t + ((frozenset(), frozenset()),) * (n - len(t))
def comp(x, y, j):                       # x then y along j; None if not composable
    if x[j][1] != y[j][0] or x[:j] != y[:j]: return None
    r = list(x[:j]) + [(x[j][0], y[j][1])]
    for i in range(j + 1, len(x)):
        a, b = x[i], y[i]
        assert not (a[0] & b[0]) and not (a[1] & b[1])
        r.append((a[0] | b[0], a[1] | b[1]))
    return tuple(r)
def cdim(x): return max(i for i, (a, b) in enumerate(x) if a or b)
def cells(K, cap):
    N = K.top + 1
    C = {pad(K.atom(e), N) for e in K.dim}
    # identities are the same tables; close under composition
    new = set(C)
    while new:
        nx = set()
        for x in new:
            for y in list(C):
                for j in range(N - 1):
                    for p, q in ((x, y), (y, x)):
                        if cdim(p) > j and cdim(q) > j:
                            z = comp(p, q, j)
                            if z is not None and z not in C: nx.add(z)
        C |= nx; new = nx
        if len(C) > cap: return None
    return C

def below(K, a, b): return bool(K.d[a][1] & K.d[b][0])
def preorder(K, x, k):                   # reachability matrix of At_k(x)
    X = sorted(x[k][1], key=repr); cl = K.closure(set().union(*[a | b for a, b in x]))
    E = {(a, a) for a in X}
    for c in cl:
        if K.dim[c] > k:
            T = K.atom(c)[k][1] & set(X); E |= {(a, b) for a in T for b in T}
    E |= {(a, b) for a in X for b in X if below(K, a, b)}
    for m in X:
        for a in X:
            if (a, m) in E:
                E |= {(a, b) for b in X if (m, b) in E}
    return X, E, cl
def is_eq(E): return all((b, a) in E for a, b in E)

def run(name, K, cap=3000):
    C = cells(K, cap)
    if C is None: print(name, 'skipped: more than', cap, 'cells'); return
    n = dict(cells=len(C), levels=0, R_fails=0, C_bad=0, P_bad=0, E_bad=0, V_bad=0)
    bysrc = {}
    for x in C:
        for j in range(K.top): bysrc.setdefault((j, x[:j], x[j][0]), []).append(x)
    ex = None
    for x in C:
        m = cdim(x)
        if m == 0: continue
        cl = K.closure(set().union(*[a | b for a, b in x]))
        for i in range(m):
            for g in cl:
                if K.dim[g] == i and (g in x[i][1]) == any(g in K.d[e][0] for e in cl if K.dim[e] == i + 1): n['E_bad'] += 1
        # maximal elements
        big = set()
        for e in cl:
            if not any(e in K.d[f][0] or e in K.d[f][1] for f in cl): big.add(e)
        ok = True
        for k in range(m, 0, -1):
            X, E, _ = preorder(K, x, k)
            n['levels'] += 1
            for i in range(k + 1, m + 1):
                for a in x[i][1]:
                    if not K.atom(a)[k][1] <= x[k][1]:
                        n['R_fails'] += 1; ex = ex or (k, a)
            seen = set()
            for a in big:
                if K.dim[a] > k:
                    T = K.atom(a)[k][1]
                    if not T <= x[k][1] or T & seen: n['C_bad'] += 1
                    seen |= T
            # downsets vs two-piece cuts
            down = 0
            if len(X) <= 12:
                for r in range(1, len(X)):
                    for D in itertools.combinations(X, r):
                        D = set(D)
                        if all(a in D for a, b in E if b in D): down += 1
                cuts = set()
                for y in bysrc.get((k-1, x[:k-1], x[k-1][0]), []):
                    if cdim(y) >= k and y[k][1] < x[k][1]:
                        for z in bysrc.get((k-1, x[:k-1], y[k-1][1]), []):
                            if cdim(z) >= k and comp(y, z, k-1) == x: cuts.add((y, z))
                if len(cuts) != down: n['P_bad'] += 1
            if not is_eq(E): break
        # valid layerings of the top chain
        S = sorted(x[m][1], key=repr); u = x[m-1][0]
        if len(S) <= 5:
            for f in itertools.product(range(len(S)), repeat=len(S)):
                b = max(f) + 1
                if set(f) != set(range(b)): continue
                val = True
                for t in range(b):
                    c = {}
                    for g in u: c[g] = 1
                    for e, l in zip(S, f):
                        if l < t:
                            for g in K.d[e][1]: c[g] = c.get(g, 0) + 1
                        if l <= t:
                            for g in K.d[e][0]: c[g] = c.get(g, 0) - 1
                    val &= min(c.values(), default=0) >= 0
                sep = all(f[i] < f[j] for i, a in enumerate(S) for j, b2 in enumerate(S) if below(K, a, b2))
                if val != sep: n['V_bad'] += 1
    print(name, n, 'first failure of (R): level %s, element %s' % ex if ex else '')
    sys.stdout.flush()
    return n

if __name__ == '__main__':
    I = simplex(1); G2 = susp(I); G3 = susp(G2)
    S2 = Cx({0:0,1:0,2:0,'a':1,'b':1}, {0:(frozenset(),)*2,1:(frozenset(),)*2,2:(frozenset(),)*2,
        'a':(frozenset([0]),frozenset([1])),'b':(frozenset([1]),frozenset([2]))})
    O2, O3, O4 = simplex(2), simplex(3), simplex(4)
    res = []
    for nm, K in [('S(O2)', susp(O2)), ('SS(O2)', susp(susp(O2))), ('O3', O3), ('S(O3)', susp(O3)), ('O4', O4),
                  ('I2', tensor(I, I)), ('S(I2)', susp(tensor(I, I))), ('I3', tensor(I, tensor(I, I))),
                  ('S(I3)', susp(tensor(I, tensor(I, I)))),
                  ('I x G2', tensor(I, G2)), ('G2 x I', tensor(G2, I)), ('G2 x G2', tensor(G2, G2)),
                  ('S(I x G2)', susp(tensor(I, G2))), ('[2] x I', tensor(S2, I)), ('[2] x [2]', tensor(S2, S2)),
                  ('S([2] x [2])', susp(tensor(S2, S2))), ('[2] x G2', tensor(S2, G2))]:
        r = run(nm, K)
        if r: res.append(r)
    bad = sum(r[k] for r in res for k in ('C_bad', 'P_bad', 'E_bad', 'V_bad'))
    print('refuted form fails %d times; corrected statements fail %d times' % (sum(r['R_fails'] for r in res), bad))
    sys.exit(bad != 0)
