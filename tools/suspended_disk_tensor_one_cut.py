"""Chapter 8 note §7.9 (GB-probe at disk pairs, step 5 of §7.4).

For m, n >= 0 builds K = lambda(D^m) (x) lambda(D^n) (Steiner's tensor of
augmented directed complexes) and its suspension Sigma K, the complex of the
context D^m (x) D^n placed in the one hom K(T, X) (INIT's Delta_Gamma).
Checks, for each pair:
  * d^2 = 0, unitality and strong loop-freeness of K and of Sigma K;
  * the one-cut condition of R1 Theorem 6.6 for Sigma K: every basis element
    of degree >= 1 has 0-source in U = {-} and 0-target in V = {+}, and no
    1-cell of the base graph goes from V to U (the base graph is {-} alone);
  * for contrast, the best one-cut partition of the unsuspended K
    (exists iff min(m, n) <= 1, chapter8-brep.md §7.7 / review Addendum 2).
Pure chain-complex combinatorics; no L term is produced.
"""
import itertools, sys
from collections import defaultdict


def add(a, b, k=1):
    r = defaultdict(int, a)
    for x, v in b.items():
        r[x] += k * v
    return {x: v for x, v in r.items() if v}


def globe(n):
    B, d = {}, {}
    for k in range(n):
        for s in '-+':
            B[(k, s)] = k
    B[(n, '')] = n
    for c, k in B.items():
        d[c] = {} if k == 0 else {(k - 1, '+'): 1, (k - 1, '-'): -1}
    return B, d


def tensor(A, dA, C, dC):
    B, d = {}, {}
    for a, b in itertools.product(A, C):
        B[(a, b)] = A[a] + C[b]
        r = {}
        for x, v in dA[a].items():
            r = add(r, {(x, b): 1}, v)
        for y, v in dC[b].items():
            r = add(r, {(a, y): 1}, v * (-1) ** A[a])
        d[(a, b)] = r
    return B, d


def suspend(A, dA):
    B, d = {'-': 0, '+': 0}, {'-': {}, '+': {}}
    for a, k in A.items():
        B[('s', a)] = k + 1
        d[('s', a)] = ({'+': 1, '-': -1} if k == 0
                       else {('s', x): v for x, v in dA[a].items()})
    return B, d


pos = lambda c: {x: v for x, v in c.items() if v > 0}
neg = lambda c: {x: -v for x, v in c.items() if v < 0}


def atom(B, d, b):
    """Steiner atom <b>: lists of (minus_k, plus_k) chains, k = 0..|b|."""
    k = B[b]
    up, dn = {b: 1}, {b: 1}
    rows = {k: ({b: 1}, {b: 1})}
    for i in range(k, 0, -1):
        dp, dm = {}, {}
        for x, v in up.items():
            dp = add(dp, d[x], v)
        for x, v in dn.items():
            dm = add(dm, d[x], v)
        up, dn = pos(dp), neg(dm)
        rows[i - 1] = (dn, up)
    return rows


def check(B, d):
    for b in B:
        dd = {}
        for x, v in d[b].items():
            dd = add(dd, d[x], v)
        if dd:
            return False, False
    E = defaultdict(set)
    for b in B:
        for a in neg(d[b]):
            E[a].add(b)
        for c in pos(d[b]):
            E[b].add(c)
    col = {}

    def dfs(u):
        col[u] = 1
        for w in E[u]:
            if col.get(w) == 1:
                return False
            if w not in col and not dfs(w):
                return False
        col[u] = 2
        return True
    sys.setrecursionlimit(100000)
    slf = all(dfs(u) for u in list(B) if u not in col)
    un = all(sum(atom(B, d, b)[0][0].values()) == 1 and
             sum(atom(B, d, b)[0][1].values()) == 1
             for b in B if B[b] > 0)
    return slf, un


def zero_ends(B, d, b):
    s, t = atom(B, d, b)[0]
    (x,), (y,) = s, t
    return x, y


def one_cut(B, d, verts, higher_only):
    """Is there a partition verts = U + V, no 1-cell V -> U, with every
    cell of degree >= 2 (higher_only) from U to V?"""
    ends = {b: zero_ends(B, d, b) for b in B if B[b] > 0}
    edges = [ends[b] for b in B if B[b] == 1]
    high = [ends[b] for b in B if B[b] >= (2 if higher_only else 1)]
    for mask in range(1 << len(verts)):
        U = {v for i, v in enumerate(verts) if mask >> i & 1}
        if all(x in U and y not in U for x, y in high) and \
           not any(x not in U and y in U for x, y in edges):
            return True
    return False


def main(N=4):
    bad = 0
    for m in range(N + 1):
        for n in range(N + 1):
            Dm, dDm = globe(m)
            Dn, dDn = globe(n)
            K, dK = tensor(Dm, dDm, Dn, dDn)
            S, dS = suspend(K, dK)
            k_ok = check(K, dK)
            s_ok = check(S, dS)
            # Sigma K: every basis element of degree >= 1 runs - -> +
            sus_cut = all(zero_ends(S, dS, b) == ('-', '+')
                          for b in S if S[b] >= 1)
            verts = [b for b in K if K[b] == 0]
            raw_cut = one_cut(K, dK, verts, True)
            ok = k_ok == (True, True) and s_ok == (True, True) and sus_cut \
                and raw_cut == (min(m, n) <= 1)
            bad += not ok
            print(f"m={m} n={n} |K|={len(K):3d} K slf/unital={k_ok} "
                  f"SigmaK slf/unital={s_ok} SigmaK one-cut={sus_cut} "
                  f"K one-cut={raw_cut}{'' if ok else '  <-- FAIL'}")
    print("ok" if not bad else f"FAILURES: {bad}")
    return bad


if __name__ == '__main__':
    sys.exit(main(int(sys.argv[1]) if len(sys.argv) > 1 else 4))
