#!/usr/bin/env python3
"""Combinatorics behind step 1 of Theorem HSS (notes/unified-engine.md 5.3).

Hom-degree-0 model of the raw crossing hom A(0,m) of an acyclic context: raw
terms are composition trees over a directed graph on 0..m, and a tree's *outer
zero-image* is the set of intermediate vertices at its root.  Unit heads and
heads of positive degree are left out; they carry the same outer-image data.

For a flag U_0 < ... < U_n of nonempty vertex sets, G(flag) is the image of
E'_{U_0}(E'_{U_1}(...E'_{U_n}(A)...)).

Checked, for every graph listed:
  1. the single-level diagram V |-> E'_V(A) is NOT contravariant in V: some
     tree lies in G({V}) and not in G({V'}) with V' < V  (from length 3 on);
  2. dropping a level of a flag gives an inclusion G(flag) <= G(subflag);
  3. for every tree x, P_x = {flags with x in G(flag)} is closed under
     subflags, contains {T} (T = outer image of x), and is closed under
     adding T, so P_x contracts by  flag <= flag+{T} >= {T};
  4. the Euler characteristic of the nerve of P_x is 1 (independent of 3).
"""
from functools import lru_cache
from itertools import combinations, product


def subsets(s):
    s = sorted(s)
    return [frozenset(c) for r in range(1, len(s) + 1) for c in combinations(s, r)]


def flags(sets):
    out = []

    def go(fl):
        if fl:
            out.append(tuple(fl))
        for s in sets:
            if not fl or fl[-1] < s:
                go(fl + [s])
    go([])
    return out


def euler(poset):
    """Euler characteristic of the nerve of a finite poset of frozensets."""
    poset = sorted(poset, key=len)
    val = {}
    for p in poset:
        val[p] = 1 - sum(val[q] for q in val if q < p)
    return sum(val.values())


def run(m, edges):
    @lru_cache(None)
    def terms(a, b):
        out = {("var", a, b, k) for k in range(edges.count((a, b)))}
        for T in subsets(range(a + 1, b)):
            v = [a, *sorted(T), b]
            for args in product(*(terms(p, q) for p, q in zip(v, v[1:]))):
                out.add(("comp", tuple(v), args))
        return frozenset(out)

    @lru_cache(None)
    def G(a, b, flag):
        flag = tuple(f for f in (frozenset(x for x in U if a < x < b) for U in flag) if f)
        if not flag:
            return terms(a, b)
        U, rest = flag[0], flag[1:]
        out = set()
        # E'_U(D): outer image T <= U, arguments in E' of the blocks of D
        for T in subsets(U):
            v = [a, *sorted(T), b]
            pools = []
            for p, q in zip(v, v[1:]):
                inner = frozenset(x for x in U if p < x < q)
                pools.append(G(p, q, ((inner,) if inner else ()) + rest))
            for args in product(*pools):
                out.add(("comp", tuple(v), args))
        return frozenset(out)

    S = [V for V in subsets(range(1, m)) if G(0, m, (V,))]
    F = flags(S)
    val = {f: G(0, m, f) for f in F}
    crossing = {t for t in terms(0, m) if t[0] == "comp"}
    naive = sum(1 for V in S for W in S if V < W and not val[(W,)] <= val[(V,)])
    for f in F:
        for i in range(len(f)):
            g = f[:i] + f[i + 1:]
            if g:
                assert val[f] <= val[g], (f, g)
    for x in crossing:
        T = frozenset(x[1][1:-1])
        P = {frozenset(f) for f in F if x in val[f]}
        assert frozenset([T]) in P
        assert all(p | {T} in P for p in P)
        assert euler(P) == 1
    return len(crossing), len(F), naive


if __name__ == "__main__":
    path = lambda m: [(i, i + 1) for i in range(m)]
    cases = [(m, path(m)) for m in (2, 3, 4, 5)]
    cases += [(3, path(3) + [(0, 2)]), (3, path(3) + [(1, 3), (0, 3)]),
              (4, path(4) + [(1, 3)]), (4, path(4) + [(0, 2), (2, 4), (1, 2)])]
    for m, e in cases:
        c, f, n = run(m, e)
        print(f"0..{m}, extra {e[m:]}: {c} crossing trees, {f} flags, all P_x contractible;"
              f" single-level inclusions failing: {n}")
