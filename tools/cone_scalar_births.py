#!/usr/bin/env python3
"""The test case of conservativity-reduction.md §9 (G): the cone over (X, C, f, a : 1_f -> 1_f).

Used by notes/reviews/looped-index-gluing-check-2026-12-22.md §3. In the hom (c, C) of the
free cone, the 2-cells on p_f that end at p_X * a^n form the classifying space of the braid
group Br_n, and p_a : 1 -> p_f * a creates one strand at the wall p_f. The values P(w), for w
a word in n copies of a, are ways of creating n strands:

    (i_1, ..., i_n) g      insert the k-th strand at height i_k (0 <= i_k < k), then act by g.

Relations, read off a Gray presentation (the only 4-dimensional relations of the free cone):
  slide   inserting above a neighbour = inserting below it, then crossing on the wall side;
  swap    two insertions at different heights can be done in either order.
There is one relation cell for each. For n = 2 no higher cells exist, so the space of values is
the graph below. We check that it is a line on which the braiding l acts by translation, and
that without 'swap' (or without the cone) l is not absorbed. For n = 3 we check connectedness.
Braids in Br_3 are given by the reduced Burau matrices at t = 2, up to checking only that
words found equal are equal in the group; no faithfulness is used.
"""
from fractions import Fraction as F


def n2(window, swap=True):
    """Vertices (i, k): insertions (0, i), then the k-th power of the crossing."""
    V = [(i, k) for i in (0, 1) for k in range(-window, window + 1)]
    E = [((1, k), (0, k + 1)) for k in range(-window, window)]
    if swap:
        E += [((1, k), (0, k)) for k in range(-window, window + 1)]
    return V, E


def comps(V, E):
    p = {v: v for v in V}

    def find(v):
        while p[v] != v:
            p[v] = p[p[v]]
            v = p[v]
        return v
    for a, b in E:
        p[find(a)] = find(b)
    return find


def mul(a, b):
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(2)) for j in range(2)) for i in range(2))


T = F(2)
ONE = ((F(1), F(0)), (F(0), F(1)))
S1 = ((-T, F(1)), (F(0), F(1)))
S2 = ((F(1), F(0)), (T, -T))


def inv(m):
    (a, b), (c, d) = m
    e = a * d - b * c
    return ((d / e, -b / e), (-c / e, a / e))


def n3_neighbours(v, swap=True):
    """Neighbours of (i2, i3, g) by the relations, in both directions."""
    i, j, g = v
    s = {1: S1, 2: S2}
    out = []
    # slide at the last insertion: (i, j+1) g = (i, j) s_{j+1} g
    if j >= 1:
        out.append((i, j - 1, mul(s[j], g)))
    if j <= 1:
        out.append((i, j + 1, mul(inv(s[j + 1]), g)))
    # slide at the second insertion, when the third strand is outside the pair
    if j == 0:
        out.append((1 - i, 0, mul(S2 if i == 1 else inv(S2), g)))
    if j == 2:
        out.append((1 - i, 2, mul(S1 if i == 1 else inv(S1), g)))
    if swap:
        # insertions 1, 2 : (0, 1) = (0, 0)
        out.append((1 - i, j, g))
        # insertions 2, 3 : insert at i then at j > i  =  insert at j - 1 then at i
        if j > i:
            out.append((j - 1, i, g))
        else:
            out.append((j, i + 1, g))
    return out


def reach(start, goal, depth, **kw):
    seen, front = {start}, [start]
    for _ in range(depth):
        front = [w for v in front for w in n3_neighbours(v, **kw) if w not in seen]
        front = list(dict.fromkeys(front))
        seen.update(front)
        if goal in seen:
            return True
    return False


def main():
    assert mul(mul(S1, S2), S1) == mul(mul(S2, S1), S2)
    N = 50
    V, E = n2(N)
    f = comps(V, E)
    deg = {v: sum(v in e for e in E) for v in V}
    assert len({f(v) for v in V}) == 1 and len(E) == len(V) - 1        # a tree
    assert max(deg.values()) == 2                                      # in fact a line
    assert set(((i, k + 1), (j, m + 1)) for (i, k), (j, m) in E if max(k, m) < N - 1) <= set(E)
    print('n = 2: the space of values is a line; the braiding moves it by one step')
    V, E = n2(N, swap=False)
    f = comps(V, E)
    assert f((0, 0)) != f((0, 1))
    print('n = 2 without the swap of births: the braiding is not absorbed (control)')
    b = (0, 0, ONE)
    for name, s in (('s1', S1), ('s2', S2)):
        assert reach(b, (0, 0, s), 8), name
        assert not reach(b, (0, 0, s), 8, swap=False), name
    print('n = 3: both crossings are absorbed; not without the swap (control, depth 8)')


if __name__ == '__main__':
    main()
