"""Loops in the tuple quotient of rel-reduction-check-2026-12-22.md section 3.

At a groupoid point where the core M is a point and the fibre of G has q
points, the arrows of the tuple object forget entries, and all of them are
inverted.  So length N gives the classifying space of the poset P(q, N) of
nonempty partial functions N -> q.  It is the subdivision of the N-fold join
of q points.  The script computes its Betti numbers over F_2 from that
complex, and the rank on homology of the shift P(q, N) -> P(q, N + 1).

It also checks, for the walking triangle, that the tuple object over t is the
product of the interval a -> b with P(2, N).  Nothing else is checked."""
from itertools import combinations, product


def simplices(q, N, d):
    return [tuple(zip(S, v)) for S in combinations(range(N), d + 1)
            for v in product(range(q), repeat=d + 1)]


def rank(rows):
    piv = {}
    for r in rows:
        while r:
            h = r.bit_length()
            if h not in piv:
                piv[h] = r
                break
            r ^= piv[h]
    return len(piv)


def boundary(q, N, d):
    """Boundaries of the d-simplices, as bit vectors over (d-1)-simplices."""
    if d == 0:
        return [0 for _ in simplices(q, N, 0)]
    ix = {s: i for i, s in enumerate(simplices(q, N, d - 1))}
    return [sum(1 << ix[s[:i] + s[i + 1:]] for i in range(d + 1))
            for s in simplices(q, N, d)]


def cycles(q, N, d):
    rows, piv, out = boundary(q, N, d), {}, []
    for i, r in enumerate(rows):
        c = 1 << i
        while r:
            h = r.bit_length()
            if h not in piv:
                piv[h] = (r, c)
                break
            r, c = r ^ piv[h][0], c ^ piv[h][1]
        if not r:
            out.append(c)
    return out


def betti(q, N, d):
    return len(cycles(q, N, d)) - rank(boundary(q, N, d + 1))


def shift_rank(q, N, d):
    old, new = simplices(q, N, d), simplices(q, N + 1, d)
    ix = {s: i for i, s in enumerate(new)}
    img = [sum(1 << ix[old[i]] for i in range(len(old)) if c >> i & 1)
           for c in cycles(q, N, d)]
    b = boundary(q, N + 1, d + 1)
    return rank(b + img) - rank(b)


for q in (1, 2, 3):
    for N in (1, 2, 3, 4):
        bs = [betti(q, N, d) for d in range(N)]
        sh = [shift_rank(q, N, d) for d in range(N)]
        assert bs[-1] == (q - 1) ** N + (N == 1)
        assert sh == [1] + [0] * (N - 1)
        print(f"q={q} N={N} Betti={bs} rank of shift={sh}")


def partial(q, N):
    return [f for f in product([None, *range(q)], repeat=N) if any(x is not None for x in f)]


def forget(f, g):
    return all(y is None or x == y for x, y in zip(f, g))


# Walking triangle: over t, G is (f -> g) + (a -> b), two copies of a -> b.
# A tuple is a point l of a -> b and entries (copy, l); an arrow is l <= l'
# with an arrow of the same copy at every entry that is kept.
for N in (1, 2, 3):
    ob = [(l, tuple(None if c is None else (c, l) for c in f))
          for l in (0, 1) for f in partial(2, N)]
    def arrow(s, t):
        return s[0] <= t[0] and all(
            y is None or (x is not None and x[0] == y[0] and x[1] <= y[1])
            for x, y in zip(s[1], t[1]))
    strip = lambda s: tuple(None if x is None else x[0] for x in s[1])
    assert all(arrow(s, t) == (s[0] <= t[0] and forget(strip(s), strip(t)))
               for s in ob for t in ob)
    print(f"triangle N={N}: tuple object = interval x P(2,{N}), {len(ob)} points")
