"""Independent check of the closed-body counterexample (heads-r2 answer, sections 1-4).

The answer picks weights in F_2^2 and checks that they fit. Here no weights are
chosen. Take the free vector space (over Q and over F_2) on the arrow constants
L_j(s), R_i(s), P_{s,t}. Every closed 2-cell that the hypotheses force gives a
relation: the action squares of L and R for all body changes, and d10, d11, d01.
The query L_0(a_0) => R_0(a_0) can be excluded by some additive weight iff its
difference vector is outside the span. Bodies: all binary words in 1_x up to the
given depth.
"""
from itertools import product

I = "I"
a = (I, (I, I))


def bodies(depth):
    out = {I}
    for _ in range(depth):
        out |= set(product(out, repeat=2))
    return sorted(out, key=str)


def vec(*terms):
    v = {}
    for c, k in terms:
        if k is not None:
            v[k] = v.get(k, 0) + c
    return {k: c for k, c in v.items() if c}


def P(s, t):
    return None if s == t else ("P", s, t)     # P_{s,s} is the identity


def L(j, s):
    return ("L", j, s)


def R(i, s):
    return ("R", i, s)


def b(i, j):
    return (a[i], a[j])


def in_span(rows, target, p):
    """Gaussian elimination over F_p on sparse vectors."""
    pivots = {}

    def reduce(v):
        v = {k: c % p for k, c in v.items() if c % p}
        while True:
            k = next((k for k in v if k in pivots), None)
            if k is None:
                return v
            c = v[k]
            for k2, c2 in pivots[k].items():
                n = (v.get(k2, 0) - c * c2) % p
                if n:
                    v[k2] = n
                else:
                    v.pop(k2, None)

    for r in rows:
        r = reduce(r)
        if r:
            k = min(r, key=str)
            inv = pow(r[k], -1, p)
            new = {x: c * inv % p for x, c in r.items()}
            for q, row in list(pivots.items()):    # keep fully reduced
                if k in row:
                    c = row[k]
                    pivots[q] = {x: y for x in {*row, *new}
                                 if (y := (row.get(x, 0) - c * new.get(x, 0)) % p)}
            pivots[k] = new
    return not reduce(target)


def run(depth, p):
    B = bodies(depth)
    squares = []
    for s, t in product(B, repeat=2):
        for j in range(2):
            if s != t:
                squares.append(vec((1, L(j, s)), (1, P((s, a[j]), (t, a[j]))), (-1, L(j, t))))
                squares.append(vec((1, R(j, s)), (1, P((a[j], s), (a[j], t))), (-1, R(j, t))))
    d = [vec((1, L(0, a[1])), (-1, R(1, a[0]))),
         vec((1, R(1, a[1])), (-1, L(1, a[1]))),
         vec((1, L(1, a[0])), (-1, R(0, a[1])))]
    query = vec((1, L(0, a[0])), (-1, R(0, a[0])))
    U = ((1, P(b(0, 0), b(1, 0))), (1, P(b(1, 0), b(1, 1))))
    W = ((1, P(b(0, 0), b(0, 1))), (1, P(b(0, 1), b(1, 1))))
    D = ((-1, P(b(0, 0), b(1, 1))),)
    triU, triW = vec(*U, *D), vec(*W, *D)
    base = squares + d
    assert not in_span(base, query, p)                 # separated
    assert not in_span(base + [triU], query, p)        # one triangle: no marked return
    assert not in_span(base + [triW], query, p)
    assert in_span(base + [triU, triW], query, p)      # both triangles: marked return
    square = vec(*U, *((-c, k) for c, k in W))
    assert in_span(base + [square], query, p)          # one law U => W already gives it
    assert not in_span(base + [triU], triW, p)         # triangles are independent
    assert not in_span(base + [triW], triU, p)
    without_d = [in_span(base[:-3] + [square] + d[:i] + d[i + 1:], query, p) for i in range(3)]
    assert without_d == [False] * 3                    # each d is used
    print(f"depth {depth}, {len(B)} bodies, p = {p}: {len(squares)} squares; "
          "query outside the span, inside it once U => W is added")


if __name__ == "__main__":
    for depth, p in product((2, 3), (2, 1000003)):
        run(depth, p)
