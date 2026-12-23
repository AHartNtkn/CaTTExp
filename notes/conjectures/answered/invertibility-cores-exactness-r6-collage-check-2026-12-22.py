"""Finite checks for (COLL). No dependencies. Run with python3 -I."""

from itertools import product


def compose(g, f):
    return tuple(g[i] for i in f)


def actions(n):
    """Both endpoint categories are the one-object idempotent monoid."""
    for a, b in product(product(range(n), repeat=n), repeat=2):
        if compose(a, a) == a and compose(b, b) == b and compose(a, b) == compose(b, a):
            yield (tuple(range(n)), a), (tuple(range(n)), b)


def square_category(left, right):
    # p is carried to q over (a,b) exactly when b.p=q.a.
    points = range(len(left[0]))
    return {(p, a, b, q) for p, q in product(points, repeat=2)
            for a, b in product(range(2), repeat=2) if right[b][p] == left[a][q]}


def check_collages():
    # A functor of these square categories over the endpoints has no extra
    # choices on morphisms. The coordinate pair determines the square uniquely.
    tested = good = 0
    for n in range(1, 4):
        families = [(l, r, square_category(l, r)) for l, r in actions(n)]
        for (l, r, a), (ll, rr, b) in product(families, repeat=2):
            for f in product(range(n), repeat=n):
                over_base = all((f[p], i, j, f[q]) in b for p, i, j, q in a)
                cart = all(f[l[1][p]] == ll[1][f[p]] for p in range(n))
                cocart = all(f[r[1][p]] == rr[1][f[p]] for p in range(n))
                # Check all composites through the single crossing.
                module = all(f[l[i][r[j][p]]] == ll[i][rr[j][f[p]]]
                             for p in range(n) for i, j in product(range(2), repeat=2))
                assert (over_base and cart and cocart) == module
                tested += 1
                good += int(module)
    return tested, good


def check_posets():
    # A labelled linear extension fixes a direction for every possible edge.
    count = pairs = 0
    for size in range(1, 7):
        upper = [(i, j) for i in range(size) for j in range(i + 1, size)]
        for bits in product((False, True), repeat=len(upper)):
            edges = {edge for edge, use in zip(upper, bits) if use}
            if not edges or any((i, k) not in edges
                                for i, j in edges for h, k in edges if j == h):
                continue
            count += 1
            for p, q in edges:
                r = [int(x == q or (q, x) in edges) for x in range(size)]
                assert (r[p], r[q]) == (0, 1)
                assert all(r[i] <= r[j] for i, j in edges)
                pairs += 1
    return count, pairs


if __name__ == "__main__":
    print("Square assignments and bimodule maps", check_collages())
    print("Non-discrete posets and verified interval retractions", check_posets())
