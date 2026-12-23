"""Concrete CaTT check of the four-dimensional obstruction. Run with python3."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "tools"))
from catt import (STAR, arr, chain_tree, check_ctx, coh_between, comp2, infer,
                  maximal_vars, src, tdim_tm, tgt, tree_ctx, v)


def maximal(P):
    return [v(i) for i in maximal_vars(P)]


def layer(P, x, e):
    return comp2(P, 1, comp2(P, 0, x, src(P, e)), comp2(P, 0, tgt(P, x), e))


def horizontal(P, x, e):
    return comp2(P, 0, x, e)


def comparison(D, tree, args, body):
    P = tree_ctx(tree)
    a, b = (body(P, op, *maximal(P)) for op in (horizontal, layer))
    result = coh_between(D, tree, args, a, b)
    infer(D, result)
    return result


def example():
    D = (STAR,) * 5
    for i, j in [(0, 1), (1, 2), (2, 3), (0, 2), (1, 3), (3, 4), (3, 4), (3, 4)]:
        D += (arr(STAR, v(i), v(j)),)
    p, q, k, r, s, e, mid, end = map(v, range(5, 13))
    for a, b in [(r, comp2(D, 0, p, q)), (comp2(D, 0, q, k), s), (e, mid), (mid, end)]:
        D += (arr(infer(D, a), a, b),)
    check_ctx(D)
    F, G, E, H = map(v, range(13, 17))
    path = chain_tree(3)
    P = tree_ctx(path)
    i, j, l = maximal(P)
    alpha = coh_between(D, path, [p, q, k], comp2(P, 0, comp2(P, 0, i, j), l),
                        comp2(P, 0, i, comp2(P, 0, j, l)))
    X, Y = comp2(D, 0, F, k), comp2(D, 0, p, G)
    assert src(D, alpha) == tgt(D, X) and tgt(D, alpha) == src(D, Y)

    column, pair = chain_tree(1), chain_tree(2)
    big = comparison(D, (pair, pair), [comp2(D, 1, X, alpha), Y, E, H],
                     lambda P, op, x, y, a, b: comp2(P, 1, op(P, x, a), op(P, y, b)))
    left = comparison(D, (column, (), column), [F, k, E],
                      lambda P, op, f, u, a: op(P, comp2(P, 0, f, u), a))
    right = comparison(D, ((), column, column), [p, G, H],
                       lambda P, op, u, g, b: op(P, comp2(P, 0, u, g), b))
    bridge = comp2(D, 0, alpha, mid)
    first = comp2(D, 1, left, comp2(D, 1, bridge, src(D, right)))
    second = comp2(D, 1, tgt(D, left), comp2(D, 1, bridge, right))
    small = comp2(D, 2, first, second)
    return D, big, small, alpha


def check():
    D, big, small, alpha = example()
    # Evaluate just the 1- and 2-cells occurring in the two inferred types.
    # Each nonempty 2-list entry records the left and right paths of a whisker.
    def value(t):
        n = tdim_tm(D, t)
        if n == 1:
            return (t,) if t[0] == 'v' else sum((value(t[3][i]) for i in maximal_vars(t[1])), ())
        assert n == 2
        if t[0] == 'v':
            return (((), t, ()),)
        if t == alpha:
            assert value(src(D, t)) == value(tgt(D, t))
            return ()
        a, b = (t[3][i] for i in maximal_vars(t[1]))
        x, y = value(a), value(b)
        if tdim_tm(D, a) == 1:
            return tuple((x + l, z, r) for l, z, r in y)
        if tdim_tm(D, b) == 1:
            return tuple((l, z, r + y) for l, z, r in x)
        if tgt(D, a) == src(D, b):
            return x + y
        assert t == horizontal(D, a, b)
        return (((), ('horizontal', x, y), ()),)

    for t in (big, small):
        infer(D, t)
        assert tdim_tm(D, t) == 3
    for face in (src, tgt):
        a, b = face(D, big), face(D, small)
        assert infer(D, a) == infer(D, b)
        assert value(a) == value(b)
    assert src(D, big) != src(D, small)
    assert len(value(src(D, big))) == 2 and len(value(tgt(D, big))) == 4

    def seams(t):
        # Read first arguments of the two actual horizontal occurrences.
        def arguments(u):
            if u[0] == 'v' or u == alpha:
                return []
            a, b = (u[3][i] for i in maximal_vars(u[1]))
            if tdim_tm(D, a) == tdim_tm(D, b) == 2 and tgt(D, a) != src(D, b):
                return [a]
            return arguments(a) + arguments(b)
        x, y = arguments(src(D, t))
        return tgt(D, x), src(D, y)

    assert seams(big) == (tgt(D, alpha), tgt(D, alpha))
    assert seams(small) == (src(D, alpha), tgt(D, alpha))
    def contains_pq(m):
        if value(m) == (v(5), v(6)):
            return True
        return m[0] != 'v' and any(contains_pq(m[3][i]) for i in maximal_vars(m[1]))

    # The W targets have no horizontal occurrences, so their counts are zero.
    for term, expected in [(big, 0), (small, 1)]:
        assert all(z[0] == 'v' for _, z, _ in value(tgt(D, term)))
        x, y = seams(term)
        assert contains_pq(x) - contains_pq(y) == expected
    print("CaTT typing, both boundary values, literal seams and differences 0 and 1 verified.")


if __name__ == "__main__":
    check()
