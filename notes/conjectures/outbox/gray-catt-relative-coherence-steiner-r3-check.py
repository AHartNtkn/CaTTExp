"""Finite checks for the shared-interchanger counterexample. Run with python3 -B."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "tools"))
from catt import (STAR, arr, check_ctx, comp2, glue_tree, infer, maximal_vars,
                  sub_from, subst_tm, subst_ty, tree_ctx, v)
from ct_suspension import susp_ctx, susp_tm
from rc_oracle import top_chain
from relative_coherence import relative_coherence_middle_wire as wire
from steiner import Complex, ch_add


def declare(ctx, s, t):
    assert infer(ctx, s) == infer(ctx, t)
    return ctx + (arr(infer(ctx, s), s, t),)


def extend(ctx, small, images):
    """Check a suspended substitution, adjoining the missing final variables."""
    sphere = susp_ctx(small)
    images = list(images)
    prefix = len(images)
    for i, ty in enumerate(sphere):
        expected = subst_ty(ty, images)
        if i >= prefix:
            images.append(v(len(ctx)))
            ctx += (expected,)
        assert infer(ctx, images[i]) == expected, i
    check_ctx(ctx)
    return ctx, tuple(images)


def ordinary(m):
    # f, g, uv, uv', u'v, u'v', then xi, zeta, d, e, B0, A1, A0, B1
    c = (STAR,) * 6
    for i, j in [(0, 2), (5, 1), (0, 1), (0, 1), (2, 3), (3, 5), (2, 4), (4, 5)]:
        c = declare(c, v(i), v(j))
    c = declare(c, comp2(c, 0, v(10), v(11)), comp2(c, 0, v(12), v(13)))
    j = comp2(c, 0, comp2(c, 0, v(6), v(14)), v(7))
    s0, s1 = infer(c, j)[2:]
    for s, t in [(v(8), s0), (v(8), s0), (s1, v(9)), (s1, v(9))]:
        c = declare(c, s, t)
    return extend(c, m, [v(0), v(1), v(8), s0, s1, v(9), v(15), v(16), j, v(17), v(18)])


def interchanger(g, alpha, beta):
    # The directed L head on two consecutive suspended intervals.
    p = tree_ctx(glue_tree(2, 0, 2))
    a, b = map(v, maximal_vars(p))
    u, up = infer(p, a)[2:]
    w, wp = infer(p, b)[2:]
    s = comp2(p, 1, comp2(p, 0, u, b), comp2(p, 0, a, wp))
    t = comp2(p, 1, comp2(p, 0, a, w), comp2(p, 0, up, b))
    sub = sub_from(p, g, dict(zip(maximal_vars(p), [alpha, beta])))
    return ('coh', p, arr(infer(p, s), s, t), sub)


def gray(c):
    g = (STAR,) * 3
    for i, j in [(0, 2), (0, 2), (0, 1), (0, 1), (1, 2), (1, 2)]:
        g = declare(g, v(i), v(j))
    f, h, u, up, w, wp = map(v, range(3, 9))
    paths = [comp2(g, 0, a, b) for a in (u, up) for b in (w, wp)]
    for s, t in [(f, paths[0]), (paths[-1], h), (f, h), (f, h), (u, up), (w, wp)]:
        g = declare(g, s, t)
    a, b = v(13), v(14)
    steps = [comp2(g, 0, left, right) for left, right in [(u, b), (a, wp), (a, w), (up, b)]]
    return extend(g, c, [v(0), v(2), f, h, *paths, *map(v, range(9, 13)),
                         *steps, interchanger(g, a, b)])


def check_tables(name, ctx, failures, odd_dual=False):
    k = Complex(ctx)
    # Use the signed differential. Common terms can cancel.
    for i in range(len(ctx)):
        boundary = dict(ch_add(k.dp[i], k.dm[i], -1))
        k.dm[i] = tuple((j, -n) for j, n in boundary.items() if n < 0)
        k.dp[i] = tuple((j, n) for j, n in boundary.items() if n > 0)
        if odd_dual and k.deg[i] % 2:
            k.dm[i], k.dp[i] = k.dp[i], k.dm[i]
    assert k.is_strong_steiner()
    bad = {}
    for i, ty in enumerate(ctx):
        assert not k.d(k.d(((i, 1),)))
        actual = []
        while ty != STAR:
            actual.append(tuple(top_chain(ctx, t) for t in ty[2:]))
            ty = ty[1]
        actual.reverse()
        if odd_dual:
            for r in range(0, len(actual), 2):
                actual[r] = actual[r][::-1]
        atom = k.atom(i)
        mismatch = [r for r, row in enumerate(actual) if row != atom[r]]
        if mismatch:
            bad[i] = mismatch
    assert bad == failures, (name, bad)
    print(f"{name}: {len(ctx)} generators, strong linearization, differing rows {bad}")


def paths(ctx, start, end):
    def walk(i):
        if i == end:
            yield ()
        for j, ty in enumerate(ctx):
            if ty != STAR and ty[1] == STAR and ty[2] == v(i):
                for tail in walk(ty[3][1]):
                    yield (j,) + tail
    return set(walk(start))


def main():
    m = wire.check_context()
    c, mc = ordinary(m)
    g, cg = gray(c)
    assert paths(c, 0, 1) == {(8,), (9,), (6, 10, 11, 7), (6, 12, 13, 7)}
    assert paths(g, 0, 2) == {(3,), (4,), (5, 7), (5, 8), (6, 7), (6, 8)}
    check_tables("middle wire", m, {13: [0, 1], 14: [0, 1]})
    check_tables("word hom", c, {23: [1, 2], 24: [1, 2]})
    check_tables("strict quotient", g, {})
    check_tables("odd dual strict quotient", g, {}, odd_dual=True)
    paste, exchange, corners = wire.check_generic_exchange()
    tiles, changes = wire.check_tiles(m, paste, exchange, corners)
    for term in tiles + changes:
        for ctx, sigma in [(c, mc), (g, cg)]:
            term = subst_tm(susp_tm(term), sigma)
            infer(ctx, term)
    vertices, edges = wire.check_diagonal_necklaces()
    assert edges - vertices + 1 == 1
    print(f"Both substitutions typed, {len(tiles)} tiles and {len(changes)} corner comparisons lifted")
    print(f"Connected necklace graph with {vertices} vertices and {edges} edges, first Betti number 1")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the mathematical checks")
    main()
