"""Finite checks for the Gray rank argument. Run with Python 3."""
from collections import defaultdict, deque
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'tools'))
import _toolpath  # noqa: F401,E402
from catt import (TypeError_, arr, chain_tree, comp2, disc_tree, glue_tree, infer,
                  src, tree_ctx, sub_from, subst_tm, subst_ty, tdim, tgt, v,
                  ucomp)  # noqa: E402
from semistrict_surface_equal_rank import identity, slots, suspend  # noqa: E402


def check_unary(rank, left, length):
    """One moving column, with a full stationary path as coefficient."""
    moving = suspend(chain_tree(2), rank - 1)
    arrows = chain_tree(length)
    ctx = tree_ctx(arrows + moving if left else moving + arrows)
    terms = slots(ctx)
    a, b = terms[-2:] if left else terms[:2]
    first, *rest = terms[:-2] if left else terms[2:]
    f = first
    for arrow in rest:
        f = comp2(ctx, 0, f, arrow)

    def whisker(x):
        return comp2(ctx, 0, f, x) if left else comp2(ctx, 0, x, f)

    whole = whisker(comp2(ctx, rank - 1, a, b))
    pieces = comp2(ctx, rank - 1, whisker(a), whisker(b))
    assert infer(ctx, whole) == infer(ctx, pieces)
    x = src(ctx, a)
    assert infer(ctx, whisker(identity(ctx, x))) == infer(ctx, identity(ctx, whisker(x)))
    if length == 1:
        target = tree_ctx(moving)
        u, w = slots(target)
        unit = identity(target, v(0 if left else 1))
        sigma = sub_from(ctx, target, {a[1]: u, b[1]: w, f[1]: unit})

        def action(x):
            return comp2(target, 0, unit, x) if left else comp2(target, 0, x, unit)

        assert subst_tm(whole, sigma) == action(comp2(target, rank - 1, u, w))
        assert subst_tm(pieces, sigma) == comp2(target, rank - 1, action(u), action(w))
        assert infer(target, subst_tm(whole, sigma)) == infer(target, subst_tm(pieces, sigma))
    else:
        if left:
            nested = comp2(ctx, 0, first, comp2(ctx, 0, rest[0], a))
        else:
            nested = comp2(ctx, 0, comp2(ctx, 0, a, first), rest[0])
        assert infer(ctx, nested) != infer(ctx, whisker(a))


def chains(counts):
    """Directed tensor edges labelled by all their stationary vertices."""
    def paths(v):
        if v == counts:
            yield ()
        for i, stop in enumerate(counts):
            if v[i] < stop:
                w = list(v)
                w[i] += 1
                for suffix in paths(tuple(w)):
                    yield ((i, v),) + suffix

    seen = set()
    for path in paths((0,) * len(counts)):
        chain = frozenset(path)
        assert tuple(sorted(chain, key=lambda e: sum(e[1]))) == path
        assert chain not in seen
        seen.add(chain)
    return len(seen)


def saturate(ctx, rank, records):
    """Witness search at a fixed budget. Input records are checked heads and lower labels."""
    waiting = defaultdict(list)
    queue = deque((ty, v(i)) for i, ty in enumerate(ctx) if tdim(ty) + 1 == rank)
    reached = {}

    def fire(rule):
        arity, head, rho, needs = rule
        args = tuple(reached[needs[i]] if i in needs else t for i, t in enumerate(rho))
        queue.append((subst_ty(head, rho), ('coh', arity, head, args)))

    for arity, head, rho in records:
        needs = {i: subst_ty(ty, rho) for i, ty in enumerate(arity) if tdim(ty) + 1 == rank}
        rule = arity, head, rho, needs
        remaining = set(needs.values())
        if not remaining:
            fire(rule)
        for premise in remaining:
            waiting[premise].append((rule, remaining))
    while queue:
        ty, witness = queue.popleft()
        if ty in reached:
            continue
        reached[ty] = witness
        for rule, remaining in waiting[ty]:
            remaining.remove(ty)
            if not remaining:
                fire(rule)
    return reached


def check_search(rank, length):
    """Exhaust the temporal composition and identity fragment on a line."""
    ctx = tree_ctx(suspend(chain_tree(length), rank - 1))
    arrows = slots(ctx)
    points = [src(ctx, t) for t in arrows] + [tgt(ctx, arrows[-1])]
    arity = tree_ctx(glue_tree(rank, rank - 1, rank))
    head = ucomp(arity)[2]
    first, second = slots(arity)
    records = []
    for p in points:
        _, disc, unit_head, labels = identity(ctx, p)
        records.append((disc, unit_head, labels))
    for p, q, r in product(points, repeat=3):
        layout = {src(arity, first)[1]: p, tgt(arity, first)[1]: q, tgt(arity, second)[1]: r}
        rho = tuple(layout.get(i, v(i)) if tdim(ty) + 1 < rank else None
                    for i, ty in enumerate(arity))
        records.append((arity, head, rho))
    found = saturate(ctx, rank, reversed(records))
    expected = {arr(infer(ctx, p), p, q) for i, p in enumerate(points) for q in points[i:]}
    assert set(found) == expected
    for ty, witness in found.items():
        assert infer(ctx, witness) == ty
    return len(found)


def check_corner(a, c, b=None):
    """Build genuine attaching maps and try both c-orders of each d-corner."""
    d = c + 1
    column = disc_tree(d - a - 1)
    columns = (column, column) if b else (column, disc_tree(c - a - 1), column)
    ctx = tree_ctx(suspend(columns, a))
    u, *middle, w = slots(ctx)

    def face(t, height, side):
        for _ in range(d - height):
            t = (src, tgt)[side](ctx, t)
        return t

    def pair(x, y):
        return comp2(ctx, a, x, y)

    def left(x, sign=0):
        return pair(x, face(w, b, sign) if b else middle[0])

    def right(y, sign=0):
        return pair(face(u, b, sign) if b else middle[0], y)

    u1, w1 = v(len(ctx)), v(len(ctx) + 1)
    ctx += (infer(ctx, u), infer(ctx, w))
    x, y = v(len(ctx)), v(len(ctx) + 1)
    ctx += (arr(infer(ctx, left(u)), left(u), left(u1)),
            arr(infer(ctx, right(w)), right(w), right(w1)))
    for i, j in product((0, 1), repeat=2):
        p, q = face(u, c, i), face(w, c, j)
        rx = comp2(ctx, b, x, right(q, 1)) if b else pair(x, q)
        ry = comp2(ctx, b, y, left(p, 1)) if b else pair(p, y)
        for first, second in ((rx, ry), (ry, rx)):
            for level in (d, d+1):
                l, r = (first, second) if level > d else (tgt(ctx, first), src(ctx, second))
                arity = tree_ctx(glue_tree(level, c, level))
                try:
                    sub_from(arity, ctx, dict(zip((t[1] for t in slots(arity)), (l, r))))
                except TypeError_ as exc:
                    assert 'unify clash' in str(exc)
                else:
                    raise AssertionError('literal seam between moving positions')
        if b and b + 1 < c:
            # The intermediate seam is the b-exchange on two (b+1)-faces.
            l = b + 1
            z, t = face(u, l, 1), face(w, l, 0)
            lhs = comp2(ctx, b, left(z), right(t, 1))
            rhs = comp2(ctx, b, right(t), left(z, 1))
            assert lhs != rhs and infer(ctx, lhs) == infer(ctx, rhs)
            ex = comp2(ctx, b, x, right(t, 1))
            ey = comp2(ctx, b, y, left(z, 1))
            for _ in range(d + 1 - l):
                ex, ey = tgt(ctx, ex), src(ctx, ey)
            assert ex == lhs and ey == rhs


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for args in product(range(2, 8), (False, True), (1, 2)):
        check_unary(*args)
    print('24 unary profiles, 12 identity substitutions, 12 bracketing controls')
    assert chains((1, 1)) == 2
    assert chains((2, 2, 2)) == 90
    assert chains((2, 2, 2, 2)) == 2520
    print('2612 tensor paths recovered from their chains')
    assert sum(check_search(rank, 8) for rank in range(1, 6)) == 225
    print('225 witnesses reconstructed and checked, 180 reverse queries excluded in fragment')
    for a, c in combinations(range(1, 7), 2):
        check_corner(a, c)
    for a, b, c in combinations(range(1, 7), 3):
        check_corner(a, c, b)
    print('35 overlap contexts, 560 literal clashes, 40 intermediate seam checks')
