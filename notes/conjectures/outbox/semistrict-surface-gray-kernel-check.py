"""Finite checks of the exchange disk and the two shared-boundary constructions.

Tuples (cut, left, right) are products. Leaves have a name, rank and face
index. Inputs below the first cut are implicit. This is a word calculation,
not a type checker for coherence heads or a proof of the rank argument.
"""

from collections import deque
from functools import cache
from itertools import combinations, product


@cache
def rank(term):
    name, a, b = term
    return a if isinstance(name, str) else max(rank(a), rank(b))


def face(term, level, side):
    if rank(term) <= level:
        return term
    cut, a, b = term
    if isinstance(cut, str):
        return cut, level, side
    if level <= cut:
        return face(b if side else a, level, side)
    return cut, face(a, level, side), face(b, level, side)


def exchange(a, b, cut, level, side):
    if side:
        return level, (cut, face(a, level, 0), b), (cut, a, face(b, level, 1))
    return level, (cut, a, face(b, level, 0)), (cut, face(a, level, 1), b)


@cache
def flips(term):
    k, a, b = term
    if isinstance(k, str):
        return ()
    out = [(k, other, b) for other in flips(a)]
    out.extend((k, a, other) for other in flips(b))
    i = a[0]
    if isinstance(i, int) and i == b[0] and i < k:
        for side, x, y in [(0, a[1], b[2]), (1, b[1], a[2])]:
            if min(rank(x), rank(y)) > k and exchange(x, y, i, k, side) == term:
                out.append(exchange(x, y, i, k, 1 - side))
    return tuple(out)


def orbit(term):
    queue = deque([term])
    seen = {term}
    while queue:
        for other in flips(queue.popleft()):
            if other not in seen:
                seen.add(other)
                queue.append(other)
    return seen


def check_disk(i, j, k, p, q):
    x, y = ("x", p, 0), ("y", q, 0)
    forms = {}
    for path, u, v in product(range(2), repeat=3):
        pairs = ([(face(x, k, 0), y), (x, face(y, k, 1))] if path
                 else [(x, face(y, k, 0)), (face(x, k, 1), y)])
        a, b = (exchange(m, n, i, j, s) for (m, n), s in zip(pairs, [u, v]))
        assert face(b, k, 0) in orbit(face(a, k, 1))
        forms[path, u, v] = k, a, b
    start = forms[0, 0, 0]
    assert len(set(forms.values())) == 8 and orbit(start) == set(forms.values())
    for (path, u, v), term in forms.items():
        neighbors = {forms[path, 1-u, v], forms[path, u, 1-v]}
        if u == v:
            neighbors.add(forms[1-path, u, v])
        assert set(flips(term)) == neighbors
        for side in [0, 1]:
            for level in range(i+1, max(p, q)):
                assert face(term, level, side) in orbit(face(start, level, side))


def check_overlap(a, c, b=None):
    """Test the matching equations without assuming any unit equations."""
    d = c + 1
    u, v = ("u", d, 0), ("v", d, 0)
    x, y = ("X", d+1, 0), ("Y", d+1, 0)
    minus, plus = (0, 1)
    if b is None:
        g = ("g", c, 0)
        left = lambda z: (a, z, g)
        right = lambda z: (a, g, z)
        right_partner = lambda z: z
        left_partner = lambda z: z
        edge_cut = a
    else:
        assert a < b and c == b+1
        left = lambda z: (a, z, face(v, b, minus))
        right = lambda z: (a, face(u, b, minus), z)
        right_partner = lambda z: (a, face(u, b, plus), z)
        left_partner = lambda z: (a, z, face(v, b, plus))
        edge_cut = b

    def at(term, level, side):
        if rank(term) <= level:
            return term
        if term == x:
            return face(left(("u", d, side)), level, side)
        if term == y:
            return face(right(("v", d, side)), level, side)
        cut, l, r = term
        if isinstance(cut, str):
            return face(term, level, side)
        if level <= cut:
            return at(r if side else l, level, side)
        return cut, at(l, level, side), at(r, level, side)

    def equal_lower(l, r):
        if l == r:
            return True
        if b is None:
            def flatten(t):
                return flatten(t[1]) + flatten(t[2]) if t[0] == a else [t]
            return flatten(l) == flatten(r)
        # The sole lower move is exchange across a at height b.
        return r in flips(l) and l[0] == b and l[1][0] == a and min(
            rank(l[1]), rank(l[2])) == b+1

    def xrow(sign):
        return edge_cut, x, right_partner(face(v, c, sign))

    def yrow(sign):
        partner = left_partner(face(u, c, sign))
        return (a, partner, y) if b is None else (b, y, partner)

    for first, second in [(xrow(minus), yrow(plus)), (yrow(minus), xrow(plus))]:
        l, r = at(first, c, plus), at(second, c, minus)
        assert l != r and equal_lower(l, r)

    for side in (minus, plus):
        for event, row, fixed, other in [
            (x, xrow, right_partner(("v", d, side)), yrow),
            (y, yrow, left_partner(("u", d, side)), xrow),
        ]:
            assert min(rank(event), rank(fixed)) == c+1
            for sign in (minus, plus):
                stationary = at(other(sign), d, side)
                if event == x or b is not None:
                    expected = edge_cut, at(event, c, sign), fixed
                    assert row(sign) == (edge_cut, event, face(fixed, c, sign))
                else:
                    expected = edge_cut, fixed, at(event, c, sign)
                    assert row(sign) == (edge_cut, face(fixed, c, sign), event)
                assert equal_lower(stationary, expected)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    total = immediate = overlaps = 0
    for i, j, k in combinations(range(1, 9), 3):
        for p, q in product(range(k+1, 11), repeat=2):
            check_disk(i, j, k, p, q)
            total += 1
            immediate += k == j+1 and min(p, q) == k+1
    for a, c in combinations(range(1, 10), 2):
        check_overlap(a, c)
        overlaps += 1
        if a < c-1:
            check_overlap(a, c, c-1)
            overlaps += 1
    print(f"{total} disks ({immediate} immediate), {total*8} words, "
          f"{total*10} edges, {overlaps} overlap contexts")
