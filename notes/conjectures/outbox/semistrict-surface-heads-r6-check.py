"""Finite checks for R6. Run with Python 3.10+ and assertions enabled."""
from itertools import product


def id1(obj):
    return ("id", obj)


def comp(f, g):
    return (";", f, g)


def flatten(f):
    match f:
        case ("id", _):
            return ()
        case (";", a, b):
            return flatten(a) + flatten(b)
        case _:
            return (f,)


def seam(h, y):
    # A single identity witness at h has the second type only via U.
    t = (h, h)
    u = (comp(h, id1(y)), h)
    assert t != u
    assert tuple(map(flatten, t)) == tuple(map(flatten, u))


def test_map_rule():
    # The model of section 3 and its closure under the two repairs.
    # Values are maps between endpoints, with at most one map per pair.
    def closure(common_witness):
        edges = {(0, 0), (1, 1), (0, 1)}
        while True:
            prev = edges.copy()
            edges.update((x, z) for x, y in prev for w, z in prev if y == w)
            edges.update((x, 0) for x, y in prev if y == 1
                         and ((x, 0) in prev or common_witness))
            if edges == prev:
                return edges

    assert (1, 0) not in closure(False)
    assert (1, 0) in closure(True)
    for w in (0, 1):
        seam(("!", w), 1)


objs = ("W", "X", "Y")
homs = {(x, x): (id1(x),) for x in objs}
homs.update({("W", "X"): ("p", "q"), ("X", "Y"): ("R",), ("W", "Y"): ("a", "b")})


def hom(x, y):
    return homs.get((x, y), ())


def cat(f, g):
    if f in [id1(x) for x in objs]:
        return g
    if g in [id1(x) for x in objs]:
        return f
    return {("p", "R"): "a", ("q", "R"): "b"}[f, g]


def le(f, g):
    return f == g or (f, g) == ("a", "b")


def test_cell_rule():
    count = [0, 0, 0]
    for w, x, y, z in product(objs, repeat=4):
        for f, g, h in product(hom(w, x), hom(x, y), hom(y, z)):
            assert cat(cat(f, g), h) == cat(f, cat(g, h))
            count[0] += 1
    for w, x, y in product(objs, repeat=3):
        for f, g, r, t in product(hom(w, x), hom(w, x), hom(x, y), hom(x, y)):
            a, b = cat(f, r), cat(g, t)
            assert a in hom(w, y)
            assert cat(id1(w), a) == cat(a, id1(y)) == a
            if le(f, g) and le(r, t):
                assert le(a, b)
            if r != t:
                continue
            count[1] += 1
            assert (a == b) == (f == g)
            if le(a, b) and le(b, a):
                assert f == g  # lift is identity
                count[2] += 1
            seam(a, y)
            seam(comp(f, r), y)
    assert le(cat("p", "R"), cat("q", "R"))
    assert not le("p", "q")
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    test_map_rule()
    a, b, c = test_cell_rule()
    print("map rule and unit checks passed")
    print(f"{a} composable triples, {b} postcomposition tests, {c} admissible lifts")
