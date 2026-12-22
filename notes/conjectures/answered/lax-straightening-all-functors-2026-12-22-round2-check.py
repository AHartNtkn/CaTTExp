"""Finite calculations for the all-functors analysis and right morphism note."""

from collections import Counter
from itertools import product


# The locally posetal walking 2-cell. A path has at most one nonidentity edge.
ENDS = {"0": (0, 0), "1": (1, 1), "f": (0, 1), "g": (0, 1)}


def path(first, second):
    if ENDS[first][1] != ENDS[second][0]:
        return None
    return second if first in ("0", "1") else first


def squares():
    """Calculate both paths of each typed square before testing the filler."""
    directed = set()
    product_squares = set()
    for r, s, u, v in product(ENDS, repeat=4):
        left, right = path(u, s), path(r, v)
        if left is None or right is None or ENDS[left] != ENDS[right]:
            continue
        if left == right:
            product_squares.add((r, s, u, v))
        if left == right or (left, right) == ("f", "g"):
            directed.add((r, s, u, v))
    assert (len(directed), len(product_squares)) == (14, 10)
    assert ("g", "f", "0", "1") in directed - product_squares
    endpoints = {(r, s) for r, s, _, _ in directed}
    assert all((s, r) not in endpoints for r, s in endpoints if r != s)
    print("Square maps, directed and cartesian:", len(directed), len(product_squares))

    # Collapsing the top edge gives the cone over I. Also check the other end.
    for collapsed in (1, 0):
        gray, cart = [
            {sq for sq in family if sq[collapsed] in ("0", "1")}
            for family in (directed, product_squares)
        ]
        assert (len(gray), len(cart)) == (8, 6)
        if collapsed == 1:
            assert ("g", "1", "f", "1") in gray - cart
            for family, count in ((gray, 3), (cart, 2)):
                images = Counter((*ENDS[a], ENDS[p][1]) for a, _, p, _ in family)
                assert images == {(0, 0, 0): 1, (1, 1, 1): 1,
                                  (0, 0, 1): count, (0, 1, 1): count}
    print("Triangle maps in either orientation, directed and cartesian:", len(gray), len(cart))


def comma_weight():
    """Maps to I detect the effect of inverting the internal weight edge."""
    # A = X = 1, B = D^2, b = 1. The comma category is the hom f < g.
    edges = (("f", "f"), ("g", "g"), ("f", "g"))
    maps = []
    for f, g in product(range(2), repeat=2):
        values = {"f": f, "g": g}
        if all(values[i] <= values[j] for i, j in edges):
            maps.append(values)

    def local(marked):
        return [m for m in maps if all(m[i] == m[j] for i, j in marked)]

    # Over a point the distinguished arrows of the weight are its isomorphisms.
    joint = {(i, j) for i, j in edges if (j, i) in edges}
    assert len(local(joint)) == 3 and len(local(edges)) == 2
    assert {"f": 0, "g": 1} in local(joint) and {"f": 0, "g": 1} not in local(edges)
    print("Comma maps to I, joint marking and X projection alone:", 3, 2)


def mixed_test():
    """Compute lift preservation and the whole edge comparison independently."""
    # Endomorphisms x < e, tensor min. Invertible components must be units.
    x, e = 0, 1
    hom = (x, e)
    units = {p for p, q in product(hom, repeat=2) if min(p, q) == e}
    assert units == {e}

    def comparison(u, v):
        # An equivalence square between edges u and v in B.
        return any(min(c, v) == min(u, d) for c, d in product(units, repeat=2))

    vertex_only, global_cells, compatible = set(), set(), set()
    for a, r, s, k in product(hom, repeat=4):
        if a not in units or r not in units or s not in units:
            continue
        if comparison(a, k):
            compatible.add(k)
        # The global triangle requires kr -> sa. Test its inverse separately.
        kr, sa = min(k, r), min(s, a)
        if kr <= sa:
            vertex_only.add(k)
            if sa <= kr:
                global_cells.add(k)
    assert vertex_only == {x, e}
    assert compatible == global_cells == {e}
    print("Right cells, vertex tests, whole comparisons, all lifts:",
          len(vertex_only), len(compatible), len(global_cells))


if __name__ == "__main__":
    squares()
    comma_weight()
    mixed_test()
