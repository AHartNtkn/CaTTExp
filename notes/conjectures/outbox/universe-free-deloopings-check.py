"""Finite set check of the first two pushouts. Run with Python 3."""

from itertools import permutations, product


def compose(f, g):
    return tuple(f[x] for x in g)


def inverse(f):
    return tuple(f.index(i) for i in range(len(f)))


def lift(frame, edge):
    """Transport a frame along an edge of the base."""
    return compose(frame, inverse(edge))


def check(size):
    identity = tuple(range(size))
    group = list(permutations(identity))

    # A1 has one edge e: 0 -> 1 per permutation. A2 cones off T1.
    # Each lifted edge gives a triangle with sides (01, 12, 02).
    triangles = set()
    frame_edges = set()
    for e, u in product(group, repeat=2):
        v = lift(u, e)
        assert compose(v, e) == u
        assert compose(inverse(v), u) == e
        frame_edges.add((u, v))
        triangles.add((e, v, u))
    assert frame_edges == set(product(group, repeat=2))

    # Check the complete triangle presentation after contracting the tree
    # 01(id), 12(id). Triangles with a tree side identify each generator
    # with the 02 edge of the same label, and 02(id) is trivial.
    for e in group:
        assert (identity, e, e) in triangles
        assert (e, identity, e) in triangles
    # All remaining relations are exactly the multiplication table.
    # Inverses and arbitrary words therefore reduce to single labels,
    # distinguished by their actions on F.
    assert triangles == {(e, v, compose(v, e)) for e, v in product(group, repeat=2)}

    # Lift each A2 triangle starting at each frame a. Both paths to the
    # apex must agree, and each triple in the threefold join occurs once.
    lifted = set()
    for (e, v, u), a in product(triangles, group):
        b = lift(a, e)
        c = lift(a, u)
        assert lift(b, v) == c
        assert (a, b, c) not in lifted
        lifted.add((a, b, c))
    assert lifted == set(product(group, repeat=3))

    # Check the fibre/path comparison for every label, frame and transport.
    for q, d, p in product(group, repeat=3):
        assert (lift(compose(q, d), p) == q) == (p == d)
    print(f"|F|={size}   |Aut(F)|={len(group)}   "
          f"A2 triangles={len(triangles)}   T2 triangles={len(lifted)}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    for cardinality in range(5):
        check(cardinality)
