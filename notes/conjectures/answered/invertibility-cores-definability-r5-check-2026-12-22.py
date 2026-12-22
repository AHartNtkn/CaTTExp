"""Finite checks of the split-pair argument and the comma orientation.

Run with python3 -I. These tests exercise finite shadows of the arguments.
They do not test the unknown comparison maps of the internal telescope.
"""

from collections import Counter
from itertools import permutations, product


def compose(p, q):
    return tuple(p[i] for i in q)


def inverse(p):
    return tuple(p.index(i) for i in range(len(p)))


def split_pair_check():
    """Use B(S3) -> B(C2), with parity projection and a reflection section.

    Try both endomorphisms downstairs, all conjugates of the split composite
    upstairs, and every choice of naturality loop. Upstairs there are cases
    where the contraction homotopy does not respect the given section.
    """
    group = tuple(permutations(range(3)))
    identity = (0, 1, 2)
    reflections = [g for g in group if sum(x == i for i, x in enumerate(g)) == 1]
    parity = {g: int(g in reflections) for g in group}
    cases = 0
    moved = 0
    for reflection, conjugator, scalar, twist in product(
        reflections, group, range(2), range(2)
    ):
        def u(g):
            middle = reflection if scalar * parity[g] else identity
            return compose(compose(conjugator, middle), inverse(conjugator))

        def image(loop):
            return parity[loop] ^ twist

        # Objects of the homotopy equaliser are loops. Morphisms act by
        # twisted conjugation. Compare every hom-set, including automorphisms.
        assert {image(g) for g in group} == {0, 1}
        for x, y in product(group, repeat=2):
            upstairs = [
                parity[g]
                for g in group
                if compose(compose(u(g), x), inverse(g)) == y
            ]
            downstairs = [
                a for a in range(2) if (scalar * a ^ image(x) ^ a) == image(y)
            ]
            assert sorted(upstairs) == downstairs
        cases += 1
        moved += int(scalar and u(reflection) != reflection)
    assert (cases, moved) == (72, 24)
    return cases, moved


def triangle_check():
    """Check the prefix and suffix squares on the two-element interval."""
    for s, t, z in product(range(2), repeat=3):
        prefix = min(t, max(s, z))
        suffix = max(t, min(s, z))
        assert prefix == (min(s, t) if z == 0 else t)
        assert suffix == (t if z == 0 else max(s, t))


def comma_check():
    """One-object strict 2-category with hom the ordered max monoid.

    In its lax outgoing comma, arrows over g from u to v satisfy gu <= v.
    The chosen lift ends at gu. In the hom over g -> g' the universal
    lift is the restriction from g' to g with that same target v.
    """
    counts = Counter()
    for size in range(2, 9):
        elements = range(size)
        for u, v, g, w in product(elements, repeat=4):
            if max(g, u) > v:
                continue
            lifted = max(g, u)
            # Closure of a triangle under postcomposition.
            assert max(w, g, u) <= max(w, v)
            # Every test on one further edge gives the cocartesian
            # factorisation if and only if gu = v.
            if w == 0:
                universal = all(
                    (max(h, g, u) <= z) == (max(h, v) <= z)
                    for h, z in product(elements, repeat=2)
                )
                assert universal == (lifted == v)
                counts["universal" if universal else "other"] += 1
            if w <= g:
                assert max(w, u) <= v
                counts["hom lifts"] += 1
    return counts


def grid_check():
    """Compare binary path labels on a 3 by 3 grid and its diagonal.

    A prescribed bit on each square gives the difference of its two routes.
    Gauge changes at the off-diagonal vertices preserve the diagonal paths.
    Check that every diagonal cocone has exactly one free orbit of extensions.
    """
    vertices = tuple(product(range(3), repeat=2))
    off = [p for p in vertices if p[0] != p[1]]
    edges = [(p, q) for p in vertices for q in vertices
             if (q[0] - p[0], q[1] - p[1]) in ((1, 0), (0, 1))]
    gauges = [sum(1 << j for j, edge in enumerate(edges) if p in edge)
              for p in off]
    orbit = {0}
    for g in gauges:
        orbit |= {x ^ g for x in orbit}
    assert len(orbit) == 2 ** len(off)
    classes = {}
    for mask in range(1 << len(edges)):
        labels = {e: (mask >> j) & 1 for j, e in enumerate(edges)}
        squares, diagonal = [], []
        for x, y in product(range(2), repeat=2):
            p, right, up, q = (x, y), (x+1, y), (x, y+1), (x+1, y+1)
            vh = labels[p, up] ^ labels[up, q]
            hv = labels[p, right] ^ labels[right, q]
            squares.append(vh ^ hv)
            if x == y:
                diagonal.append(vh)
        key = tuple(squares + diagonal)
        assert mask ^ classes.setdefault(key, mask) in orbit
    assert len(classes) == 2 ** 6
    return len(classes), len(orbit)


if __name__ == "__main__":
    triangle_check()
    print("Split pairs and cases moving the section", split_pair_check())
    print("Comma checks", dict(comma_check()))
    print("Grid classes and orbit size", grid_check())
