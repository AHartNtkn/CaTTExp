"""Adversarial examples for the image and normalization arguments."""
from functools import cache
from itertools import product


def dependent_choices():
    # T = free orbit times B(C2). Equivariant T-points of A are the
    # permutations commuting with the free action. There is no global point.
    group = (0, 1)
    assert not any((x ^ 1) == x for x in group)
    points = [f for f in product(group, repeat=2)
              if all(f[x ^ 1] == f[x] ^ 1 for x in group)]
    assert len(points) == 2
    # A T-point of B(C2) has loop image 0 or 1, invariant under conjugacy.
    # A representation is a bijection fixed by that monodromy.
    lifts = {m: [e for e in group if e ^ m == e] for m in group}
    chosen = {p: 1 for p in points}
    assert all(not lifts[chosen[p]] for p in points)
    # Precomposition with the loop collapse fixes p and kills the output.
    assert all(chosen[p] != 0 for p in points) and lifts[0]
    print("Two first test points, no dependent lifts, loop collapse detects failure.")


def tags():
    # Both the parameter groupoid and the completed core are B(C2).
    # The family is the two-element set with its transposition action.
    # Raw labels are a nonempty discrete set, all decoding to that set.
    # (k,e) consists of a raw label and a decoding equivalence in C2.
    group = (0, 1)
    for n in (1, 2, 3):
        raw = set(product(range(n), group))
        action = lambda g, rep: (rep[0], rep[1] ^ g)
        assert raw and not any(action(1, r) == r for r in raw)
        # The relative image is terminal in each fibre, hence has a section.
        image = {bool(raw)}
        assert image == {True}
        # Between completed representations e,e' there is exactly one
        # comparison of codes k compatible with the decoding equivalences.
        for e, f in product(group, repeat=2):
            assert [k for k in group if k ^ e == f] == [e ^ f]
        # Descent along the free orbit cover. Coherent raw representatives
        # exist on that cover, with no invariant representative downstairs.
        lifts = [(x, y) for x, y in product(raw, repeat=2)
                 if action(1, x) == y and action(1, y) == x]
        assert len(lifts) == 2*n and all(x != y for x, y in lifts)
    print("Three tag covers: all fibre images full, zero raw sections.")


# Skeletal monoidal groupoid with objects and automorphisms in Z/3.
# Change the tensor comparison by a cochain which is nonzero at units.
# A formal nullary generator is different from a letter of value zero.
UNIT = "unit"


def cochain(x, y):
    return (1 + x + 2*y + x*x*y) % 3


def associator(x, y, z):
    return (x*((y+z)//3) + cochain(x, y) + cochain((x+y) % 3, z)
            - cochain(y, z) - cochain(x, (y+z) % 3)) % 3


@cache
def value(tree):
    if tree == UNIT:
        return 0
    if isinstance(tree, int):
        return tree
    return sum(map(value, tree)) % 3


@cache
def trees(n):
    if n == 1:
        return (UNIT, 0, 1, 2)
    return tuple(t for i in range(1, n)
                 for t in product(trees(i), trees(n-i)))


def steps(tree, fault):
    if not isinstance(tree, tuple):
        return
    x, y = tree
    if x == UNIT:
        yield y, 0 if fault == "left" else cochain(0, value(y))
    if y == UNIT:
        yield x, 0 if fault == "right" else cochain(value(x), 0)
    if isinstance(x, tuple):
        a, b = x
        triple = value(a), value(b), value(y)
        delta = associator(*triple)
        if fault == "pentagon" and triple == (1, 1, 1):
            delta += 1
        yield (a, (b, y)), delta
    for z, d in steps(x, fault):
        yield (z, y), d
    for z, d in steps(y, fault):
        yield (x, z), d


@cache
def outcomes(tree, fault=None):
    answers = set()
    for target, d in steps(tree, fault):
        assert value(tree) == value(target)
        for normal, tail in outcomes(target, fault):
            answers.add((normal, (d + tail) % 3))
    return answers or {(tree, 0)}


def normalizations():
    count = 0
    for n in range(1, 6):
        for tree in trees(n):
            assert len(outcomes(tree)) == 1
            count += 1
    for fault in ("left", "right"):
        assert len(outcomes((UNIT, UNIT), fault)) > 1
    # With no units the sole ambiguity on four letters is the pentagon.
    assert any(len(outcomes((((x, y), z), w), "pentagon")) > 1
               for x, y, z, w in product(range(3), repeat=4))
    print(f"{count:,} trees agree on all routes. Both unit faults and a "
          "pentagon fault detected.")


if __name__ == "__main__":
    tags()
    dependent_choices()
    normalizations()
