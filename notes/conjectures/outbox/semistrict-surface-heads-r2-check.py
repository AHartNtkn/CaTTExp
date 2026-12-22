"""Run with Python 3.10+ to check the finite calculations in the analysis."""

from dataclasses import dataclass
from itertools import product

# Trees encode the binary composition head, with I for the identity on x.
# In the bounded check all leaves use x, so the other arguments are forced.
I = "I"
A = (I, (I, I))
ZERO, E, Q = 0b00, 0b11, 0b10
BITS = (0b10, 0b01)


def unit_normal_form(t):
    if t == I:
        return I
    left, right = map(unit_normal_form, t)
    if left == I:
        return right
    if right == I:
        return left
    return (left, right)


def corner(i, j):
    return (A[i], A[j])


@dataclass(frozen=True)
class Arrow:
    source: object
    target: object
    weight: int
    name: tuple

    def then(self, other):
        assert self.target == other.source
        return Arrow(self.source, other.target, self.weight ^ other.weight,
                     ("mul", self.name, other.name))

    def surface(self):
        tag, index, s = self.name
        assert tag in ("L", "R")
        return self.source, unit_normal_form(self.target), tag, index, unit_normal_form(s)


def left(j, s):
    return Arrow("C", (s, A[j]), E if j == 1 and s == A[0] else ZERO, ("L", j, s))


def right(i, t):
    return Arrow("C", (A[i], t), E if i == 0 else ZERO, ("R", i, t))


def transport(s, t):
    # Compute *every* applicable prescription and check agreement.
    choices = set()
    if s == t:
        choices.add(ZERO)
    if {s, t} == {corner(0, 0), corner(1, 1)}:
        choices.add(Q)
    if s != I and t != I:
        for k, a in enumerate(A):
            if s[1] == t[1] == a:
                choices.add(left(k, s[0]).weight ^ left(k, t[0]).weight)
            if s[0] == t[0] == a:
                choices.add(right(k, s[1]).weight ^ right(k, t[1]).weight)
    assert len(choices) <= 1
    return Arrow(s, t, next(iter(choices), ZERO), ("P", s, t))


def defect(f, g):
    assert (f.source, f.target) == (g.source, g.target)
    return f.weight ^ g.weight


def check_square():
    bodies = {I}
    for _ in range(4):
        bodies |= set(product(bodies, repeat=2))
    assert len(set(corner(i, j) for i, j in product(range(2), repeat=2))) == 4
    # Each pair tests both orientations as the loop runs.
    for s, t in product(bodies, repeat=2):
        for family, k in product((left, right), range(2)):
            f, g = family(k, s), family(k, t)
            p = transport(f.target, g.target)
            assert defect(f.then(p), g) == ZERO
    print(f"{len(bodies)} bodies, {4 * len(bodies)**2} action squares")

    start, end = left(0, A[0]), right(0, A[0])
    steps = [(left(0, A[1]), right(1, A[0])),
             (right(1, A[1]), left(1, A[1])),
             (left(1, A[0]), right(0, A[1]))]
    current = start
    for f, g in steps:
        assert current != f and current.surface() == f.surface()
        assert defect(f, g) == ZERO
        current = g
    assert current != end and current.surface() == end.surface()
    assert defect(start, end) == E
    print("3 parallel raw pairs, 4 unit conversions, query defect 11")

    x, y = corner(0, 0), corner(1, 1)
    direct = transport(x, y)
    sides = [transport(x, z).then(transport(z, y))
             for z in (corner(1, 0), corner(0, 1))]
    assert tuple(defect(route, direct) for route in sides) == BITS
    print("composition defects", *(f"{defect(r, direct):02b}" for r in sides))


def check_comparison_laws():
    # For two generic arrow variables every possible weight difference
    # is affine in their values. Test every such formula and every subset
    # of the four possible assignments in each coordinate, even empty.
    assignments = range(4)
    equations = list(product(range(4), range(4)))  # variable mask, constant
    verdicts = {}
    for bit, eq in product(BITS, equations):
        mask, constant = eq
        valid = sum(1 << v for v in assignments
                    if (mask & v).bit_count() % 2 == bool(constant & bit))
        verdicts[bit, eq] = valid
    common = 0
    for eq, allowed1, allowed2 in product(equations, range(16), range(16)):
        ok1 = (allowed1 & ~verdicts[BITS[0], eq]) == 0
        ok2 = (allowed2 & ~verdicts[BITS[1], eq]) == 0
        # Independent valuations in (4), as opposed to a product test.
        satisfied = all((eq[0] & v).bit_count() % 2 == bool(eq[1] & bit)
                        for bit, allowed in zip(BITS, (allowed1, allowed2))
                        for v in assignments if allowed & (1 << v))
        assert satisfied == (ok1 and ok2)
        common += satisfied
    print(f"4096 generic comparison tests, {common} common")

    # A context of marked closed premises excludes a coordinate when
    # any premise differs there. Compute all consequences and fire (5).
    for premises in range(16):
        given = {d for d in range(4) if premises & (1 << d)}
        possible = {bit for bit in BITS if all(d & bit == 0 for d in given)}
        marked = {d for d in range(4) if all(d & bit == 0 for bit in possible)}
        triangles = marked.intersection(BITS)
        directed = set(range(4)) if triangles else marked
        assert (E in directed) == bool(given - {ZERO})
        if len(given) == 1 and given <= set(BITS):
            assert triangles == given
    print("16 closed premise sets, each nonzero defect enables a triangle")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the checks execute")
    check_square()
    check_comparison_laws()
