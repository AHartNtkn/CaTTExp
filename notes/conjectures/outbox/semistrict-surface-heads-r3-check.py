"""Finite checks for the path permutation binder. Run with Python 3.10+."""

from dataclasses import dataclass
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "tools"))
import _toolpath  # noqa: F401,E402
from catt import (STAR, arr, chain_tree, comp2, infer, maximal_vars,  # noqa: E402
                  tree_ctx, ucomp, v)
from relative_coherence_hidden_seam import identity  # noqa: E402

POINT = (STAR,)
X = v(0)
I = identity(POINT, X)
J = comp2(POINT, 0, I, I)
BINARY = tree_ctx(chain_tree(2))
BITS = (0, 1)


def reduce_units(t):
    if t == I or t[0] == "v":
        return t
    _, arity, head, sub = t
    assert arity == BINARY and head == ucomp(arity)[2]
    p, q = (reduce_units(sub[k]) for k in maximal_vars(arity))
    return q if p == I else p if q == I else ("product", p, q)


# A vertex is a root variable and the ordered B indices above it.
ROOT = ("x", ())
FREE = ("a", ())


@dataclass(frozen=True)
class Step:
    index: tuple
    arg: tuple
    backwards: bool = False

    def ends(self):
        root, path = self.arg
        child = (root, path + (self.index,))
        return (child, self.arg) if self.backwards else (self.arg, child)

    def inverse(self):
        return Step(self.index, self.arg, not self.backwards)


def converted(vertex):
    root, path = vertex
    return root, tuple(map(reduce_units, path))


def paste(path, surface=False):
    point = path[0].ends()[0]
    for edge in path:
        a, b = edge.ends()
        if a != point and not (surface and converted(a) == converted(point)):
            return None
        point = b
    return point


def act(path, pair):
    for edge in path:
        if edge.index == I and edge.arg == ROOT:
            pair = pair[::-1]
    return pair[0]


def check_seam():
    assert infer(POINT, I) == infer(POINT, J) == arr(STAR, X, X)
    assert I != J and reduce_units(J) == I
    loop = (STAR, arr(STAR, X, X))
    f = v(1)
    assert reduce_units(comp2(loop, 0, f, I)) == f != I
    s = (Step(I, ROOT), Step(J, ROOT, True))
    assert paste(s) is None and paste(s, surface=True) == ROOT
    # The result is a literal CaTT 2-type over a loop.
    targets = (f, I)
    target = act(s, targets)
    assert infer(loop, f) == infer(loop, target) == loop[1]
    assert arr(loop[1], f, target) == arr(loop[1], f, I)
    # A raw route around the seam through the representing arrows.
    repair = (s[0].inverse(), s[1].inverse())
    repaired = (s[0], *repair, s[1])
    assert paste(repaired) == ROOT and act(repaired, targets) == f
    for p, q in product((I, J), repeat=2):
        path = (Step(p, ROOT), Step(q, ROOT, True))
        assert (paste(path) == ROOT) == (p == q)
        assert paste(path, surface=True) == ROOT
        assert act(path, BITS) == (p != q)
    print("4 seams, 2 raw loops, both converted cross terms swap, raw repair fixes")


def check_walks():
    # Compare direct evaluation with an independently computed vertex potential.
    other = comp2(POINT, 0, J, I)
    pending = [(ROOT, ())]
    loops = walks = 0
    for _ in range(8):
        new = []
        for vertex, path in pending:
            edges = [Step(t, vertex) for t in (I, J, other)]
            root, stack = vertex
            if stack:
                edges.append(Step(stack[-1], (root, stack[:-1]), True))
            for edge in edges:
                extended = path + (edge,)
                end = paste(extended)
                assert end is not None
                potential = int(bool(end[1]) and end[1][0] == I)
                assert act(extended, BITS) == potential
                if end == ROOT:
                    loops += 1
                    assert act(extended, BITS) == 0
                walks += 1
                new.append((end, extended))
        pending = new
    print(f"{walks} raw walks, {loops} nonempty raw loops, every loop fixes")


def check_substitution():
    # Reindex an ambient root to a variable or compound object. An ambient
    # arrow variable may itself be replaced by an entire path containing u_i.
    y = ("b", ())
    count = 0
    for a, b in product((FREE, y, ("b", (I,))), repeat=2):
        sigma = {"a": a, "b": b, "x": ROOT}
        for idx, arg, rev in product((I, J), (FREE, y, ROOT, ("a", (J,))), BITS):
            root, stack = arg
            new_root, prefix = sigma[root]
            substituted = Step(idx, (new_root, prefix + stack), rev)
            assert act([Step(idx, arg, rev)], BITS) == act([substituted], BITS)
            count += 1
        free_arrow = (Step(I, a), Step(J, a, True))
        assert paste(free_arrow, surface=True) == a and act(free_arrow, BITS) == 0
    print(f"{count} reindexed edges, 9 weakened substitutions for free loops")


def check_actions():
    # Enumerate valuations on the *generic* diagrams. Both u generators
    # have bit zero. A triangle or an action square determines the lift bit.
    for u, w in product(BITS, repeat=2):
        solutions = [p for p in BITS if u ^ p == w]
        assert solutions == [(-u + w) % 2]
    for v0, v1, v2 in product(BITS, repeat=3):
        p, q, r = (0 ^ v ^ 0 for v in (v0, v1, v2))
        assert p ^ q == 0 ^ (v0 ^ v1) ^ 0
        assert (p ^ q) ^ r == p ^ (q ^ r) == v0 ^ v1 ^ v2
        if v0 == v1:
            assert p == q
        if v0 == 0:
            assert p == 0
    for f, g, p, q in product(BITS, repeat=4):
        if f ^ q == p ^ g:
            assert (-f + p) % 2 == (q - g) % 2
    # The fresh loop can be valued 1 over every zero ambient valuation.
    assert all(r == act((Step(I, ROOT), Step(I, ROOT, True)), (r, 0)) for r in BITS)
    assert any(r != 0 for r in BITS)
    print("Triangle uniqueness, units, composition, changes, inverse squares checked")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check_seam()
    check_walks()
    check_substitution()
    check_actions()
