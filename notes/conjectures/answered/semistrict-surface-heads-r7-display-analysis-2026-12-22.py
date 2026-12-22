"""Finite checks for R7 with (D), in a one-object fragment.

The cells here are endomorphisms of W and 2-cells between them. The
common W and H are fixed. A substitution into O writes both 1-faces
and the complete evidence subject. All dataclasses represent syntax.
This is not an implementation of general CaTT or a non-inhabitation test.
"""
from dataclasses import dataclass
from itertools import product


W, I, F = "W", ("unit", "W"), "f"


def comp(x, y):
    return ("comp", x, y)


def specialize(x):
    if x == F:
        return I
    if isinstance(x, tuple):
        return tuple(specialize(k) for k in x)
    return x


def word(x):
    if x == I:
        return ()
    if isinstance(x, tuple) and x[0] == "comp":
        return word(x[1]) + word(x[2])
    return (x,)


@dataclass(frozen=True)
class Subject:
    term: tuple
    src: object
    tgt: object

    def at_unit(self):
        return Subject(*(specialize(x) for x in (self.term, self.src, self.tgt)))


def right(x):
    return Subject(("R", W, W, x), comp(x, I), x)


def left(x):
    return Subject(("left", W, W, x), comp(I, x), x)


@dataclass(frozen=True)
class Evidence:
    constructor: str
    subject: Subject
    scheme: str = "H"

    def selected(self):
        return self.constructor == "opq-mark:R"

    def at_unit(self):
        return Evidence(self.constructor, self.subject.at_unit(), self.scheme)


def exported(x):
    return Evidence("opq-mark:R", right(x))


def empty(subject):
    return Evidence("intro:H", subject)


@dataclass(frozen=True)
class Box:
    x: str
    y: str
    src: object
    tgt: object
    cell: tuple
    proof: Evidence


def box(a, e):
    assert a == e.subject and e.scheme == "H"
    return Box(W, W, a.src, a.tgt, a.term, e)


BVAR = Subject(("var", "b"), comp(I, I), I)
HYP = Evidence("hyp:b", BVAR)


def plug(tree, t, d):
    """Substitute b and its evidence. The test family uses no binders."""
    assert (t.src, t.tgt) == (BVAR.src, BVAR.tgt) and d.subject == t
    if isinstance(tree, Box):
        a = t if tree.cell == BVAR.term else Subject(tree.cell, tree.src, tree.tgt)
        if tree.proof == HYP:
            return box(a, d)
        return box(a, Evidence(tree.proof.constructor, a))
    if isinstance(tree, Evidence):
        if tree == HYP:
            return d
        return Evidence(tree.constructor, t if tree.subject == BVAR else tree.subject)
    if isinstance(tree, tuple):
        return tuple(plug(x, t, d) for x in tree)
    return tree


def translate(tree):
    if isinstance(tree, Box):
        return "zero" if tree.proof.selected() else "K"
    if isinstance(tree, Evidence):
        return empty(tree.subject)
    if isinstance(tree, tuple):
        return tuple(translate(x) for x in tree)
    return tree


def test():
    actual = right(F)
    generic = Subject(actual.term, left(F).src, F)
    assert actual != generic
    assert word(actual.src) == word(generic.src) and actual.tgt == generic.tgt
    assert actual.at_unit() == generic.at_unit() == right(I)
    retyped = Evidence("opq-mark:R", generic)
    assert retyped != exported(F) and retyped.at_unit() == exported(I)
    # The original and the converted generic displays differ even in O.
    assert box(generic, retyped) != box(actual, exported(F))
    body = box(BVAR, HYP)
    r = right(I)
    A = box(r, empty(r))
    B = box(r, exported(I))
    assert A != B and (translate(A), translate(B)) == ("K", "zero")
    assert plug(body, r, empty(r)) == A
    assert plug(body, r, retyped.at_unit()) == B
    # Negative control. Arbitrary substitution for H does not commute.
    assert translate(plug(body, r, exported(I))) != plug(translate(body), r, empty(r))

    # Every term examined is a potential argument h of the opaque R.
    arrows = [I, F, "g", "h"]
    for _ in range(3):
        arrows = [I, F, "g", "h"] + [comp(x, y) for x, y in product(arrows, repeat=2)]
    for h in arrows:
        a = right(h)
        assert (a.src, a.tgt) != (comp(I, F), F)
        assert exported(h).at_unit() == exported(specialize(h))
    # Ill-typed open displays become legal at the identity only.
    assert [h for h in arrows if comp(h, I) == comp(I, h)] == [I]

    # Stress the structural cases of (5) with repeated evidence occurrences,
    # an independent selected constant and an independent unselected constant.
    terms = [body, box(BVAR, empty(BVAR)), HYP, empty(BVAR), A, B, "constant"]
    for _ in range(2):
        terms += [("pair", s, t) for s, t in product(terms, repeat=2)]
    t = left(F).at_unit()
    n = 0
    for kind in ("intro:H", "cohS:left", "conj:H", "full-mark:H"):
        # The latter two stand for roots, without checking their proof trees.
        d = Evidence(kind, left(F)).at_unit()
        for term in terms:
            x = translate(plug(term, t, empty(t)))
            y = translate(plug(term, t, d))
            assert x == y == plug(translate(term), t, empty(t))
            n += 1
    print(f"{len(arrows)} raw head arguments, {n} substitution checks, controls passed")


if __name__ == "__main__":
    test()
