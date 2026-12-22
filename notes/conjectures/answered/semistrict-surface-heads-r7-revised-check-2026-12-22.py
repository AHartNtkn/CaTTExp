"""Finite syntax checks for §§1–3 of the revised R7 response.

This is a first-order tree model of the relevant substitution operations.
Names starting with @ are bound and globally fresh for substitution images.
kcheck separately tests the underlying CaTT and FULL terms.
"""
from itertools import product


def subst(tree, env):
    if isinstance(tree, str):
        return env.get(tree, tree)
    head, *args = tree
    return (head, *(subst(a, env) for a in args))


def unitor(v):
    return ("ru", v)


def faces(cell):
    head, v = cell
    if head == "ru":
        return (("comp", v, "unit"), v)
    assert head == "id"
    return v, v


def label(e, env):
    if isinstance(e, str):
        return env.get(e, "n")
    match e:
        case ("cohS", ("ru", _)):
            return "r"
        case ("full-mark",
              ("full", _, "@x",
               ("id", _, _, ("uni", ("full", _, _, _, "H"), "@x", inner)),
               "H"), _):
            return "b" if label(inner, env) == "r" else "n"
        case _:
            return "n"


def code(a, e, bound=True):
    inner = ("full", "top", "@y", a, "H")

    def intro(h):
        return ("uni", inner, h, e)

    body = ("id", "top", inner, intro("@x" if bound else "free"))
    outer = ("full", "top", "@x", body, "H")
    point = ("comp", ("uni", outer, "unit", ("intro",)), ("iota", outer))
    j = intro(point)
    proof = ("full-mark", outer, point)
    return ("O", "top", inner, j, j, ("id", "top", inner, j), proof)


def arrows(depth):
    if depth == 0:
        return ["f", "g", "unit"]
    prev = arrows(depth - 1)
    return arrows(0) + [("comp", v, w) for v, w in product(prev, repeat=2)]


def check():
    template = code("a", "e")
    values = arrows(2)
    cases = 0
    for v in values:
        for cell in [unitor(v), ("id", v)]:
            left, right = faces(cell)
            for proof in [("cohS", cell), ("intro",), ("conj", ("cohS", cell))]:
                env = {"a": cell, "e": proof, "u": right}
                actual = subst(template, env)
                assert actual == code(cell, proof)
                assert label(actual[-1], {}) == label(template[-1], {"e": label(proof, {})})
                bad = label(actual[-1], {}) == "b"
                if left == right:
                    assert not bad
                if cell == unitor(v) and proof[0] == "cohS":
                    assert left != right and bad
                    # The annotated variant would fail literal equality.
                    assert subst(("disk", "u", "u", template), env) != (
                        "disk", left, right, actual)
                cases += 1

    # Syntactic substitution stress test. No image can mention the
    # locally bound @x. Try to create a match by changing an outer root,
    # an introduction, or just its map argument.
    inner = ("full", "top", "@y", unitor("f"), "H")
    trigger = ("cohS", unitor("f"))
    intro = ("uni", inner, "free", trigger)
    body = ("id", "top", inner, intro)
    tests = [
        "free", body, ("id", "top", inner, "free"),
        ("id", "top", inner, ("uni", inner, "@x", trigger)),
        ("id", "top", inner, ("uni", inner, ("comp", "free", "@x"), trigger)),
    ]
    changes = 0
    for test, image in product(tests, [*values, body, intro]):
        node = ("full-mark", ("full", "top", "@x", test, "H"), "p")
        before = label(node, {})
        after = label(subst(node, {"free": image, "f": image}), {})
        assert before == after
        changes += 1

    # Negative control for the reason to bind x. Merely matching an
    # introduction at an arbitrary map would change under substitution.
    naive = ("id", "top", inner, "free")
    assert subst(naive, {"free": intro}) == body and naive != body
    assert label(code(unitor("f"), trigger, bound=False)[-1], {}) == "n"
    print(f"{cases} clause substitutions, {changes} binder tests, controls passed")


if __name__ == "__main__":
    check()
