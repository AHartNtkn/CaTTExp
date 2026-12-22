"""Finite checks for the endpoint and single-degree arguments.

Run with Python 3. These check ordinary categories and the monoid calculation,
not higher categorical descent or the presentation of a derived pushout.
"""

from itertools import product


def compose(g, f):
    return tuple(g[i] for i in f)


def maps(a, b):
    return tuple(product(range(b), repeat=a))


def check_factorisations():
    # A skeleton of finite sets of size at most three. Restrict to the two
    # canonical factorisations at the end, after checking each factorisation.
    sizes = range(4)
    hom = {(a, b): maps(a, b) for a, b in product(sizes, repeat=2)}
    identity = {a: tuple(range(a)) for a in sizes}
    count = split = 0
    for (x, y), arrows in hom.items():
        for f in arrows:
            left = (x, identity[x], f)
            right = (y, f, identity[y])

            def between(source, target):
                z, u, v = source
                w, s, t = target
                return [h for h in hom[z, w]
                        if compose(h, u) == s and compose(t, h) == v]

            for z in sizes:
                for u, v in product(hom[x, z], hom[z, y]):
                    if compose(v, u) == f:
                        point = (z, u, v)
                        assert between(left, point) == [u]
                        assert between(point, right) == [v]
                        count += 1
            assert between(left, right) == [f]
            invertible = x == y == len(set(f))
            assert len(between(right, left)) == int(invertible)
            if not invertible and any(compose(b, f) == identity[x]
                                      for b in hom[y, x]):
                split += 1
            # Three composition-closed choices containing all isomorphisms.
            for marked in (lambda a, b, h: a == b == len(set(h)),
                           lambda a, b, h: a == len(set(h)),
                           lambda a, b, h: b == len(set(h))):
                square = (marked(x, x, identity[x]) and marked(x, y, f)
                          and marked(y, y, identity[y]))
                assert square == marked(x, y, f)
    assert split > 0
    print(f"{count} factorisations, including {split} split non-isomorphisms")


def check_marks(bound=5):
    # Work in the finite quotient of N with addition capped at bound.
    def add(a, b):
        return tuple(min(bound, x + y) for x, y in zip(a, b))

    axis = range(bound + 1)
    total = {(i, j, c) for i, j, c in product(axis, repeat=3)
             if c <= min(i, j)}
    assert all(add(a, b) in total for a, b in product(total, repeat=2))
    lifts = {(i, j, 0) for i, j in product(axis, repeat=2)}
    assert lifts <= total
    pieces = {a for a in total if a[0] == 0 or a[1] == 0}
    generated = pieces.copy()
    while True:
        new = {add(a, b) for a, b in product(generated, pieces)} - generated
        if not new:
            break
        generated.update(new)
    assert generated == lifts
    assert (1, 1, 1) in total - generated
    assert (0, 0, 1) not in total  # removal of the lift fails
    print(f"{len(total)} total marks, {len(generated)} generated, (1,1,1) missed")


if __name__ == "__main__":
    check_factorisations()
    check_marks()
