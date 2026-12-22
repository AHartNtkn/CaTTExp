"""Finite checks for the fragment model. Run with Python 3, without -O."""

from itertools import product


def vectors(n):
    return tuple(product((0, 1), repeat=n))


def add(x, y):
    return tuple(a ^ b for a, b in zip(x, y, strict=True))


def test_edge_lifts():
    # All ordered pairs of directed edges on two vertices, including loops,
    # both linear actions, and all coherent edge markings.
    bits = vectors(2)
    count = 0
    for edges in product(vectors(3), repeat=2):
        def differential(v):
            return tuple(v[y] ^ (action & v[x]) for x, y, action in edges)

        for mask in bits:
            def marked(b):
                return tuple(value & m for value, m in zip(b, mask, strict=True))

            def normalize(b):
                _, v = min((marked(add(b, differential(w))), w) for w in bits)
                return add(b, differential(v)), v

            for b, c, u in product(bits, repeat=3):
                left, v = normalize(b)
                right, w = normalize(c)
                assert add(left, differential(v)) == b
                assert add(right, differential(w)) == c
                if marked(add(b, c)) == marked(differential(u)):
                    assert marked(left) == marked(right)
                    lift = add(add(v, u), w)
                    assert marked(differential(lift)) == (0, 0)
                    if add(b, c) == differential(u):
                        assert add(left, right) == differential(lift)
                count += 1
    return count


def test_orbits(n):
    # The two restriction actions vanish. Translate both labels by the
    # central vertex label, and compare canonical orbit representatives.
    labels = vectors(n)
    representatives = {}
    for a, b in product(labels, repeat=2):
        orbit = frozenset((add(a, v), add(b, v)) for v in labels)
        key = add(a, b)
        assert representatives.setdefault(key, orbit) == orbit
    assert len(set(representatives.values())) == 2**n
    return len(representatives)


def test_higher_marks():
    # (source state, marked edge pair, unmarked edge pair).
    # Each pair is constrained by a marked 2-generator.
    states = [(s, a, b) for s, a, b in product((0, 1), vectors(2), vectors(2))
              if a[0] ^ a[1] == s == b[0] ^ b[1]]

    def possible(x, y, all_edges):
        for v, w in vectors(2):
            if add(x[1], y[1]) != (w, w ^ v):
                continue
            if not all_edges or add(x[2], y[2]) == (w, w):
                return True
        return False

    a, b = [(s, (0, s), (0, s)) for s in (0, 1)]
    assert possible(a, b, False)
    # Even allowing the map comparisons to choose other vertex states,
    # no two representatives can share their universal marked labels.
    left = [x for x in states if possible(a, x, True)]
    right = [x for x in states if possible(b, x, True)]
    assert left and right
    assert all(x[1] != y[1] for x, y in product(left, right))
    return len(states)


if __name__ == "__main__":
    print("Edge lift cases", test_edge_lifts())
    print("Orbit counts for 0 through 4 vertices", [test_orbits(n) for n in range(5)])
    print("States passing both higher tests", test_higher_marks())
