"""Check (8) with a nontrivial associator on the categorical group Z/3.

Objects are residues, with endomorphism group Z/3 and no other arrows.
Composition and tensor on arrows are addition. The associator from
((x y) z) to (x (y z)) is the carry cocycle x floor((y+z)/3).
"""
from functools import cache
from itertools import combinations_with_replacement, product


def associator(x, y, z):
    return x * ((y + z) // 3) % 3


@cache
def maps(n):
    # Include repetitions, unused ends and all choices of output vertex.
    return tuple(f for m in range(4)
                 for f in combinations_with_replacement(range(n + 1), m + 1))


@cache
def blocks(f):
    return tuple(zip(f, f[1:]))


@cache
def fold(f, xs):
    return tuple(sum(xs[i:j]) % 3 for i, j in blocks(f))


@cache
def join(left, right):
    """Rotate two right combs into the comb of their concatenation."""
    if len(left) <= 1 or not right:
        return 0
    x, tail = left[0], left[1:]
    return (associator(x, sum(tail) % 3, sum(right) % 3)
            + join(tail, right)) % 3


@cache
def mu(xs, f, g):
    # In each outer comb, flatten the suffix before adjoining its first block.
    return tuple(sum(join(xs[f[k]:f[k+1]], xs[f[k+1]:f[j]])
                     for k in range(i, j)) % 3 for i, j in blocks(g))


@cache
def compose(xs, f, s, g, t):
    gf = tuple(f[i] for i in g)
    return gf, tuple((z + y - u) % 3
                     for z, y, u in zip(t, fold(g, s), mu(xs, f, g)))


def check():
    # Two ways to lift a three-letter contraction. The left one has target
    # ((x y) z), so following it by the given associator must recover the right.
    for xs in product(range(3), repeat=3):
        left = compose(xs, (0, 2, 3), (0, 0), (0, 2), (associator(*xs),))
        right = compose(xs, (0, 1, 3), (0, 0), (0, 2), (0,))
        assert left == right == ((0, 3), (0,))

    # Maps on vertical arrows are sums on disjoint intervals. Their linear
    # parts compose by concatenation, so test the offsets at zero arrows.
    triples = 0
    offsets = set()
    for n in range(5):
        for xs in product(range(3), repeat=n):
            for f in maps(n):
                ys = fold(f, xs)
                s = (0,) * len(ys)
                for g in maps(len(ys)):
                    t = (0,) * len(blocks(g))
                    gf, ts = compose(xs, f, s, g, t)
                    offsets.update(ts)
                    for h in maps(len(t)):
                        u = (0,) * len(blocks(h))
                        hg, ut = compose(ys, g, t, h, u)
                        assert compose(xs, gf, ts, h, u) == compose(xs, f, s, hg, ut)
                        triples += 1
    assert offsets == {0, 1, 2}
    print(f"Checked 27 associators and {triples:,} composable triples.")


if __name__ == "__main__":
    check()
