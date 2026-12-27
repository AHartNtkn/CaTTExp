"""Finite tests for the pseudo part, in the strict square and on intervals."""
from itertools import combinations_with_replacement, product


def paths(a, b):
    """Arrows in the free square, with time ordered from left to right."""
    if a == b:
        return ("",)
    if any(i > j for i, j in zip(a, b)):
        return ()
    if a == (0, 0) and b == (1, 1):
        return ("XY", "YX")
    return ("X" if a[0] < b[0] else "Y",)


def square():
    # X is the argument of a functor I → Q, Y the transformation parameter.
    vertices = tuple(product(range(2), repeat=2))
    lax, pseudo = set(), set()
    for a, b, c, d in product(vertices, repeat=4):
        for f, g, u, v in product(paths(a, b), paths(c, d),
                                  paths(a, c), paths(b, d)):
            lhs, rhs = u + g, f + v
            # The unique nonidentity 2-cell has boundary YX → XY.
            if lhs != rhs and (lhs, rhs) != ("YX", "XY"):
                continue
            z = (a, b, c, d, f, g, u, v)
            lax.add(z)
            # Interchange with every preceding arrow of I, including identities.
            rows = (("", "", u, u), (f, g, u, v), ("", "", v, v))
            if all(left + bottom == top + right
                   for top, bottom, left, right in rows):
                pseudo.add(z)
    walk = ((0, 0), (1, 0), (0, 1), (1, 1), "X", "X", "Y", "Y")
    assert walk in lax - pseudo
    # Each path from 00 to 11 has three possible cuts (including ends).
    assert len(lax - pseudo) == 3 * 3
    assert pseudo == {z for z in lax if z[6] + z[5] == z[4] + z[7]}
    # A noninvertible transformation survives in the pseudo hom.
    assert ((0, 0), (0, 0), (1, 0), (1, 0), "", "", "X", "X") in pseudo
    print(f"Free square: {len(lax)} lax arrows, {len(pseudo)} pseudo.")


def intervals(bound=4):
    maps = [[tuple(combinations_with_replacement(range(n + 1), m + 1))
             for m in range(bound + 1)] for n in range(bound + 1)]
    count = 0
    for n, row in enumerate(maps):
        word = tuple(range(1, n + 1))
        for m, arrows in enumerate(row):
            for alpha in arrows:
                for k, following in enumerate(maps[m]):
                    for beta in following:
                        for r, s in combinations_with_replacement(range(k + 1), 2):
                            a, b = beta[r], beta[s]
                            lo, hi = alpha[a], alpha[b]
                            # Restrict twice, renumbering at each left vertex.
                            first = tuple(x - lo for x in alpha[a:b+1])
                            second = tuple(y - a for y in beta[r:s+1])
                            assert tuple(first[y] for y in second) == tuple(
                                alpha[y] - lo for y in beta[r:s+1])
                            # Discarding ends and flattening product projections.
                            leaves = tuple(i for j in range(a, b)
                                           for i in word[alpha[j]:alpha[j+1]])
                            assert leaves == word[lo:hi]
                            count += 1
    print(f"Through [{bound}]: {count:,} intervals on composable pairs.")


if __name__ == "__main__":
    square()
    intervals()
