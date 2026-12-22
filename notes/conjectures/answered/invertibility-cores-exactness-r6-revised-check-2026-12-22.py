"""Run with python3 -I. Finite auxiliary tests for revised round six."""

from itertools import permutations, product


def compose(p, q):
    return tuple(p[i] for i in q)


def inv(p):
    return tuple(p.index(i) for i in range(len(p)))


def boundary_paths():
    """Noncommuting paths in B(S3) over B(C2), with sign projection.

    The shift is any inner conjugate of the composite of sign with a section.
    Two candidate end paths over the same base path need not agree. Their
    images after one further shift must agree, in both endpoint slots.
    """
    group = list(permutations(range(3)))
    unit = tuple(range(3))
    odd = [g for g in group if sum(i == x for i, x in enumerate(g)) == 1]
    pairs = [(a, b) for a, b in product(group, repeat=2) if (a in odd) == (b in odd)]
    count = different = 0
    for reflection, change in product(odd, group):
        shift = {a: compose(compose(change, reflection if a in odd else unit), inv(change))
                 for a in group}
        for a, b in product(group, repeat=2):
            assert shift[compose(a, b)] == compose(shift[a], shift[b])
        for (a, b), (c, d) in product(pairs, repeat=2):
            # a,c are obtained paths, b,d prescribed. Rebase the cylinder
            # by the two discrepancies, which disappear under shift.
            assert shift[compose(inv(b), a)] == unit
            assert shift[compose(inv(d), c)] == unit
            assert (shift[a], shift[c]) == (shift[b], shift[d])
            count += 1
            different += int((a, c) != (b, d))
    return count, different


def grades():
    """Model absorption by an operation retaining a single label per fibre."""
    count = 0
    for r, n in product(range(16), repeat=2):
        for left, right in product(range(3), repeat=2):
            x, y = (r, 0, left), (n, 1, right)

            def advance(cell, steps):
                grade, label, witness = cell
                return grade + steps, label, 0 if steps else witness

            def construct(x, y):
                a = advance(x, y[0])
                b = advance(y, x[0])
                assert a[0] == b[0]
                return advance(a, 1), advance(b, 1)

            old = construct(x, y)
            assert construct(x, advance(y, 1)) == tuple(advance(z, 1) for z in old)
            assert construct(advance(x, 1), y) == tuple(advance(z, 1) for z in old)
            count += 1
    return count


def variance():
    """Use the one-object hom given by the ordered-by-factorisation max monoid.

    For a coslice, arrows over k run from theta to max(k, theta).
    For a slice they run from max(theta, k) to theta. Check the universal
    factorisations against every further arrow, and absence of reverse lifts.
    """
    count = 0
    for size in range(2, 9):
        m = range(size)
        coslice = {(x, k, max(x, k)) for x, k in product(m, repeat=2)}
        slice_arrows = {(z, k, x) for x, k, z in coslice}
        for x, k in product(m, repeat=2):
            lift = max(k, x)
            assert (x, k, lift) in coslice and (lift, k, x) in slice_arrows
            for h, z in product(m, repeat=2):
                assert ((x, max(h, k), z) in coslice) == ((lift, h, z) in coslice)
                assert ((z, max(h, k), x) in slice_arrows) == ((z, h, lift) in slice_arrows)
                count += 1
        assert not any((x, 1, 0) in coslice for x in m)
    return count


if __name__ == "__main__":
    print("Boundary path pairs and pairs needing correction", boundary_paths())
    print("Independent grade shifts", grades())
    print("Dual factorisation checks", variance())
