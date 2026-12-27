"""Three labels, with disjoint intervals on both short homs."""
from itertools import product


def interval(keep_step, step):
    return ("", step) if keep_step else ("",)


def product_action(directed, first, second):
    # On a pair of summands the tensor acts by the free square if
    # directed, and by its projection to the commuting square otherwise.
    # Compare images of both boundary paths for all pairs of arrows.
    # The two identity arrows have the same effect on this test.
    def image(path):
        return path if directed else "".join(sorted(path))

    for x, y in product(interval(first, "X"), interval(second, "Y")):
        if image(x + y) != image(y + x):
            return False
    return True


def check(n):
    pairs = tuple(product(range(n), repeat=2))
    subsets = tuple(product((False, True), repeat=n))
    full = (True,) * n
    count = cartesian = lifts = greatest = 0
    for pattern in product((False, True), repeat=len(pairs)):
        squares = dict(zip(pairs, pattern))

        def compatible(left, right):
            return all(product_action(squares[i, j], left[i], right[j])
                       for i, j in pairs)

        # Test each second generator against the entire incoming row.
        pseudo = tuple(all(product_action(squares[i, j], True, True)
                           for i in range(n)) for j in range(n))
        assert compatible(full, pseudo)
        union_left, union_right = set(), set()
        for left, right in product(subsets, repeat=2):
            count += 1
            if not compatible(left, right):
                continue
            cartesian += 1
            union_left.update(i for i, keep in enumerate(left) if keep)
            union_right.update(j for j, keep in enumerate(right) if keep)
            # A cartesian restriction can be enlarged to retain the
            # full incoming hom iff its inclusion lands in the pseudo part.
            factors = all(not keep or pseudo[j] for j, keep in enumerate(right))
            extends = compatible(full, right)
            assert factors == extends
            lifts += factors
        assert len(union_left) == len(union_right) == n
        greatest += compatible(full, full)
    assert greatest == 1
    # Independent counts by active pairs and by forbidden columns.
    assert cartesian == sum(2 ** (n*n - sum(l)*sum(r))
                            for l, r in product(subsets, repeat=2))
    assert lifts == 2**n * (1 + 2**n)**n
    print(f"{n} by {n}: {2**(n*n)} patterns, {count} restrictions, "
          f"{cartesian} cartesian, {lifts} lifts, {greatest} greatest.")


if __name__ == "__main__":
    for size in range(1, 4):
        check(size)
