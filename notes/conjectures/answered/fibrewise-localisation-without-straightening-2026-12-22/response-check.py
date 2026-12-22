"""Check the suspension calculation in finite locally posetal examples.

Both fibres and the parameter hom K are the chain 0 < 1 < 2. Test every
monotone attaching map, both variances, and every choice of marked adjacent
edges. This tests a strict quotient and the order of the lifts only.
"""

from collections import Counter
from itertools import combinations_with_replacement, product

CHAIN = range(3)
GRID = tuple(product(CHAIN, repeat=2))


def attachments():
    rows = tuple(combinations_with_replacement(CHAIN, 3))
    for table in product(rows, repeat=3):
        if all(table[0][a] <= table[1][a] <= table[2][a] for a in CHAIN):
            yield table


def quotients():
    # Every monotone surjection contracting a subset of the two edges.
    for i, j in product(range(2), repeat=2):
        yield (0, i, i + j)


def le(pair, other):
    return all(x <= y for x, y in zip(pair, other))


def check(table, lower, upper, cocartesian):
    domain, codomain = (lower, upper) if cocartesian else (upper, lower)
    # The transport-stability test is taken after saturation.
    values = {}
    for k, d in GRID:
        key, value = (k, domain[d]), codomain[table[k][d]]
        if values.setdefault(key, value) != value:
            return "unstable"
    assert all(values[i] <= values[j] for i, j in product(values, repeat=2) if le(i, j))

    def allowed(x, k, y):
        return table[k][x] <= y if cocartesian else x <= table[k][y]

    def after(a, k, b):
        return values[k, a] <= b if cocartesian else a <= values[k, b]

    # Compute mixed arrows independently from the original total category.
    # With thin fibres there is at most one arrow at each (x,k,y).
    # Whiskering with a contracted endpoint arrow identifies its two copies.
    changed = False
    for a, b in product(set(lower), set(upper)):
        endpoints = [(x, y) for x, y in GRID if (lower[x], upper[y]) == (a, b)]
        hom = {k for k in CHAIN if after(a, k, b)}
        copies = {k: {(x, y) for x, y in endpoints if allowed(x, k, y)} for k in CHAIN}
        assert {k for k, points in copies.items() if points} == hom
        # Every nonempty set of copies is connected by marked whiskerings:
        # move the source down, then the target up, to the common corner.
        xmin, ymax = min(x for x, _ in endpoints), max(y for _, y in endpoints)
        for k in hom:
            for x, y in copies[k]:
                assert all((z, y) in copies[k] for z in range(xmin, x + 1))
                assert all((xmin, z) in copies[k] for z in range(y, ymax + 1))
        # The order induced by 2-cells present before quotienting.
        order = {(i, j) for i, j in GRID if i <= j and copies[i] & copies[j]}
        assert order == {(i, j) for i, j in product(hom, repeat=2) if i <= j}
        # A cocartesian total category has cartesian mixed homs and vice versa.
        for i, j in GRID:
            if i <= j and (j if cocartesian else i) in hom:
                assert (i, j) in order
        changed |= any({k for k in CHAIN if allowed(x, k, y)} != hom for x, y in endpoints)

    # Whiskering must carry the lifts to the same lifts at the new endpoints.
    for x, y in GRID:
        for k in CHAIN:
            a, b = lower[x], upper[y]
            if after(a, k, b):
                assert all(after(lower[u], k, upper[v]) for u, v in GRID if u <= x and y <= v)
    return "stable, hom enlarged" if changed else "stable, hom unchanged"


if __name__ == "__main__":
    for variance in (True, False):
        counts = Counter(check(t, a, b, variance)
                         for t, a, b in product(attachments(), quotients(), quotients()))
        assert sum(counts.values()) == 175 * 16
        assert len(counts) == 3
        print("cocartesian" if variance else "cartesian", dict(counts))
