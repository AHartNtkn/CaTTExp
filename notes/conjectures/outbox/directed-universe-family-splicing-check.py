"""Finite support test of identity, substitution, and simultaneous grafting."""
from itertools import product

U = range(3)
SETS = [frozenset(x for x in U if mask & (1 << x)) for mask in range(8)]
ROWS = [h for h in product(SETS, repeat=3) if all(a in h[a] for a in U)]


def transitive(h):
    return all(h[b] <= h[a] for a in U for b in h[a])


def closed(h, op):
    return all(op[x, y] in row for row in h for x, y in product(row, repeat=2))


def generated(op, extras):
    # Actual trees with the original input and additional nullary symbols.
    def row(a):
        current = extras | {a}
        while True:
            new = current | {op[x, y] for x, y in product(current, repeat=2)}
            if new == current:
                return current
            current = new

    return tuple(row(a) for a in U)


def check():
    # All commutative binary operations. No associativity or unit is assumed.
    pairs = [(x, y) for x in U for y in U if x <= y]
    good = strict = need_cut = need_graft = 0
    for values in product(U, repeat=len(pairs)):
        op = dict(zip(pairs, values))
        op.update({(y, x): v for (x, y), v in list(op.items())})
        exact = generated(op, frozenset())
        extended = generated(op, frozenset({2}))
        for h in (exact, extended):
            assert transitive(h) and closed(h, op)
        assert all(x <= y for x, y in zip(exact, extended))
        strict += exact != extended
        for h in ROWS:
            compose = transitive(h)
            graft = closed(h, op)
            need_cut += graft and not compose
            need_graft += compose and not graft
            if not (compose and graft):
                continue
            good += 1
            assert all(x <= y for x, y in zip(exact, h))
            # Substitute two variable trees based at b and c, then graft.
            for row in h:
                for b, c in product(row, repeat=2):
                    assert all(op[x, y] in row for x in h[b] for y in h[c])
    assert strict and need_cut and need_graft
    print(good, "valid operation and row assignments")
    print(strict, "operations where an extra constant enlarges the image")
    print(need_cut, "assignments passing grafting but failing substitution")
    print(need_graft, "assignments passing substitution but failing grafting")


if __name__ == "__main__":
    check()
