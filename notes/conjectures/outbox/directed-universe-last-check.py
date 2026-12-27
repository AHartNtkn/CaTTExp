"""Finite supports for first/last signatures. No higher-cell or size claims."""
from itertools import product


def subsets(states):
    return [frozenset(x for x in states if mask >> x & 1)
            for mask in range(1 << len(states))]


def fixed(f, start):
    x = start
    while (y := f(x)) != x:
        x = y
    return x


def check(n):
    states = frozenset(range(n))
    sets = subsets(states)
    empty = frozenset()
    comparisons = 0
    gains = 0
    for edges in product(sets, repeat=n):
        # Direct definition by all reachable nodes. Include the empty walk.
        reach = [fixed(lambda r: r.union(*(edges[t] for t in r)), frozenset([s]))
                 for s in states]
        for c in product(range(n), repeat=n):
            def obs(r):
                return frozenset(c[t] for s in r for t in reach[s])

            def runs(d):
                def step(r):
                    return frozenset(s for s in states if c[s] in d and edges[s] <= r)
                return fixed(step, states)

            run = {d: runs(d) for d in sets}
            for r in sets:
                o = obs(r)
                for d in sets:
                    assert (o <= d) == (r <= run[d])

            # Fixed binary requirement. Also test every possible seed below.
            def prem(t):
                return t.union((c[s] for s in t), *(edges[s] for s in t),
                               [n - 1] if {0, 1} <= t else [])

            closed = [t for t in sets if prem(t) <= t and run[t] <= t]
            for s in states:
                seed = frozenset([s])
                least = fixed(lambda t: prem(t) | run[t], seed)
                assert least == states.intersection(*(t for t in closed if s in t))
                assert run[least] == least
                gains += least != fixed(prem, seed)
                comparisons += 1
    assert gains
    print(f"{comparisons} pointed graphs with observations, {gains} strict gains")

    # Replacing last by first loses the point on an identity cycle.
    assert fixed(lambda t: t, empty) != fixed(lambda t: t, states)


if __name__ == "__main__":
    check(3)
