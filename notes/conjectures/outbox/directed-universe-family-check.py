"""Finite checks of the support laws. The labels have no higher structure."""
from itertools import product


def subsets(u):
    return tuple(frozenset(x for x in u if i >> x & 1)
                 for i in range(1 << len(u)))


def fixed(f, start):
    while (y := f(start)) != start:
        start = y
    return start


def check():
    u = frozenset(range(3))
    parts = subsets(u)
    cases = internal_only = strict = 0

    # Test a binary production in addition to the seed and the observation
    # and successor rules. Every instance has a fixed list of input values.
    for edges in product(parts, repeat=3):
        for obs in product(range(3), repeat=3):
            def actions(x):
                return x.union((obs[i] for i in x), *(edges[i] for i in x),
                               [2] if {0, 1} <= x else [])

            def coal(x, b):
                return all(obs[i] in b and edges[i] <= x for i in x)

            # Reference specification by outside competitors.
            last = {b: frozenset().union(*(x for x in parts if coal(x, b)))
                    for b in parts}

            # Restricted computation uses only the proposed answer as index.
            def restricted(b, s):
                return fixed(lambda x: frozenset(
                    i for i in s if obs[i] in b and edges[i] <= x), s)

            relative = {(b, s): restricted(b, s)
                        for s in parts for b in parts if b <= s}
            for t in parts:
                if last[t] == t:
                    for b in parts:
                        if b <= t:
                            assert relative[b, t] == last[b]

            for seed in u:
                start = frozenset([seed])
                pre = [s for s in parts if start <= s and actions(s) == s]
                models = [s for s in pre if last[s] == s]
                answer = u.intersection(*models)
                assert answer in models
                strict += fixed(actions, start) < answer
                solutions = []
                for s in pre:
                    # Compute firstness only with relative runs inside s.
                    t = fixed(lambda b: actions(b) | relative[b, s], start)
                    assert t <= s
                    if t == s:
                        if last[s] != s:
                            internal_only += 1
                        else:
                            solutions.append(s)
                    # For outside targets there is no ambient containment
                    # requirement. Pull the candidate algebra back by meet.
                    for z in models:
                        meet = s & z
                        assert actions(meet) <= meet and relative[meet, s] <= meet
                assert solutions == [answer]
                cases += 1
    print(cases, "pointed graphs, unique answer in every case")
    print(internal_only, "internal first tests rejected by outside last")
    print(strict, "cases where the recursive operation adds states")
    assert internal_only and strict

    # A morphism from the single new label into either copy has a choice.
    # An image proposition alone cannot detect that failure of uniqueness.
    for labels in [(0,), (0, 0)]:
        maps = [i for i, val in enumerate(labels) if val == 0]
        assert maps
        assert (len(maps) == 1) == (len(labels) == 1)


if __name__ == "__main__":
    check()
