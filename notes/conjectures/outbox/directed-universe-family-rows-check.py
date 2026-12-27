"""Finite support tests for collection. Run with python3, without -O.

A table is a relation and two fixed operations on subsets. The latter
stand for the labels and total of a row, tested only for extensionality.
There is no cardinality, homotopy or metatheory claim in this test.
"""
from itertools import product


def subsets(values):
    return tuple(frozenset(x for x in values if mask >> x & 1)
                 for mask in range(1 << len(values)))


def least(seed, step):
    result = seed
    while (new := result | step(result)) != result:
        result = new
    return result


def compute():
    all_values = frozenset(range(3))
    parts = subsets(all_values)
    seeds = [frozenset([i]) for i in all_values]
    # Test also nonmonotone packaging. The construction must keep a
    # whole row fixed when taking the premises of the ordinary first.
    packages = (
        lambda r: frozenset([len(r) % 3, sum(r) % 3]),
        lambda r: frozenset([min(r, default=2), max(r, default=0)]),
        lambda r: frozenset([0]),
    )
    cases = changes = failures = switches = 0
    for pack in packages:
        for relation in product(parts, repeat=3):
            def targets(a, domain):
                row = relation[a] & domain
                return row | pack(row)

            def step(b, domain=all_values):
                return frozenset().union(*(targets(a, domain) for a in b))

            closed = [z for z in parts if step(z) <= z]
            for seed in seeds:
                answer = least(seed, step)
                models = [z for z in closed if seed <= z]
                assert answer == all_values.intersection(*models)
                assert all(targets(a, answer) == targets(a, all_values)
                           for a in answer)
                # Test firstness again on the chosen answer.
                inside = least(seed, lambda b: step(b, answer))
                assert inside == answer
                for z in closed:
                    assert (seed <= z) == (answer <= z)
                    meet = answer & z
                    assert step(meet, answer) <= meet
                for a in answer:
                    assert least(seeds[a], step) <= answer
                # Two incorrect implementations.
                wrong = least(seed, lambda b: step(b, b))
                changes += wrong != answer
                no_edges = least(seed, lambda b:
                                 frozenset().union(*(pack(relation[a]) for a in b)))
                failures += any(not relation[a] <= no_edges for a in no_edges)
                # Compare against arbitrary different tables agreeing
                # on just the inputs used by the chosen answer.
                for a in all_values - answer:
                    other = list(relation)
                    other[a] = all_values - relation[a]
                    alt = least(seed, lambda b: frozenset().union(
                        *(other[x] | pack(other[x]) for x in b)))
                    assert alt == answer
                    switches += 1
                cases += 1
    print(cases, "least solutions checked against all competitors")
    print(switches, "changes away from retained inputs")
    print(changes, "incorrect results recomputing rows inside premises")
    print(failures, "missed edges with only the packaged outputs")
    assert changes and failures

    # Without agreement, both answers can pass their own first tests.
    start = seeds[0]
    left = least(start, lambda b: b | seeds[0])
    right = least(start, lambda b: b | seeds[0] | seeds[1])
    assert left != right


if __name__ == "__main__":
    compute()
