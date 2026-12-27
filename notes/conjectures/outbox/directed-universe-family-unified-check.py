"""Finite checks of the support arguments for first judgments."""
from itertools import combinations, product


def subsets(xs):
    return tuple(frozenset(ys) for n in range(len(xs) + 1)
                 for ys in combinations(xs, n))


def closed(a, rules):
    return all(not inputs <= a or out in a for inputs, out in rules)


def least(supply, rules):
    return supply.intersection(*(a for a in subsets(tuple(supply)) if closed(a, rules)))


def check():
    # The final point lacks syntactic output classification in the source.
    # The target has a point not in the source and can lack a source realizer.
    points = frozenset(range(4))
    source = points - {3}
    targets = [a for a in subsets(tuple(points)) if 3 in a]
    clauses = [(frozenset(), 0), (frozenset(), 1),
               (frozenset({0, 1}), 2), (frozenset({2}), 0),
               (frozenset({1}), 3), (frozenset({3}), 0),
               (frozenset({0}), 1), (frozenset({0, 2}), 1)]
    cases = strict = failed = 0
    for rules in subsets(clauses):
        # A syntactically classified output has room for the actual result
        # when its inputs are in the supply. Here only output 3 is unlabelled.
        active = [(xs, y) for xs, y in rules if y in source]
        u = least(source, active)
        assert closed(u, active)
        for z in targets:
            if closed(z, active):
                assert closed(source & z, active)
                assert u <= z
                cases += 1
                strict += u < source & z
        # Omitting the syntactic qualification can generate extra realizers.
        failed += u != source & least(points, rules)
    assert strict and failed

    # Incidence of observations and successors on three states.
    # Check that one rule per run and a nested greatest predicate agree.
    states = frozenset(range(3))
    sub = subsets(tuple(states))
    runs = 0
    for obs, nxt in product(product(range(3), repeat=3), repeat=2):
        coalgebras = [x for x in sub if all(nxt[a] in x for a in x)]
        for bound in sub:
            eligible = [x for x in coalgebras if all(obs[a] in bound for a in x)]
            union = frozenset().union(*eligible)
            g = states
            while True:
                smaller = frozenset(a for a in g if obs[a] in bound and nxt[a] in g)
                if smaller == g:
                    break
                g = smaller
            assert union == g
            assert (g <= bound) == all(x <= bound for x in eligible)
            runs += 1
    print(cases, "conditional comparisons,", strict, "strict restrictions")
    print(failed, "changes when the syntactic output check is omitted")
    print(runs, "run calculations")


if __name__ == "__main__":
    check()
