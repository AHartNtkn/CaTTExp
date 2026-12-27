"""Check induction with finite lists on all three-point unary relations.

The unknown relation plays the role of single-input ordinary formation.
A binary operation and the seed are the old part of the problem.
"""
from itertools import product


def subsets(u):
    return [frozenset(x for n, x in enumerate(u) if mask >> n & 1)
            for mask in range(1 << len(u))]


def close(start, relation, ambient, binary):
    x = start
    while True:
        more = x.union(*(relation[i] & ambient for i in x))
        if {0, 1} <= x:
            more |= binary
        assert more <= ambient
        if more == x:
            return x
        x = more


def check():
    u = frozenset(range(3))
    parts = subsets(u)
    cases = ambient_pairs = extra = reduced = 0
    for r in product(parts, repeat=3):
        tests = [s for s in parts if all(r[i] <= s for i in s)]
        for listed in subsets(tests):
            relation = tuple(u.intersection(*(t for t in listed if i in t))
                             for i in range(3))
            assert all(r[i] <= relation[i] for i in u)
            for value in u:
                binary = frozenset([value])
                for seed in u:
                    start = frozenset([seed])
                    answer = close(start, relation, u, binary)
                    exact = close(start, r, u, binary)
                    assert exact <= answer and answer in tests
                    eligible = [s for s in tests if start <= s and
                                (not {0, 1} <= s or binary <= s)]
                    assert u.intersection(*eligible) == exact
                    assert all(answer <= s for s in listed if s in eligible)
                    if exact in listed:
                        assert answer == exact
                    local = [close(start, relation, s, binary)
                             for s in eligible if s in listed]
                    assert all(x == answer for x in local)
                    ambient_pairs += len(local) * (len(local) - 1) // 2
                    for s in tests:
                        finer = tuple(relation[i] & s if i in s else relation[i]
                                      for i in range(3))
                        new = close(start, finer, u, binary)
                        assert exact <= new <= answer
                        reduced += new < answer
                    extra += answer != exact
                    cases += 1
    assert ambient_pairs and reduced and extra
    print(cases, "test-list problems")
    print(ambient_pairs, "pairs of distinct listed eligible ambient families")
    print(extra, "proper upper approximations")
    print(reduced, "strict decreases on adding one test")


if __name__ == "__main__":
    check()
