"""Finite check of the two index variances in directed-universe-operators.md.

A wire is labelled by its source position. Test tensors concatenate labels,
and the singleton components of an operation make an ordered tuple of them.
Projection to the empty subset always has the unique empty answer.
"""
from functools import cache
from itertools import combinations_with_replacement


@cache
def subsets(n):
    return tuple(tuple(i for i in range(n) if (mask >> i) & 1)
                 for mask in range(1 << n))


@cache
def intervals(alpha):
    return tuple(tuple(range(a, b)) for a, b in zip(alpha, alpha[1:]))


def inverse(blocks, output):
    return tuple(i for j in output for i in blocks[j])


def check(bound=4):
    arrows = pairs = subsets_checked = 0
    tables = {
        n: [(m, a) for m in range(bound + 1)
            for a in combinations_with_replacement(range(n + 1), m + 1)]
        for n in range(bound + 1)
    }
    for n in tables:
        inputs = tuple((i,) for i in range(n))
        identity = intervals(tuple(range(n + 1)))
        assert identity == inputs
        for m, alpha in tables[n]:
            arrows += 1
            first = intervals(alpha)
            retained = inverse(first, tuple(range(m)))
            assert retained == tuple(range(alpha[0], alpha[-1]))
            if all(a == alpha[0] + j for j, a in enumerate(alpha)):
                assert first == inputs[alpha[0]:alpha[-1]]
            for p, beta in tables[m]:
                pairs += 1
                second = intervals(beta)
                direct = intervals(tuple(alpha[j] for j in beta))
                # Each second operation consumes exactly its ordered sublist.
                # An empty first operation is still an input at the next level.
                nested = tuple(tuple(first[j] for j in interval)
                               for interval in second)
                assert all(len(row) == len(interval)
                           for row, interval in zip(nested, second))
                assert tuple(tuple(i for block in row for i in block)
                             for row in nested) == direct
                for output in subsets(p):
                    subsets_checked += 1
                    middle = inverse(second, output)
                    assert inverse(first, middle) == inverse(direct, output)
                    # Reading a map from the subset via all its projections.
                    projected = tuple(nested[k] for k in output)
                    assert tuple(i for row in projected for block in row
                                 for i in block) == inverse(direct, output)
    print(f"Through [{bound}] checked {arrows} arrows, {pairs} pairs, "
          f"{subsets_checked} output subsets.")


if __name__ == "__main__":
    check()
