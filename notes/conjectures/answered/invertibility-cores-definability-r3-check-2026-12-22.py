"""Finite checks of the algebra used in the round-three arguments.

These test rules on generators and powerset lattices, not higher categories.
Run with Python 3 and assertions enabled. No packages are required.
"""

from itertools import product


def legal_inputs(r, upper, max_degree):
    for degree in range(max_degree + 1):
        yield degree, False
        if r <= degree <= upper:
            yield degree, True


def tensor(x, y, r, upper, symmetric):
    n, a = x
    m, b = y
    return n + m, r <= n + m <= upper and (a or ((symmetric or n == 0) and b))


def check_associativity():
    count = 0
    for r in range(2, 6):
        for upper in (r, r + 1, r + 4, float('inf')):
            for symmetric in (False, True):
                def op(x, y):
                    return tensor(x, y, r, upper, symmetric)

                for x, y, z in product(legal_inputs(r, upper, 9), repeat=3):
                    assert op(op(x, y), z) == op(x, op(y, z))
                    assert op(x, (0, False)) == op((0, False), x) == x
                    count += 1
    return count


def check_suspensions():
    # Follow one cell through matched brackets. S and H are respectively
    # suspension and the corresponding fixed-endpoint hom.
    def sweep(actions, n, marked, r, upper):
        for action in actions:
            if action == 'S':
                n, marked = tensor((n, marked), (1, False), r, upper, True)
            else:
                n -= 1
                # Above the cutoff there are only equivalence marks. At
                # the cutoff the residual imposes only vertex conditions.
                marked = n == upper or (n < upper and marked)
        return marked

    count = 0
    for length in range(1, 8):
        for actions in product('SH', repeat=2 * length):
            depth = peak = 0
            for action in actions:
                depth += 1 if action == 'S' else -1
                if depth < 0:
                    break
                peak = max(peak, depth)
            if depth != 0:
                continue
            for bound in range(1, 7):
                r, upper = 3, 3 + bound
                for n in range(r, upper + 1):
                    for marked in (False, True):
                        assert sweep(actions, n, marked, r, upper) == (
                            marked or n + peak > upper)
                        count += 1
    return count


def check_relations():
    # Direct images along every relation between finite sets with at
    # most three colours on either side, including the empty sets.
    onto = misses = 0
    for m, n in product(range(4), repeat=2):
        source, target = range(1 << m), range(1 << n)
        for rows in product(target, repeat=m):
            forward = []
            for v in source:
                value = 0
                for i, row in enumerate(rows):
                    if v & (1 << i):
                        value |= row
                forward.append(value)
            backward = [sum(1 << i for i, row in enumerate(rows)
                            if row & t == row) for t in target]
            for v, t in product(source, target):
                assert (forward[v] & t == forward[v]) == (v & backward[t] == v)
            surjective = set(forward) == set(target)
            assert surjective == all(forward[backward[t]] == t for t in target)
            if surjective:
                onto += 1
                continue
            misses += 1
            for t in set(target) - set(forward):
                u = forward[backward[t]]
                assert u != t and u & t == u and backward[u] == backward[t]
                for w in target:
                    if w & t == w:
                        assert backward[w & u] == backward[w]

                # Check the modified weights on the two-axis example.
                # Use ordinary addition, with bounded inputs only.
                def weight(i, j):
                    if i == j == 0:
                        return (1 << n) - 1
                    return t if i == j else u

                for i, j, k, l in product(range(3), repeat=4):
                    lower_bound = weight(i, j) & weight(k, l)
                    assert lower_bound & weight(i + k, j + l) == lower_bound
                assert weight(1, 0) == weight(0, 1) == u
                assert weight(1, 1) & u != weight(1, 1)
    return onto, misses


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O to enable the checks")
    print("Generator triples:", check_associativity())
    print("Suspension and hom cases:", check_suspensions())
    onto, misses = check_relations()
    print(f"Colour relations: {onto} onto, {misses} with missing weights")
