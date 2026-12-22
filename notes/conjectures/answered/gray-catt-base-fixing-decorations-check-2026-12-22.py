"""Finite checks of the block cone map, prism collapse and strand model."""

from collections import Counter
from itertools import permutations, product


def linear(chain, action):
    result = Counter()
    for cell, coefficient in chain.items():
        for face, sign in action(cell):
            result[face] += coefficient * sign
    return {cell: n for cell, n in result.items() if n}


def sign(degree):
    return (-1) ** degree


# A globe basis element is (degree, pole). Only the degree affects d.
def degree(word):
    return sum(d for d, _ in word)


def boundary(word, dual_from=None):
    parity = 1
    for i, (d, _) in enumerate(word):
        if d:
            dual = -1 if dual_from is not None and i >= dual_from else 1
            for pole in (-1, 1):
                yield word[:i] + ((d - 1, pole),) + word[i + 1:], parity * dual * pole
            parity *= sign(d)


# (False, prefix) ends in a leg, (True, prefix) in the cone of
# the last letter. The empty prefix denotes the initial leg.
def hom_boundary(cell):
    cone, word = cell
    for face, s in boundary(word):
        yield (cone, face), s
    if cone:
        yield (False, word), sign(degree(word))
        if word[-1][0] == 0:
            yield (False, word[:-1]), -sign(degree(word[:-1]))


def phi(word):
    for i in range(1, len(word) + 1):
        if degree(word[i:]) == 0:
            yield (True, word[:i]), 1


def cone_d_then_phi(word):
    for face, s in boundary(word):
        for cell, n in phi(face):
            yield cell, s * n
    yield (False, word), sign(degree(word))
    if degree(word) == 0:
        yield (False, ()), -1


def check_blocks():
    cases = cuts = 0
    for length in range(7):
        for dims in product(range(4), repeat=length):
            word = tuple((d, 0) for d in dims)
            expected = linear({word: 1}, cone_d_then_phi)
            actual = linear(dict(phi(word)), hom_boundary)
            assert actual == expected, (word, actual, expected)
            cases += 1
            for i in range(length + 1):
                left, right = word[:i], word[i:]
                via_cut = {(True, left + w): n for (_, w), n in phi(right)}
                if degree(right) == 0:
                    via_cut.update(phi(left))
                assert via_cut == dict(phi(word))
                cuts += 1
    print(f"{cases} cone differentials and {cuts} cuts, including empty blocks")


# Compute BOTH hemispheres recursively after cancellation, then
# project each row. The top has one undualized and two dual factors.
def atom(word):
    row = {word: 1}
    yield row, row
    for _ in range(degree(word)):
        delta = linear(row, lambda w: boundary(w, dual_from=1))
        minus = {w: -n for w, n in delta.items() if n < 0}
        plus = {w: n for w, n in delta.items() if n > 0}
        yield minus, plus
        row = minus


def check_prisms():
    def project(word):
        if word[-1][0] == 0:
            yield word[:-1], 1

    for m, d in product(range(9), repeat=2):
        base = ((m, 0), (d, 0))
        prism = list(atom(base + ((1, 0),)))
        assert linear(prism[0][0], project) == {}
        for row, expected in zip(prism[1:], atom(base), strict=True):
            assert tuple(linear(side, project) for side in row) == expected
        # Distinguish the two top copies before folding them together.
        ends = [next(w[-1][1] for w in side if not w[-1][0]) for side in prism[1]]
        assert ends == [sign(m + d), -sign(m + d)]
    print("81 interval projections, both labelled ends and every lower row")


# An arrow is a permutation with a count on each incoming strand.
def compose(a, b):
    p, u = a
    q, v = b
    return tuple(q[i] for i in p), tuple(u[j] + v[i] for j, i in enumerate(p))


def tensor(a, b):
    p, u = a
    q, v = b
    return p + tuple(len(p) + i for i in q), u + v


def marked(a):
    return any(n >= 2 for n in a[1])


def check_strands():
    one = ((0,), (0,))
    dot = ((0,), (1,))
    left = tensor(dot, one)
    right = tensor(one, dot)
    swap = ((1, 0), (0, 0))
    assert compose(left, swap) == compose(swap, right)
    same, split = compose(left, left), compose(right, left)
    assert sum(same[1]) == sum(split[1]) and marked(same) and not marked(split)
    squares = contexts = 0
    for n in range(4):
        arrows = [(p, u) for p in permutations(range(n)) for u in product(range(3), repeat=n)]
        for a, b in product(arrows, repeat=2):
            assert sum(compose(a, b)[1]) == sum(a[1]) + sum(b[1])
            if marked(a) or marked(b):
                assert marked(compose(a, b)) and marked(tensor(a, b))
            contexts += 1
        if n == 2:
            squares = [e for e in arrows if not any(e[1]) and
                       compose(left, e) == compose(e, right) and
                       compose(left, e) == compose(e, left)]
            assert not squares
    print(f"{contexts} strand contexts, separate swap exists, no common swap")
    print(f"same {same[1]} permits count one, split {split[1]} forces zero")


if __name__ == "__main__":
    check_blocks()
    check_prisms()
    check_strands()
