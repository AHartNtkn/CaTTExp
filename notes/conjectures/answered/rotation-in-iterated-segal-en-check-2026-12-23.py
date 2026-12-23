"""Finite checks for the order, fibre and crossing calculations. Run with Python 3."""

from itertools import permutations, product


def reduce_word(word):
    stack = []
    for x in word:
        if stack and stack[-1] == -x:
            stack.pop()
        else:
            stack.append(x)
    return tuple(stack)


def inverse(word):
    return tuple(-x for x in reversed(word))


def substitute(word, images):
    return reduce_word(y for x in word for y in (
        images[x] if x > 0 else inverse(images[-x])
    ))


def check_refinement(blocks):
    # Kill the first parallel edge in each block. The edge at slot j
    # becomes the product of the first j successive differences.
    order = [x for block in blocks for x in block]
    paths = [tuple(x for x in order if x <= j) for j in range(len(order) + 1)]
    forward = {x: reduce_word(paths[x] + inverse(paths[x - 1])) for x in order}
    backward = {}
    for block in blocks:
        for x in block:
            prefix = substitute(tuple(y for y in order[:order.index(x)] if y < x),
                                backward)
            backward[x] = inverse(prefix) + (x,) + prefix
    for x in order:
        assert substitute(forward[x], backward) == (x,)
        assert substitute(backward[x], forward) == (x,)


def cross(strands, index, sign):
    # Artin action of an adjacent crossing on the free group.
    a, b = strands[index:index + 2]
    strands[index:index + 2] = (
        [reduce_word(a + b + inverse(a)), a] if sign > 0
        else [b, reduce_word(inverse(b) + a + b)]
    )


def move(strands, start, middle, end, sign=-1):
    for j in range(end - middle):
        for i in reversed(range(start + j, middle + j)):
            cross(strands, i, sign)


def check_actions(n):
    for left in (True, False):
        # Compare multiplying n acting pairs first with n separate actions.
        offset = 0 if left else 1
        pairs = [(i,) for i in range(1, 2 * n + 2)]
        successive = pairs.copy()
        for i in range(1, n):
            move(pairs, offset + i, offset + 2*i, offset + 2*i + 1, 1)
        start = 0 if left else n + 1
        for i in range(1, n):
            move(pairs, start, start + i, start + i + 1)
        if left:
            move(pairs, 0, n, 2*n + 1)
            for i in reversed(range(n)):
                move(successive, 2*i, 2*i + 1, 2*n + 1)
        else:
            move(pairs, 0, n + 1, 2*n + 1)
            for i in range(n):
                move(successive, 0, 2*i + 2, 2*i + 3)
        assert pairs == successive


def check_tensor_comparison():
    # On D A D' A', compare multiplying before and after K(D) K(A) -> K(A D).
    left = [(i,) for i in range(1, 5)]
    right = left.copy()
    cross(left, 1, 1)
    cross(left, 0, -1)
    cross(left, 2, -1)
    move(left, 0, 2, 4)
    cross(right, 0, -1)
    cross(right, 2, -1)
    move(right, 0, 2, 4)
    cross(right, 1, 1)
    assert left == right


def check_turn():
    # Full binary sign records on x,y,x+y. Read the intersection zigzags
    # in the eight-cycle of strict partial orders.
    cycle = [(1, 0), (1, 1), (0, 1), (-1, 1),
             (-1, 0), (-1, -1), (0, -1), (1, -1)]
    sign = lambda x: (x > 0) - (x < 0)
    for x, y in product(range(-2, 3), repeat=2):
        if x == y == 0:
            continue
        a, b, c = map(sign, (x, y, x+y))
        path = [(a, b), (c, b), (c, -a), (b, -a)]
        steps = 0
        for source, target in zip(path, path[1:]):
            meet = tuple(u if u == v else 0 for u, v in zip(source, target))
            assert meet in cycle
            for p, q in ((source, meet), (meet, target)):
                delta = (cycle.index(q) - cycle.index(p) + 4) % 8 - 4
                assert abs(delta) <= 1
                steps += delta
        assert steps == -2


if __name__ == "__main__":
    check_turn()
    check_tensor_comparison()
    count = 0
    for n in range(1, 7):
        check_actions(n)
        for letters in permutations(range(1, n + 1)):
            for cuts in product((False, True), repeat=n - 1):
                blocks = [[letters[0]]]
                for cut, x in zip(cuts, letters[1:]):
                    if cut:
                        blocks.append([])
                    blocks[-1].append(x)
                if all(block == sorted(block) for block in blocks):
                    check_refinement(blocks)
                    count += 1
    print(f"Binary turn, tensor comparison, both actions through six pairs, {count} block refinements passed.")
