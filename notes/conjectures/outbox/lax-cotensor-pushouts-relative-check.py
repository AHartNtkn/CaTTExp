"""Finite checks of the shape and group calculations, not a type checker for T."""

from collections import Counter
from itertools import permutations, product


def globe(n):
    # A letter is (degree, side). The single top has side 0.
    return [(i, s) for i in range(n + 1) for s in range(1 if i == n else 2)]


def boundary(letter):
    degree, _ = letter
    if not degree:
        return {}
    return {(degree - 1, 1): 1, (degree - 1, 0): -1}


def cylinder_boundary(letter):
    i, z = letter
    result = {(a, z): c for a, c in boundary(i).items()}
    result.update({(i, b): (-1)**i[0] * c for b, c in boundary(z).items()})
    return result


def extend(chain, image):
    result = Counter()
    for a, c in chain.items():
        for b, d in image(a).items():
            result[b] += c * d
    return {b: d for b, d in result.items() if d}


def suspension(j):
    def quotient(letter):
        i, (degree, side) = letter
        if not i[0]:
            return {i: 1} if degree == 0 else {}
        # The negative sign in the interval Leibniz rule swaps lower faces.
        return {(degree + 1, side ^ int(degree < j)): 1}

    cylinder = list(product(globe(1), globe(j)))
    for a in cylinder:
        assert extend(cylinder_boundary(a), quotient) == extend(quotient(a), boundary)
        assert not extend(cylinder_boundary(a), cylinder_boundary)

    # Compute the entire atom table by taking negative and positive parts.
    edge = (1, 0)
    top = (j + 1, 0)
    section = {top: {(edge, (j, 0)): 1}}
    for degree in range(j, -1, -1):
        d = extend(section[degree + 1, 0], cylinder_boundary)
        for side, sign in enumerate((-1, 1)):
            section[degree, side] = {a: sign*c for a, c in d.items() if sign*c > 0}
    for z in globe(j + 1):
        assert extend(section[z], cylinder_boundary) == extend(boundary(z), section.get)
        assert extend(section[z], quotient) == {z: 1}
    assert all(sum(section[0, s].values()) == 1 for s in (0, 1))
    return len(cylinder)


def loops():
    # Test both vertex conjugations with noncommuting letters, in traversal order.
    group = list(permutations(range(3)))
    unit = group[0]

    def paste(*letters):
        p = unit
        for a in letters:
            p = tuple(a[i] for i in p)
        return p

    def inv(a):
        return tuple(a.index(i) for i in unit)

    count = 0
    for f, g, b, c, fp, gp in product(group, repeat=6):
        # F(t), G(t), b_x, b_x', F(p0), G(p0). Use the reversed f, g pair
        # as the two images of p1 for this finite sample.
        fq, gq = g, f
        fd = paste(fp, f, inv(fq))
        gd = paste(gp, g, inv(gq))
        bz = paste(fp, b, inv(gp))
        bz1 = paste(fq, c, inv(gq))
        delta = paste(f, c, inv(paste(b, g)))
        evaluated = paste(fd, bz1, inv(paste(bz, gd)))
        assert evaluated == paste(fp, delta, inv(fp))
        count += 1

    # Check the actual cancellation test on all functions, units or otherwise.
    # This monoid example only tests the algebra, not the limit rules.
    nontrivial = 0
    for k, d in product(product(range(3), repeat=3), group):
        if paste(k, d) == k and d != unit:
            assert k not in group
            nontrivial += 1
    assert nontrivial > 0
    return count, nontrivial


if __name__ == "__main__":
    print("Cylinder atoms checked for j = 1,...,12", sum(map(suspension, range(1, 13))))
    print("Conjugations and nontrivial stabilizers", loops())
