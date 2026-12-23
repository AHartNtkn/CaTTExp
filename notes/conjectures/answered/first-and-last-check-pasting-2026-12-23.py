"""Finite check of the pasting lemma. Run with python3 notes/conjectures/answered/first-and-last-check-pasting-2026-12-23.py.

For each q from P to Q, compare its predicted depth with restriction of
ordinary diagrams into the gaunt disks. This only tests W = point.
"""

from functools import cache
from itertools import combinations_with_replacement, product
from math import inf
from typing import NamedTuple


# A shape is the tuple of labels on the intervals between adjacent vertices.
class Map(NamedTuple):
    vertices: tuple
    components: tuple  # one per traversed target interval, in order
    target_length: int


@cache
def maps(source, target):
    result = []
    for a in combinations_with_replacement(range(len(target) + 1), len(source) + 1):
        choices = [
            maps(label, target[j])
            for i, label in enumerate(source)
            for j in range(a[i], a[i + 1])
        ]
        result.extend(Map(a, components, len(target)) for components in product(*choices))
    return tuple(result)


def depth(f):
    if f.vertices != tuple(range(f.target_length + 1)):
        return 0
    return 1 + min(map(depth, f.components), default=inf)


def compose(f, g):
    a, b = f.vertices, g.vertices
    # A traversed interval j of the middle shape traverses b[j] to b[j+1].
    components = tuple(
        compose(f.components[j - a[0]], g.components[k - b[0]])
        for j in range(a[0], a[-1])
        for k in range(b[j], b[j + 1])
    )
    return Map(tuple(b[i] for i in a), components, g.target_length)


def check():
    disks = [()]
    for _ in range(4):
        disks.append((disks[-1],))
    point, arrow, cell = disks[:3]
    pair = (point, point)
    shapes = disks + [
        pair, (point, point, point), (arrow, point), (point, arrow),
        (arrow, arrow), (pair,), (cell, arrow),
    ]
    count = 0
    for source, target in product(shapes, repeat=2):
        for f in maps(source, target):
            count += 1
            for k, disk in enumerate(disks):
                domain = maps(target, disk)
                codomain = maps(source, disk)
                image = {compose(f, g) for g in domain}
                assert image <= set(codomain)
                bijective = len(domain) == len(image) == len(codomain)
                # D^k has noninvertible cells through level k and none above.
                assert bijective == (k <= depth(f)), (source, target, f, k)
    print(f"{count} shape maps passed {count * len(disks)} disk tests")


if __name__ == "__main__":
    check()
