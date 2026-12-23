"""Check the strict part of the globe retraction in free-arrow-proof-2026-12-23.md §2.

Run with python3 notes/conjectures/answered/free-arrow-check-2026-12-23.py. This checks all atom tableaux,
including the lower whiskers. It does not check weak terms or the lift rule.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "tools" / "gray"))
from gray_globe_comparison import atom, globe


def collapse(pair):
    """Image on normalized chains. None denotes a zero chain."""
    (degree, face), (time, end) = pair
    if time:
        return ((degree + 1, face),)
    return None if degree else ((0, end),)


def check_examples():
    """Check the two written mixed boundaries before collapsing the ends."""
    vertex0, vertex1, edge = globe(1)
    u, v = (vertex0, edge), (vertex1, edge)
    a, b = (edge, vertex0), (edge, vertex1)
    # u ; b -> a ; v. Tableau rows are sorted chains, not paths.
    square = atom((edge, edge))
    if square[1] != ((u, b), (v, a)):
        raise AssertionError(square)

    _, _, source, target, cell = globe(2)
    s, t = (source, edge), (target, edge)
    p, q = (cell, vertex0), (cell, vertex1)
    # s followed by whiskered p -> whiskered q followed by t.
    cylinder = atom((cell, edge))
    if cylinder[2] != ((s, p), (t, q)):
        raise AssertionError(cylinder)


def check(j):
    count = 0
    for a in globe(j):
        for b in globe(1):
            rows = atom((a, b))
            image = tuple(
                tuple(tuple(x for g in chain if (x := collapse(g)) is not None)
                      for chain in row)
                for row in rows
            )
            if b[0]:
                expected = atom(((a[0] + 1, a[1]),))
            else:
                expected = atom(((0, b[1]),)) + (((), ()),) * a[0]
            if image != expected:
                raise AssertionError((j, a, b, image, expected))
            count += 1
    return count


if __name__ == "__main__":
    check_examples()
    total = sum(check(j) for j in range(33))
    print(f"Checked {total} right cylinder atoms for j = 0 through 32.")
