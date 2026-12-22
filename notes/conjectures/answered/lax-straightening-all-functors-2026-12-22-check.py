"""Enumerate the strict finite calculations in §§2–4 and the companion §6."""

from itertools import product


# The walking 2-cell. All homs are posets.
edges = {"i": (0, 0), "j": (1, 1), "f": (0, 1), "g": (0, 1)}


def cell(a, b):
    return a == b or (a, b) == ("f", "g")


def compose(b, a):
    assert edges[a][1] == edges[b][0]
    return b if a in ("i", "j") else a


def globe():
    # The parallel edges determine the vertex images.
    maps = {(a, b) for a, b in product(edges, repeat=2)
            if edges[a] == edges[b] and cell(a, b)}
    preserving = {(a, b) for a, b in maps if cell(b, a)}
    assert len(maps) == 5 and len(preserving) == 4
    assert maps - preserving == {("f", "g")}
    print("Globe maps and maps preserving cartesian 2-cells:", len(maps), len(preserving))


def squares():
    gray, cartesian = set(), set()
    for r, s, u, v in product(edges, repeat=4):
        if edges[u] != (edges[r][0], edges[s][0]):
            continue
        if edges[v] != (edges[r][1], edges[s][1]):
            continue
        su, vr = compose(s, u), compose(v, r)
        if cell(su, vr):
            gray.add((r, s, u, v))
        if su == vr:
            cartesian.add((r, s, u, v))
    assert cartesian < gray
    assert ("g", "f", "i", "j") in gray - cartesian
    boundaries = {(r, s) for r, s, _, _ in gray}
    assert ("f", "g") not in boundaries
    # A two-sided equivalence of restrictions requires squares both ways.
    assert all(r == s for r, s in boundaries if (s, r) in boundaries)
    assert ("g", "f") not in {(r, s) for r, s, _, _ in cartesian}
    print("Gray squares and product squares:", len(gray), len(cartesian))


def marked_slice():
    # In B the sole object has endomorphisms x < e with composition min.
    x, e = 0, 1
    hom = (x, e)
    units = {a for a in hom if any(min(a, b) == e for b in hom)}
    # Images of r, s, k determine the composite kr and the filler b: kr -> s.
    maps = {(r, s, k) for r, s, k in product(hom, repeat=3) if min(k, r) <= s}
    arrows = {(r, s, k) for r, s, k in maps if r in units and s in units}
    full = {(r, s, k) for r, s, k in arrows if s <= min(k, r)}
    assert full == {(e, e, e)} and arrows - full == {(e, e, x)}
    print("Transformations passing the arrow and all-degree tests:", len(arrows), len(full))


if __name__ == "__main__":
    globe()
    squares()
    marked_slice()
