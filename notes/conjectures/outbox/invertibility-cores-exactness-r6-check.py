"""Finite checks for the R6 restriction obstruction and closure example.

Run with python3 -I. Only the finite data are checked here.
"""

from itertools import combinations, product


class ThinHoms:
    """Strict 2-category with at most one arrow over each specified base arrow."""

    def __init__(self, arrows, proper_pairs):
        self.arr = arrows
        self.proper = set(proper_pairs)

    def hom(self, x, y):
        return [a for a, pair in self.arr.items() if pair == x + y]

    def le(self, f, g):
        return f == g or (f, g) in self.proper


B = ThinHoms({"s": "ss", "t": "tt", "f": "st", "g": "st"}, [("f", "g")])
E = ThinHoms(dict(x="xx", a="aa", b="bb", l="xa", u="ab", m="xb", r="xb"),
             [("m", "r")])  # m = u l
p = dict(x="s", a="t", b="t", l="f", u="t", m="f", r="g")


def comp(cat, first, last):
    x, y = cat.arr[first]
    z, w = cat.arr[last]
    assert y == z
    if x == y:
        return last
    if z == w:
        return first
    assert cat is E and (first, last) == ("l", "u")
    return "m"


def comparison(f):
    return E.arr[f][0], p[f]


def comma_hom(first, last):
    x, f = first
    y, g = last
    return [(u, v) for u in E.hom(x, y) for v in B.hom(B.arr[f][1], B.arr[g][1])
            if comp(B, f, v) == comp(B, p[u], g)]


def square_hom(f, g):
    x, y = E.arr[f]
    z, w = E.arr[g]
    return [(u, v) for u in E.hom(x, z) for v in E.hom(y, w)
            if comp(E, f, v) == comp(E, u, g)]


def check_adjunction():
    comma = [(x, f) for x in "xab" for f, (s, _) in B.arr.items() if s == p[x]]
    chosen = {comparison(e): e for e in "xlabr"}
    assert set(chosen) == set(comma)
    assert all(comparison(chosen[c]) == c for c in comma)
    # For each possible input c and arrow e, r is an order isomorphism
    # Hom(lift c,e) -> Hom(c,r e). This comparison is already a functor.
    count = 0
    for c, e in product(comma, E.arr):
        top = square_hom(chosen[c], e)
        down = comma_hom(c, comparison(e))
        assert sorted((u, p[v]) for u, v in top) == sorted(down)
        for (u, v), (h, k) in product(top, repeat=2):
            assert (E.le(u, h) and E.le(v, k)) == (E.le(u, h) and B.le(p[v], p[k]))
        count += 1
    # Every marked comma arrow is an identity.
    for c, d in product(comma, repeat=2):
        for u, v in comma_hom(c, d):
            if u in "xab" and v in "st":
                assert c == d
    return count


def check_homs():
    count = 0
    for x, y in product("xab", repeat=2):
        hom = E.hom(x, y)
        for v in hom:
            for f in B.hom(p[x], p[y]):
                if not B.le(f, p[v]):
                    continue
                lift, = [u for u in hom if E.le(u, v) and p[u] == f]
                assert all(E.le(w, lift) == (E.le(w, v) and B.le(p[w], f))
                           for w in hom)
                count += 1
    return count


def check_endpoints():
    # Cocartesian lifts restricted to the two one-edge bases.
    outputs = {}
    for f in "fg":
        candidates = []
        for e in E.arr:
            if p[e] != f:
                continue
            y = E.arr[e][1]
            if all(sorted(comp(E, e, h) for h in E.hom(y, z))
                   == sorted(h for h in E.hom("x", z) if p[h] == f)
                   for z in "ab"):
                candidates.append(y)
        outputs[f], = candidates
    assert outputs == {"f": "a", "g": "b"}
    assert all(not any(e in "ab" for e in E.hom(x, y))
               for x, y in [("a", "b"), ("b", "a")])
    return outputs


def witness(marked, x, y, length):
    # Reachable labels after each prefix, allowing identities/repeated vertices.
    vertices = {x}
    for _ in range(length):
        a = {v for v in range(x, y + 1) if (x, v) in marked and any(k <= v for k in vertices)}
        vertices = {v for v in range(x, y + 1) if (v, y) in marked and any(k <= v for k in a)}
    return bool(vertices)


def check_orders():
    count = 0
    for size in range(1, 7):
        edges = list(combinations(range(size), 2))
        for mask in range(1 << len(edges)):
            marked = {(v, v) for v in range(size)}
            marked.update(e for j, e in enumerate(edges) if (mask >> j) & 1)
            if any((a, b) in marked and (b, c) in marked and (a, c) not in marked
                   for a, b, c in combinations(range(size), 3)):
                continue
            count += 1
            for x, y in edges:
                assert witness(marked, x, y, size // 2 + 1) == ((x, y) in marked)
    for n in range(33):
        end = 2 * n + 1
        marks = {(v, v) for v in range(end + 1)}
        marks.update((0, v) for v in range(1, end, 2))
        marks.update((v, end) for v in range(2, end, 2))
        assert (0, end) not in marks
        assert witness(marks, 0, end, n)
        assert not witness(marks, 0, end, max(1, n) + 1)
    return count


if __name__ == "__main__":
    print("Comparison hom isomorphisms", check_adjunction())
    print("Hom-lifting problems", check_homs())
    print("Required endpoint values", check_endpoints())
    print("Composition-closed order markings", check_orders())
    print("Stage witnesses checked through n = 32")
