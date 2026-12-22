"""Finite checks of the two ordinary-category calculations, Python 3."""

from itertools import product


def check(objects, identities, source, target, compose):
    arrows = set(source)
    assert set(target) == arrows
    for f in arrows:
        assert compose(f, identities[source[f]]) == f == compose(identities[target[f]], f)
    pairs = [(g, f) for g in arrows for f in arrows if source[g] == target[f]]
    for g, f in pairs:
        gf = compose(g, f)
        assert (source[gf], target[gf]) == (source[f], target[g])
        for h in arrows:
            if source[h] == target[g]:
                assert compose(h, gf) == compose(compose(h, g), f)

    def probe(src, dst, mul):
        split = {
            f for f in arrows
            if any(src[g] == dst[f] and mul(g, f) == identities[src[f]] for g in arrows)
        }

        def act(i, u, p, t):
            up = mul(u, p)
            return up, i if p in split and up not in split else t

        strict = set()
        for u, p in product(arrows, repeat=2):
            if src[u] != dst[p]:
                continue
            for i in (0, 1):
                assert act(i, u, p, 0)[1] <= act(i, u, p, 1)[1]
            for t in (0, 1):
                a, b = (act(i, u, p, t) for i in (0, 1))
                assert a[0] == b[0] and a[1] <= b[1]
                if a != b:
                    strict.add(u)
                for i in (0, 1):
                    assert act(i, identities[dst[p]], p, t) == (p, t)
                    for v in arrows:
                        if src[v] == dst[u]:
                            assert act(i, v, *act(i, u, p, t)) == act(i, mul(v, u), p, t)
        assert strict == arrows - split
        return strict

    left = probe(source, target, compose)
    right = probe(target, source, lambda g, f: compose(f, g))
    units = {
        f for g, f in pairs
        if target[g] == source[f] and compose(g, f) == identities[source[f]]
        and compose(f, g) == identities[target[f]]
    }
    assert arrows - (left | right) == units

    cuts = [dict(zip(objects, bits)) for bits in product((0, 1), repeat=len(objects))]
    cuts = [p for p in cuts if all(p[source[f]] <= p[target[f]] for f in arrows)]

    def le(q, p):
        return all(q[x] <= p[x] for x in objects)

    def least(x):
        candidates = [p for p in cuts if p[x]]
        q, = [q for q in candidates if all(le(q, p) for p in candidates)]
        return q

    label = {x: least(x) for x in objects}
    retained = {f for f in arrows if le(label[source[f]], label[target[f]])}
    assert retained == {f for g, f in pairs if target[g] == source[f]}
    return len(arrows), len(units), len(left - right), len(right - left), len(retained)


def finite_sets():
    objects = range(4)
    arrows = [(m, n, f) for m in objects for n in objects for f in product(range(n), repeat=m)]
    return check(objects, {m: (m, m, tuple(range(m))) for m in objects},
                 {a: a[0] for a in arrows}, {a: a[1] for a in arrows},
                 lambda g, f: (f[0], g[1], tuple(g[2][i] for i in f[2])))


def preorders(n):
    objects = range(n)
    diagonal = {x: (x, x) for x in objects}
    off = [(x, y) for x in objects for y in objects if x != y]
    count = 0
    for bits in product((0, 1), repeat=len(off)):
        arrows = set(diagonal.values()) | {a for a, bit in zip(off, bits) if bit}
        if any((x, z) not in arrows for x, y in arrows for w, z in arrows if y == w):
            continue
        check(objects, diagonal, {a: a[0] for a in arrows},
              {a: a[1] for a in arrows}, lambda g, f: (f[0], g[1]))
        count += 1
    return count


if __name__ == "__main__":
    print("Preorders by size:", [preorders(n) for n in range(5)])
    print("Finite sets through size 3, arrows / units / right only / left only / retained:", finite_sets())
