"""Whiskers around C'_h in the faces of a modification cell M_h (review brep-modification-2026-12-22).

The hom x -> y^1 over the disk D^k, for cylinders C, C' and cells between them.  E = D^(k-1) is
the hom of D^k and G = D^r the shape of the cells between cylinders (r = 1: C, C' and M).
Words, for e in E of degree p and g in G of degree q:
  Q(e,g) = e.y~g in E (x) G,   S(e,g) = x~g.e in G (x) E,   R(e,g) = the cell of g at e,
with  dR^(e,g) = (-1)^(pq) S(e,g) - Q(e,g) - R^(d(e (x) g))  and  R = a(p,q) R^.  The signs a are the only
freedom.  A cell is built from its table: at each level the factors are put in an order for
which every partial chain is positive, and each factor is decomposed again one level down.
Checked, for both lax directions of the cylinders:
 1. signs for which every face of every M_e is a pasting: one choice below the top
    (lax: all a(p,1) = +1; the oplax case is dual);
 2. the closed formulas for the tables (proof, all k) and the whiskers around C'_h;
 3. for r = 2 (cells between modifications): whether directed faces exist at all.
Run: python3 -B whiskers.py
"""
from collections import defaultdict
from functools import lru_cache
from itertools import product


def disk(n):
    return [(q, s) for q in range(n) for s in (0, 1)] + [(n, 0)]


def bd(c):
    return {} if c[0] == 0 else {(c[0] - 1, 1): 1, (c[0] - 1, 0): -1}


class Hom:
    def __init__(self, p, r, sign):
        """sign: dict (p, q) -> +-1"""
        self.p, self.r, self.a = p, r, sign
        self.boundary = lru_cache(None)(self._boundary)
        self.table = lru_cache(None)(self._table)

    @staticmethod
    def deg(b):
        return b[1][0] + b[2][0] + (b[0] == 'R')

    def _boundary(self, b):
        t, e, g = b
        p, q = e[0], g[0]
        out = defaultdict(int)
        if t == 'R':
            a = self.a
            out['S', e, g] += a[p, q] * (-1) ** (p * q)
            out['Q', e, g] -= a[p, q]
            for f, c in bd(e).items():
                out['R', f, g] -= a[p, q] * a[p - 1, q] * c
            for h, c in bd(g).items():
                out['R', e, h] -= a[p, q] * a[p, q - 1] * c * (-1) ** p
        else:
            for f, c in bd(e).items():
                out[t, f, g] += c * ((-1) ** q if t == 'S' else 1)
            for h, c in bd(g).items():
                out[t, e, h] += c * ((-1) ** p if t == 'Q' else 1)
        return dict(out)

    def d(self, chain):
        out = defaultdict(int)
        for b, c in chain.items():
            for f, v in self.boundary(b).items():
                out[f] += c * v
        return {b: c for b, c in out.items() if c}

    def _table(self, b):
        """T[j] = (source, target) chains of degree j < deg b."""
        n = self.deg(b)
        T = [None] * n
        for e in (0, 1):
            x = {b: 1}
            for j in range(n - 1, -1, -1):
                y = self.d(x)
                x = {c: abs(v) for c, v in y.items() if (v > 0) == bool(e)}
                T[j] = (T[j] or (None, None))[:e] + (x,) + (T[j] or (None, None))[e + 1:]
        return T


def plus(x, y, s=1):
    out = defaultdict(int, x)
    for b, c in y.items():
        out[b] += s * c
    return {b: c for b, c in out.items() if c}


class Fail(Exception):
    pass


def orders(H, start, items, level):
    """Orders of the factors at this cut, with the leftover chain around each factor.
    items: list of (label, source, target), chains of degree `level`."""
    if not items:
        yield start, []
    for i, (lab, s, t) in enumerate(items):
        rest = plus(start, s, -1)
        if min(rest.values(), default=0) >= 0:
            for end, more in orders(H, plus(rest, t), items[:i] + items[i + 1:], level):
                yield end, [(lab, rest)] + more


def nest(H, A, x, chain, level, seen, ways=None):
    """Decompose the cell with one top factor x and chain (leftover) at `level`, all lower
    faces being those of A.  Records the leftovers around x; recurses into every factor."""
    key = (x, level, frozenset(chain.items()))
    if key in seen:
        if seen[key] is None:                          # tried before, no order works
            raise Fail
        return seen[key]
    seen[key] = None
    if level == 0:
        if chain:
            raise Fail
        seen[key] = {()}
        return seen[key]
    T = H.table(x)
    if max(chain.values(), default=1) > 1:
        raise Fail
    items = [(x, *T[level - 1])] + [(b, *H.table(b)[level - 1]) for b in chain]
    found = set()
    for end, order in orders(H, A[level - 1][0], items, level - 1):
        if end != A[level - 1][1]:
            continue
        try:
            inner = None
            for lab, left in order:
                w = nest(H, A, lab, left, level - 1, seen)
                if lab == x:
                    inner = w
            found |= {(tuple(sorted(chain)),) + w for w in inner}
        except Fail:
            continue
    if not found:
        raise Fail
    seen[key] = found
    return found


def side(H, m, e):
    """Decompose the face e of m; all ways, as {factor: set of whisker lists by level}."""
    A, n = H.table(m), H.deg(m)
    if n == 0:
        return {}
    top = A[n - 1][e]
    if max(top.values()) > 1 or [sum(z.values()) for z in A[0]] != [1, 1]:
        raise Fail
    if n == 1:
        return {b: {()} for b in top}
    items = [(b, *H.table(b)[n - 2]) for b in top]
    out, seen = defaultdict(set), {}
    for end, order in orders(H, A[n - 2][0], items, n - 2):
        if end != A[n - 2][1]:
            continue
        try:
            parts = [(lab, nest(H, A, lab, left, n - 2, seen)) for lab, left in order]
        except Fail:
            continue
        for lab, w in parts:
            out[lab] |= w
    if not out:
        raise Fail
    return out


def good(H, m):
    try:
        return [side(H, m, e) for e in (0, 1)]
    except Fail:
        return None


def base(p, lax):
    return 1 if lax else -(-1) ** p


def signs(top, r, lax):
    """All sign choices for which every face of every cell R(e, g), e of degree <= top, is a pasting."""
    alive = [{(p, 0): base(p, lax) for p in range(top + 1)}]
    for q in range(1, r + 1):
        for p in range(top + 1):
            new = []
            for a in alive:
                H = Hom(p, q, {**a, (p, q): 1})
                if good(H, ('R', (p, 0), (q, 0))):
                    new += [{**a, (p, q): s} for s in (1, -1)]
            alive = new
        yield q, alive


def formula(j, e):
    """Tables of M_h below the top (lax), e = 1 target; indices < 0 are dropped."""
    lo, hi, M = (0, 0), (0, 1), (1, 0)
    if j % 2:
        L = [('S', j, 1, hi), ('R', j - 1, 0, lo), ('S', j - 1, 0, M), ('R', j - 2, 0, M)] if e else \
            [('Q', j, 0, hi), ('R', j - 1, 1, hi), ('Q', j - 1, 0, M), ('R', j - 2, 1, M)]
    else:
        L = [('S', j, 1, hi), ('R', j - 1, 0, hi), ('R', j - 2, 0, M)] if e else \
            [('Q', j, 0, lo), ('R', j - 1, 1, lo), ('S', j - 1, 1, M), ('Q', j - 1, 0, M), ('R', j - 2, 1, M)]
    return L


def tables(top):
    a = {(p, 0): 1 for p in range(top + 1)} | {(p, 1): 1 for p in range(top + 1)}
    for p in range(top + 1):
        H = Hom(p, 1, {**a, (p, 1): (-1) ** (p + 1)})      # C'_h in the target
        h = (p, 0)
        T = H.table(('R', h, (1, 0)))
        for j, e in product(range(p + 1), (0, 1)):
            want = {(t, h if i == p else (i, s), g): 1 for t, i, s, g in formula(j, e) if i >= 0}
            assert T[j][e] == want, (p, j, e)
        w = side(H, ('R', h, (1, 0)), 1)['R', h, (0, 1)]
        # level j: even: M at the source (j-2)-face; odd: that of Q(e, M_y) and M at the target (j-2)-face
        want = tuple(tuple(sorted((t, (i, s), (1, 0)) for t, i, s in
                                  ([('Q', j - 1, 0), ('R', j - 2, 1)] if j % 2 else [('R', j - 2, 0)]) if i >= 0))
                     for j in range(p, 0, -1))
        assert w == {want}, (p, w, want)
    print(f'lax: table formulas and the unique nest around C\'_h, k <= {top + 1}')


def main():
    tables(9)
    for lax in (True, False):
        name = 'lax' if lax else 'oplax'
        (_, alive), = signs(7, 1, lax)
        low = {tuple(a[p, 1] for p in range(7)) for a in alive}
        assert len(low) == 1 and len(alive) == 2
        print(f'{name}: k <= 8, one sign choice for M below the top: {low}')
        n = 0
        for a, p in product(alive, range(8)):
            H = Hom(p, 1, a)
            assert all(not H.d(H.boundary((t, e, g))) for t in 'QSR' for e in disk(p) for g in disk(1))
            faces = good(H, ('R', (p, 0), (1, 0)))
            for g in ((0, 0), (0, 1)):
                w = next(f['R', (p, 0), g] for f in faces if ('R', (p, 0), g) in f)
                assert all(b[2] == (1, 0) for way in w for lev in way for b in lev)
                n += 1
        print(f'{name}: k <= 8, both faces of M_h are pastings; every whisker around C_h and C\'_h '
              f'has a cell of M ({n} cases)')
        for top in range(4):
            print(f'{name}: cells between modifications, k <= {top + 1}: sign choices with directed faces:',
                  [len(alive) for _, alive in signs(top, 2, lax)][1])


if __name__ == '__main__':
    main()
