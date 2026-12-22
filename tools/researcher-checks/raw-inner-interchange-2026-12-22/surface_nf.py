"""Normal forms for raw-parallel {A, U, I+} words over the Gray kernel.

A word is ('v', name) | ('id', w) | ('c', j, a, b).  A context maps each name to
its literal type: None for an object, (source, target) otherwise.

* `Reduced(ctx, unit_functor)`: the equal-rank theory with cut-0 whiskers opaque.
  With unit_functor=True, whiskering by an identity 1-cell also preserves
  temporal composition.
* `Free(ctx)`: equality in the free {A, U, I+}-algebra, computed independently from
  chain tables on whisker atoms (each hom is a free strict omega-category on a
  loop-free set of atoms).
"""
from functools import lru_cache


def V(x):
    return ('v', x)


def I(w):
    return ('id', w)


def C(j, a, b):
    return ('c', j, a, b)


class Literal:
    def __init__(self, ctx):
        self.ctx = ctx
        self.dim = lru_cache(None)(self._dim)
        self.face = lru_cache(None)(self._face)

    def _dim(self, w):
        if w[0] == 'v':
            t = self.ctx[w[1]]
            return 0 if t is None else 1 + self.dim(t[0])
        if w[0] == 'id':
            return 1 + self.dim(w[1])
        return max(self.dim(w[2]), self.dim(w[3]))

    def _face(self, w, e):
        """Literal codimension-one source (e=0) or target (e=1)."""
        if w[0] == 'v':
            return self.ctx[w[1]][e]
        if w[0] == 'id':
            return w[1]
        _, j, a, b = w
        p, q = self.dim(a), self.dim(b)
        if p == q == j + 1:
            return self.face((a, b)[e], e)
        return C(j, self.face(a, e) if p >= q else a, self.face(b, e) if q >= p else b)

    def bd(self, w, k, e):
        while self.dim(w) > k:
            w = self.face(w, e)
        return w

    def composable(self, j, a, b):
        p, q = self.dim(a), self.dim(b)
        if min(p, q) <= j or (j == 0 and min(p, q) > 1):
            return False
        return self.bd(a, j, 1) == self.bd(b, j, 0)


class Reduced:
    """Cells are (rank, source, target, factors); objects are (0, name)."""

    def __init__(self, lit, unit_functor=True):
        self.lit, self.unit = lit, unit_functor
        self.nf = lru_cache(None)(self._nf)

    @staticmethod
    def ident(x):
        return (x[0] + 1, x, x, ())

    def seq(self, a, b):
        assert a[2] == b[1], 'temporal seam'
        fs = a[3] + b[3]
        if a[3] and b[3]:
            m = self.merge(a[3][-1], b[3][0])
            if m:
                fs = a[3][:-1] + (m,) + b[3][1:]
        return (a[0], a[1], b[2], fs)

    def merge(self, f, g):
        if f[0] == g[0] == 'box' and f[1] == g[1]:
            if f[2][2] == g[2][1] and f[3][2] == g[3][1]:
                return ('box', f[1], self.seq(f[2], g[2]), self.seq(f[3], g[3]))
        if self.unit and f[0] == g[0] and f[0] in ('L', 'R') and f[1] == g[1]:
            if not f[1][3] and f[2][2] == g[2][1]:
                return (f[0], f[1], self.seq(f[2], g[2]))
        return None

    def prod(self, j, a, b):
        """Product of cells at cut j; unequal ranks are padded when j >= 1."""
        p, q = a[0], b[0]
        if j == 0 and max(p, q) > 1:
            side, f, c = ('L', a, b) if p == 1 else ('R', b, a)
            assert f[0] == 1
            s, t = ((self.prod(0, f, x) if side == 'L' else self.prod(0, x, f)) for x in c[1:3])
            return (c[0], s, t, ((side, f, c),) if c[3] else ())
        while a[0] < q:
            a = self.ident(a)
        while b[0] < p:
            b = self.ident(b)
        r = a[0]
        if j == r - 1:
            return self.seq(a, b)
        s, t = self.prod(j, a[1], b[1]), self.prod(j, a[2], b[2])
        return (r, s, t, (('box', j, a, b),) if a[3] or b[3] else ())

    def _nf(self, w):
        if w[0] == 'v':
            d = self.lit.dim(w)
            if d == 0:
                return (0, w[1])
            return (d, self.nf(self.lit.face(w, 0)), self.nf(self.lit.face(w, 1)), (w,))
        if w[0] == 'id':
            return self.ident(self.nf(w[1]))
        return self.prod(w[1], self.nf(w[2]), self.nf(w[3]))


class Free:
    """0-cells: name. 1-cells: (s, t, names). Higher: (rank, rows) where rows[k] is
    the pair of source/target k-dimensional parts, k = 1..rank; row 1 holds 1-cells,
    higher rows are multisets of atoms ('v', x) or ('W', f, g, cell)."""

    def __init__(self, lit):
        self.lit = lit
        self.val = lru_cache(None)(self._val)

    @staticmethod
    def add(x, y):
        d = dict(x)
        for k, n in y:
            d[k] = d.get(k, 0) + n
        return frozenset(d.items())

    def pad(self, x, r):
        n, rows = x
        return (r, rows + ((frozenset(), frozenset()),) * (r - n))

    def face(self, x, e):
        n, rows = x
        return (n - 1, rows[:n - 2] + ((rows[n - 2][e],) * 2,))

    def one(self, x):
        assert x[0] == 1
        return x[1][0][0]

    def _val(self, w):
        lit = self.lit
        if w[0] == 'v':
            d = lit.dim(w)
            if d == 0:
                return (0, w[1])
            if d == 1:
                s, t = (lit.face(w, e)[1] for e in (0, 1))
                one = (s, t, (w[1],))
                return (1, ((one, one),))
            top = frozenset({(w, 1)})
            s, t = (self.val(lit.face(w, e)) for e in (0, 1))
            rows = tuple((s[1][k][0], t[1][k][1]) if k == d - 2 else s[1][k] for k in range(d - 1))
            return (d, rows + ((top, top),))
        if w[0] == 'id':
            x = self.val(w[1])
            if x[0] == 0:
                one = (x[1], x[1], ())
                return (1, ((one, one),))
            return self.pad(x, x[0] + 1)
        _, j, a, b = w
        x, y = self.val(a), self.val(b)
        if j == 0:
            cat = lambda f, g: (f[0], g[1], f[2] + g[2])
            if x[0] == y[0] == 1:
                one = cat(self.one(x), self.one(y))
                return (1, ((one, one),))
            return (self.whisker(self.one(x), None, y) if x[0] == 1
                    else self.whisker(None, self.one(y), x))
        r = max(x[0], y[0])
        x, y = self.pad(x, r)[1], self.pad(y, r)[1]
        rows = tuple(x[k - 1] if k < j else (x[k - 1][0], y[k - 1][1]) if k == j else
                     tuple(map(self.add, x[k - 1], y[k - 1])) for k in range(1, r + 1))
        return (r, rows)

    def root_whisker(self, c):
        """If c is an identity or a single whisker atom, return its parts."""
        n, rows = c
        while n > 1 and not rows[n - 1][0]:
            n -= 1
        return n, rows[:n]

    def whisker(self, f, g, c):
        f = f if f and f[2] else None
        g = g if g and g[2] else None
        if not f and not g:
            return c
        cat = lambda p: ((f[0] if f else p[0]), (g[1] if g else p[1]),
                         (f[2] if f else ()) + p[2] + (g[2] if g else ()))
        r, rows = c
        if r == 1:
            one = cat(rows[0][0])
            return (1, ((one, one),))
        n, _ = self.root_whisker(c)
        if n < r:      # identity: whisker the core and pad
            core = c
            for _ in range(r - n):
                core = self.face(core, 0)
            return self.pad(self.whisker(f, g, core), r)
        fw, gw = (f[2] if f else ()), (g[2] if g else ())
        atom = ('W', fw, gw, c)
        inner = self.single(c)
        if inner:
            _, f0, g0, c0 = inner
            atom = ('W', fw + f0, g0 + gw, c0)
        top = frozenset({(atom, 1)})
        s, t = (self.whisker(f, g, self.face(c, e)) for e in (0, 1))
        low = tuple((s[1][k][0], t[1][k][1]) if k == r - 2 else s[1][k] for k in range(r - 1))
        return (r, low + ((top, top),))

    def single(self, c):
        """The whisker atom whose own cell is c, if there is one."""
        r, rows = c
        if len(rows[r - 1][0]) != 1:
            return None
        (a, n), = rows[r - 1][0]
        if n != 1 or a[0] != 'W':
            return None
        return a if self.rebuild(a, c) == c else None

    def rebuild(self, a, c):
        """The atom's own cell: whisker its inner cell again, with the ends of c."""
        s, t = c[1][0][0][0], c[1][0][1][1]
        inner = a[3]
        p = inner[1][0][0]
        f = (s, p[0], a[1]) if a[1] else None
        g = (p[1], t, a[2]) if a[2] else None
        r = inner[0]
        top = frozenset({(a, 1)})
        fs = [self.whisker(f, g, self.face(inner, e)) for e in (0, 1)]
        low = tuple((fs[0][1][k][0], fs[1][1][k][1]) if k == r - 2 else fs[0][1][k]
                    for k in range(r - 1))
        return (r, low + ((top, top),))
