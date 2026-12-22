"""Second, independent test of the repaired step (a) (S65).

The free {A, U, I+}-algebra over a pasting context is built as a complete finite
table: all composites of all cells, with the laws imposed one instance at a time by
congruence closure.  No normal form is assumed.  Literal words are then compared by
their class in this table and by their *history* (review, Proposition 2.2', step 3).
Run: python3 -B free_table.py [word size]
"""
import sys
from collections import defaultdict


class Table:
    """Cells are integers; laws merge them.  Unequal operands at cuts >= 1 are padded."""

    def __init__(self, ctx):
        self.par, self.dim, self.bd = [], [], []
        self.node, self.uses, self.todo = {}, defaultdict(list), []
        self.var = {}
        self.top = 0
        for n, t in ctx.items():
            d = 0 if t is None else self.lit_dim(ctx, t[0]) + 1
            self.top = max(self.top, d)
        for d in range(self.top + 1):
            for n, t in ctx.items():
                if (0 if t is None else self.lit_dim(ctx, t[0]) + 1) == d:
                    self.var[n] = self.new(d, None if d == 0 else tuple(self.word(x) for x in t))
            self.saturate(d)

    def lit_dim(self, ctx, w):
        if w[0] == 'v':
            t = ctx[w[1]]
            return 0 if t is None else 1 + self.lit_dim(ctx, t[0])
        return 1 + self.lit_dim(ctx, w[1]) if w[0] == 'id' else \
            max(self.lit_dim(ctx, w[2]), self.lit_dim(ctx, w[3]))

    def find(self, x):
        while self.par[x] != x:
            self.par[x] = self.par[self.par[x]]
            x = self.par[x]
        return x

    def new(self, d, bd):
        self.par.append(len(self.par)); self.dim.append(d); self.bd.append(bd)
        return len(self.par) - 1

    def face(self, x, k, e):
        x = self.find(x)
        while self.dim[x] > k:
            x = self.find(self.bd[x][e])
        return x

    def mk(self, key, bd):
        key = tuple(self.find(k) if i and not (key[0] == 'c' and i == 1) else k
                    for i, k in enumerate(key))
        if key in self.node:
            return self.find(self.node[key])
        d = self.dim[key[-1]] + (key[0] == 'id')
        x = self.new(d, bd() if callable(bd) else bd)
        self.node[key] = x
        for a in set(key[2:] if key[0] == 'c' else key[1:]):
            self.uses[a].append(key)
        return x

    def ident(self, a):
        return self.mk(('id', a), (a, a))

    def pad(self, a, d):
        while self.dim[self.find(a)] < d:
            a = self.ident(a)
        return self.find(a)

    def ok(self, j, a, b):
        p, q = self.dim[a], self.dim[b]
        return min(p, q) > j and not (j == 0 and min(p, q) > 1) and \
            self.face(a, j, 1) == self.face(b, j, 0)

    def comp(self, j, a, b):
        a, b = self.find(a), self.find(b)
        if j or max(self.dim[a], self.dim[b]) == 1:
            d = max(self.dim[a], self.dim[b])
            a, b = self.pad(a, d), self.pad(b, d)
        assert self.ok(j, a, b)
        p, q = self.dim[a], self.dim[b]

        def bd():
            if p == q == j + 1:
                return (self.bd[a][0], self.bd[b][1])
            return tuple(self.comp(j, self.bd[a][e] if p >= q else a, self.bd[b][e] if q >= p else b)
                         for e in (0, 1))
        key = ('c', j, a, b)
        if key in self.node:
            return self.find(self.node[key])
        faces = bd()
        x = self.new(max(p, q), faces)
        self.node[key] = x
        for c in {a, b}:
            self.uses[c].append(key)
        return x

    def merge(self, x, y):
        todo, hit = [(x, y)], False
        while todo:
            x, y = map(self.find, todo.pop())
            if x == y:
                continue
            assert self.dim[x] == self.dim[y]
            assert self.dim[x] == 0 or all(self.find(self.bd[x][e]) == self.find(self.bd[y][e])
                                           for e in (0, 1)), 'faces of merged cells'
            hit = True
            self.par[y] = x
            for key in self.uses.pop(y, ()):
                if key not in self.node:
                    continue
                v = self.node.pop(key)
                s = 2 if key[0] == 'c' else 1
                k2 = key[:s] + tuple(map(self.find, key[s:]))
                if k2 in self.node:
                    todo.append((self.node[k2], v))
                else:
                    self.node[k2] = v
                    for c in set(k2[s:]):
                        self.uses[c].append(k2)
        return hit

    def cells(self, d):
        return [x for x in range(len(self.par)) if self.par[x] == x and self.dim[x] == d]

    def saturate(self, d):
        """Close dimension d (lower dimensions are complete) under composition and laws."""
        if d == 0:
            return
        for a in self.cells(d - 1):
            self.ident(a)
        while True:
            n = len(self.par)
            cs = self.cells(d)
            ones = self.cells(1)
            for j in range(d):
                if j == 0 and d > 1:
                    pairs = [(f, c) for f in ones for c in cs] + [(c, f) for f in ones for c in cs]
                else:
                    left = defaultdict(list)
                    for b in cs:
                        left[self.face(b, j, 0)].append(b)
                    pairs = [(a, b) for a in cs for b in left[self.face(a, j, 1)]]
                for a, b in pairs:
                    if self.ok(j, self.find(a), self.find(b)):
                        self.comp(j, a, b)
            hit = True
            changed = False
            while hit:
                hit = self.laws(d)
                changed |= hit
            if len(self.cells(d)) == len(cs) and set(self.cells(d)) == set(cs) and len(self.par) == n:
                return
            assert len(self.cells(d)) < 6000, 'table too large'

    def laws(self, d):
        hit = False
        comps = defaultdict(list)
        for key, v in list(self.node.items()):
            if key[0] == 'c' and self.dim[self.find(v)] == d:
                comps[key[1]].append(key)
        get = lambda j, a, b: self.node.get(('c', j) + tuple(map(self.find, self.lift(j, a, b))))
        for j, keys in comps.items():
            first = defaultdict(list)
            for k in keys:
                first[self.find(k[2])].append(k)
            for _, _, a, b in keys:
                ab = get(j, a, b)
                if ab is None:
                    continue
                # units at cut j: iterated identities on j-cells (arrows only at cut 0)
                for x, y, e in ((a, b, 0), (b, a, 1)):
                    u = self.face(x, j, 1 - e)
                    if self.find(x) == self.pad(u, self.dim[self.find(x)]):
                        hit |= self.merge(ab, y) if self.dim[self.find(y)] == d else False
                # associativity: (a b) c = a (b c), with b c already present
                for _, _, _, c in first[self.find(b)]:
                    if j == 0 and d > 1 and [self.dim[self.find(z)] for z in (a, b, c)].count(1) < 2:
                        continue
                    bc = get(j, b, c)
                    if bc is None:
                        continue
                    l, r = get(j, ab, c), get(j, a, bc)
                    if l is not None and r is not None:
                        hit |= self.merge(l, r)
                if j == 0 and d > 1:       # two arrows on one side: f (g c) = (f g) c etc.
                    f, c = (a, b) if self.dim[self.find(a)] == 1 else (b, a)
                    for k0, v0 in list(self.node.items()):
                        if k0[0] == 'c' and k0[1] == 0 and self.find(v0) == self.find(f) \
                                and self.dim[self.find(v0)] == 1:
                            f1, g1 = k0[2], k0[3]
                            if self.find(f) == self.find(a):
                                o = self.comp(0, f1, self.comp(0, g1, c))
                            else:
                                o = self.comp(0, self.comp(0, c, f1), g1)
                            hit |= self.merge(ab, o)
        # identities of composites
        for key, v in list(self.node.items()):
            if key[0] == 'c' and self.dim[self.find(v)] == d - 1:
                _, j, a, b = key
                if j == 0 and d - 1 > 1:
                    f = self.dim[self.find(a)] == 1
                    o = self.comp(0, a, self.ident(b)) if f else self.comp(0, self.ident(a), b)
                elif j == 0:
                    # f . 1_u = 1_{f u} = 1_f . u
                    o = self.comp(0, a, self.ident(b))
                    hit |= self.merge(o, self.comp(0, self.ident(a), b))
                else:
                    o = self.comp(j, self.ident(a), self.ident(b))
                hit |= self.merge(self.ident(v), o)
        # interchange at cuts 1 <= j < k
        for j in range(1, d):
            for k in range(j + 1, d):
                ks = [(x, self.find(self.node[x])) for x in comps[k] if x in self.node]
                left = defaultdict(list)
                for q in ks:
                    left[self.face(q[1], j, 0)].append(q)
                for (_, _, a, b), p in ks:
                    for (_, _, c, e), q in left[self.face(p, j, 1)]:
                        l = get(j, p, q)
                        ac, be = get(j, a, c), get(j, b, e)
                        if None in (l, ac, be):
                            continue
                        r = get(k, ac, be)
                        if r is not None:
                            hit |= self.merge(l, r)
        return hit

    def lift(self, j, a, b):
        a, b = self.find(a), self.find(b)
        if j or max(self.dim[a], self.dim[b]) == 1:
            d = max(self.dim[a], self.dim[b])
            return self.pad(a, d), self.pad(b, d)
        return a, b

    def word(self, w):
        if w[0] == 'v':
            return self.find(self.var[w[1]])
        if w[0] == 'id':
            return self.ident(self.word(w[1]))
        return self.comp(w[1], self.word(w[2]), self.word(w[3]))


# ---------------------------------------------------------------- literal words

class Words:
    def __init__(self, ctx):
        self.ctx, self.d, self.f = ctx, {}, {}

    def dim(self, w):
        if w not in self.d:
            self.d[w] = (0 if self.ctx[w[1]] is None else 1 + self.dim(self.ctx[w[1]][0])) \
                if w[0] == 'v' else 1 + self.dim(w[1]) if w[0] == 'id' else \
                max(self.dim(w[2]), self.dim(w[3]))
        return self.d[w]

    def face(self, w, e):
        if (w, e) not in self.f:
            if w[0] == 'v':
                r = self.ctx[w[1]][e]
            elif w[0] == 'id':
                r = w[1]
            else:
                _, j, a, b = w
                p, q = self.dim(a), self.dim(b)
                r = self.face((a, b)[e], e) if p == q == j + 1 else \
                    ('c', j, self.face(a, e) if p >= q else a, self.face(b, e) if q >= p else b)
            self.f[w, e] = r
        return self.f[w, e]

    def bd(self, w, k, e):
        while self.dim(w) > k:
            w = self.face(w, e)
        return w

    def all(self, size):
        lv = [[('v', n) for n in self.ctx]]
        top = max(map(self.dim, lv[0]))
        for n in range(1, size + 1):
            new = [('id', w) for w in lv[-1] if self.dim(w) < top]
            for i in range(n):
                at = defaultdict(list)
                for b in lv[n - 1 - i]:
                    for j in range(self.dim(b)):
                        at[j, self.bd(b, j, 0)].append(b)
                for a in lv[i]:
                    for j in range(self.dim(a)):
                        for b in at.get((j, self.bd(a, j, 1)), ()):
                            if j or min(self.dim(a), self.dim(b)) == 1:
                                new.append(('c', j, a, b))
            lv.append(new)
        return [w for l in lv for w in l]

    def trivial(self, f):
        """Is a 1-cell word an identity arrow?"""
        return f[0] == 'id' or (f[0] == 'c' and self.trivial(f[2]) and self.trivial(f[3]))

    # histories; None is the empty one.  mode: 'repaired', 'as written', 'distribute'
    def hist(self, w, mode):
        r = self.dim(w)
        if w[0] == 'v':
            return ('V', (w[1],))
        if w[0] == 'id':
            return None
        _, j, a, b = w
        h, k = (self.hist(x, mode) if self.dim(x) == r else None for x in (a, b))
        if j == r - 1:
            return self.cat(h, k)
        if h is None and k is None:
            return None
        if j == 0:
            f, c, side = (a, k, 'l') if self.dim(a) == 1 else (b, h, 'r')
            if mode == 'distribute' or mode == 'repaired' and self.trivial(f):
                return ('F' + side, c)
            return ('B', ((side, c),))
        return ('P', h, k)

    def cat(self, h, k):
        if h is None or k is None:
            return h or k
        if h[0] != k[0]:                    # only in mode 'distribute': two sides of one node
            return ('B', (h, k))
        if h[0] in 'VB':
            return (h[0], h[1] + k[1])
        return (h[0],) + tuple(map(self.cat, h[1:], k[1:]))


def show(w):
    return w[1] if w[0] == 'v' else f'1[{show(w[1])}]' if w[0] == 'id' else \
        f'({show(w[2])} *{w[1]} {show(w[3])})'


def v(*xs):
    return tuple(('v', x) if isinstance(x, str) else x for x in xs)


def ctx(objs, **k):
    c = {o: None for o in objs}
    c.update({n: v(*t) for n, t in k.items()})
    return c


HOM3 = dict(u='yz', v='yz', a='uv', b='uv', A='ab')
CONTEXTS = {
    'row of two 2-discs': ctx('xy', u='xy', v='xy', w='xy', a='uv', b='vw'),
    'row of three 2-discs': ctx('xy', u='xy', v='xy', w='xy', t='xy', a='uv', b='vw', c='wt'),
    'arrow, row of two 2-discs': ctx('xyz', f='xy', u='yz', v='yz', w='yz', a='uv', b='vw'),
    'two arrows, 2-disc': ctx('wxyz', e='wx', f='xy', u='yz', v='yz', a='uv'),
    'arrow, 2-disc, arrow': ctx('xyzt', f='xy', u='yz', v='yz', a='uv', h='zt'),
    '2-disc, 2-disc': ctx('xyz', f='xy', g='xy', p='fg', u='yz', v='yz', a='uv'),
    '2-disc, row of two 2-discs': ctx('xyz', f='xy', g='xy', p='fg', u='yz', v='yz', w='yz', a='uv', b='vw'),
    'row of two 3-discs': ctx('xy', u='xy', v='xy', a='uv', b='uv', c='uv', A='ab', B='bc'),
    'arrow, row of two 3-discs': ctx('xyz', f='xy', c='uv', B='bc', **HOM3),
    '3-discs at cut 1': ctx('xy', u='xy', v='xy', w='xy', a='uv', b='uv', c='vw', d='vw', A='ab', B='cd'),
    'arrow, 3-disc and 2-disc at cut 1': ctx('xyz', f='xy', w='yz', c='vw', **HOM3),
    'arrow, 3-discs at cut 1': ctx('xyz', f='xy', w='yz', c='vw', d='vw', B='cd', **HOM3),
    '2-disc, 3-disc': ctx('xyz', f='xy', g='xy', p='fg', **HOM3),
    '4-disc': ctx('xy', u='xy', v='xy', a='uv', b='uv', A='ab', B='ab', X='AB'),
    'arrow, 4-disc': ctx('xyz', f='xy', B='ab', X='AB', **HOM3),
}


def run(name, c, size, modes=('repaired', 'as written', 'distribute')):
    c = {n: c[n] for n in c}
    T, W = Table(c), Words(c)
    groups = defaultdict(list)
    ws = W.all(size)
    for w in ws:
        if W.dim(w):
            groups[W.face(w, 0), W.face(w, 1)].append(w)
    out = {m: [0, 0, None] for m in modes}
    pairs = 0
    for g in groups.values():
        val = {w: T.word(w) for w in g}
        pairs += len(g) - len(set(val.values()))
        for m in modes:
            byv, byh = defaultdict(dict), defaultdict(dict)
            for w in g:
                h = W.hist(w, m)
                byv[val[w]].setdefault(h, w)
                byh[h].setdefault(val[w], w)
            out[m][0] += sum(len(x) > 1 for x in byv.values())
            out[m][1] += sum(len(x) > 1 for x in byh.values())
            for x in byv.values():
                if len(x) > 1 and m == 'repaired':
                    out[m][2] = [show(q) for q in x.values()][:2]
    print(f'{name}: cells by dimension {[len(T.cells(d)) for d in range(T.top + 1)]}, '
          f'{len(ws)} words, {pairs} identifications')
    for m in modes:
        print(f'    {m}: {out[m][0]} missed, {out[m][1]} unsound', out[m][2] or '')
    sys.stdout.flush()
    return out


if __name__ == '__main__':
    size = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    for n, c in CONTEXTS.items():
        o = run(n, c, size)
        assert o['repaired'][:2] == [0, 0], n
