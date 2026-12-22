#!/usr/bin/env python3
"""Top cells of a cone over a cone, and of a cone over a transfor shape.

For notes/reviews/looped-index-gluing-k-mark-2026-12-22.md.  Chain level, in the
Gray-enriched category of a pasting context R with an apex c and a second apex c'.

A pasting context is a tree: a list of trees, one per hom factor.  Cells of
hom(c, x_i) and hom(c', x_i) are integer combinations of words.  Letters:
  ('s', i, a)        cell a of the i-th hom factor, from x_{i-1} to x_i
  ('N', l, i, a)     transfor cell over the cell l of D^n and a (a None: over x_i)
  ('P', i, a)        leg of the second apex c' (a None: at x_i)
  ('q',)             c' -> c
  ('k', l, i, a)     leg of c' at ('N', l, i, a)
n = 0 is the cone Cone(R; c), n >= 1 the transfor shape Tr_n(R; c).

Checked on every generator word of each shape:
  1. d d = 0, and the two cone operators are homotopies;
  2. in the c'-component of the value over (l, v), dim v >= 1, every top word starts
     with some ('k', l, i, a), a not None, for the same l;
  3. the contraction (q to 1, P to the leg at 0-, k at l to the cell p_l or to 0)
     is a chain map;
  4. control: the c'-component of a whiskered word x-leg.rho does have top words
     without k, so 2 is not a formality;
  5. two freely chosen loops k_f, k_g at the legs of a 2-cell f => g leave a
     non-zero obstruction to a cell at the 2-cell.
Run: python3 -I tools/double_cone_top_cells.py
"""
import itertools, random
from collections import Counter

def add(*parts):
    r = Counter()
    for c, v in parts:
        for w, m in v.items():
            r[w] += c * m
    return {w: m for w, m in r.items() if m}

# ---- pasting trees ----
def cells(T):
    """(cell, dim) of a tree; a 0-cell is an int, a higher cell is (i, cell of T_i)."""
    out = [(i, 0) for i in range(len(T) + 1)]
    for i, S in enumerate(T, 1):
        out += [((i, a), d + 1) for a, d in cells(S)]
    return out

def bd(a):
    """boundary of a cell of a tree, as a combination of cells"""
    if isinstance(a, int):
        return {}
    i, b = a
    if isinstance(b, int):
        return {i: 1, i - 1: -1}
    return {(i, c): m for c, m in bd(b).items()}

def adim(a):
    return 0 if isinstance(a, int) else 1 + adim(a[1])

# ---- the disk D^n and its strict cone from 0- ----
def disk(n):
    return [(k, e) for k in range(n) for e in '-+'] + [(n, '')]

def dbd(l):
    k = l[0]
    return {} if k == 0 else {(k - 1, '+'): 1, (k - 1, '-'): -1}

def leg(l, n):
    """p_l as a cell of D^n, or None when it is an identity"""
    k, e = l
    if e != '+':
        return None
    return (k + 1, '-') if k < n - 1 else (n, '')

class Shape:
    def __init__(self, R, n):
        self.R, self.n = R, n

    def dim(self, w):
        t = 0
        for x in w:
            if x[0] == 's': t += adim(x[2])
            elif x[0] == 'N': t += x[1][0] + (0 if x[3] is None else adim(x[3]) + 1)
            elif x[0] == 'P': t += 0 if x[2] is None else adim(x[2]) + 1
            elif x[0] == 'k': t += 1 + x[1][0] + (0 if x[3] is None else adim(x[3]) + 1)
        return t

    # cone operators on words of base letters
    def lift(self, w, start, head):
        """c * w : sum of head(i, a) . rest over the first positive factor and all before it"""
        r = {}
        for j, x in enumerate(w):
            r = add((1, r), (1, {(head(x[1], x[2]),) + w[j + 1:]: 1}))
            if adim(x[2]) > 0:
                break
        return r

    def V(self, l, w):                       # value over (l, w)
        return self.lift(w, None, lambda i, a: ('N', l, i, a))

    def CP(self, w):                         # component of c' at a base word
        return self.lift(w, None, lambda i, a: ('P', i, a))

    def C2(self, w):                         # component of c' at a word from c
        x, rest = w[0], w[1:]
        r = {(('k',) + x[1:],) + rest: 1}
        if self.dim((x,)) == 0:
            r = add((1, r), (1, self.CP(rest)))
        return r

    def lin(self, f, v):
        return add(*[(m, f(w)) for w, m in v.items()])

    def dletter(self, x):
        if x[0] == 'q':
            return {}
        if x[0] == 's':
            return {(('s', x[1], b),): m for b, m in bd(x[2]).items()}
        if x[0] == 'P':
            _, i, a = x
            if a is None:
                return {}
            r = add((1, {(('P', i - 1, None), ('s', i, a)): 1}),
                    (-1, self.lin(self.CP, self.dletter(('s', i, a)))))
            return add((1, r), (-1, {(('P', i, None),): 1})) if adim(a) == 0 else r
        if x[0] == 'N':
            _, l, i, a = x
            r = {(('N', b, i, a),): m for b, m in dbd(l).items()}
            if a is None:
                return r
            sg = (-1) ** l[0]
            inner = add((1, {(('N', l, i - 1, None), ('s', i, a)): 1}),
                        (-1, self.lin(lambda w: self.V(l, w), self.dletter(('s', i, a)))))
            if adim(a) == 0:
                inner = add((1, inner), (-1, {(('N', l, i, None),): 1}))
            return add((1, r), (sg, inner))
        _, l, i, a = x                       # k
        y = ('N', l, i, a)
        r = add((1, {(('q',), y): 1}), (-1, self.lin(self.C2, self.dletter(y))))
        return add((1, r), (-1, {(('P', i, None),): 1})) if self.dim((y,)) == 0 else r

    def d(self, w):
        r, sg = {}, 1
        for j, x in enumerate(w):
            r = add((1, r), (sg, {w[:j] + u + w[j + 1:]: m for u, m in self.dletter(x).items()}))
            sg *= (-1) ** self.dim((x,))
        return r

    def contract(self, w):
        x, rest = w[0], w[1:]
        if x[0] == 'q':
            return {rest: 1}
        first = disk(self.n)[0]
        if x[0] == 'P':
            return {(('N', first, x[1], x[2]),) + rest: 1}
        if x[0] == 'k':
            p = leg(x[1], self.n)
            return {} if p is None else {(('N', p, x[2], x[3]),) + rest: 1}
        return {w: 1}

    # word lists
    def base(self, i, j):
        L = [[('s', k, a) for a, _ in cells(self.R[k - 1])] for k in range(i + 1, j + 1)]
        return [tuple(t) for t in itertools.product(*L)]

    def fromc(self, kind):
        m = len(self.R)
        heads = [()] if kind == 'P' else [(l,) for l in disk(self.n)]
        out = []
        for h in heads:
            for i in range(m + 1):
                for a in [None] + ([a for a, _ in cells(self.R[i - 1])] if i else []):
                    for j in range(i, m + 1):
                        out += [((kind,) + h + (i, a),) + r for r in self.base(i, j)]
        return out

def end(w):
    x = w[-1]
    return x[1] if x[0] in 'sP' else x[2]

def check(R, n):
    S = Shape(R, n); m = len(R); cnt = Counter()
    base = [w for i in range(m) for j in range(i + 1, m + 1) for w in S.base(i, j)]
    N, P, K = S.fromc('N'), S.fromc('P'), S.fromc('k')
    for w in base + N + P + K:                                        # 1
        assert S.lin(S.d, S.d(w)) == {}, w
    for w in base:
        i = w[0][1] - 1
        h = add((1, {(('P', i, None),) + w: 1}), (-1, S.lin(S.CP, S.d(w))))
        if S.dim(w) == 0:
            h = add((1, h), (-1, {(('P', end(w), None),): 1}))
        assert S.lin(S.d, S.CP(w)) == h, w
    for w in N:
        h = add((1, {(('q',),) + w: 1}), (-1, S.lin(S.C2, S.d(w))))
        if S.dim(w) == 0:
            h = add((1, h), (-1, {(('P', end(w), None),): 1}))
        assert S.lin(S.d, S.C2(w)) == h, w
        cnt['homotopy'] += 1
    for l in disk(n):                                                 # 2
        for w in base:
            v = S.V(l, w)
            assert v and all(S.dim(u) == S.dim(w) + l[0] + 1 for u in v)
            for u, c in S.lin(S.C2, v).items():
                assert u[0][0] == 'k' and u[0][1] == l and u[0][3] is not None and c == 1
                cnt['top words'] += 1
    for w in P + K + N + [(('q',),) + w for w in N]:                  # 3
        assert S.lin(S.contract, S.d(w)) == S.lin(S.d, S.contract(w)), w
        cnt['contraction'] += 1
    for w in N:                                                       # 4
        if S.dim(w[:1]) == 0 and len(w) > 1:
            assert any(u[0][0] == 'P' for u in S.C2(w))
            cnt['controls'] += 1
    return cnt

def obstruction():                                                    # 5
    S = Shape([[[]]], 0); l = (0, '')
    val = S.d((('k', l, 1, (1, 0)),))
    kf, kg = (('k', l, 1, 0),), (('k', l, 1, 1),)
    return val.get(kf, 0), val.get(kg, 0)

def rtree(depth, rnd):
    return [rtree(depth - 1, rnd) for _ in range(rnd.randint(0, 2))] if depth else []

if __name__ == '__main__':
    rnd = random.Random(1)
    named = {'D1': [[]], 'D2': [[[]]], 'D3': [[[[]]]], '3-chain': [[], [], []],
             'D2vD2': [[[]], [[]]], 'D2vD1vD2': [[[]], [], [[]]], 'vertical pair': [[[], []]],
             'D3vD2': [[[[]]], [[]]], 'D1vD3': [[], [[[]]]]}
    shapes = list(named.items())
    while len(shapes) < 40:
        T = rtree(3, rnd)
        if T and len(cells(T)) <= 14:
            shapes.append(('random', T))
    for n in range(4):
        tot = Counter()
        for _, T in shapes:
            tot += check(T, n)
        print('Cone ' if n == 0 else 'Tr_%d ' % n, len(shapes), 'pasting contexts:', dict(tot))
    a, b = obstruction()
    assert a * b == -1
    print('free k_f, k_g at a 2-cell: coefficients', a, b, '- a cell at the 2-cell needs k_f = k_g')
