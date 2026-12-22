"""Cone transport along cylinders on one k-disk, at transfor level n (ledger S66(c)).

The context glues the n-transfor cone shape on D^k (apex c) to one of the following on D^k,
along the end 0:  one cylinder; two cylinders end to end; two parallel cylinders with a
modification M between them.  The disk runs x -> y.  Words of the hom from c to the far copy
of y (p = cone cells, ~i = i-th cylinder, e = a cell of positive dimension of the disk):
    P_e = p_e . y~        degree |e|          Q_e = p_x . (e at end 0) . y~     degree |e| - 1
    R_e = p_x . e~        degree |e|          S_e = p_x . x~ . (e at the end)   degree |e| - 1
and everything is tensored on the left with D^n.
Checked for k <= 6, n <= 4 (modifications: k = 1 only):
 1. d d = 0, unital and strongly loop-free, so the hom complex is strong Steiner;
 2. transport T_h = P_h + R_h has the boundary of a cone cell at the transported faces;
 3. in the cell T_h, all whiskers around the atom of d(x)P_h are words containing a cylinder
    cell of positive dimension;
 4. in either face of a cone (n+1)-cell e_h, all whiskers around the atom of the n-cell
    component are components of e (so they are invertible when e is).
Run: python3 -B transport_hom.py
"""
from collections import defaultdict


def add(x, y, k=1):
    for b, c in y.items():
        x[b] += k * c
        if not x[b]:
            del x[b]
    return x


def cells(k):
    return [(m, e) for m in range(k) for e in (0, 1)] + [(k, 0)]


def bd_disk(e):
    m = e[0]
    return {} if m == 0 else {(m - 1, 1): 1, (m - 1, 0): -1}


class Hom:
    """kind: 'cone', 'cyl' (one cylinder), 'stack' (two), 'mod' (two parallel and M)."""

    def __init__(self, k, n, kind='cyl'):
        self.k, self.n, self.kind = k, n, kind
        pos = [e for e in cells(k) if e[0] >= 1]
        y = (0, 1)
        if kind == 'mod':
            # second index: 0, 1 for the two cylinders, 2 for M (degree one more)
            self.w = [(t, e, i) for i in (0, 1, 2) for t, es in
                      (('P', [y] + pos), ('Q', pos), ('R', pos), ('S', pos)) for e in es]
        else:
            m = {'cone': 0, 'cyl': 1, 'stack': 2}[kind]
            self.w = [('P', e, 0) for e in [y] + pos] + [('Q', e, i) for e in pos for i in range(m + 1)] \
                + [('R', e, i) for e in pos for i in range(1, m + 1)]
        self.basis = [(d, w) for d in cells(n) for w in self.w]

    def dw(self, w):
        t, e, i = w
        return e[0] - (t in 'QS') + (self.kind == 'mod' and i == 2)

    def deg(self, b):
        return b[0][0] + self.dw(b[1])

    def bw(self, w):
        t, e, i = w
        m, y = e[0], (0, 1)
        s, u = (m - 1, 0), (m - 1, 1)
        if self.kind == 'mod' and i == 2:
            if t == 'R':
                # M_f : (f at 0) M_y ; f~1  =>  f~0 ; M_x (f at the end), then alternating signs.
                a = (-1) ** m
                out = {('R', e, 1): a, ('R', e, 0): -a, ('S', e, 2): -a, ('Q', e, 2): -1}
                if m > 1:
                    out.update({('R', u, 2): -1, ('R', s, 2): 1})
                return out
            # P, Q: M_y is the last factor; S: M_x is before e
            sgn = (-1) ** (m if t == 'P' else m - 1) if t != 'S' else 1
            out = {(t, e, 1): sgn, (t, e, 0): -sgn}
            inner = -1 if t == 'S' else 1
            for (a, f, _), c in self.bw((t, e, 0)).items():
                out[a, f, 2] = inner * c
            return out
        if m == 0:
            return {}
        if t in 'QS':
            return {} if m == 1 else {(t, u, i): 1, (t, s, i): -1}
        if t == 'P':
            return {('Q', e, i): 1, ('P', y, i): -1} if m == 1 else \
                {('Q', e, i): 1, ('P', s, i): 1, ('P', u, i): -1}
        far, near = (('S', e, i), ('Q', e, i)) if self.kind == 'mod' else (('Q', e, i), ('Q', e, i - 1))
        return {far: 1, near: -1} if m == 1 else {far: 1, near: -1, ('R', s, i): 1, ('R', u, i): -1}

    def d(self, chain):
        out = defaultdict(int)
        for (g, w), c in chain.items():
            add(out, {(h, w): c * v for h, v in bd_disk(g).items()})
            add(out, {(g, v): c * (-1) ** g[0] * a for v, a in self.bw(w).items()})
        return out

    def split(self, chain):
        return ({b: -c for b, c in chain.items() if c < 0}, {b: c for b, c in chain.items() if c > 0})

    def table(self, top):
        r, = {self.deg(b) for b in top}
        rows = {r: (dict(top), dict(top))}
        for i in range(r - 1, -1, -1):
            rows[i] = tuple(self.split(self.d(rows[i + 1][e]))[e] for e in (0, 1))
        return rows

    def steiner(self):
        after = defaultdict(set)
        for b in self.basis:
            assert not self.d(self.d({b: 1})), ('d d', b)
            assert [sum(x.values()) for x in self.table({b: 1})[0]] == [1, 1], ('unital', b)
            m, p = self.split(self.d({b: 1}))
            for a in m:
                after[a].add(b)
            after[b] |= set(p)
        state = {}

        def visit(a):
            state[a] = 1
            for b in after[a]:
                assert state.get(b) != 1, ('loop', self.kind, a, b)
                if b not in state:
                    visit(b)
            state[a] = 2
        for b in self.basis:
            if b not in state:
                visit(b)
        return len(self.basis)


def peel(H, atom, T, i, s, t):
    """All nests of whiskers around the atom, for the cell with i-dimensional faces (s, t) and
    lower faces from the table T.  Returns lists of whisker words of positive dimension."""
    a0, a1 = atom[i]
    out = add(defaultdict(int, s), a0, -1)
    if out != add(defaultdict(int, t), a1, -1) or any(c < 0 for c in out.values()):
        return []
    if i == 0:
        return [] if out else [[]]
    ws, res = list(out), []
    assert all(c == 1 for c in out.values())
    for pick in range(2 ** len(ws)):
        s1, t1 = (defaultdict(int, x) for x in T[i - 1])
        for j, w in enumerate(ws):
            if pick >> j & 1:
                add(s1, H.d({w: 1}))
            else:
                add(t1, H.d({w: 1}), -1)
        res += [ws + more for more in peel(H, atom, T, i - 1, s1, t1)]
    return res


def whiskers(H, a, top, T, good):
    r = H.deg(a)
    ways = peel(H, H.table({a: 1}), T, r, top, top)
    assert ways, ('no decomposition', H.k, H.n, a)
    assert any(all(map(good, w)) for w in ways), ('a whisker of another kind', H.k, H.n, a)


def transport(k, n):
    H = Hom(k, n)
    size, g, h = H.steiner(), (n, 0), (k, 0)
    P, R = (g, ('P', h, 0)), (g, ('R', h, 1))
    T = H.table({P: 1, R: 1})
    want = defaultdict(int)
    for (q, (t, e, _)), c in H.d({P: 1}).items():
        v = [('Q', e, 1)] if t == 'Q' else [('P', e, 0)] + [('R', e, 1)] * (e[0] > 0)
        add(want, {(q, x): c for x in v})
    assert want == H.d({P: 1, R: 1}), 'transported boundary'
    whiskers(H, P, {P: 1, R: 1}, T, lambda b: b[1][0] == 'R')
    return size


def isofibration(k, n):
    H = Hom(k, n + 1, 'cone')
    H.steiner()
    T = H.table({((n + 1, 0), ('P', (k, 0), 0)): 1})
    for e in (0, 1):
        a = ((n, e), ('P', (k, 0), 0))
        side = next(i for i in (0, 1) if a in T[n + k][i])
        whiskers(H, a, T[n + k][side], T, lambda b: b[0] == (n + 1, 0))


if __name__ == '__main__':
    for k in range(1, 7):
        sizes = []
        for n in range(5):
            sizes.append((transport(k, n), Hom(k, n, 'stack').steiner()))
            if k == 1:                 # for k = 2 see modification_hom.py
                Hom(k, n, 'mod').steiner()
            isofibration(k, n)
        print(f'k={k}, n=0..4: all checks pass; words (one cylinder, two cylinders): {sizes}')
