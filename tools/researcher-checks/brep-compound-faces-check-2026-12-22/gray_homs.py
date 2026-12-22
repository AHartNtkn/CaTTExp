"""Homs of J_n(Q) in the Gray kernel, for review brep-compound-faces-2026-12-22 (ledger S52(b2')).

Q is a pasting context: a chain of m edges with hom complexes H_1, ..., H_m (globular, one per subtree).
A cell of a hom is a word of letters; the differential is the Leibniz rule.  Letters (dimension in the hom):
  x_i.h, y_i.h  [|h|]    the cell h of H_i at end 0 / end 1        X_i    [0]      the cylinder at vertex i
  C_i.h         [|h|+1]  the cylinder at h:  d = X_{i-1} y_i.h - x_i.h X_i - C_i(dh)
  p_i           [0]      the cone at vertex i
  P_i.h         [|h|+1]  the cone at h:      d = p_{i-1} x_i.h - [|h|=0] p_i - P_i(dh)
  e             [|e|]    a cell of D^n, first letter of every word starting at the apex.
Checks, for every tree with <= N edges:
  A. (paper: review section 2) the explicit total order of the proof contains a < b whenever
     a in (db)^- or b in (da)^+, for every hom out of c (n <= 2) and every hom from end 0 to end 1;
     every such hom is unital, and dd = 0;
  B. the same for the strict complex J_n(Q) of the author's jq_steiner.py, with the order
     c < P < Q^- < I < Q^+, n <= 4;
  C. (review section 3) for every basis word s of the hom x_0 -> x_m of Q, with
       L(s) = P(s) X_m + p_0 C(s)              the transport formula at s,
       R(s) = the cone operation applied to the transported cone,
     L - R = dN - Nd, where N(a b) = (-1)^|a| P(a) C(b) + eps(a) N(b).  N is not zero as soon as m >= 2,
     so L(s) != R(s) in the Gray kernel, e.g. for the composite of two 1-cells.
     Deleting the cylinder (C -> 0, X -> unit, y -> x) sends L and R to the same chain P(s).
Run: python3 -B gray_homs.py [N]     (default N = 6)
"""
import itertools
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'brep-compound-faces-2026-12-22'))
from jq_steiner import trees, globular, complex_J, disk_cells, d_disk, add  # noqa: E402


def cells(tree):
    """H = the globular complex of a tree: dims, differential, and a rank refining its order."""
    V = globular(tree)
    dim = {v[0]: v[1] for v in V}
    d = {v[0]: ({v[3]: 1, v[2]: -1} if v[1] else {}) for v in V}
    return dim, d, rank(dim, d)


def rank(dim, d):
    after = {b: set() for b in dim}
    for b in dim:
        for a, c in d[b].items():
            after[a if c < 0 else b].add(b if c < 0 else a)
    order, state = [], {}

    def visit(b):
        assert state.get(b) != 1, 'loop'
        if b not in state:
            state[b] = 1
            for a in sorted(after[b], key=repr):
                visit(a)
            state[b] = 2
            order.append(b)
    for b in sorted(dim, key=repr):
        visit(b)
    return {b: i for i, b in enumerate(reversed(order))}


class J:
    def __init__(self, tree, n):
        self.H = [None] + [cells(t) for t in tree]
        self.m = len(tree)
        self.D = {e: e[0] for e in disk_cells(n)}
        self.Drank = rank(self.D, {e: d_disk(e) for e in self.D})

    def ldim(self, a):
        if a[0] == 'e':
            return self.D[a[1]]
        if a[0] in 'Xp':
            return 0
        return self.H[a[1]][0][a[2]] + (a[0] in 'CP')

    def dim(self, w):
        return sum(map(self.ldim, w))

    def dl(self, a):
        k = a[0]
        if k == 'e':
            return {(('e', f),): c for f, c in d_disk(a[1]).items()}
        if k in 'Xp':
            return {}
        i, h = a[1], a[2]
        dh = self.H[i][1][h]
        if k in 'xy':
            return {((k, i, g),): c for g, c in dh.items()}
        out = {((k, i, g),): -c for g, c in dh.items()}
        if k == 'C':
            return add(out, {(('X', i - 1), ('y', i, h)): 1, (('x', i, h), ('X', i)): -1})
        out = add(out, {(('p', i - 1), ('x', i, h)): 1})
        return out if dh else add(out, {(('p', i),): -1})

    def d(self, ch):
        r = {}
        for w, c in ch.items():
            s = 1
            for k, a in enumerate(w):
                r = add(r, {w[:k] + u + w[k + 1:]: v for u, v in self.dl(a).items()}, c * s)
                s *= (-1) ** self.ldim(a)
        return r

    # words
    def ys(self, i):
        return [tuple(('y', k + i + 1, h) for k, h in enumerate(t))
                for t in itertools.product(*(self.H[k][0] for k in range(i + 1, self.m + 1)))]

    def cross(self, i):
        """x_i -> y_m"""
        out = [(('X', i),) + v for v in self.ys(i)]
        if i < self.m:
            out += [(('C', i + 1, h),) + v for h in self.H[i + 1][0] for v in self.ys(i + 1)]
            out += [(('x', i + 1, h),) + v for h in self.H[i + 1][0] for v in self.cross(i + 1)]
        return out

    def apex(self):
        """c -> y_m"""
        starts = [(('p', i),) for i in range(self.m + 1)]
        starts += [(('P', i, h),) for i in range(1, self.m + 1) for h in self.H[i][0]]
        return [(('e', e),) + s + w for e in self.D for s in starts for w in self.cross(s[0][1])]

    # the order of the proof
    def key(self, a):
        k = a[0]
        if k == 'e':
            return (self.Drank[a[1]],)
        if k == 'p':
            return (-2 * a[1], 0)
        if k == 'P':                       # p_i < P_i (reversed) < p_{i-1}
            return (-2 * a[1] + 1, -self.H[a[1]][2][a[2]])
        if k == 'X':
            return (2, 0)
        return ({'x': 0, 'C': 1, 'y': 0}[k], self.H[a[1]][2][a[2]] * (-1 if k == 'C' else 1))

    def less(self, u, v):
        flip = 1
        for a, b in zip(u, v):
            if a != b:
                ka, kb = self.key(a), self.key(b)
                assert ka != kb
                return (ka < kb) == (flip == 1)
            flip *= (-1) ** self.ldim(a)
        raise AssertionError((u, v))


def check(basis, dim, d, less):
    S = set(basis)
    for b in basis:
        db = d({b: 1})
        assert set(db) <= S and d(db) == {}
        for a, c in db.items():
            assert less(a, b) if c < 0 else less(b, a), ('order', a, b)
        lo = hi = {b: 1}
        for _ in range(dim(b)):
            lo = {a: -c for a, c in d(lo).items() if c < 0}
            hi = {a: c for a, c in d(hi).items() if c > 0}
        assert list(lo.values()) == [1] == list(hi.values()), ('unital', b)


def strict_order(tree, n):
    B, D = complex_J(tree, n)
    V = globular(tree)
    q = rank({v[0]: v[1] for v in V}, {v[0]: ({v[3]: 1, v[2]: -1} if v[1] else {}) for v in V})
    e = rank({c: c[0] for c in disk_cells(n)}, {c: d_disk(c) for c in disk_cells(n)})

    def key(b):
        if b == ('c',):
            return (0,)
        if b[0] == 'P':
            return (1, e[b[1]], q[b[2]] * (1 if b[1][0] % 2 else -1))
        return {'-': (2, 0), 'I': (3, 0), '+': (4, 0)}[b[0]][:1] + (q[b[1]] * (-1 if b[0] == 'I' else 1),)

    def d(ch):
        r = {}
        for b, c in ch.items():
            r = add(r, D[b], c)
        return r
    check(list(B), B.get, d, lambda a, b: key(a) < key(b))


def naturality(j):
    """Part C.  Returns True if N is nonzero somewhere."""
    m = j.m

    def eps(a):
        return int(j.ldim(a) == 0)

    def P(s, i=0):                       # P(a b) = P(a) b + eps(a) P(b)
        if not s:
            return {}
        a = s[0]
        r = {(('P', i + 1, a[2]),) + s[1:]: 1}
        return add(r, P(s[1:], i + 1)) if eps(a) else r

    def C(s, i=0):                       # C(a b) = C(a) b^1 + (-1)^|a| a C(b)
        if not s:
            return {}
        a = s[0]
        r = {(('C', i + 1, a[2]),) + tuple(('y',) + b[1:] for b in s[1:]): 1}
        return add(r, {(a,) + w: c for w, c in C(s[1:], i + 1).items()}, (-1) ** j.ldim(a))

    def L(s, i=0):
        r = {w + (('X', m),): c for w, c in P(s, i).items()}
        return add(r, {(('p', i),) + w: c for w, c in C(s, i).items()})

    def R(s):
        r = {}
        for i, a in enumerate(s):
            t = {(('P', i + 1, a[2]), ('X', i + 1)): 1, (('p', i), ('C', i + 1, a[2])): 1}
            tail = tuple(('y',) + b[1:] for b in s[i + 1:])
            r = add(r, {w + tail: c for w, c in t.items()})
            if not eps(a):
                break
        return r

    def N(s, i=0):
        if len(s) < 2:
            return {}
        a = s[0]
        r = {(('P', i + 1, a[2]),) + w: c * (-1) ** j.ldim(a) for w, c in C(s[1:], i + 1).items()}
        return add(r, N(s[1:], i + 1)) if eps(a) else r

    def lin(f, ch):
        r = {}
        for w, c in ch.items():
            r = add(r, f(w), c)
        return r

    def erase(ch):
        r = {}
        for w, c in ch.items():
            if not any(a[0] == 'C' for a in w):
                r = add(r, {tuple(('x',) + a[1:] if a[0] == 'y' else a for a in w if a[0] != 'X'): c})
        return r
    seen = False
    for t in itertools.product(*(j.H[i][0] for i in range(1, m + 1))):
        s = tuple(('x', i + 1, h) for i, h in enumerate(t))
        diff = add(L(s), R(s), -1)
        assert diff == add(j.d(N(s)), lin(N, j.d({s: 1})), -1), s
        assert erase(L(s)) == erase(R(s)) == P(s)
        seen |= bool(diff)
        if m >= 2 and all(eps(a) for a in s):
            assert diff, s
    return seen


if __name__ == '__main__':
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    homs = strict = nat = 0
    for k in range(top + 1):
        for t in trees(k):
            for n in range(5):
                strict_order(t, n)
                strict += 1
            if not t:
                continue
            for n in range(3 if k < top else 1):
                j = J(t, n)
                check(j.apex(), j.dim, j.d, j.less)
                homs += 1
            check(j.cross(0), j.dim, j.d, j.less)
            assert naturality(j) == (len(t) >= 2)
            nat += 1
    print(f'A: {homs} homs out of the apex, order and unitality hold')
    print(f'B: {strict} strict complexes J_n(Q), n <= 4, order and unitality hold')
    print(f'C: {nat} pasting contexts: L - R = dN - Nd, L = R without the cylinder, L != R iff Q has >= 2 edges in its chain')
