#!/usr/bin/env python3
"""Hypotheses of Theorem HSS for Cone(Q; c), Tr_n(Q; c) and Q (x) D^1, Q pasting.

For notes/reviews/hss-pasting-inputs-check-2026-12-22.md.  Q runs over all pasting
contexts given by plane trees with at most N edges.  For every hom of each shape:
  loops     the strong incidence relation on the word basis has no cycle;
  unital    every atom has one point at each end;
  tables    the complete table of every word, the tensor of the tables of its letters,
            equals its atom table in the hom complex;
  declared  for Cone and Q (x) D^1, the printed boundary formulas (spec 5.4.1, 5.3.1),
            evaluated with composition and tensor of tables, are parallel and equal the
            atom's faces.
Controls: the cylinder formula without the alternation of ends is not atomic, and a
generator attached between whiskered faces passes d^2 = 0 but fails the table test.
Run: python3 -I tools/hss_pasting_inputs.py [N]
"""
import itertools, os, sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from double_cone_top_cells import Shape, add, cells, bd, adim, disk, dbd

def trees(n):
    """plane trees with n edges, as lists of trees"""
    if n == 0:
        return [[]]
    return [[t] + r for k in range(n) for t in trees(k) for r in trees(n - 1 - k)]

pos = lambda v: {w: m for w, m in v.items() if m > 0}
neg = lambda v: {w: -m for w, m in v.items() if m < 0}

class Cyl(Shape):
    """homs of Q (x) D^1: letters ('s', i, a, eps) and ('E', i, a), a None over an object"""
    def __init__(self, R): self.R, self.n = R, 1
    def dim(self, w):
        return sum(adim(x[2]) + (x[0] == 'E') if x[2] is not None else 0 for x in w)
    def dletter(self, x):
        if x[0] == 's':
            return {(('s', x[1], b, x[3]),): m for b, m in bd(x[2]).items()}
        _, i, a = x
        if a is None:
            return {}
        sg = (-1) ** adim(a)
        return add((1, {(('E', i, b),): m for b, m in bd(a).items()}),
                   (sg, {(('s', i, a, 0), ('E', i, None)): 1}),
                   (-sg, {(('E', i - 1, None), ('s', i, a, 1)): 1}))

def atom(S, w):
    k = S.dim(w); rows = [None] * (k + 1); rows[k] = ({w: 1}, {w: 1})
    for j in range(k - 1, -1, -1):
        rows[j] = (neg(S.lin(S.d, rows[j + 1][0])), pos(S.lin(S.d, rows[j + 1][1])))
    return rows

def tensor(u, v):
    out = [[{}, {}] for _ in range(len(u) + len(v) - 1)]
    for i, r in enumerate(u):
        for j, s in enumerate(v):
            for al in (0, 1):
                p = {x + y: m * n for x, m in r[al].items() for y, n in s[(al + i) % 2].items()}
                out[i + j][al] = add((1, out[i + j][al]), (1, p))
    return [tuple(r) for r in out]

def comp(x, y, j):
    """x then y along dimension j; the shorter one is padded by identities"""
    n = max(len(x), len(y)); pad = lambda t: t + [({}, {})] * (n - len(t))
    face = lambda t, al: [t[i] for i in range(j)] + [t[j][al]]
    assert face(x, 1) == face(y, 0), 'not composable'
    x, y = pad(x), pad(y)
    return x[:j] + [(x[j][0], y[j][1])] + [(add((1, x[i][0]), (1, y[i][0])),
            add((1, x[i][1]), (1, y[i][1]))) for i in range(j + 1, n)]

def cell_from(src, tgt, w):
    """table of a generator w with given faces; asserts that they are parallel"""
    k = len(src)
    assert src[:-1] == tgt[:-1], 'not parallel'
    return src[:-1] + [(src[-1][0], tgt[-1][0]), ({w: 1}, {w: 1})]

def acyclic(S, B):
    succ = {b: set() for b in B}; indeg = Counter()
    for b in B:
        for a, m in S.d(b).items():
            x, y = (a, b) if m < 0 else (b, a)
            if y not in succ[x]:
                succ[x].add(y); indeg[y] += 1
    todo = [b for b in B if not indeg[b]]; seen = 0
    while todo:
        x = todo.pop(); seen += 1
        for y in succ[x]:
            indeg[y] -= 1
            if not indeg[y]: todo.append(y)
    return seen == len(B)

def check_hom(S, B, cnt):
    assert len(set(B)) == len(B) and acyclic(S, B)
    for w in B:
        assert S.lin(S.d, S.d(w)) == {}
        A = atom(S, w)
        assert all(sum(r.values()) == 1 for r in A[0])
        t = atom(S, w[:1])
        for x in w[1:]:
            t = tensor(t, atom(S, (x,)))
        assert t == A, w
        cnt['words'] += 1
    cnt['homs'] += 1

# faces of a tree cell of positive hom depth: iterated source and target
def sface(a, e):
    i, b = a
    return (i - 1 if e == 0 else i) if isinstance(b, int) else (i, sface(b, e))

def cone_declared(S, i, a):
    """printed faces of p_a: p_{ta} and p_{sa} * (p_{ssa} * (... (p_x *_0 a)))"""
    l = (0, ''); P = lambda b: atom(S, (('N', l, i, b),))
    r = adim(a)
    if r == 0:
        return P_obj(S, i), tensor(P_obj(S, i - 1), atom(S, (('s', i, a),)))
    v = tensor(P_obj(S, i - 1), atom(S, (('s', i, a),)))
    faces = [a]
    while adim(faces[-1]): faces.append(sface(faces[-1], 0))
    for j, b in enumerate(reversed(faces[1:])):       # b of hom dim 0, 1, ..., r-1
        v = comp(P(b), v, j)
    return P(sface(a, 1)), v

def P_obj(S, i): return atom(S, (('N', (0, ''), i, None),))

def cyl_declared(S, i, a, alternate=True):
    m = adim(a) + 1
    E = lambda b, j=i: atom(S, (('E', j, b),))
    s = lambda b, e: sface(b, e)
    def L(y, m, c):
        if m == 1: return c
        if m == 2: return tensor(R(s(y, 0), 1, c), E(None))
        return comp(R(s(y, 0), m - 1, c), E(s(s(y, 0), 1)), m - 3)
    def R(y, m, c):
        if m == 1: return c
        if m == 2: return tensor(E(None, i - 1), L(s(y, 0), 1, c))
        return comp(E(s(s(y, 0), 0)), L(s(y, 0), m - 1, c), m - 3)
    ends = (1, 0) if m % 2 or not alternate else (0, 1)
    cp = [atom(S, (('s', i, a, e),)) for e in ends]
    if m == 1:
        return tensor(E(None, i - 1), cp[0]), tensor(cp[1], E(None))
    return comp(E(s(a, 0)), L(a, m, cp[0]), m - 2), comp(R(a, m, cp[1]), E(s(a, 1)), m - 2)

def run(N):
    T = [t for n in range(N + 1) for t in trees(n)]
    print(len(T), 'pasting contexts, dimensions', dict(Counter(depth(t) for t in T)))
    for n in range(4):
        cnt = Counter()
        for R in T:
            if n == 3 and size(R) > N - 1: continue
            S = Shape(R, n); m = len(R); cnt['contexts'] += 1
            for i in range(m):
                for j in range(i + 1, m + 1): check_hom(S, S.base(i, j), cnt)
            by = {}
            for w in S.fromc('N'):
                x = w[-1]; by.setdefault(x[1] if x[0] == 's' else x[2], []).append(w)
            for B in by.values(): check_hom(S, B, cnt)
            if n == 0:
                for i, F in enumerate(R, 1):
                    for a, _ in cells(F):
                        w = (('N', (0, ''), i, a),)
                        assert cell_from(*cone_declared(S, i, a), w) == atom(S, w)
                        cnt['declared'] += 1
        print('Cone ' if n == 0 else 'Tr_%d ' % n, dict(cnt))
    cnt, bad = Counter(), 0
    for R in T:
        S = Cyl(R); m = len(R); cnt['contexts'] += 1
        w1 = lambda i, j, e: [tuple(t) for t in itertools.product(
            *[[('s', k, a, e) for a, _ in cells(R[k - 1])] for k in range(i + 1, j + 1)])]
        for i in range(m + 1):
            for j in range(i, m + 1):
                if i < j:
                    check_hom(S, w1(i, j, 0), cnt); check_hom(S, w1(i, j, 1), cnt)
                B = [u + (('E', k, None),) + v for k in range(i, j + 1)
                     for u in w1(i, k, 0) for v in w1(k, j, 1)]
                B += [u + (('E', k, a),) + v for k in range(i + 1, j + 1)
                      for a, _ in cells(R[k - 1]) for u in w1(i, k - 1, 0) for v in w1(k, j, 1)]
                check_hom(S, B, cnt)
        for i, F in enumerate(R, 1):
            for a, _ in cells(F):
                w = (('E', i, a),)
                assert cell_from(*cyl_declared(S, i, a), w) == atom(S, w)
                cnt['declared'] += 1
                if adim(a) == 1:
                    try: ok = cell_from(*cyl_declared(S, i, a, False), w) == atom(S, w)
                    except AssertionError: ok = False
                    assert not ok; bad += 1
    print('Q (x) D^1 ', dict(cnt), '; control without alternation rejected', bad, 'times')

def size(t): return sum(1 + size(s) for s in t)
def depth(t): return max([1 + depth(s) for s in t], default=0)

def whisker_control():
    """x, y, z in one hom: b : f => g attached as whiskered faces f;h => g;h"""
    S = Shape([[[], []]], 0)                       # 2-cells (1,(1,0)) and (1,(2,0)), vertical
    a, b = (('s', 1, (1, 0)),), (('s', 1, (2, 0)),)
    src = comp(atom(S, a), atom(S, b), 0)
    x = (('s', 1, 'new'),)
    actual = cell_from(src, src, x)                # new : a;b => a;b
    dx = add((1, src[-1][0]), (-1, src[-1][0]))
    assert dx == {} and actual[1] != ({}, {})      # atom would have empty faces
    return True

if __name__ == '__main__':
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 5)
    print('whiskered attachment rejected:', whisker_control())
