"""J_n(Q) is strong Steiner for every pasting context Q (ledger S52(b2'), notes/archive/brep-compound-faces.md §3).

J_n(Q) glues the n-transfor cone shape Tr_n(Q; c) to the forward cylinder on Q along its end 0.
Basis (dimension in brackets):
  ('-', x) [|x|]      x at end 0 (the cone's diagram)      ('+', x) [|x|]   x at end 1
  ('I', x) [|x|+1]    cylinder cell x~                     ('c',)  [0]      apex
  ('P', e, x) [|e|+|x|+1]  the transfor cell at e in D^n over the cone cell p_x
Differentials:
  d('I', x)   = x+ - x- - I(dx)                         (x~ : x0 ; t~ => s~ ; x1, as in specified-cones.md §2)
  d p_x       = x- - c (|x| = 0),   x- - p(dx) (|x| >= 1)  (the join, spec §5.4.1)
  d(e (x) p_x) = de (x) p_x + (-1)^|e| e (x) d p_x,  with e (x) y- = y-, e (x) c = c if |e| = 0 and 0 otherwise
For every Batanin tree Q with <= N edges and n <= NMAX, checks d d = 0, strong loop-freeness
(a < b if a in (db)^- or b in (da)^+; acyclic) and unitality (both 0-atoms of every basis element
are single vertices).  With n = 0 the cone is Cone(Q; c); J_0(Q) is then also a subcomplex of
c * (D^1 (x) Q), which is the paper argument of §3.
Default run (N = 7, NMAX = 4): 3130 pairs, about 6 s.
Run: python3 -B jq_steiner.py [N] [NMAX]
"""
import sys
from collections import defaultdict


def trees(n):
    if n == 0:
        yield ()
        return
    for k in range(n):
        for c in trees(k):
            for rest in trees(n - k - 1):
                yield (c,) + rest


def globular(tree):
    V = []

    def build(t, prefix, d, lo, hi):
        objs = []
        for i in range(len(t) + 1):
            nm = prefix + ('o', i)
            V.append((nm, d, lo, hi))
            objs.append(nm)
        for i, c in enumerate(t):
            build(c, prefix + ('c', i), d + 1, objs[i], objs[i + 1])
    build(tree, (), 0, None, None)
    return V


def add(a, b, s=1):
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, 0) + s * v
        if r[k] == 0:
            del r[k]
    return r


def disk_cells(n):
    return [(m, e) for m in range(n) for e in (0, 1)] + [(n, 0)]


def d_disk(e):
    m = e[0]
    return {} if m == 0 else {(m - 1, 1): 1, (m - 1, 0): -1}


def complex_J(tree, n):
    V = globular(tree)
    dim = {v[0]: v[1] for v in V}
    src = {v[0]: v[2] for v in V}
    tgt = {v[0]: v[3] for v in V}
    names = [v[0] for v in V]
    B, D = {}, {}

    def dq(x):  # d of x in Q, as a chain of names
        return {} if dim[x] == 0 else add({tgt[x]: 1}, {src[x]: -1})
    for x in names:
        for s in '-+':
            B[(s, x)] = dim[x]
            D[(s, x)] = {(s, y): c for y, c in dq(x).items()}
        B[('I', x)] = dim[x] + 1
        D[('I', x)] = add(add({('+', x): 1}, {('-', x): 1}, -1), {('I', y): c for y, c in dq(x).items()}, -1)
    B[('c',)] = 0
    D[('c',)] = {}

    def dp(x):  # d p_x as a chain in {('-',y), ('c',), ('p', y)}
        if dim[x] == 0:
            return {('-', x): 1, ('c',): -1}
        return add({('-', x): 1}, {('p', y): c for y, c in dq(x).items()}, -1)
    for e in disk_cells(n):
        for x in names:
            b = ('P', e, x)
            B[b] = e[0] + dim[x] + 1
            out = {('P', f, x): c for f, c in d_disk(e).items()}
            for a, c in dp(x).items():
                c *= (-1) ** e[0]
                if a[0] == 'p':
                    out = add(out, {('P', e, a[1]): c})
                elif e[0] == 0:
                    out = add(out, {a: c})
            D[b] = out
    return B, D


def bdc(D, ch):
    r = {}
    for b, c in ch.items():
        r = add(r, D[b], c)
    return r


def steiner(B, D, tag):
    for b in B:
        assert bdc(D, D[b]) == {}, ('dd', tag, b)
    E = defaultdict(set)
    for b in B:
        for a, c in D[b].items():
            if c < 0:
                E[a].add(b)
            else:
                E[b].add(a)
    col = {}

    def dfs(u):
        col[u] = 1
        for w in E[u]:
            if col.get(w) == 1:
                return False
            if w not in col and not dfs(w):
                return False
        col[u] = 2
        return True
    sys.setrecursionlimit(100000)
    for b in B:
        if b not in col:
            assert dfs(b), ('loop', tag)
    for b, k in B.items():
        lo, hi = {b: 1}, {b: 1}
        for _ in range(k):
            lo = {a: -c for a, c in bdc(D, lo).items() if c < 0}
            hi = {a: c for a, c in bdc(D, hi).items() if c > 0}
            assert all(v == 1 for v in list(lo.values()) + list(hi.values())), ('atom multiplicity', tag, b)
        if k > 0:
            assert sum(lo.values()) == 1 and sum(hi.values()) == 1, ('unital', tag, b)


def join_formula(tree, n, D):
    """The transfor part equals the join D^n * Q^0 with D^n collapsed to c (Ara-Maltsiniotis sign
    d(e * b) = de * b + (-1)^(|e|+1) e * db, e * () = e, () * b = b, d(vertex) = ()), which is
    the paper proof of Lemma J for every n."""
    V = globular(tree)
    dim = {v[0]: v[1] for v in V}
    src = {v[0]: v[2] for v in V}
    tgt = {v[0]: v[3] for v in V}
    for e in disk_cells(n):
        for x in dim:
            out = {('-', x): 1} if e[0] == 0 else {('P', f, x): c for f, c in d_disk(e).items()}
            s = (-1) ** (e[0] + 1)
            if dim[x] == 0:
                if e[0] == 0:
                    out = add(out, {('c',): s})
            else:
                out = add(out, {('P', e, src[x]): -s, ('P', e, tgt[x]): s})
            assert out == D[('P', e, x)], ('join formula', tree, n, e, x)


def control():
    # the checker is not vacuous: a 2-cycle of 1-cells is rejected as a loop
    B = {'a': 0, 'b': 0, 'f': 1, 'g': 1}
    D = {'a': {}, 'b': {}, 'f': {'b': 1, 'a': -1}, 'g': {'a': 1, 'b': -1}}
    try:
        steiner(B, D, 'control')
    except AssertionError as e:
        assert e.args[0][0] == 'loop'
        return
    raise AssertionError('control complex accepted')


if __name__ == '__main__':
    control()
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    count = 0
    for m in range(N + 1):
        for t in trees(m):
            for n in range(NMAX + 1):
                B, D = complex_J(t, n)
                steiner(B, D, (t, n))
                join_formula(t, n, D)
                count += 1
    print(f'{count} pairs (pasting Q with <= {N} edges, n <= {NMAX}): J_n(Q) is a chain complex, '
          f'strongly loop-free and unital; '
          f'its transfor part is the collapsed join (D^n * Q)/D^n')
