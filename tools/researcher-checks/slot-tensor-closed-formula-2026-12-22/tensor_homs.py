"""Small-shape test of kernel-soundness.md §41.3 (closed formula P ⊗ J ≃ P × |J|^⊔), bare Π.

For a bare planar context Π (one colour, nodes of given arities) and a shape J, the operation
space of O_{Π⊗J} over a fixed planar Π-tree T, with input levels and an output level, is presented
by the rewriting complex of Π ⊗ J:
  vertices  decorations of T: a level (object of J) for each node, and a chain of J-arrows (the
            legs e_a) on each edge, from the lower end's level to the upper end's;
  1-cells   the squares (f, a): e_a ∘ f_s ⇒ f_t ∘ ⟪e_a, …⟫ at a node, and the cells (x, j) of J's
            2-cells j : p ⇒ q at a subword of an edge chain;
  2-cells   commuting squares of two moves with disjoint supports, and the 3-cells (f, j):
            the loop  (x,j) at f's output, then the squares of q  versus  the squares of p, then
            (x,j) on every input.
The formula predicts: components = ∏ over input leaves of π₀ |J|(j_k, j), and every component
with the homotopy type ∏_k |J|(j_k, j). We compute π₀ and H₁ (ranks over Q, F₂, F₃).
This tests the formula and asphericity in low degrees for bare Π only; it says nothing about
cube colours or directed cells.  Run: python3 -B tensor_homs.py
"""
import itertools
from fractions import Fraction

class Shape:
    def __init__(self, objs, arrows, cells, cells3=None):
        self.cells3 = cells3 or []            # list of (source word, pathA, pathB): paths are
                                              # lists of (2-cell name, offset, '+'/'-')
        self.objs = objs                      # list of names
        self.arrows = arrows                  # name -> (src, tgt)
        self.cells = cells                    # name -> (p, q), tuples of arrow names (bottom first)
    def paths(self, a, b, maxlen=6):
        out = []
        def go(cur, acc):
            if cur == b:
                out.append(tuple(acc))
            if len(acc) >= maxlen:
                return
            for n, (s, t) in self.arrows.items():
                if s == cur:
                    go(t, acc + [n])
        go(a, [])
        return out

# ---------------------------------------------------------------- trees and decorations
# tree: ('L',) input leaf, or (node, arity, [children])
def tree_nodes(T, p=()):
    if T[0] == 'L':
        return []
    out = [p]
    for i, c in enumerate(T[2]):
        out += tree_nodes(c, p + (i,))
    return out

def tree_leaves(T, p=()):
    if T[0] == 'L':
        return [p]
    return sum((tree_leaves(c, p + (i,)) for i, c in enumerate(T[2])), [])

def subt(T, p):
    for i in p:
        T = T[2][i]
    return T

def vertices(J, T, inlev, outlev):
    nodes = tree_nodes(T)
    leaves = tree_leaves(T)
    lev_in = dict(zip(leaves, inlev))
    # edges: every position except the root, plus the root's output edge (key ('out',))
    edges = [p for p in nodes + leaves if p != ()] + [('out',)]
    if T[0] == 'L':
        edges = [('out',)]
    res = []
    for levs in itertools.product(J.objs, repeat=len(nodes)):
        L = dict(zip(nodes, levs)); L.update({k: x for k, x in lev_in.items() if k != ()})
        def lo(e):
            if e == ('out',):
                return L[()] if () in L else inlev[0]
            return L[e]
        def hi(e):
            return outlev if e == ('out',) else L[e[:-1]]
        choices = [J.paths(lo(e), hi(e)) for e in edges]
        if any(not c for c in choices):
            continue
        for ch in itertools.product(*choices):
            res.append((levs, ch))
    return nodes, edges, res

def moves(J, T, nodes, edges, v):
    """list of (label, support, new vertex)."""
    levs, ch = v
    L = dict(zip(nodes, levs))
    E = {e: i for i, e in enumerate(edges)}
    out = []
    for ni, n in enumerate(nodes):
        oe = ('out',) if n == () else n
        c = ch[E[oe]]
        if not c:
            continue
        a = c[0]
        s, t = J.arrows[a]
        if L[n] != s:
            continue
        nch = list(ch)
        nch[E[oe]] = c[1:]
        kids = [n + (i,) for i in range(len(subt(T, n)[2]))]
        for k in kids:
            nch[E[k]] = ch[E[k]] + (a,)
        nlevs = list(levs); nlevs[ni] = t
        supp = {('node', n), ('bot', oe)} | {('top', k) for k in kids}
        out.append((('sq', n, a), supp, (tuple(nlevs), tuple(nch))))
    for e in edges:
        c = ch[E[e]]
        for jn, (p, q) in J.cells.items():
            for (src, dst, lab) in ((p, q, '+'), (q, p, '-')):
                for i in range(len(c) - len(src) + 1):
                    if c[i:i + len(src)] == src:
                        nch = list(ch); nch[E[e]] = c[:i] + dst + c[i + len(src):]
                        supp = {('pos', e, k) for k in range(i, i + len(src))}
                        if i == 0:
                            supp |= {('bot', e)}
                        out.append((('cell', e, jn, lab, i), supp, (levs, tuple(nch))))
    return out

def rank(rows, ncols, prime=None):
    M = [dict(r) for r in rows if r]
    r = 0
    piv = {}
    for row in M:
        row = {k: (Fraction(x) if prime is None else x % prime) for k, x in row.items()}
        row = {k: x for k, x in row.items() if x != 0}
        while row:
            k = min(row)
            if k in piv:
                prow = piv[k]
                f = row[k] / prow[k] if prime is None else row[k] * pow(prow[k], prime - 2, prime) % prime
                for kk, xx in prow.items():
                    nv = row.get(kk, 0) - f * xx
                    if prime is not None:
                        nv %= prime
                    if nv == 0:
                        row.pop(kk, None)
                    else:
                        row[kk] = nv
            else:
                piv[k] = row; r += 1; break
    return r

def analyse(J, T, inlev, outlev, threecells=True):
    nodes, edges, V = vertices(J, T, inlev, outlev)
    idx = {v: i for i, v in enumerate(V)}
    E1 = {}                                   # (v, label) -> (edge id, target)
    elist = []
    for v in V:
        for lab, supp, w in moves(J, T, nodes, edges, v):
            if lab[0] == 'cell' and lab[3] == '-':
                continue                      # keep one orientation of each cell application
            E1[(v, lab)] = len(elist)
            elist.append((idx[v], idx[w]))
    # also index reverse cell moves to their forward edge
    def edge_of(v, lab, w):
        if (v, lab) in E1:
            return E1[(v, lab)], 1
        if lab[0] == 'cell':
            lab2 = ('cell', lab[1], lab[2], '+', lab[4])
            if (w, lab2) in E1:
                return E1[(w, lab2)], -1
        raise KeyError
    faces = []
    # commuting squares
    for v in V:
        ms = moves(J, T, nodes, edges, v)
        for (l1, s1, w1), (l2, s2, w2) in itertools.combinations(ms, 2):
            if s1 & s2:
                continue
            for (l3, s3, x1) in moves(J, T, nodes, edges, w1):
                for (l4, s4, x2) in moves(J, T, nodes, edges, w2):
                    if x1 == x2 and same(l3, l2) and same(l4, l1):
                        e1, o1 = edge_of(v, l1, w1); e3, o3 = edge_of(w1, l3, x1)
                        e2, o2 = edge_of(v, l2, w2); e4, o4 = edge_of(w2, l4, x2)
                        faces.append({e1: o1, e3: o3, e2: -o2, e4: -o4})
    # 3-cells (f, j)
    for v in (V if threecells else []):
        levs, ch = v
        L = dict(zip(nodes, levs))
        Eix = {e: i for i, e in enumerate(edges)}
        for n in nodes:
            oe = ('out',) if n == () else n
            for jn, (p, q) in J.cells.items():
                c = ch[Eix[oe]]
                if c[:len(p)] != p or L[n] != J.arrows[p[0]][0]:
                    continue
                kids = [n + (i,) for i in range(len(subt(T, n)[2]))]
                bnd = {}
                def walk(start, seq):
                    cur = start
                    path = []
                    for want in seq:
                        for lab, supp, w in moves(J, T, nodes, edges, cur):
                            if want(lab, cur):
                                e, o = edge_of(cur, lab, w)
                                path.append((e, o)); cur = w; break
                        else:
                            return None, None
                    return path, cur
                isq = lambda a: (lambda lab, cur: lab[0] == 'sq' and lab[1] == n and lab[2] == a)
                def iscell(e, at_top, sign):
                    def f(lab, cur):
                        if lab[0] != 'cell' or lab[1] != e or lab[2] != jn or lab[3] != sign:
                            return False
                        c2 = cur[1][Eix[e]]
                        src = p if sign == '+' else q
                        return lab[4] == (len(c2) - len(src) if at_top else 0)
                    return f
                pathA, endA = walk(v, [iscell(oe, False, '+')] + [isq(a) for a in q])
                pathB, endB = walk(v, [isq(a) for a in p] + [iscell(k, True, '+') for k in kids])
                if pathA is None or pathB is None or endA != endB:
                    raise AssertionError(('3-cell boundary not closed', n, jn, v))
                for e, o in pathA:
                    bnd[e] = bnd.get(e, 0) + o
                for e, o in pathB:
                    bnd[e] = bnd.get(e, 0) - o
                faces.append({e: o for e, o in bnd.items() if o})
    for v in V:
        levs, ch = v
        for ei, e in enumerate(edges):
            c = ch[ei]
            for (w0, pA, pB) in J.cells3:
                for i in range(len(c) - len(w0) + 1):
                    if c[i:i + len(w0)] != w0:
                        continue
                    ends = []
                    bnd = {}
                    for path, sg in ((pA, 1), (pB, -1)):
                        cur = v
                        for (jn, off, d) in path:
                            for lab, supp, w in moves(J, T, nodes, edges, cur):
                                if lab[0] == 'cell' and lab[1] == e and lab[2] == jn and lab[3] == d and lab[4] == i + off:
                                    eid, o = edge_of(cur, lab, w)
                                    bnd[eid] = bnd.get(eid, 0) + sg * o
                                    cur = w
                                    break
                            else:
                                raise AssertionError(('3-cell path blocked', jn, off, d, cur))
                        ends.append(cur)
                    if ends[0] != ends[1]:
                        raise AssertionError('3-cell boundary not closed')
                    faces.append({k: x for k, x in bnd.items() if x})
    nV, nE = len(V), len(elist)
    d1 = [{a: -1, b: 1} if a != b else {} for (a, b) in elist]
    res = {}
    for pr in (None, 2, 3):
        r1 = rank(d1, nV, pr)
        r2 = rank(faces, nE, pr)
        res[pr] = (nV - r1, nE - r1 - r2)
    return nV, nE, len(faces), res

def same(a, b):
    if a[0] != b[0]:
        return False
    if a[0] == 'sq':
        return a[1:] == b[1:]
    return a[1:4] == b[1:4]                   # same edge, cell and direction (position may shift)

# ---------------------------------------------------------------- shapes
S = {}
S['[1]'] = Shape(['0', '1'], {'a': ('0', '1')}, {})
S['Lambda'] = Shape(['r', '0', '1'], {'a': ('r', '0'), 'b': ('r', '1')}, {})
S['V (cospan)'] = Shape(['0', 't', '1'], {'a': ('0', 't'), 'b': ('1', 't')}, {})
S['[2] with inv 2-cell'] = Shape(['0', '1', '2'], {'a': ('0', '1'), 'b': ('1', '2'), 'c': ('0', '2')},
                                 {'j': (('a', 'b'), ('c',))})
S['[1]x[1] with inv square'] = Shape(['00', '10', '01', '11'],
    {'h0': ('00', '10'), 'v1': ('10', '11'), 'v0': ('00', '01'), 'h1': ('01', '11')},
    {'q': (('h0', 'v1'), ('v0', 'h1'))})
S['parallel pair (not generated)'] = Shape(['0', '1'], {'a': ('0', '1'), 'b': ('0', '1')}, {})
S['parallel pair + inv 2-cell'] = Shape(['0', '1'], {'a': ('0', '1'), 'b': ('0', '1')}, {'j': (('a',), ('b',))})
S['parallel pair + two inv 2-cells'] = Shape(['0', '1'], {'a': ('0', '1'), 'b': ('0', '1')},
                                            {'j': (('a',), ('b',)), 'k': (('a',), ('b',))})

L = ('L',)
TREES = {
    'm(L,L)': ('m', 2, [L, L]),
    'm(m(L,L),L)': ('m', 2, [('m', 2, [L, L]), L]),
    'm(u,L)': ('m', 2, [('u', 0, []), L]),
    'g(m(L,L))': ('g', 1, [('m', 2, [L, L])]),
}

def top_bottom(J):
    # (input level, output level) pairs to test: every ordered pair of objects
    return [(a, b) for a in J.objs for b in J.objs]

def control():
    print('== control: without the 3-cells (f, j), H1 must be nonzero')
    for sn in ('[2] with inv 2-cell', '[1]x[1] with inv square'):
        J = S[sn]
        lo, hi = J.objs[0], J.objs[-1]
        for tn in ('m(L,L)', 'm(u,L)'):
            T = TREES[tn]
            print('  ', sn, tn, analyse(J, T, [lo] * len(tree_leaves(T)), hi, threecells=False)[3][None])

if __name__ == '__main__':
    control()
    for sn, J in S.items():
        print('==', sn)
        for tn, T in TREES.items():
            nl = len(tree_leaves(T))
            for a, b in top_bottom(J):
                if not J.paths(a, b):
                    continue
                nV, nE, nF, res = analyse(J, T, [a] * nl, b)
                pred = len(J.paths(a, b))   # π0 |J|(a, b) before 2-cells; refine below
                print(f'  {tn:14s} in {a} -> out {b}: V={nV} E={nE} F={nF}  (π0, H1) over Q,F2,F3 =',
                      res[None], res[2], res[3])
