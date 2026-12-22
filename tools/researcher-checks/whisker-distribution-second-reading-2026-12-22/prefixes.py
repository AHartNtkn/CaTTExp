"""Brute-force checks of conservativity-reduction.md §5'' (Lemmas T, U, CR, item 5) on small words.

Model: globular CaTT words. A term is ('v', name) | ('id', t) | ('c', k, a, b); ('c', k, a, b)
is a ∗_k b, a whiskering when the dimensions differ. Boundaries follow the usual globular rules.

Lemma T, ground truth: for a prefix P of a word w (a set of internal nodes closed under
ancestors), put a fresh disk at each leaf (child of a P-node outside P, or the root if P is
empty), impose the typing equations of the composition nodes of P, and unify. Unification
fails when it must equate a variable with a non-variable term. Otherwise the quotient is the
context; it must be a Batanin tree (`is_ps`). Criterion of Lemma T: at every composition node,
the k-boundary shapes (prefix exposures) of the two children agree.

Run: python3 -B prefixes.py
"""
import itertools, sys
from collections import deque

# ---------------------------------------------------------------- terms over a context
class Ctx:
    def __init__(self, cells):            # cells: list of (name, src, tgt) or (name,) for 0-cells
        self.ty = {}
        for c in cells:
            self.ty[c[0]] = None if len(c) == 1 else (c[1], c[2])

    def dim(self, t):
        if t[0] == 'v':
            ty = self.ty[t[1]]
            return 0 if ty is None else self.dim(ty[0]) + 1
        if t[0] == 'id':
            return self.dim(t[1]) + 1
        return max(self.dim(t[2]), self.dim(t[3]))

    def bd(self, t, side):                # side 0 source, 1 target
        if t[0] == 'v':
            return self.ty[t[1]][side]
        if t[0] == 'id':
            return t[1]
        k, a, b = t[1], t[2], t[3]
        n = self.dim(t)
        if k == n - 1:
            return self.bd(a if side == 0 else b, side)
        a2 = self.bd(a, side) if self.dim(a) == n else a
        b2 = self.bd(b, side) if self.dim(b) == n else b
        return ('c', k, a2, b2)

    def bdk(self, t, k, side):
        while self.dim(t) > k:
            t = self.bd(t, side)
        return t

    def typed(self, t):
        if t[0] == 'v':
            return True
        if t[0] == 'id':
            return self.typed(t[1])
        k, a, b = t[1], t[2], t[3]
        if not (self.typed(a) and self.typed(b)):
            return False
        if self.dim(a) < k + 1 or self.dim(b) < k + 1:
            return False
        return self.bdk(a, k, 1) == self.bdk(b, k, 0)


def size(t):
    if t[0] == 'v':
        return 1
    if t[0] == 'id':
        return 1 + size(t[1])
    return 1 + size(t[2]) + size(t[3])


def words(G, N, maxdim):
    by = {1: [('v', x) for x in G.ty]}
    for s in range(2, N + 1):
        out = []
        for t in by[s - 1]:
            if G.dim(t) < maxdim:
                out.append(('id', t))
        for s1 in range(1, s - 1):
            for a in by[s1]:
                for b in by[s - 1 - s1]:
                    for k in range(0, min(G.dim(a), G.dim(b))):
                        t = ('c', k, a, b)
                        if G.typed(t):
                            out.append(t)
        by[s] = out
    return by


# ---------------------------------------------------------------- positions
def nodes(t, p=()):
    """internal nodes (paths) of t."""
    if t[0] == 'v':
        return []
    out = [p]
    kids = [t[1]] if t[0] == 'id' else [t[2], t[3]]
    for i, c in enumerate(kids):
        out += nodes(c, p + (i,))
    return out


def sub(t, p):
    for i in p:
        t = t[1] if t[0] == 'id' else t[2 + i]
    return t


def prefixes(t):
    ns = nodes(t)
    res = [frozenset()]
    if not ns:
        return res
    # enumerate ancestor-closed subsets containing the root
    def rec(term, p):
        if term[0] == 'v':
            return [frozenset()]
        kids = [term[1]] if term[0] == 'id' else [term[2], term[3]]
        opts = []
        for i, c in enumerate(kids):
            o = [frozenset()] + [s for s in rec(c, p + (i,)) if s]
            opts.append(o)
        out = []
        for combo in itertools.product(*opts):
            out.append(frozenset({p}).union(*combo))
        return out
    return res + rec(t, ())


# ---------------------------------------------------------------- Lemma T criterion (shapes)
def shape(G, w, P, p, cache):
    """shape of the word part of w at p under P; leaves are ('X', dim)."""
    t = sub(w, p)
    if p not in P:
        return ('X', G.dim(t))
    if t[0] == 'id':
        return ('id', shape(G, w, P, p + (0,), cache))
    return ('c', t[1], shape(G, w, P, p + (0,), cache), shape(G, w, P, p + (1,), cache))


def sdim(s):
    if s[0] == 'X':
        return s[1]
    if s[0] == 'id':
        return sdim(s[1]) + 1
    return max(sdim(s[2]), sdim(s[3]))


def sbd(s, side):
    if s[0] == 'X':
        return ('X', s[1] - 1)
    if s[0] == 'id':
        return s[1]
    k, a, b = s[1], s[2], s[3]
    n = sdim(s)
    if k == n - 1:
        return sbd(a if side == 0 else b, side)
    a2 = sbd(a, side) if sdim(a) == n else a
    b2 = sbd(b, side) if sdim(b) == n else b
    return ('c', k, a2, b2)


def sbdk(s, k, side):
    while sdim(s) > k:
        s = sbd(s, side)
    return s


def criterion(G, w, P):
    for p in P:
        t = sub(w, p)
        if t[0] == 'c':
            k = t[1]
            l = shape(G, w, P, p + (0,), None)
            r = shape(G, w, P, p + (1,), None)
            if sbdk(l, k, 1) != sbdk(r, k, 0):
                return False
    return True


# ---------------------------------------------------------------- ground truth: unification + Batanin check
class UF:
    def __init__(self):
        self.par = {}
    def find(self, x):
        while self.par.get(x, x) != x:
            x = self.par[x]
        return x
    def union(self, a, b):
        a, b = self.find(a), self.find(b)
        if a != b:
            self.par[a] = b


def ground(G, w, P):
    """Return (Delta, wbar) or None. Delta: dict var -> (src, tgt) over representative vars."""
    cnt = itertools.count()
    vty = {}                               # fresh var -> None | (src term, tgt term)

    def disk(d):
        # returns a fresh top variable of dim d with a fresh globular boundary
        if d == 0:
            v = 'u%d' % next(cnt); vty[v] = None; return ('v', v)
        s = disk(d - 1)
        if d - 1 == 0:
            t = ('v', 'u%d' % next(cnt)); vty[t[1]] = None
        else:
            # target has the same boundary as s
            t = ('v', 'u%d' % next(cnt)); vty[t[1]] = vty[s[1]]
        v = 'u%d' % next(cnt); vty[v] = (s, t)
        return ('v', v)

    leafval = {}
    def build(p):
        t = sub(w, p)
        if p not in P:
            x = disk(G.dim(t))
            leafval[x[1]] = t
            return x
        if t[0] == 'id':
            return ('id', build(p + (0,)))
        return ('c', t[1], build(p + (0,)), build(p + (1,)))
    wbar = build(())
    D = Ctx([])
    D.ty = vty
    uf = UF()
    eqs = []
    def collect(t):
        if t[0] == 'c':
            collect(t[2]); collect(t[3])
            eqs.append((D.bdk(t[2], t[1], 1), D.bdk(t[3], t[1], 0)))
        elif t[0] == 'id':
            collect(t[1])
    collect(wbar)

    def unify(a, b):
        if a[0] == 'v' and b[0] == 'v':
            ra, rb = uf.find(a[1]), uf.find(b[1])
            if ra != rb:
                uf.union(ra, rb)
                ta, tb = vty[ra], vty[rb]
                if (ta is None) != (tb is None):
                    return False
                if ta is not None:
                    return unify(ta[0], tb[0]) and unify(ta[1], tb[1])
            return True
        if a[0] == 'v' or b[0] == 'v':
            return False                   # a variable against a written word
        if a[0] != b[0]:
            return False
        if a[0] == 'id':
            return unify(a[1], b[1])
        if a[1] != b[1]:
            return False
        return unify(a[2], b[2]) and unify(a[3], b[3])

    for (a, b) in eqs:
        if not unify(a, b):
            return None
    # quotient context
    def norm(t):
        if t[0] == 'v':
            return ('v', uf.find(t[1]))
        if t[0] == 'id':
            return ('id', norm(t[1]))
        return ('c', t[1], norm(t[2]), norm(t[3]))
    reps = {uf.find(v) for v in vty}
    Q = {}
    for r in reps:
        ty = vty[r]
        Q[r] = None if ty is None else (norm(ty[0]), norm(ty[1]))
    # consistency: all members of a class have the same normalised type (guaranteed by unify)
    return Q, norm(wbar)


def is_ps(Q):
    """Batanin-tree test for a finite globular set given by Q: var -> None | (('v',s),('v',t))."""
    for r, ty in Q.items():
        if ty is not None and (ty[0][0] != 'v' or ty[1][0] != 'v'):
            return False
    return ps_rec(set(Q), {r: (None if ty is None else (ty[0][1], ty[1][1])) for r, ty in Q.items()})


def ps_rec(cells, ty):
    def dim(c):
        d = 0
        while ty[c] is not None:
            c = ty[c][0]; d += 1
        return d
    zero = [c for c in cells if dim(c) == 0]
    one = [c for c in cells if dim(c) == 1]
    if not zero:
        return False
    # 0-cells must form a path x0 -> x1 -> ... with 1-cells only between consecutive
    succ = {}
    for e in one:
        s, t = ty[e]
        if s == t:
            return False
        succ.setdefault(s, set()).add(t)
    for s in succ:
        if len(succ[s]) != 1:
            return False
    indeg = {}
    for s in succ:
        for t in succ[s]:
            indeg[t] = indeg.get(t, 0) + 1
            if indeg[t] > 1:
                return False
    starts = [z for z in zero if indeg.get(z, 0) == 0]
    if len(starts) != 1:
        return False
    order = [starts[0]]
    while order[-1] in succ:
        nxt = next(iter(succ[order[-1]]))
        if nxt in order:
            return False
        order.append(nxt)
    if len(order) != len(zero):
        return False
    def zb(c):
        while dim(c) > 1:
            c = ty[c][0]
        return ty[c]
    for i in range(len(order) - 1):
        x, y = order[i], order[i + 1]
        H = {c for c in cells if dim(c) >= 1 and zb(c) == (x, y)}
        # shift down: 1-cells become 0-cells
        ty2 = {c: (None if dim(c) == 1 else ty[c]) for c in H}
        if not ps_rec(H, ty2):
            return False
    covered = sum(1 for c in cells if dim(c) >= 1)
    if covered != sum(len({c for c in cells if dim(c) >= 1 and zb(c) == (order[i], order[i + 1])})
                      for i in range(len(order) - 1)):
        return False
    return True


def typable(G, w, P):
    g = ground(G, w, P)
    return g is not None and is_ps(g[0])


# ---------------------------------------------------------------- contexts
def ctxs():
    Gs = {}
    Gs['loop'] = (Ctx([('x',), ('f', ('v', 'x'), ('v', 'x')), ('a', ('v', 'f'), ('v', 'f'))]), 2)
    Gs['scalar2'] = (Ctx([('x',), ('a', ('id', ('v', 'x')), ('id', ('v', 'x'))),
                          ('b', ('id', ('v', 'x')), ('id', ('v', 'x')))]), 2)
    Gs['whisk'] = (Ctx([('x',), ('y',), ('z',), ('f', ('v', 'x'), ('v', 'y')), ('g', ('v', 'x'), ('v', 'y')),
                        ('h', ('v', 'y'), ('v', 'z')), ('al', ('v', 'f'), ('v', 'g'))]), 2)
    Gs['scalar3'] = (Ctx([('X',), ('C',), ('f', ('v', 'X'), ('v', 'C')),
                          ('a', ('id', ('v', 'f')), ('id', ('v', 'f'))),
                          ('b', ('id', ('v', 'f')), ('id', ('v', 'f')))]), 3)
    return Gs


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    tot = {'words': 0, 'prefixes': 0, 'typable': 0}
    bad = []
    for name, (G, md) in ctxs().items():
        by = words(G, N, md)
        nw = 0
        for s in by:
            for w in by[s]:
                nw += 1
                Ps = prefixes(w)
                typ = {}
                for P in Ps:
                    gt = typable(G, w, P)
                    cr = criterion(G, w, P)
                    typ[P] = gt
                    tot['prefixes'] += 1
                    tot['typable'] += gt
                    if gt != cr:
                        bad.append(('T', name, w, sorted(P), gt, cr))
                T = [P for P in Ps if typ[P]]
                for P1, P2 in itertools.combinations(T, 2):
                    if not typ.get(P1 | P2, False):
                        bad.append(('U', name, w, sorted(P1), sorted(P2)))
        tot['words'] += nw
        print(name, 'words', nw)
    print(tot)
    print('failures', len(bad))
    for b in bad[:20]:
        print(b)


if __name__ == '__main__':
    main()
