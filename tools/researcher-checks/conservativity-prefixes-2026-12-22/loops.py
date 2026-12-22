"""Item 5 of §5'': along (P)-steps, is the induced map on occurrences path-independent?

Each atom occurrence of the start word gets a token. Steps carry tokens: A keeps them, U deletes
the tokens of a deleted identity and gives fresh copies (same tokens) to an inserted identity's
boundary, D0 duplicates the whiskering factor's tokens, and its reverse merges them (union).
A step is taken only when it is a (P)-instance: its redex nodes lie in the finest typable
prefix of the current word (the union of all typable prefixes, typable by Lemma U).
BFS over the component (size-bounded); a word reached twice with a different token labelling
of its occurrences means two step paths induce different occurrence maps (item 5 fails).

Run: python3 -B loops.py [start size] [bound]
"""
import sys
from collections import deque
from prefixes import Ctx, ctxs, words, prefixes, typable, nodes, sub

def strip(t):
    if t[0] == 'v':
        return ('v', t[1])
    if t[0] == 'id':
        return ('id', strip(t[1]))
    return ('c', t[1], strip(t[2]), strip(t[3]))

def tag(t, it):
    if t[0] == 'v':
        return ('v', t[1], frozenset([next(it)]))
    if t[0] == 'id':
        return ('id', tag(t[1], it))
    return ('c', t[1], tag(t[2], it), tag(t[3], it))

def labels(t, p=()):
    if t[0] == 'v':
        return [(p, t[1], t[2])]
    if t[0] == 'id':
        return labels(t[1], p + (0,))
    return labels(t[2], p + (0,)) + labels(t[3], p + (1,))

def top(G, t):
    """labels of the top-dimensional atom occurrences (dimension = the word's)."""
    d = G.dim(strip(t))
    return [(p, x, k) for (p, x, k) in labels(t) if G.dim(('v', x)) == d]

def union_tok(a, b):
    """merge two tokened terms with the same strip."""
    if a[0] == 'v':
        return ('v', a[1], a[2] | b[2])
    if a[0] == 'id':
        return ('id', union_tok(a[1], b[1]))
    return ('c', a[1], union_tok(a[2], b[2]), union_tok(a[3], b[3]))

class TG:
    """boundary of a tokened term: tokens carried along (boundary copies keep tokens)."""
    def __init__(self, G):
        self.G = G
    def dim(self, t):
        return self.G.dim(strip(t))
    def bd(self, t, side):
        if t[0] == 'v':
            b = self.G.ty[t[1]][side]
            return self._fresh(b)
        if t[0] == 'id':
            return t[1]
        k, a, b = t[1], t[2], t[3]
        n = self.dim(t)
        if k == n - 1:
            return self.bd(a if side == 0 else b, side)
        a2 = self.bd(a, side) if self.dim(a) == n else a
        b2 = self.bd(b, side) if self.dim(b) == n else b
        return ('c', k, a2, b2)
    def _fresh(self, b):
        # boundary of an atom: not an occurrence of the word, no tokens
        if b[0] == 'v':
            return ('v', b[1], frozenset())
        if b[0] == 'id':
            return ('id', self._fresh(b[1]))
        return ('c', b[1], self._fresh(b[2]), self._fresh(b[3]))
    def bdk(self, t, k, side):
        while self.dim(t) > k:
            t = self.bd(t, side)
        return t

def iter_id(t):
    j = 0
    while t[0] == 'id':
        t = t[1]; j += 1
    return j, t

def steps(G, TGc, t, p=()):
    """(new term, redex node paths in t) for every A/U/D0 step at every position, both directions."""
    out = []
    def put(new, red):
        out.append((new, [p + r for r in red]))
    s = strip(t)
    if t[0] == 'c':
        k, a, b = t[1], t[2], t[3]
        # A, both directions
        if a[0] == 'c' and a[1] == k:
            put(('c', k, a[2], ('c', k, a[3], b)), [(), (0,)])
        if b[0] == 'c' and b[1] == k:
            put(('c', k, ('c', k, a, b[2]), b[3]), [(), (1,)])
        # U, deleting an identity factor
        j, y = iter_id(a)
        if j >= 1 and G.dim(strip(y)) == k and G.dim(strip(a)) <= G.dim(strip(b)):
            put(b, [()] + [(0,) * i for i in range(1, j + 1)])
        j, y = iter_id(b)
        if j >= 1 and G.dim(strip(y)) == k and G.dim(strip(b)) <= G.dim(strip(a)):
            put(a, [()] + [(1,) + (0,) * (i - 1) for i in range(1, j + 1)])
        # D0 left whisker: h *k (a' *j b') -> (h *k a') *j (h *k b')
        h, x = a, b
        if x[0] == 'c' and x[1] > k and G.dim(strip(h)) <= x[1] and G.dim(strip(h)) < G.dim(strip(x)):
            new = ('c', x[1], ('c', k, h, x[2]), ('c', k, h, x[3]))
            if G.typed(strip(new)):
                put(new, [(), (1,)])
        x, h = a, b
        if x[0] == 'c' and x[1] > k and G.dim(strip(h)) <= x[1] and G.dim(strip(h)) < G.dim(strip(x)):
            new = ('c', x[1], ('c', k, x[2], h), ('c', k, x[3], h))
            if G.typed(strip(new)):
                put(new, [(), (0,)])
        # D0 reverse (merge)
        if a[0] == 'c' and b[0] == 'c' and a[1] == b[1] and a[1] < k:
            kk = a[1]
            if strip(a[2]) == strip(b[2]) and G.dim(strip(a[2])) <= k and G.dim(strip(a[2])) < G.dim(strip(a[3])):
                new = ('c', kk, union_tok(a[2], b[2]), ('c', k, a[3], b[3]))
                if G.typed(strip(new)):
                    put(new, [(), (0,), (1,)])
            if strip(a[3]) == strip(b[3]) and G.dim(strip(a[3])) <= k and G.dim(strip(a[3])) < G.dim(strip(a[2])):
                new = ('c', kk, ('c', k, a[2], b[2]), union_tok(a[3], b[3]))
                if G.typed(strip(new)):
                    put(new, [(), (0,), (1,)])
    if t[0] == 'id' and t[1][0] == 'c':
        u = t[1]
        new = ('c', u[1], ('id', u[2]), ('id', u[3]))
        if G.typed(strip(new)):
            put(new, [(), (0,)])
    if t[0] == 'c' and t[2][0] == 'id' and t[3][0] == 'id':
        new = ('id', ('c', t[1], t[2][1], t[3][1]))
        if G.typed(strip(new)):
            put(new, [(), (0,), (1,)])
    # U reverse: insert an identity factor next to x (x any subterm), j = 1 .. dim x - k
    dx = G.dim(s)
    for k in range(dx):
        for j in range(1, dx - k + 1):
            y0 = TGc.bdk(t, k, 0); y1 = TGc.bdk(t, k, 1)
            idl = y0
            for _ in range(j):
                idl = ('id', idl)
            idr = y1
            for _ in range(j):
                idr = ('id', idr)
            put(('c', k, idl, t), [])      # redex is the new pattern: checked on the new word
            put(('c', k, t, idr), [])
    # recurse
    if t[0] == 'id':
        for (n, r) in steps(G, TGc, t[1], p + (0,)):
            out.append((rebuild(t, (0,), n), r))
    elif t[0] == 'c':
        for i in (0, 1):
            for (n, r) in steps(G, TGc, t[2 + i], p + (i,)):
                out.append((rebuild(t, (i,), n), r))
    return out

def rebuild(t, path, new):
    if not path:
        return new
    i = path[0]
    if t[0] == 'id':
        return ('id', rebuild(t[1], path[1:], new))
    if i == 0:
        return ('c', t[1], rebuild(t[2], path[1:], new), t[3])
    return ('c', t[1], t[2], rebuild(t[3], path[1:], new))

def size(t):
    if t[0] == 'v':
        return 1
    if t[0] == 'id':
        return 1 + size(t[1])
    return 1 + size(t[2]) + size(t[3])

PM = {}
def pmax(G, w):
    key = (id(G), w)
    if key not in PM:
        T = [P for P in prefixes(w) if typable(G, w, P)]
        U = frozenset().union(*T) if T else frozenset()
        assert typable(G, w, U)
        PM[key] = U
    return PM[key]

def anc(p):
    return {p[:i] for i in range(len(p) + 1)}

def allowed(G, old, new, red):
    """(P)-instance test. For inserted units the pattern lives in the new word."""
    so, sn = strip(old), strip(new)
    if not red:
        # unit insertion: find the position where old and new differ, and test the reverse step
        return any(strip(m) == so and allowed(G, new, m, r) for (m, r) in steps(G, TG(G), new) if r)
    P = pmax(G, so)
    need = set().union(*[anc(r) for r in red])
    return need <= P

def explore(G, w0, bound, maxdim):
    it = iter(range(10 ** 9))
    t0 = tag(w0, it)
    seen = {strip(t0): t0}
    q = deque([t0])
    bad = []
    TGc = TG(G)
    while q:
        t = q.popleft()
        for (n, red) in steps(G, TGc, t):
            sn = strip(n)
            if size(sn) > bound or G.dim(sn) > maxdim + 1 or not G.typed(sn):
                continue
            if not allowed(G, t, n, red):
                continue
            if sn in seen:
                if top(G, seen[sn]) != top(G, n):
                    bad.append((strip(t0), sn, top(G, seen[sn]), top(G, n)))
                continue
            seen[sn] = n
            q.append(n)
    return seen, bad

def main():
    S = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    bound = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    nbad = 0; ncomp = 0; nwords = 0
    for name, (G, md) in ctxs().items():
        by = words(G, S, md)
        for s in by:
            for w in by[s]:
                seen, bad = explore(G, w, bound, md)
                ncomp += 1; nwords += len(seen)
                if bad:
                    nbad += 1
                    if nbad <= 5:
                        print(name, 'path-dependent occurrence map from', w)
                        print('   at', bad[0][1]); print('   ', bad[0][2]); print('   ', bad[0][3])
        print(name, 'done')
    print('start words', ncomp, 'words visited', nwords, 'start words with path dependence', nbad)

if __name__ == '__main__':
    main()
