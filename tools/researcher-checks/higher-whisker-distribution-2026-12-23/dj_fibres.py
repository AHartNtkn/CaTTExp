"""Finite check for (D_j) (notes/higher-whisker-distribution.md, Theorem 3^D).

Model: two cuts j < k. Cut-j lists ('J') hold entries (names) and slots; a
single-slot cut-j list is a whisker (an action). Cut-k lists ('K') hold slots
only. Leaves are inputs; 'U' is an identity slot (E-1). Q^D identifies terms by
(A) at each cut, (U), and (D_j): a cut-j whisker distributes over a cut-k list.
Multi-slot cut-j lists below cut-k lists (interchange) are excluded.

For an operation w, D(w) is the category of trees of chartable vertices whose
composite is w, ordered by contraction (a vertex is chartable when its
composite is a cut-j list over cut-k lists of bare holes, or a cut-k list of
bare holes: a pasting chart). The script computes the reduced Z/2 homology of
the order complex of D(w). The control drops the generalized vertices (cut-j
lists with a cut-k list in a slot, other than single-slot whiskers), as in WD.

An identity slot belongs to the vertex it sits in (E-1); it is not an input.
Read as an input, [b ∘]_j(z *_k 1) has a disconnected fibre (26 trees,
reduced H_0 of rank 8), because (U) then cannot act inside a vertex.

Run: python3 dj_fibres.py [--check-bound]   (about 5 minutes)
"""
import itertools, sys, functools

# ---- raw terms -------------------------------------------------------------
# ('x', name) | ('U', entry) | ('J', items) items: ('e', b) or ('s', term)
# | ('K', (terms...))

def leaves(t):
    if t[0] in ('x', 'U'):
        return [t]
    if t[0] == 'J':
        return [l for it in t[1] if it[0] == 's' for l in leaves(it[1])]
    return [l for c in t[1] for l in leaves(c)]

# ---- canonical form in Q^D ---------------------------------------------------
# A canonical form is: ('x',n) | ('h',i) hole | ('J', items) with slots holding
# leaves or K-forms | ('K', leaves) where a K-leaf is (L, leaf, R), L,R tuples.

def kleaves(t, L=(), R=()):
    """Distribute into a cut-k context: list of (L, base, R)."""
    if t[0] in ('x', 'h'):
        return [(L, t, R)]
    if t[0] == 'U':
        return []                       # 1 *_k x = x; whiskered identity is identity
    if t[0] == 'K':
        return [l for c in t[1] for l in kleaves(c, L, R)]
    slots = [it for it in t[1] if it[0] == 's']
    assert len(slots) == 1, "multi-slot cut-j list below a cut-k list"
    i = t[1].index(slots[0])
    l = tuple(it[1] for it in t[1][:i]); r = tuple(it[1] for it in t[1][i+1:])
    return kleaves(slots[0][1], L + l, r + R)

def jitems(t):
    """Items of t read in a cut-j context (flattened)."""
    if t[0] in ('x', 'h'):
        return [('s', t)]
    if t[0] == 'U':
        return [('e', 'id_' + t[1])]
    if t[0] == 'J':
        return [x for it in t[1] for x in (jitems(it[1]) if it[0] == 's' else [it])]
    ls = kleaves(t)
    if not ls:
        return []
    if len(ls) == 1:
        L, b, R = ls[0]
        return [('e', e) for e in L] + [('s', b)] + [('e', e) for e in R]
    # factor the common outer whiskers into the cut-j list
    def common(seqs, rev):
        out = []
        for z in zip(*[s[::-1] if rev else s for s in seqs]):
            if len(set(z)) == 1: out.append(z[0])
            else: break
        return tuple(out[::-1]) if rev else tuple(out)
    cL = common([l[0] for l in ls], False); cR = common([l[2] for l in ls], True)
    inner = tuple((l[0][len(cL):], l[1], l[2][:len(l[2]) - len(cR)]) for l in ls)
    return [('e', e) for e in cL] + [('s', ('K', inner))] + [('e', e) for e in cR]

def canon(t):
    it = jitems(t)
    if len(it) == 1 and it[0][0] == 's':
        return it[0][1]
    return ('J', tuple(it))

def chartable(c, gen):
    """c: canonical form of a group, holes as ('h',i)."""
    def bareK(k):
        return k[0] == 'K' and all(L == () and R == () and b[0] == 'h' for L, b, R in k[1])
    if c[0] == 'K':
        return bareK(c)
    if c[0] != 'J':
        return False
    slots = [it[1] for it in c[1] if it[0] == 's']
    ks = [s for s in slots if s[0] == 'K']
    if not all(s[0] == 'h' or bareK(s) for s in slots):
        return False
    if ks and len(slots) > 1 and not gen:
        return False                    # a generalized vertex
    return True

# ---- enumeration of raw terms ------------------------------------------------

def ecount(t):
    """Number of entry occurrences in a raw term."""
    if t[0] in ('x', 'U'):
        return 0
    if t[0] == 'J':
        return sum(1 if it[0] == 'e' else ecount(it[1]) for it in t[1])
    return sum(ecount(c) for c in t[1])


def width(t):
    """Number of cut-k components t has after full distribution."""
    if t[0] == 'x':
        return 1
    if t[0] == 'U':
        return 0
    if t[0] == 'K':
        return sum(width(c) for c in t[1])
    slots = [it[1] for it in t[1] if it[0] == 's']
    return width(slots[0]) if len(slots) == 1 else 1


def bound(omega, seg):
    """Entry budget for the enumeration: (entries of the canonical form) x
    (number of leaves).  An entry can be copied by (D_j) at most once per
    leaf below it.  This bound is not proved; the script checks it against
    the unpruned enumeration on the cases where that one finishes
    (check_bound)."""
    return ecount(canon_raw(canon(omega))) * len(seg)


def canon_raw(c):
    """A canonical form as a raw term (K-leaves (L, b, R) become whiskers)."""
    if c[0] in ('x', 'h', 'U'):
        return c
    if c[0] == 'J':
        return ('J', tuple(it if it[0] == 'e' else ('s', canon_raw(it[1])) for it in c[1]))
    out = []
    for L, b0, R in c[1]:
        if L or R:
            out.append(('J', tuple([('e', e) for e in L] + [('s', b0)] + [('e', e) for e in R])))
        else:
            out.append(b0)
    return ('K', tuple(out))


def gen_terms(seg, ents, depth, budget=None):
    """Raw terms with leaves seg (in order); entries drawn from ents; at most
    budget entry occurrences (None: no bound)."""
    b = 10 ** 9 if budget is None else budget
    return _gen(tuple(seg), tuple(ents), depth, b)


@functools.lru_cache(maxsize=None)
def _gen(seg, ents, depth, budget):
    ents = list(ents)
    out = set()
    if len(seg) == 1:
        out.add(seg[0])
    if depth == 0:
        return frozenset(out)
    n = len(seg)
    for k in range(2, n + 1):
        for cuts in itertools.combinations(range(1, n), k - 1):
            parts = [seg[a:b] for a, b in zip((0,) + cuts, cuts + (n,))]
            subs = [_gen(p, tuple(ents), depth - 1, budget) for p in parts]
            for ch in itertools.product(*subs):
                e0 = sum(ecount(c) for c in ch)
                if e0 > budget:
                    continue
                if all(c[0] != 'J' or sum(1 for i in c[1] if i[0] == 's') == 1 for c in ch):
                    out.add(('K', tuple(ch)))
                for gaps in itertools.product([None] + ents, repeat=k + 1):
                    if e0 + sum(1 for g in gaps if g) > budget:
                        continue
                    items = []
                    for g, c in zip(gaps, ch + (None,)):
                        if g: items.append(('e', g))
                        if c is not None: items.append(('s', c))
                    out.add(('J', tuple(items)))
    for t in _gen(seg, tuple(ents), depth - 1, budget):
        for l, r in itertools.product([None] + ents, repeat=2):
            if (l or r) and ecount(t) + (l is not None) + (r is not None) <= budget:
                items = ([('e', l)] if l else []) + [('s', t)] + ([('e', r)] if r else [])
                out.add(('J', tuple(items)))
    return frozenset(out)

# ---- trees of vertices: partitions of raw nodes --------------------------------

def nodes(t, path=()):
    if t[0] in ('x', 'U'):
        return []
    res = [path]
    kids = [it[1] for it in t[1] if it[0] == 's'] if t[0] == 'J' else list(t[1])
    for i, c in enumerate(kids):
        res += nodes(c, path + (i,))
    return res

def kids(t):
    return [it[1] for it in t[1] if it[0] == 's'] if t[0] == 'J' else list(t[1])

def sub(t, p):
    for i in p: t = kids(t)[i]
    return t

def group_term(t, path, group, holes):
    """The raw subterm at path, cut at nodes not in group (holes)."""
    s = sub(t, path)
    if s[0] == 'U':
        return s                        # an identity slot belongs to its vertex (E-1)
    if s[0] == 'x':
        holes.append((path, s)); return ('h', len(holes) - 1)
    if path not in group:
        holes.append((path, s)); return ('h', len(holes) - 1)
    if s[0] == 'J':
        items, i = [], 0
        for it in s[1]:
            if it[0] == 'e': items.append(it)
            else: items.append(('s', group_term(t, path + (i,), group, holes))); i += 1
        return ('J', tuple(items))
    return ('K', tuple(group_term(t, path + (i,), group, holes) for i in range(len(s[1]))))

def quotient(t, part, gen):
    """part: list of groups (sets of paths), connected. Returns tree or None."""
    top = {p: g for g in part for p in g}
    def build(root):
        g = top[root]; holes = []
        gt = group_term(t, root, g, holes)
        try:
            c = canon(gt)
        except AssertionError:
            return None
        if not chartable(c, gen):
            return None
        ch = []
        for path, s in holes:
            if s[0] in ('x', 'U'):
                ch.append(s)
            else:
                b = build(path)
                if b is None: return None
                ch.append(b)
        return (c, tuple(ch))
    return build(())

def partitions(t):
    ns = nodes(t)
    parent = {p: p[:-1] for p in ns if p}
    # each node either joins its parent's group or starts a group
    for joins in itertools.product((0, 1), repeat=len(ns) - 1):
        grp = {(): {()}}
        rep = {(): ()}
        for p, j in zip([q for q in ns if q], joins):
            r = rep[parent[p]] if j else p
            rep[p] = r; grp.setdefault(r, set()).add(p)
        yield [frozenset(g) for g in grp.values()], joins

# ---- homology over Z/2 ---------------------------------------------------------

def reduced_homology(elems, less):
    up = {a: {b for b in elems if less(a, b)} for a in elems}
    chains = [[(a,) for a in elems]]
    while chains[-1]:
        nxt = [c + (b,) for c in chains[-1] for b in up[c[-1]]]
        chains.append(nxt)
    chains.pop()
    ranks = []
    for d in range(1, len(chains)):
        idx = {c: i for i, c in enumerate(chains[d - 1])}
        rows = []
        for c in chains[d]:
            v = 0
            for i in range(len(c)):
                v ^= 1 << idx[c[:i] + c[i + 1:]]
            rows.append(v)
        ranks.append(rank2(rows))
    dims = [len(c) for c in chains]
    betti = []
    for d in range(len(dims)):
        rin = ranks[d - 1] if d >= 1 else 0
        rout = ranks[d] if d < len(ranks) else 0
        betti.append(dims[d] - rin - rout)
    betti[0] -= 1
    return betti

def rank2(rows):
    piv = {}
    r = 0
    for v in rows:
        while v:
            h = v.bit_length() - 1
            if h in piv: v ^= piv[h]
            else: piv[h] = v; r += 1; break
    return r

def fibre(omega, seg, ents, depth, gen, prune=True):
    target = canon(omega)
    objs, pairs = set(), set()
    noU = all(l[0] != 'U' for l in seg)
    for t in gen_terms(seg, ents, depth, bound(omega, seg) if noU and prune else None):
        try:
            if canon(t) != target:
                continue
        except AssertionError:
            continue
        qs = {}
        for part, joins in partitions(t):
            q = quotient(t, part, gen)
            if q is not None:
                qs[joins] = q
        for a, qa in qs.items():
            objs.add(qa)
            for b, qb in qs.items():
                if a != b and all(x <= y for x, y in zip(a, b)):
                    pairs.add((qa, qb))
    objs = sorted(objs, key=repr)
    pr = {(a, b) for a, b in pairs if a != b}
    return objs, reduced_homology(objs, lambda a, b: (a, b) in pr)

CASES = [
    ("[∘ b ∘]_j(Z, W), Z, W 2-slot cut-k lists",
     ('J', (('s', ('K', (('x', 'z1'), ('x', 'z2')))), ('e', 'b'), ('s', ('K', (('x', 'w1'), ('x', 'w2')))))),
     [('x', 'z1'), ('x', 'z2'), ('x', 'w1'), ('x', 'w2')], ['b'], 3),
    ("[∘ b c ∘]_j(Z, W): two entries in one gap",
     ('J', (('s', ('K', (('x', 'z1'), ('x', 'z2')))), ('e', 'b'), ('e', 'c'), ('s', ('x', 'w')))),
     [('x', 'z1'), ('x', 'z2'), ('x', 'w')], ['b', 'c'], 3),
    ("[∘ b ∘]_j(Z, w), one neighbour an input",
     ('J', (('s', ('K', (('x', 'z1'), ('x', 'z2')))), ('e', 'b'), ('s', ('x', 'w')))),
     [('x', 'z1'), ('x', 'z2'), ('x', 'w')], ['b'], 3),
    ("[b ∘]_j(Z): one-sided whisker of a cut-k list",
     ('J', (('e', 'b'), ('s', ('K', (('x', 'z1'), ('x', 'z2')))))),
     [('x', 'z1'), ('x', 'z2')], ['b'], 3),
    ("[b ∘]_j(z *_k 1): identity slot in a whiskered cut-k list (E-1)",
     ('J', (('e', 'b'), ('s', ('K', (('x', 'z'), ('U', 'a')))))),
     [('x', 'z'), ('U', 'a')], ['b'], 3),
    ("[∘ b ∘]_j(Z, 1): identity slot as a neighbour (E-1)",
     ('J', (('s', ('K', (('x', 'z1'), ('x', 'z2')))), ('e', 'b'), ('s', ('U', 'a')))),
     [('x', 'z1'), ('x', 'z2'), ('U', 'a')], ['b'], 3),
    ("[∘ b ∘]_j(z *_k 1, W): identity slot inside a neighbour (E-1)",
     ('J', (('s', ('K', (('x', 'z'), ('U', 'a')))), ('e', 'b'), ('s', ('K', (('x', 'w1'), ('x', 'w2')))))),
     [('x', 'z'), ('U', 'a'), ('x', 'w1'), ('x', 'w2')], ['b'], 3),
]

def check_bound():
    """The entry budget against the unpruned enumeration."""
    for i in (0, 3):
        name, om, seg, ents, depth = CASES[i]
        for gen in (True, False):
            assert fibre(om, seg, ents, depth, gen) == fibre(om, seg, ents, depth, gen, prune=False), name
    print("entry budget: pruned fibres equal unpruned ones on cases 1 and 4")


if __name__ == "__main__":
    if "--check-bound" in sys.argv:
        check_bound()
    bad = 0
    for name, om, seg, ents, depth in CASES:
        for gen in (True, False):
            objs, h = fibre(om, seg, ents, depth, gen)
            ok = all(x == 0 for x in h)
            tag = "generalized vertices" if gen else "control, WD vertices only"
            print(f"{name} [{tag}]: {len(objs)} trees, reduced homology {h} -> {'contractible (homology)' if ok else 'NOT acyclic'}")
            if gen and not ok: bad += 1
    sys.exit(1 if bad else 0)
