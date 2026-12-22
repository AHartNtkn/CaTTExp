"""Brute force for Theorem 3 of notes/whisker-distribution-resolution.md, in degree q = 0.

For an operation w of Q = P x| Act (formal labels, one-sided actions, lists at cuts 1 and 2,
constants (a) shared by all cuts) build the whole category D(w) of trees of presentations
over w, with the morphisms of §2 (contract connected subtrees S into a vertex v with S in
Ref(v)), and test that its nerve is contractible: first by removing beat points, and if
that stops, by GF(2) homology of the order complex.

Trees. A vertex is ('V', h, cut, p, kids): h a tuple of letters (outer first), p a tuple of
symbols, 'S' a slot or an entry (word, base) meaning word . base; cut 0 marks the shared
constant (a); kids has one entry per slot. A pure vertex has cut = p = None and one kid.
'I' is an input. Run: python3 -B trees.py
"""
import itertools, random, sys
from collections import deque

I = ('I',)

def V(h, cut, p, kids):
    return ('V', tuple(h), cut, tuple(p) if p is not None else None, tuple(kids))

def pure(h, kid):
    return V(h, None, None, (kid,))

def is_pure(t):
    return t != I and t[3] is None

def is_list(t):
    return t != I and t[3] is not None and not t[1]

def slots(p):
    return sum(1 for s in p if s == 'S')

def push(k, p):
    return tuple(s if s == 'S' else (tuple(k) + s[0], s[1]) for s in p)

def cut_of(cut, p):
    return 0 if (slots(p) == 0 and len(p) == 1) else cut

# ---------------------------------------------------------------- normal forms
def act(h, t):
    if not h:
        return t
    if t == I:
        return pure(h, I)
    if is_pure(t):                       # normal: pure only directly above an input
        return pure(tuple(h) + t[1], t[4][0])
    return V((), t[2], push(h, t[3]), [act(h, c) for c in t[4]])

def norm(t):
    if t == I:
        return I
    _, h, cut, p, kids = t
    if p is None:
        return act(h, norm(kids[0]))
    kids = [norm(c) for c in kids]
    if h:
        return act(h, norm(V((), cut, p, kids)))
    np_, nk, i = [], [], 0
    for s in p:
        if s == 'S':
            c = kids[i]; i += 1
            if is_list(c) and (c[2] == cut or c[2] == 0):
                np_.extend(c[3]); nk.extend(c[4])
            else:
                np_.append('S'); nk.append(c)
        else:
            np_.append(s)
    return V((), cut_of(cut, np_) if cut != 0 else cut_of(cut, np_), np_, nk)

# ---------------------------------------------------------------- local moves
def positions(t, path=()):
    if t == I:
        return
    yield path, t
    for i, c in enumerate(t[4]):
        yield from positions(c, path + (i,))

def replace(t, path, new):
    if not path:
        return new
    kids = list(t[4]); kids[path[0]] = replace(kids[path[0]], path[1:], new)
    return V(t[1], t[2], t[3], kids)

def local(u):
    """Trees obtained from the vertex u by one NF-preserving local move, both directions."""
    out = []
    _, h, cut, p, kids = u
    if p is not None and h:                                     # M1: mixed -> pure over list
        out.append(pure(h, V((), cut, p, kids)))
    if p is None:
        c = kids[0]
        if len(h) >= 2:                                         # M2: split a pure vertex
            for j in range(1, len(h)):
                out.append(pure(h[:j], pure(h[j:], c)))
        if c != I and is_pure(c):                               # M2 back
            out.append(pure(h + c[1], c[4][0]))
        if c != I and c[3] is not None:                         # M1 back: pure over list/mixed
            out.append(V(h + c[1], c[2], c[3], c[4]))
            if not c[1]:                                        # M3: push h through a list
                out.append(V((), c[2], push(h, c[3]), [pure(h, k) for k in c[4]]))
    if p is not None and not h:
        # M3 back: pull a common prefix k out of the entries and the kids' pure vertices
        ent = [s for s in p if s != 'S']
        if (ent or kids) and all(k != I and is_pure(k) for k in kids):
            words = [s[0] for s in ent] + [k[1] for k in kids]
            m = min(len(w) for w in words)
            for j in range(1, m + 1):
                k0 = words[0][:j]
                if all(w[:j] == k0 for w in words):
                    np_ = tuple(s if s == 'S' else (s[0][j:], s[1]) for s in p)
                    nk = [k[4][0] if len(k[1]) == j else pure(k[1][j:], k[4][0]) for k in kids]
                    out.append(pure(k0, V((), cut_of(cut, np_) if cut else 0, np_, nk)))
        # M4: splice a child list of the same cut or a shared constant
        i = 0
        for a, s in enumerate(p):
            if s == 'S':
                c = kids[i]
                if c != I and is_list(c) and (c[2] == cut or c[2] == 0):
                    np_ = p[:a] + c[3] + p[a + 1:]
                    nk = kids[:i] + c[4] + kids[i + 1:]
                    out.append(V((), cut_of(cut, np_), np_, nk))
                i += 1
        # M4 back: cut out a contiguous piece
        if cut != 0:
            for a in range(len(p)):
                for b in range(a + 1, len(p) + 1):
                    piece = p[a:b]; rest = p[:a] + ('S',) + p[b:]
                    if piece == ('S',) or rest == ('S',):
                        continue
                    i0 = slots(p[:a]); n = slots(piece)
                    child = V((), cut_of(cut, piece), piece, kids[i0:i0 + n])
                    out.append(V((), cut, rest, kids[:i0] + (child,) + kids[i0 + n:]))
    return out

CAP = 9000

def category(w):
    seen = {w}; q = deque([w])
    while q:
        if len(seen) > CAP:
            return None
        t = q.popleft()
        for path, u in positions(t):
            for n in local(u):
                t2 = replace(t, path, n)
                assert norm(t2) == w, (t, t2)
                if t2 not in seen:
                    seen.add(t2); q.append(t2)
    return seen

# ---------------------------------------------------------------- Ref(v) and contractions
def subtrees(t):
    """Connected vertex sets containing the root of t: (shape with holes, list of hole subtrees)."""
    if t == I:
        return
    choices = []
    for c in t[4]:
        opts = [('hole', c)]
        if c != I:
            opts += [('in', s) for s in subtrees(c)]
        choices.append(opts)
    for pick in itertools.product(*choices):
        kids, holes = [], []
        for kind, x in pick:
            if kind == 'hole':
                kids.append(('H',)); holes.append(x)
            else:
                kids.append(x[0]); holes.extend(x[1])
        yield V(t[1], t[2], t[3], kids), holes

def strip_check(S, h, W=()):
    """If S is in Ref of an action h: (list of stripped pieces spliced as a word, cut set), else None."""
    if S == ('H',) or S == I:
        return ((('S',), set())) if tuple(W) == tuple(h) else None
    _, hu, cut, p, kids = S
    W2 = tuple(W) + hu
    if tuple(h)[:len(W2)] != W2:
        return None
    if p is None:
        return strip_check(kids[0], h, W2)
    k = tuple(h)[len(W2):]
    word, cuts, i = [], ({cut} if cut else set()), 0
    for s in p:
        if s == 'S':
            r = strip_check(kids[i], h, W2); i += 1
            if r is None:
                return None
            word.extend(r[0]); cuts |= r[1]
        else:
            if s[0][:len(k)] != k:
                return None
            word.append((s[0][len(k):], s[1]))
    return tuple(word), cuts

def letters_cands(S, W=()):
    """Candidate actions h for S: the letters above an input, or W + a prefix of an entry word."""
    out = set()
    if S == ('H',) or S == I:
        out.add(tuple(W)); return out
    _, hu, cut, p, kids = S
    W2 = tuple(W) + hu
    if p is None:
        return letters_cands(kids[0], W2)
    i = 0
    for s in p:
        if s == 'S':
            out |= letters_cands(kids[i], W2); i += 1
        else:
            for j in range(len(s[0]) + 1):
                out.add(W2 + s[0][:j])
    out.add(W2)
    return out

EDGES_ONLY = False      # control: contract only subtrees of two vertices

def nverts(S):
    if S == ('H',) or S == I:
        return 0
    return 1 + sum(nverts(k) for k in S[4])

def contractions(t):
    out = set()
    for path, u in positions(t):
        for S, holes in subtrees(u):
            if EDGES_ONLY and nverts(S) > 2:
                continue
            if S == u and all(k == ('H',) or k == I for k in u[4]):
                single = True
            else:
                single = False
            for h in letters_cands(S):
                r = strip_check(S, h)
                if r is None:
                    continue
                word, cuts = r
                if len(cuts) > 1:
                    continue
                if word == ('S',):
                    if not h:
                        continue
                    v = pure(h, holes[0])
                else:
                    cut = cut_of(min(cuts) if cuts else 0, word)
                    if cut != 0 and not cuts:
                        cut = 0
                    v = V(h, cut, word, holes)
                if v != u:
                    out.add(replace(t, path, v))
    return out

# ---------------------------------------------------------------- contractibility
def order(objs):
    up = {t: set() for t in objs}
    for t in objs:
        for t2 in contractions(t):
            assert t2 in objs, ('contraction leaves the category', t, t2)
            up[t].add(t2)
    # transitive closure
    gt = {}
    def above(t):
        if t in gt:
            return gt[t]
        s = set()
        for x in up[t]:
            s.add(x); s |= above(x)
        gt[t] = s
        return s
    for t in objs:
        above(t)
    for t in objs:
        assert t not in gt[t], 'cycle'
    return gt

def core(objs, gt):
    alive = set(objs)
    lt = {t: set() for t in objs}
    for t in objs:
        for x in gt[t]:
            lt[x].add(t)
    changed = True
    while changed and len(alive) > 1:
        changed = False
        for x in list(alive):
            U = gt[x] & alive
            if U:
                m = [y for y in U if U <= gt[y] | {y}]
                if m:
                    alive.discard(x); changed = True; continue
            D = lt[x] & alive
            if D:
                m = [y for y in D if D <= lt[y] | {y}]
                if m:
                    alive.discard(x); changed = True
    return alive

def homology_gf2(objs, gt, maxdim=6):
    objs = list(objs)
    chains = [[(x,) for x in objs]]
    for d in range(1, maxdim + 1):
        nxt = [c + (y,) for c in chains[-1] for y in gt[c[-1]]]
        if not nxt:
            break
        chains.append(nxt)
    def rank(rows):
        piv = {}; r = 0
        for v in rows:
            while v:
                hb = v.bit_length() - 1
                if hb in piv:
                    v ^= piv[hb]
                else:
                    piv[hb] = v; r += 1; break
        return r
    idx = [{c: i for i, c in enumerate(ch)} for ch in chains]
    ranks = [0]
    for d in range(1, len(chains)):
        rows = []
        for c in chains[d]:
            v = 0
            for i in range(len(c)):
                v ^= 1 << idx[d - 1][c[:i] + c[i + 1:]]
            rows.append(v)
        ranks.append(rank(rows))
    ranks.append(0)
    betti = [len(chains[d]) - ranks[d] - ranks[d + 1] for d in range(len(chains))]
    betti[0] -= 1
    return betti

# ---------------------------------------------------------------- cases
def e(word, b):
    return (tuple(word), b)

def run(name, t):
    w = norm(t)
    objs = category(w)
    if objs is None:
        print(f'{name:38s} skipped: more than {CAP} trees', flush=True)
        return True
    gt = order(objs)
    tops = [x for x in objs if not gt[x]]
    c = core(objs, gt)
    res = 'point' if len(c) == 1 else None
    if res is None:
        b = homology_gf2(c, {x: gt[x] & c for x in c})
        res = f'core {len(c)}, reduced GF(2) Betti {b}'
    print(f'{name:38s} objects {len(objs):5d}  maximal {len(tops):2d}  -> {res}', flush=True)
    return len(c) == 1

def random_tree(rng, depth=2, cuts=(1, 2)):
    h = tuple(rng.choice('fg') for _ in range(rng.choice([0, 0, 1, 2])))
    if depth == 0 or rng.random() < 0.3:
        if rng.random() < 0.5:
            return I if not h else pure(h, I)
        b = rng.choice('abc')
        return V(h, 0, (e('', b),), ())
    cut = rng.choice(cuts)
    n = rng.choice([1, 2])
    p = []
    for j in range(n):
        if rng.random() < 0.6:
            p.append(e(rng.choice(['', 'f']), rng.choice('abc')))
        p.append('S')
    if rng.random() < 0.5:
        p.append(e(rng.choice(['', 'f']), rng.choice('xy')))
    if p == ['S']:                      # a unit is not a vertex
        p = [e('', 'a'), 'S']
    kids = [random_tree(rng, depth - 1, cuts) for _ in range(n)]
    return V(h, cut, p, kids)

if __name__ == '__main__':
    A = e('', 'a'); B = e('', 'b'); C = e('', 'c'); D = e('', 'd')
    cases = {
        'f o [a S b] (cut 1)': V('f', 1, (A, 'S', B), [I]),
        'f o [a S b]_1 o [c S d]_2': V('f', 1, (A, 'S', B), [V((), 2, (C, 'S', D), [I])]),
        'fg o [a S]_1 o [S c]_2': V('fg', 1, (A, 'S'), [V((), 2, ('S', C), [I])]),
        '[S S]_1 o (f o [a S]_2, f)': V((), 1, ('S', 'S'), [V('f', 2, (A, 'S'), [I]), pure('f', I)]),
        'f o [S S]_1 o ([a S]_2, [S b]_2)': V('f', 1, ('S', 'S'), [V((), 2, (A, 'S'), [I]), V((), 2, ('S', B), [I])]),
        'f o [S a S]_1 o (g o I, [S]_2...)': V('f', 1, ('S', A, 'S'), [pure('g', I), V('g', 2, (B, 'S'), [I])]),
        'fg o [a S b S]_1': V('fg', 1, (A, 'S', B, 'S'), [I, I]),
        'f o g o [a S]_1 o f o [S b]_2': V('f', 1, ('S',), []) if False else pure('f', V('g', 1, (A, 'S'), [V('f', 2, ('S', B), [I])])),
        'const fg.a': V('fg', 0, (A,), []),
        'f o [S S]_1 o ((a), g o (b))': V('f', 1, ('S', 'S'), [V((), 0, (A,), []), V('g', 0, (B,), [])]),
    }
    ok = all([run(n, t) for n, t in cases.items()]) if '--control' not in sys.argv else True
    if '--control' in sys.argv:
        EDGES_ONLY = True
        for n, t in cases.items():
            run('control ' + n, t)
        sys.exit(0)
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    n_rand = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    for i in range(n_rand):
        t = random_tree(rng)
        if t == I or is_pure(t) and t[4][0] == I:
            continue
        ok &= run(f'random {i}', t)
    print('all contractible' if ok else 'NOT ALL CONTRACTIBLE')
