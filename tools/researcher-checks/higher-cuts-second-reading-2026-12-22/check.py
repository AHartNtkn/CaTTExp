"""Finite tests for notes/reviews/groupoid-core-higher-cuts-second-reading-2026-12-22.md.

C is a finite poset, p a monotone map, X = N x C with shift i(n, c) = (n+1, p c), T = Q(X, i).
T is computed by gluing (union-find) on grades 0..M, independently of the formulas tested.
This tests grades, offsets and interleavings only. It says nothing about cells of dimension >= 2
or about lax squares.
"""
import itertools, random

class UF(dict):
    def find(s, a):
        s.setdefault(a, a)
        while s[a] != a: a = s[a]
        return a
    def join(s, a, b): s[s.find(a)] = s.find(b)

def classes(elems, shift, M):
    """Classes of N x elems under (n, e) ~ (n+1, shift e), truncated at grade M."""
    u = UF()
    for n in range(M + 1):
        for e in elems:
            u.find((n, e))
            if n < M: u.join((n, e), (n + 1, shift(e)))
    return u

rng = random.Random(1)
stats = dict(cases=0, noninjective=0, homs=0, arrows=0, spans=0, without_offsets_empty=0)
G = 3
for _ in range(400):
    k = rng.randint(1, 4)
    le = {(a, a) for a in range(k)} | {(a, b) for a in range(k) for b in range(a + 1, k) if rng.random() < .5}
    while True:
        new = {(a, c) for (a, b) in le for (b2, c) in le if b == b2} - le
        if not new: break
        le |= new
    p = [rng.randrange(k) for _ in range(k)]
    if any((p[a], p[b]) not in le for a, b in le): continue
    stats["cases"] += 1; stats["noninjective"] += len(set(p)) < k
    M = 2 * G + 2 * k + 2
    def it(n, c):
        for _ in range(n): c = p[c]
        return c
    ob = classes(range(k), lambda c: p[c], M)
    ar = classes(sorted(le), lambda f: (p[f[0]], p[f[1]]), M)
    q = lambda n, c: ob.find((n, c))
    ends = lambda root: (q(root[0], root[1][0]), q(root[0], root[1][1]))
    arrows = {ar.find(e) for e in list(ar)}
    # Theorem A, k = 1: classes of stage arrows are determined by their ends in T (T is again a poset)
    assert len({ends(a) for a in arrows}) == len(arrows)
    stats["arrows"] += len(arrows)
    T = {ends(a) for a in arrows}
    # Proposition 1: Hom_T(qx, qy) = colim_n Hom(i^{n+s} x, i^{n+r} y), grades r of x and s of y
    for r, s in itertools.product(range(G), repeat=2):
        for x, y in itertools.product(range(k), repeat=2):
            stage = any((it(n + s, x), it(n + r, y)) in le for n in range(M - r - s + 1))
            assert stage == ((q(r, x), q(s, y)) in T); stats["homs"] += 1
            if r != s and stage: stats["without_offsets_empty"] += 1   # i^n x and i^n y never share a grade
            for n in range(3):                                          # interleaving in Theorem A
                a, b, N = n + s, n + r, n + r + s
                assert it(N, it(a, x)) == it(n, it(N, it(s, x)))        # source of i^N f at n = 0, shifted by n
                assert q(r, x) == q(r + a, it(a, x)) and q(s, y) == q(s + b, it(b, y)) and r + a == s + b == N
    # Finite limits of arrows: composable pairs with a common middle point, a pull-back over T as in Theorem B
    span = [(f, g) for f in sorted(le) for g in sorted(le) if f[1] == g[1]]
    if span:
        sp = classes(span, lambda z: tuple((p[f[0]], p[f[1]]) for f in z), M)
        got = {sp.find(e) for e in list(sp)}
        img = {(ar.find((n, f)), ar.find((n, g))) for (n, (f, g)) in got}
        want = {(f, g) for f in arrows for g in arrows if ends(f)[1] == ends(g)[1]}
        assert len(got) == len(img) and img == want; stats["spans"] += len(want)
# d = 1 fails with independent grades: X = N, T a point, but (r, s) ~ (r+1, s+1) keeps r - s
u = UF()
for r in range(6):
    for s in range(6):
        u.find((r, s))
        if r < 5 and s < 5: u.join((r, s), (r + 1, s + 1))
assert len({u.find(e) for e in list(u)}) == 11
# Case 1's counterexample: T = {0 < 1}, X = Y = point, q = 0.  h_XT compares arrows out of q with points of T.
T = {(0, 0), (0, 1), (1, 1)}
assert all(sum(f == (0, z) for f in T) == 1 for z in (0, 1)) and (1, 0) not in T
# Decorated example behind the failure of (a): 0 < a1 < b1 < ... < oo.  Distinguished in the colimit: 0->a_j, b_j->oo, 0->oo.
# A distinguished arrow of [D^1, T] is a square with both sides distinguished.  Each square that uses the new arrow 0->oo
# must again have strings (through a_j, then b_j) of every length, so that the same closure rule produces it in Q([D^1, X]).
R = 6
pts = [('0', 0)] + [(c, j) for j in range(1, R + 1) for c in 'ab'] + [('z', 0)]
pos = {v: n for n, v in enumerate(pts)}
o, z = pts[0], pts[-1]
old = {(v, v) for v in pts} | {(o, ('a', j)) for j in range(1, R + 1)} | {(('b', j), z) for j in range(1, R + 1)}
new = old | {(o, z)}
count = 0
for (P, Q), (P1, Q1) in itertools.product(new, repeat=2):
    if pos[P] > pos[P1] or pos[Q] > pos[Q1] or (o, z) not in ((P, Q), (P1, Q1)): continue
    # square (P -> P1) => (Q -> Q1); choose at each a_j and each b_j an intermediate arrow of the poset
    def opts(c, j):
        out = []
        for u, v in itertools.product(pts, repeat=2):
            if pos[u] <= pos[v]:
                left, right = ((P, u) in old and (P1, v) in old), ((u, Q) in old and (v, Q1) in old)
                if (left if c == 'a' else right): out.append((u, v))
        return out
    def chain(seq, last):
        if not seq: return pos[last[0]] <= pos[Q] and pos[last[1]] <= pos[Q1]
        return any(pos[last[0]] <= pos[u] and pos[last[1]] <= pos[v] and chain(seq[1:], (u, v)) for u, v in opts(*seq[0]))
    for r in range(1, R + 1):
        assert chain([(c, j) for j in range(1, r + 1) for c in 'ab'], (P, P1)), (P, Q, P1, Q1, r)
    count += 1
stats["decorated_squares"] = count
print(stats)
