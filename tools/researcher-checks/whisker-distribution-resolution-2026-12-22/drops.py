"""Finite check for the whisker-distribution resolution (S65).

Ref(h, p) is the poset of refinements of one presentation "h acting on the list p":
trees of pure actions, lists of one cut and mixed vertices with composite (h, p).
D(h, p) is the part in which some letter of h has passed below some piece of p.
The proof needs D(h, p) contractible.  This script computes the reduced homology
of its order complex over GF(2), and tests the facts used on the weight Phi.

Trees:  None                       an input
        ('A', word, child)         a pure action, word nonempty
        ('L', word, symbols)       a list; word is the joined action (may be empty);
                                   a symbol is 'e' (an entry) or ('s', subtree)
A letter is (side, index): left letters and right letters commute, so a word is a
pair (left tuple, right tuple).  p is a string over 's', 'e'.
"""
from itertools import combinations, product
import sys

E = ((), ())
mul = lambda a, b: (a[0] + b[0], a[1] + b[1])
ln = lambda a: len(a[0]) + len(a[1])


def splits(h):
    """All h = h1 h2."""
    for i in range(len(h[0]) + 1):
        for j in range(len(h[1]) + 1):
            yield (h[0][:i], h[1][:j]), (h[0][i:], h[1][j:])


def act(h, t):
    """Graft the pure action h (possibly trivial) on top of t."""
    return t if h == E else ('A', h, t)


def segments(n, syms):
    """Sets of disjoint segments that can be split off as nonunit child lists."""
    ok = [(i, j) for i in range(n) for j in range(i + 1, n + 1)
          if j - i >= 2 or syms[i] == 'e']
    ok = [s for s in ok if not (s == (0, n) and n >= 1)]
    out = []

    def go(k, last, cur):
        if cur:
            out.append(tuple(cur))
        for q in range(k, len(ok)):
            if ok[q][0] >= last:
                go(q + 1, ok[q][1], cur + [ok[q]])
    ok.sort()
    go(0, 0, [])
    return out


def vertex_refinements(t):
    """Refinements of the root vertex of t, children kept."""
    if t[0] == 'A':
        for a, b in splits(t[1]):
            if a != E and b != E:
                yield ('A', a, ('A', b, t[2]))
        return
    _, h, syms = t
    for a, b in splits(h):                       # a pure part on top
        if a != E:
            yield ('A', a, ('L', b, syms))
    for a, b in splits(h):                       # b passes below everything
        if b != E:
            yield ('L', a, tuple(s if s == 'e' else ('s', act(b, s[1])) for s in syms))
    for segs in segments(len(syms), syms):       # split the list, b passes the root piece
        for a, b in splits(h):
            new, k = [], 0
            for i, j in segs:
                new += [s if s == 'e' else ('s', act(b, s[1])) for s in syms[k:i]]
                new.append(('s', ('L', b, syms[i:j])))
                k = j
            new += [s if s == 'e' else ('s', act(b, s[1])) for s in syms[k:]]
            if len(new) >= 2:
                yield ('L', a, tuple(new))


def refinements(t):
    if t is None:
        return
    yield from vertex_refinements(t)
    if t[0] == 'A':
        for c in refinements(t[2]):
            yield ('A', t[1], c)
    else:
        for i, s in enumerate(t[2]):
            if s != 'e':
                for c in refinements(s[1]):
                    yield ('L', t[1], t[2][:i] + (('s', c),) + t[2][i + 1:])


def phi(t, above=0):
    if t is None:
        return 0
    n = above + ln(t[1])
    if t[0] == 'A':
        return phi(t[2], n)
    w = len(t[2]) - 1 + sum(s == 'e' for s in t[2])
    return w * n + sum(phi(s[1], n) for s in t[2] if s != 'e')


def poset(v):
    down, todo = {}, [v]
    while todo:
        t = todo.pop()
        if t in down:
            continue
        down[t] = set(refinements(t))
        todo += down[t]
    memo = {}

    def below(t):
        if t not in memo:
            memo[t] = set()
            for s in down[t]:
                memo[t] |= {s} | below(s)
        return memo[t]
    for t in down:
        assert t not in below(t)
        assert all(phi(s) <= phi(t) for s in down[t])
    return {t: below(t) for t in down}


def core(P):
    """Remove beat points (keeps the homotopy type)."""
    P = {t: set(b) for t, b in P.items()}
    up = {t: set() for t in P}
    for t, b in P.items():
        for s in b:
            up[s].add(t)
    todo = set(P)
    while todo:
        t = todo.pop()
        if t not in P:
            continue
        b, u = P[t], up[t]
        beat = any(len(P[s]) == len(b) - 1 for s in b) or any(len(up[s]) == len(u) - 1 for s in u)
        if beat and len(P) > 1:
            for s in b:
                up[s].discard(t)
            for s in u:
                P[s].discard(t)
            todo |= b | u
            del P[t], up[t]
    return P


def reduced_betti(P):
    chains = [[(t,) for t in P]]
    while chains[-1]:
        chains.append([(s,) + c for c in chains[-1] for s in P[c[0]]])
    chains.pop()
    prev, ranks = {(): 0}, []
    for cs in chains:
        piv, r = {}, 0
        for c in cs:
            x = 0
            for i in range(len(c)):
                x ^= 1 << prev[c[:i] + c[i + 1:]]
            while x:
                b = x.bit_length()
                if b not in piv:
                    piv[b] = x
                    r += 1
                    break
                x ^= piv[b]
        ranks.append(r)
        prev = {c: i for i, c in enumerate(cs)}
    dims = [len(c) for c in chains]
    ranks.append(0)
    return [dims[i] - ranks[i] - ranks[i + 1] for i in range(len(dims))]


def main(limit):
    cases = 0
    print("left right list      |Ref|   |D|  core  D")
    for size in range(1, 5):
        for syms in product('se', repeat=size):
            if syms == ('s',):
                continue
            for l, r in ((1, 0), (2, 0), (1, 1), (3, 0), (2, 1)):
                if (l + r) * size > limit:
                    continue
                h = (tuple(range(l)), tuple(range(r)))
                v = ('L', h, tuple('e' if s == 'e' else ('s', None) for s in syms))
                P = poset(v)
                top = phi(v)
                D = {t for t in P if phi(t) < top}
                PD = {t: P[t] & D for t in D}
                C = core(PD)
                ok = len(C) == 1 or not any(reduced_betti(C))
                print(f"{l:4} {r:5} {''.join(syms):8} {len(P):6} {len(D):5} {len(C):5}  "
                      f"{'contractible (one point core)' if len(C) == 1 else 'acyclic mod 2' if ok else 'NOT acyclic'}")
                assert ok
                cases += 1
    print(cases, "cases, all pass")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 6)
