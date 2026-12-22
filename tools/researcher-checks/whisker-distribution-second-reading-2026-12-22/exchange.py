"""Second reading of the wide {A, U, D₀} resolution: no exchange on real words.

Unrestricted A, U, D₀ steps (both directions, every position; U includes 1_{a*b} = 1_a * 1_b),
on globular CaTT words over small contexts with scalars, a loop and whiskers. Each atom occurrence
carries a token. BFS over each ≈-class within a size bound. A word reached twice with different
tokens on its top-dimensional occurrences means some loop of steps permutes occurrences, which is
what an exchange (Eckmann–Hilton) would produce. We also test the classic pairs directly.
Run: python3 -B exchange.py [start size] [bound]
"""
import sys
import loops
from prefixes import ctxs, words, Ctx

loops.allowed = lambda G, old, new, red: True        # every step, not only (P)-instances

def classes(G, md, S, bound):
    by = words(G, S, md)
    seen_cls = {}
    bad = []
    for s in by:
        for w in by[s]:
            if w in seen_cls:
                continue
            seen, b = loops.explore(G, w, bound, md)
            for x in seen:
                seen_cls.setdefault(x, w)
            bad += b
    return seen_cls, bad

v = lambda n: ('v', n)
if __name__ == '__main__':
    S = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    B = int(sys.argv[2]) if len(sys.argv) > 2 else 7
    for name, (G, md) in ctxs().items():
        cls, bad = classes(G, md, S, B)
        print(f'{name:8s}: words reached {len(cls)}, path-dependent occurrence maps {len(bad)}')
        for b in bad[:2]:
            print('    ', b[1], b[2], b[3])
    G, md = ctxs()['scalar2']
    pairs = {'a *0 b ~ b *0 a': (('c', 0, v('a'), v('b')), ('c', 0, v('b'), v('a'))),
             'a *1 b ~ b *1 a': (('c', 1, v('a'), v('b')), ('c', 1, v('b'), v('a'))),
             'a *0 b ~ a *1 b': (('c', 0, v('a'), v('b')), ('c', 1, v('a'), v('b')))}
    for n, (x, y) in pairs.items():
        seen, _ = loops.explore(G, x, B + 2, md)
        print(n, ':', y in seen, f'(class of the left side within size {B + 2}: {len(seen)} words)')

def extra_steps(rule):
    """Wrap loops.steps with an extra rule applied at every position. rule(u) -> list of new terms."""
    base = loops.steps
    def at(u):
        res = [(n, [()]) for n in rule(u)]
        if u[0] == 'c':
            for i in (0, 1):
                res += [(loops.rebuild(u, (i,), n), [(i,) + q for q in r]) for (n, r) in at(u[2 + i])]
        if u[0] == 'id':
            res += [(loops.rebuild(u, (0,), n), [(0,) + q for q in r]) for (n, r) in at(u[1])]
        return res
    def with_rule(G, TGc, t, p=()):
        out = base(G, TGc, t, p)
        if p == ():                   # top-level call only: base's own recursion re-enters here
            out += at(t)
        return out
    return base, with_rule

def ich(u):
    """Interchange (a *1 b) *0 (c *1 d) <-> (a *0 c) *1 (b *0 d), both directions."""
    res = []
    if u[0] == 'c' and u[1] == 0 and u[2][0] == 'c' and u[3][0] == 'c' and u[2][1] == 1 == u[3][1]:
        a, b, c, d = u[2][2], u[2][3], u[3][2], u[3][3]
        res.append(('c', 1, ('c', 0, a, c), ('c', 0, b, d)))
    if u[0] == 'c' and u[1] == 1 and u[2][0] == 'c' and u[3][0] == 'c' and u[2][1] == 0 == u[3][1]:
        a, c, b, d = u[2][2], u[2][3], u[3][2], u[3][3]
        res.append(('c', 0, ('c', 1, a, b), ('c', 1, c, d)))
    return res

def swap(u):
    """A deliberately false rule a *1 b <-> b *1 a on 2-cells, to show the occurrence test fires."""
    if u[0] == 'c' and u[1] == 1:
        return [('c', 1, u[3], u[2])]
    return []

SQUARE = Ctx([('x',), ('y',), ('z',), ('f', v('x'), v('y')), ('g', v('x'), v('y')),
              ('h', v('y'), v('z')), ('k', v('y'), v('z')), ('a', v('f'), v('g')), ('b', v('h'), v('k'))])

def control(B=11):
    """Controls showing the search is sensitive.
    1. In a square context, the two interchange sides (a*0 1_h)*1(1_g*0 b) and (1_f*0 b)*1(a*0 1_k)
       are unrelated by A/U/D0 but related once interchange is added.
    2. With the false swap rule the occurrence test reports a path-dependent map on a *1 a."""
    one = lambda t: ('id', t)
    X = ('c', 1, ('c', 0, v('a'), one(v('h'))), ('c', 0, one(v('g')), v('b')))
    Y = ('c', 1, ('c', 0, one(v('f')), v('b')), ('c', 0, v('a'), one(v('k'))))
    seen, bad = loops.explore(SQUARE, X, B, 2)
    print(f'square, A/U/D0 only:  X ~ Y: {Y in seen} ({len(seen)} words), path-dependent maps: {len(bad)}')
    base, w = extra_steps(ich)
    loops.steps = w
    seen, bad = loops.explore(SQUARE, X, B, 2)
    print(f'square, + interchange: X ~ Y: {Y in seen} ({len(seen)} words), path-dependent maps: {len(bad)}')
    loops.steps = base
    G, md = ctxs()['scalar2']
    base, w = extra_steps(swap)
    loops.steps = w
    seen, bad = loops.explore(G, ('c', 1, v('a'), v('a')), 7, md)
    print(f'scalar2, + false swap on a *1 a: path-dependent maps: {len(bad)}')
    loops.steps = base
    seen, bad = loops.explore(G, ('c', 1, v('a'), v('a')), 7, md)
    print(f'scalar2, A/U/D0 only on a *1 a:  path-dependent maps: {len(bad)}')

if __name__ == '__main__':
    control()
