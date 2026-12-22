#!/usr/bin/env python3
"""Finite checks for notes/reviews/lax-cotensor-pushouts-gluing-check-2026-12-22.md.

For each loop-free Steiner complex M below, and r = 1, 2 (D^1 -> D^0, D^2 -> D^1):
  1. D^r (x) M is unital and loop-free, for r <= 3, also after a second interval;
  2. for every atom z, doubling the last atom t (x) z of its closure (t the top of
     D^(r-1)) keeps the closure unital and loop-free;
  3. the atom table of e_r (x) z, projected by the collapse with the two copies kept
     apart, is the pair of copies in the row below the top and the common atom faces
     in every lower row.
M includes the 8-label complex of the loop-free tensor answer, which is loop-free and
not strongly loop-free. This checks chains only, not derivations.
"""
from collections import Counter


class Cx:
    def __init__(self, deg, d):
        self.deg, self.d = deg, d

    def bd(self, chain):
        out = Counter()
        for g, c in chain.items():
            for h, e in self.d[g].items():
                out[h] += c * e
        return {h: c for h, c in out.items() if c}

    def table(self, b):
        n = self.deg[b]
        rows = {n: ({b: 1}, {b: 1})}
        for i in range(n, 0, -1):
            neg = {h: -c for h, c in self.bd(rows[i][0]).items() if c < 0}
            pos = {h: c for h, c in self.bd(rows[i][1]).items() if c > 0}
            rows[i - 1] = (neg, pos)
        return rows

    def closure(self, b):
        seen, todo = {b}, [b]
        while todo:
            for row in self.table(todo.pop()).values():
                for side in row:
                    for h in side:
                        if h not in seen:
                            seen.add(h)
                            todo.append(h)
        return Cx({g: self.deg[g] for g in seen}, {g: self.d[g] for g in seen})


def unital(K):
    return all(sum(s.values()) == 1 for b in K.deg for s in K.table(b)[0])


def acyclic(nodes, edges):
    indeg = {n: 0 for n in nodes}
    for a in nodes:
        for b in edges[a]:
            indeg[b] += 1
    todo, seen = [n for n in nodes if not indeg[n]], 0
    while todo:
        a = todo.pop()
        seen += 1
        for b in edges[a]:
            indeg[b] -= 1
            if not indeg[b]:
                todo.append(b)
    return seen == len(nodes)


def loop_free(K):
    T = {b: K.table(b) for b in K.deg}
    for i in range(max(K.deg.values())):
        ns = [b for b in K.deg if K.deg[b] > i]
        e = {a: [b for b in ns if set(T[a][i][1]) & set(T[b][i][0])] for a in ns}
        if not acyclic(ns, e):
            return False
    return True


def strong(K):
    e = {b: set() for b in K.deg}
    for b in K.deg:
        for h, c in K.d[b].items():
            if c < 0:
                e[h].add(b)
            else:
                e[b].add(h)
    return acyclic(list(K.deg), e)


def tensor(K, L):
    deg, d = {}, {}
    for a in K.deg:
        for b in L.deg:
            deg[a, b] = K.deg[a] + L.deg[b]
            r = {(h, b): c for h, c in K.d[a].items()}
            for h, c in L.d[b].items():
                r[a, h] = c * (-1) ** K.deg[a]
            d[a, b] = r
    return Cx(deg, d)


def globe(n):
    deg = {('e', n): n}
    d = {}
    for j in range(n):
        for s in '-+':
            deg[s, j] = j
    for g, m in deg.items():
        d[g] = {('+', m - 1): 1, ('-', m - 1): -1} if m else {}
    return Cx(deg, d)


def oriental(n):
    from itertools import combinations
    deg, d = {}, {}
    for k in range(n + 1):
        for s in combinations(range(n + 1), k + 1):
            deg[s] = k
            d[s] = {s[:i] + s[i + 1:]: (-1) ** i for i in range(k + 1)} if k else {}
    return Cx(deg, d)


def eight():
    deg = dict(x=0, y=0, z=0, a=1, c=1, b=1, d=1, A=2)
    d = dict(x={}, y={}, z={}, a={'y': 1, 'x': -1}, c={'y': 1, 'x': -1},
             b={'z': 1, 'y': -1}, d={'z': 1, 'y': -1},
             A={'c': 1, 'd': 1, 'a': -1, 'b': -1})
    return Cx(deg, d)


def double(K, z):
    deg = {(g, 0): m for g, m in K.deg.items()}
    d = {(g, 0): {(h, 0): c for h, c in K.d[g].items()} for g in K.deg}
    deg[z, 1] = K.deg[z]
    d[z, 1] = dict(d[z, 0])
    return Cx(deg, d)


def main():
    I = globe(1)
    shapes = {'D0': globe(0), 'D1': I, 'D2': globe(2), 'D3': globe(3),
              'O2': oriental(2), 'O3': oriental(3), 'O4': oriental(4),
              'I^2': tensor(I, I), 'I^3': tensor(I, tensor(I, I)),
              'I*D2': tensor(I, globe(2)), 'K8': eight()}
    shapes['K8*I'] = tensor(eight(), I)
    assert loop_free(shapes['K8']) and not strong(shapes['K8'])
    assert not loop_free(tensor(eight(), eight()))       # the known failure is seen
    pairs = 0
    for name, M in shapes.items():
        assert unital(M) and loop_free(M), name
        for r in (1, 2, 3):
            P = tensor(globe(r), M)
            assert unital(P) and loop_free(P), (name, r)
        P = tensor(I, tensor(I, M))
        assert unital(P) and loop_free(P), name
        for r in (1, 2):
            G, H = globe(r), globe(r - 1)
            t = ('e', r - 1)
            P, Q = tensor(G, M), tensor(H, M)
            for z in M.deg:
                S = double(Q.closure((t, z)), (t, z))
                assert unital(S) and loop_free(S), (name, r, z)

                def proj(chain):
                    out = Counter()
                    for (g, m), c in chain.items():
                        if g == ('e', r):
                            continue                    # comparison: goes to an identity
                        if g[1] == r - 1:               # one of the two parallel poles
                            out[(t, m), int(g[0] == '+' and m == z)] += c
                        else:
                            out[(g, m), 0] += c
                    return dict(out)
                T, k = P.table((('e', r), z)), Q.deg[t, z]
                T0, T1 = S.table(((t, z), 0)), S.table(((t, z), 1))
                tops = {tuple(proj(T[k][s])) for s in (0, 1)}
                assert tops == {(((t, z), 0),), (((t, z), 1),)}, (name, r, z, tops)
                for i in range(k):
                    assert tuple(map(proj, T[i])) == T0[i] == T1[i], (name, r, z, i)
                pairs += 1
    print('shapes', len(shapes), 'two-top pairs', pairs, 'all checks passed')


if __name__ == '__main__':
    main()
