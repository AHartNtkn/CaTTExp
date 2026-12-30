#!/usr/bin/env python3
"""Layouts of drawn 2-cells and the drags between them (notes/drawn-two-cells.md).

A layout is a source width and a bottom-to-top list of vertices (name, position,
inputs, outputs). A drag swaps two consecutive vertices, the right one first, to
the left one first: the direction of the interchanger ich of the kernel.

For every layout with at most N vertices, arities at most 2 and source width at
most 2 the script checks, on its class under drags in both directions:
  positive pictures (no arity 0):
    (a) every incomparable pair has a fixed left and right side;
    (b) P drags to Q iff inv(Q) is contained in inv(P);
    (c) one layout reaches all the others, and one is reached from all;
    (d) the layouts are all the linear extensions of the order by wires;
  boundary-connected pictures (every vertex joined to the boundary, or connected):
    (c), and drags have no cycle;
  the others: counts those with a cycle of drags.
"""
import sys
from itertools import permutations, product

ARITY = 2


def drag(P, right):
    """All results of one drag (right=True) or one reversed drag."""
    w, vs = P
    for n in range(len(vs) - 1):
        (a, h, i, o), (b, k, j, p) = vs[n], vs[n + 1]
        if right and h >= k + j:                     # a right of b, a first
            yield (w, vs[:n] + ((b, k, j, p), (a, h + p - j, i, o)) + vs[n + 2:])
        if not right and k >= h + o:                 # a left of b, a first
            yield (w, vs[:n] + ((b, k - o + i, j, p), (a, h, i, o)) + vs[n + 2:])


def trace(P):
    """Edges by wires, connection to the boundary, and the wires at each height."""
    w, vs = P
    wires = ['in'] * w
    ups, joined = set(), []
    for (a, h, i, o) in vs:
        for s in wires[h:h + i]:
            (joined.append(('B', a)) if s == 'in' else ups.add((s, a)))
        wires[h:h + i] = [a] * o
    for s in wires:
        joined.append((s if s != 'in' else 'B', 'T'))
    return ups, joined


def order(P):
    ups, _ = trace(P)
    names = [v[0] for v in P[1]]
    lt = set(ups)
    for c, a, b in product(names, repeat=3):          # c outermost: Warshall
        if (a, c) in lt and (c, b) in lt:
            lt.add((a, b))
    return lt


def boundary_connected(P):
    ups, joined = trace(P)
    names = [v[0] for v in P[1]]
    comp = {n: n for n in names + ['B', 'T']}

    def find(x):
        while comp[x] != x:
            x = comp[x]
        return x
    for a, b in ups:
        comp[find(a)] = find(b)
    if len({find(n) for n in names}) <= 1:
        return True
    for a, b in joined:
        comp[find(a)] = find(b)
    comp[find('B')] = find('T')
    return len({find(n) for n in names}) <= 1


def sides(P, lt):
    """left[(a, b)] for incomparable a, b, read off a wire path through a."""
    w, vs = P
    left = set()
    for t, (a, *_x) in enumerate(vs):
        pos = {}
        # follow the leftmost wire up from a, and down from a
        q = vs[t][1]
        for (b, h, i, o) in vs[t + 1:]:
            if q < h:
                pos[b] = 'right'
            elif q >= h + i:
                pos[b], q = 'left', q + o - i
            else:
                pos[b], q = 'on', h
        q = vs[t][1]
        for (b, h, i, o) in reversed(vs[:t]):
            if q < h:
                pos[b] = 'right'
            elif q >= h + o:
                pos[b], q = 'left', q + i - o
            else:
                pos[b], q = 'on', h
        for b, s in pos.items():
            if (a, b) not in lt and (b, a) not in lt:
                assert s != 'on'
                left.add((a, b) if s == 'right' else (b, a))
    return left


def reach(P, succ):
    seen, todo = {P}, [P]
    while todo:
        for Q in succ[todo.pop()]:
            if Q not in seen:
                seen.add(Q)
                todo.append(Q)
    return seen


def cls(P):
    seen, todo = {P}, [P]
    while todo:
        X = todo.pop()
        for d in (True, False):
            for Q in drag(X, d):
                if Q not in seen:
                    seen.add(Q)
                    todo.append(Q)
    return seen


def layouts(n):
    def go(w0, w, vs):
        if len(vs) == n:
            yield (w0, tuple(vs))
            return
        for i, o in product(range(ARITY + 1), repeat=2):
            for h in range(w - i + 1):
                yield from go(w0, w + o - i, vs + [(len(vs), h, i, o)])
    for w0 in range(3):
        yield from go(w0, w0, [])


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    done, stat = set(), dict.fromkeys(
        ('positive', 'positive with several layouts', 'boundary-connected, not positive',
         'other', 'other with a cycle of drags'), 0)
    twice = 0
    for n in range(1, nmax + 1):
        for P in layouts(n):
            if canon(P) in done:
                continue
            C = cls(P)
            done.update(canon(Q) for Q in C)
            succ = {X: list(drag(X, True)) for X in C}
            R = {X: reach(X, succ) for X in C}
            cyc = any(X in R[Y] for X in C for Y in succ[X])
            pos = all(i and o for (_, _, i, o) in P[1])
            if pos or boundary_connected(P):
                assert not cyc, P
                assert sum(len(R[X]) == len(C) for X in C) == 1, P      # least layout
                assert sum(not succ[X] for X in C) == 1, P              # greatest layout
            if pos:
                stat['positive'] += 1
                stat['positive with several layouts'] += len(C) > 1
                lt = order(P)
                left = sides(P, lt)
                assert all(order(X) == lt and sides(X, lt) == left for X in C), P
                assert not any((b, a) in left for a, b in left), P
                rank = {X: {v[0]: t for t, v in enumerate(X[1])} for X in C}
                inv = {X: {(a, b) for a, b in left if rank[X][b] < rank[X][a]} for X in C}
                for X in C:
                    for Y in C:
                        assert (Y in R[X]) == (inv[Y] <= inv[X]), (X, Y)
                exts = sum(all(p.index(a) < p.index(b) for a, b in lt)
                           for p in permutations(range(n)))
                assert exts == len(C), P
                assert any(inv[X] == left for X in C) and any(not inv[X] for X in C)
            elif boundary_connected(P):
                stat['boundary-connected, not positive'] += 1
            else:
                stat['other'] += 1
                stat['other with a cycle of drags'] += cyc
    for k, v in stat.items():
        print(f'{k}: {v}')
    box_example()
    print('all checks passed, up to', nmax, 'vertices')


def canon(P):
    """The layout with vertices renamed by height."""
    return (P[0], tuple((t,) + v[1:] for t, v in enumerate(P[1])))


def box_example():
    """s : x -> a, r : ab -> a'b', and the rule r => (q : b -> b' first, p : a -> a')."""
    after = (2, (('s', 0, 1, 1), ('q', 1, 1, 1), ('p', 0, 1, 1)))
    C = cls(after)
    succ = {X: list(drag(X, True)) for X in C}
    first = [X for X in C if len(reach(X, succ)) == len(C)]
    assert [v[0] for v in first[0][1]] == ['q', 's', 'p']
    assert first[0] not in reach(after, succ)
    print("box example: rewriting gives s,q,p; the canonical layout q,s,p is not reachable")


if __name__ == '__main__':
    main()
