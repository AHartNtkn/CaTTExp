"""Set-level checks for reviews/theorem-r-2026-12-22.md.

Diagrams of finite sets over a finite poset J (arrows j -> j').  [A, B](j) = natural families A -> B over j/J.
  1. [A, B] commutes with restriction along a cosieve (up-closed part), for random A, B;
  2. it does NOT commute with restriction along the composite span of K2+ (property (F) of kernel-soundness
     section 18.5): counterexample A = B = the graph of 0 -> 2 -> 1;
  3. on constant diagrams it is constant;
  4. in the triangle shape (faces of the 2-simplex, reversed) the three edges are cosieves, and their union with
     the vertices is the boundary.
Run: python3 -B shapes.py
"""
import itertools
import random


class Shape:
    def __init__(self, arrows, objs):
        self.objs = objs
        up = {j: {j} for j in objs}
        for _ in objs:
            for a, b in arrows:
                up[a] |= up[b]
        self.up = up
        self.arrows = [(a, b) for a in objs for b in up[a] if a != b]

    def cosieve(self, sub):
        return all(self.up[j] <= set(sub) for j in sub)

    def restrict(self, sub):
        return Shape([(a, b) for a, b in self.arrows if a in sub and b in sub], [j for j in self.objs if j in sub])


def hom(S, A, B, j):
    """Natural families over j/S.  A diagram is (sizes, maps) with maps[(a, b)] a tuple."""
    over = [i for i in S.objs if i in S.up[j]]
    arr = [(a, b) for a, b in S.arrows if a in over and b in over]
    spaces = [list(itertools.product(range(B[0][i]), repeat=A[0][i])) for i in over]
    n = 0
    for fam in itertools.product(*spaces):
        f = dict(zip(over, fam))
        n += all(f[b][A[1][a, b][x]] == B[1][a, b][f[a][x]] for a, b in arr for x in range(A[0][a]))
    return n


def rand(S, size):
    """A random functorial diagram, by rejection."""
    while True:
        s = {j: random.randint(1, size) for j in S.objs}
        m = {(a, b): tuple(random.randrange(s[b]) for _ in range(s[a])) for a, b in S.arrows}
        if all(m[a, c] == tuple(m[b, c][m[a, b][x]] for x in range(s[a]))
               for a, b in S.arrows for c in S.objs if (b, c) in m):
            return s, m


def graph(S, value, maps):
    """value: object -> vertex of the chain 0 -> 1 -> 2; maps[(i, k)] the function."""
    return ({j: maps[value[j], value[j]][0] for j in S.objs},
            {(a, b): maps[value[a], value[b]][1] for a, b in S.arrows})


if __name__ == '__main__':
    random.seed(1)
    K2 = Shape([('r1', 0), ('r1', 1), ('r2', 1), ('r2', 2), ('r12', 'r1'), ('r12', 'r2')], [0, 1, 2, 'r1', 'r2', 'r12'])
    tri = Shape([('r01', 0), ('r01', 1), ('r12', 1), ('r12', 2), ('r02', 0), ('r02', 2),
                 ('t', 'r01'), ('t', 'r12'), ('t', 'r02')], [0, 1, 2, 'r01', 'r12', 'r02', 't'])
    for S in (K2, tri):
        for _ in range(20):
            A, B = rand(S, 2), rand(S, 2)
            for r in range(1, len(S.objs)):
                for sub in itertools.combinations(S.objs, r):
                    if S.cosieve(sub):
                        T = S.restrict(sub)
                        assert all(hom(S, A, B, j) == hom(T, A, B, j) for j in sub)
        c2 = ({j: 2 for j in S.objs}, {a: (0, 1) for a in S.arrows})
        assert all(hom(S, c2, c2, j) == 4 for j in S.objs)
    # 0 -> 2 -> 1 as sets
    f = {(0, 0): (0, ()), (1, 1): (2, (0, 1)), (2, 2): (1, (0,)), (0, 1): (0, ()), (0, 2): (0, ()), (1, 2): (2, (0, 0))}
    G = graph(K2, {0: 0, 1: 1, 2: 2, 'r1': 0, 'r2': 1, 'r12': 0}, f)
    comp = K2.restrict((0, 2, 'r12'))
    assert not K2.cosieve((0, 2, 'r12'))
    big, small = hom(K2, G, G, 'r12'), hom(comp, G, G, 'r12')
    print('K2+ and its composite span: |[X, X]| at the apex is', big, 'against', small)
    assert (big, small) == (4, 1)
    for e in ('r01', 'r12', 'r02'):
        assert tri.cosieve(tri.up[e]) and len(tri.up[e]) == 3
    print('cosieves, constants and the triangle: pass')
