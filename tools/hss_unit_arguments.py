#!/usr/bin/env python3
"""Hypotheses of Theorem HSS for a cone or transfor shape with a unit put in the index.

For notes/reviews/desc-cocone-route-check-2026-12-22.md section 4.6.  Q runs over
the pasting contexts with at most N edges, and X over the cells of Q of dimension at
least 2 with nothing attached to them.  X is replaced by the identity of its source, so its
target becomes its source.  The legs over X, its source and its target stay three
different generators, and the leg over X runs between the other two.  This is the
context of one head with a unit as its moving argument.

Checked, for Cone and Tr_n (n <= 2), on every hom: the same conditions as in
hss_pasting_inputs.py (no loops, unital, tables), and for Cone also that the printed
boundary formulas give the faces of the atoms.
Control: if the legs over source and target are identified as well, which happens in
a looped or collapsed index, the leg over X has equal ends and is a loop.
Run: python3 -I tools/hss_unit_arguments.py [N]
"""
import os, sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from double_cone_top_cells import Shape, add, cells, adim
from hss_pasting_inputs import trees, size, sface, check_hom, atom


class Unit(Shape):
    """Shape(Q) with the cell X = (i, a) replaced by the identity of its source."""
    def __init__(self, R, n, X, legs=False):
        super().__init__(R, n)
        self.i, self.X = X
        self.s, self.t = sface(self.X, 0), sface(self.X, 1)
        self.legs = legs
        self.raw = Shape(R, n)      # faces are computed before X becomes a unit

    def norm(self, v):
        out = {}
        for w, m in v.items():
            u = []
            for x in w:
                here = (x[0] == 's' and x[1] == self.i) or (
                    self.legs and x[0] == 'N' and x[2] == self.i)
                if here and x[-1] == self.X and x[0] == 's':
                    break
                u.append(x[:-1] + (self.s,) if here and x[-1] == self.t else x)
            else:
                out = add((1, out), (m, {tuple(u): 1}))
        return out

    def dletter(self, x):
        return self.norm(self.raw.dletter(x))

    def words(self, L):
        return [w for w in L if self.norm({w: 1}) == {w: 1}]


def maximal(R):
    """cells (i, a) of dimension >= 2 to which no cell of Q is attached"""
    out = []
    for i, F in enumerate(R, 1):
        used = {sface(a, e) for a, _ in cells(F) if adim(a) for e in (0, 1)}
        out += [(i, a) for a, _ in cells(F) if adim(a) and a not in used]
    return out


def run(N):
    T = [t for n in range(N + 1) for t in trees(n)]
    for n in range(3):
        cnt = Counter()
        for R in T:
            if size(R) > N - n:
                continue
            for X in maximal(R):
                S = Unit(R, n, X)
                m = len(R)
                cnt['cases'] += 1
                for i in range(m):
                    for j in range(i + 1, m + 1):
                        check_hom(S, S.words(S.base(i, j)), cnt)
                by = {}
                for w in S.words(S.fromc('N')):
                    x = w[-1]
                    by.setdefault(x[1] if x[0] == 's' else x[2], []).append(w)
                for B in by.values():
                    check_hom(S, B, cnt)
                for w in S.words(S.fromc('N')):
                    assert atom(S, w) == [tuple(S.norm(r) for r in row)
                                          for row in atom(S.raw, w)], w
                    cnt['declared'] += 1
                if n == 0:
                    C = Unit(R, n, X, legs=True)
                    loop = C.d((('N', (0, ''), X[0], X[1]),))
                    cnt['control: leg over X is a loop'] += loop == {}
        print('Cone ' if n == 0 else 'Tr_%d ' % n, dict(cnt))


if __name__ == '__main__':
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 5)
