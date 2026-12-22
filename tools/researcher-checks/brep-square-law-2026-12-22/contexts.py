"""Contexts used in notes/reviews/brep-square-law-2026-12-22.md (ledger S66(c)).

Reuses the chain model of ../brep-transport-2026-12-22/transport_hom.py.
 1. Apex: with an m-cell a : c' => c attached at the apex, the new hom is D^(m-1) (x) D^n (x) K.
    It is strong Steiner, and a (x) T_h has the boundary of T applied to the cone a (x) p.
 2. Stacks of r cylinders end to end (K from [0, r+1]): strong Steiner.
 3. Modifications M of parallel cylinders C, C': in the face of M_h that contains C'_h, some
    nest of whiskers around C'_h uses cells of M only (and the same for C_h).  This is what the
    contraction of (C', M) needs.  The hom need not be loop-free; only tables are used.
Run: python3 -B contexts.py
"""
import sys
from collections import defaultdict
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'brep-transport-2026-12-22'))
from transport_hom import Hom, add, bd_disk, cells, peel  # noqa: E402


class Stack(Hom):
    """D^l (x) D^n (x) K_r, with r cylinders end to end; l = None means no apex cell."""

    def __init__(self, k, n, r, l=0):
        super().__init__(k, n, 'cyl')
        pos = [e for e in cells(k) if e[0] >= 1]
        self.w = [('P', e, 0) for e in [(0, 1)] + pos] \
            + [('Q', e, i) for e in pos for i in range(r + 1)] \
            + [('R', e, i) for e in pos for i in range(1, r + 1)]
        self.basis = [(a, d, w) for a in cells(l) for d in cells(n) for w in self.w]

    def deg(self, b):
        return b[0][0] + b[1][0] + self.dw(b[2])

    def d(self, chain):
        out = defaultdict(int)
        for (a, g, w), c in chain.items():
            add(out, {(h, g, w): c * v for h, v in bd_disk(a).items()})
            s = (-1) ** a[0]
            add(out, {(a, h, w): s * c * v for h, v in bd_disk(g).items()})
            add(out, {(a, g, v): s * (-1) ** g[0] * c * x for v, x in self.bw(w).items()})
        return out


def transport(chain):
    """T on cone chains: P_e |-> P_e + R_e, and the far end of the cone moves to the end 1."""
    out = defaultdict(int)
    for (a, g, (t, e, i)), c in chain.items():
        if t == 'Q':
            add(out, {(a, g, ('Q', e, 1)): c})
        else:
            add(out, {(a, g, ('P', e, 0)): c})
            if e[0] > 0:
                add(out, {(a, g, ('R', e, 1)): c})
    return out


def apex():
    for k, n, l in product(range(1, 5), range(3), range(4)):
        H = Stack(k, n, 1, l)
        H.steiner()
        for e in H.w:
            if e[0] == 'P':
                b = {((l, 0), (n, 0), e): 1}
                assert H.d(transport(b)) == transport(H.d(b)), (k, n, l, e)
    print('apex: k <= 4, n <= 2, apex cells of dimension <= 4: strong Steiner, T commutes')


def stacks():
    for k, n, r in product(range(1, 5), range(3), range(1, 6)):
        Stack(k, n, r).steiner()
    print('stacks: k <= 4, n <= 2, up to 5 cylinders: strong Steiner')


class Mod(Hom):
    """The hom x -> y^1 of two parallel cylinders and M, as in modification_hom.py."""

    def __init__(self, k, lax, signs):
        self.k, self.n, self.kind, self.lax, self.signs = k, 0, 'mod', lax, signs
        self.w = [(t, e, i) for i in (0, 1, 2) for t in 'QRS' for e in cells(k) if e[0] >= 1]
        self.basis = [((0, 0), w) for w in self.w]

    def bw(self, w):
        t, e, i = w
        m = e[0]
        s, u = (m - 1, 0), (m - 1, 1)
        out = defaultdict(int)
        if t in 'QS':
            inner = -1 if t == 'S' and i == 2 else 1
            if m > 1:
                out[t, u, i], out[t, s, i] = inner, -inner
            if i == 2:
                sg = (-1) ** (m - 1) if t == 'Q' else 1
                out[t, e, 1], out[t, e, 0] = sg, -sg
        elif i < 2:
            p, g = (1, -1) if self.lax else ((-1) ** m, 1)
            out['S', e, i], out['Q', e, i] = p, -p
            if m > 1:
                out['R', u, i], out['R', s, i] = g, -g
        else:
            a, b, c, g = self.signs[m - 1]
            out['R', e, 1], out['R', e, 0], out['S', e, 2], out['Q', e, 2] = a, -a, b, c
            if m > 1:
                out['R', u, 2], out['R', s, 2] = g, -g
        return out


def modifications(top=5):
    for lax in (True, False):
        alive = [()]
        for k in range(1, top + 1):
            new, good, unital = [], 0, 0
            for old in alive:
                for sg in product((1, -1), repeat=4):
                    if k == 1 and sg[3] == 1:
                        continue
                    H = Mod(k, lax, old + (sg,))
                    if any(H.d(H.d({b: 1})) for b in H.basis):
                        continue
                    new.append(old + (sg,))
                    M = ((0, 0), ('R', (k, 0), 2))
                    T = H.table({M: 1})
                    if [sum(x.values()) for x in T[0]] != [1, 1]:
                        continue
                    unital += 1
                    ok = True
                    for i in (0, 1):
                        a = ((0, 0), ('R', (k, 0), i))
                        side = next(j for j in (0, 1) if a in T[k][j])
                        face = T[k][side]
                        ways = peel(H, H.table({a: 1}), T, k, face, face)
                        ok &= any(all(b[1][2] == 2 for b in w) for w in ways)
                    good += ok
            print('lax  ' if lax else 'oplax', f'k={k}: {len(new)} sign choices with dd = 0, '
                  f'{unital} with unital M_h, {good} with whiskers from M only')
            alive = new


if __name__ == '__main__':
    apex()
    stacks()
    modifications(4)
