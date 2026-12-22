"""The hom x -> y^1 for two parallel cylinders on D^k joined by a modification M : ~0 -> ~1.

For both lax directions of the cylinder and every choice of signs for the cells M_e with
d d = 0, test unitality and strong loop-freeness.  Words, with e of positive dimension m:
  Q_e.i = e.y~i, S_e.i = x~i.e (degree m-1, or m for i = M);  R_e.i = e~i (degree m, m+1).
Run: python3 -B modification_hom.py
"""
from collections import defaultdict
from itertools import product
from transport_hom import Hom, cells


class Mod(Hom):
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
            # lax: f~ : f y~ => x~ f ;  oplax: f~ : x~ f => f y~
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


for lax in (True, False):
    alive = [()]
    for k in range(1, 6):
        new, chain = [], 0
        for old in alive:
            for sg in product((1, -1), repeat=4):
                if k == 1 and sg[3] == 1:
                    continue
                H = Mod(k, lax, old + (sg,))
                if any(H.d(H.d({b: 1})) for b in H.basis):
                    continue
                chain += 1
                try:
                    H.steiner()
                    new.append(old + (sg,))
                except AssertionError:
                    pass
        print('f y~ => x~ f' if lax else 'x~ f => f y~', f'k={k}: {chain} complexes, {len(new)} strong Steiner')
        alive = new
        if not alive:
            break
