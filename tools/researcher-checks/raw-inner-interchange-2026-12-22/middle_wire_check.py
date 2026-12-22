"""Direct test of the raw-parallel relation on the 25-variable context (and on the plain middle wire).

Evaluates raw terms in the repaired equal-rank theory (temporal categories, product
functors at positive cuts, opaque identity-preserving cut-0 whiskers, functorial for an
identity arrow), with identity-valued heads on equal generic faces read as identities.
Every raw-parallel {A, U, I+} conversion is an equality there.  A rank-r normal form is
a row of factors, and composing rows never cancels a factor.  Run with python3 -B.
"""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path[:0] = [str(ROOT / 'tools'), str(ROOT / 'notes/conjectures/answered')]
import importlib
from catt import (STAR, arr, coh_between, comp2, disc_tree, glue_tree, infer, maximal_vars,
                  src, subst_tm, tdim_tm, tgt, tree_ctx, ucomp, v)
from ct_suspension import susp_tm
from relative_coherence import relative_coherence_middle_wire as wire
from surface_nf import Reduced
chk = importlib.import_module('gray-catt-relative-coherence-steiner-r3-2026-12-22-check')


class Raw(Reduced):
    """Evaluation of raw terms; plain=True makes cut 0 an ordinary product functor."""

    def __init__(self, plain):
        self.plain, self.unit = plain, True
        self.kinds, self.table = {}, {}

    def intern(self, x):
        return self.table.setdefault(x, x)

    def prod(self, j, a, b):
        if j == 0 and not self.plain:
            return super().prod(j, a, b)
        while a[0] < b[0]:
            a = self.ident(a)
        while b[0] < a[0]:
            b = self.ident(b)
        if j == a[0] - 1:
            return self.seq(a, b)
        s, t = self.prod(j, a[1], b[1]), self.prod(j, a[2], b[2])
        return (a[0], s, t, (('box', j, a, b),) if a[3] or b[3] else ())

    def context(self, ctx):
        env = []
        for i, ty in enumerate(ctx):
            env.append((0, i) if ty == STAR else
                       (tdim_tm(ctx, v(i)), self.ev(ty[2], env), self.ev(ty[3], env), (('v', i),)))
        return env

    def kind(self, P, ty):
        key = (P, ty)
        if key in self.kinds:
            return self.kinds[key]
        mx = maximal_vars(P)
        dims = [tdim_tm(P, v(i)) for i in mx]
        out = None
        if len(mx) == 2 and ucomp(P)[2] == ty:
            for j in range(min(dims)):
                if tree_ctx(glue_tree(dims[0], j, dims[1])) == P:
                    out = ('comp', j, *mx)
        if out is None:
            env = self.context(P)
            s, t = self.ev(ty[2], env), self.ev(ty[3], env)
            out = ('id', ty[2]) if s == t else ('head', ty[2], ty[3], (P, s, t), tuple(mx))
        self.kinds[key] = out
        return out

    def ev(self, t, env):
        memo = {}

        def go(t):
            if t[0] == 'v':
                return env[t[1]]
            if id(t) not in memo:
                _, P, ty, sub = t
                args = [go(x) for x in sub]
                k = self.kind(P, ty)
                if k[0] == 'comp':
                    r = self.prod(k[1], args[k[2]], args[k[3]])
                elif k[0] == 'id':
                    r = self.ident(self.ev(k[1], args))
                else:
                    s, u = self.ev(k[1], args), self.ev(k[2], args)
                    r = (s[0] + 1, s, u, (('h', k[3], tuple(args[i] for i in k[4])),))
                memo[id(t)] = r
            return memo[id(t)]
        return go(t)


def head(ctx, tree, args, build):
    P = tree_ctx(tree)
    s, t = build(P, *map(v, maximal_vars(P)))
    return coh_between(ctx, tree, args, s, t)


def data(m):
    """The four squares and faces of the two exchanges in the middle-wire context."""
    c = lambda k, *ts: ts[0] if len(ts) == 1 else c(k, comp2(m, k, ts[0], ts[1]), *ts[2:])
    p, J, r, a, b = (v(4), v(5)), v(6), (v(7), v(8)), (v(9), v(10)), (v(11), v(12))
    A, B = v(13), v(14)
    D2 = disc_tree(2)
    P = [c(0, x, J) for x in p]
    al = [c(0, x, J) for x in a]

    def assoc(x, h, back):
        def build(Q, f, g, h):
            pair = comp2(Q, 0, comp2(Q, 0, f, g), h), comp2(Q, 0, f, comp2(Q, 0, g, h))
            return pair[::-1] if back else pair
        return head(m, ((), (), ()), [x, J, h], build)

    def slide(x, w, back):
        """(x J) w  <->  as ; x (J w) ; as^-1 for a 2-cell w."""
        def build(Q, f, g, w):
            y, z = infer(Q, w)[2:]
            f1 = lambda h, bk: head(Q, ((), (), ()), [f, g, h], lambda R, i, j, k: (
                (comp2(R, 0, i, comp2(R, 0, j, k)), comp2(R, 0, comp2(R, 0, i, j), k)) if bk else
                (comp2(R, 0, comp2(R, 0, i, j), k), comp2(R, 0, i, comp2(R, 0, j, k)))))
            one = comp2(Q, 0, comp2(Q, 0, f, g), w)
            two = comp2(Q, 1, comp2(Q, 1, f1(y, 0), comp2(Q, 0, f, comp2(Q, 0, g, w))), f1(z, 1))
            return (two, one) if back else (one, two)
        return head(m, ((), (), D2[0]), [x, J, w], build)

    # B-edge at p_i, conjugated from (p J) b_0 to (p J) b_1
    Bh = []
    for x in p:
        mid = c(1, c(1, assoc(x, r[0], 0), c(0, x, B)), assoc(x, r[1], 1))
        Bh.append(c(2, slide(x, b[0], 0), mid, slide(x, b[1], 1)))
    X = lambda i, j: c(1, c(0, al[i], r[0]), c(0, P[1], b[j]))
    Y = lambda i, j: c(1, c(0, P[0], b[j]), c(0, al[i], r[1]))

    def godement(i, j):
        def build(Q, x, y):
            x0, x1 = infer(Q, x)[2:]
            y0, y1 = infer(Q, y)[2:]
            return (comp2(Q, 1, comp2(Q, 0, x, y0), comp2(Q, 0, x1, y)),
                    comp2(Q, 1, comp2(Q, 0, x0, y), comp2(Q, 0, x, y1)))
        return head(m, (D2[0], D2[0]), [al[i], b[j]], build)

    corner = {(i, j): godement(i, j) for i in (0, 1) for j in (0, 1)}
    for (i, j), t in corner.items():
        assert infer(m, t)[2:] == (X(i, j), Y(i, j))
    XA = [c(1, c(0, A, r[0]), c(0, P[1], b[j])) for j in (0, 1)]
    YA = [c(1, c(0, P[0], b[j]), c(0, A, r[1])) for j in (0, 1)]
    XB = [c(1, c(0, al[i], r[0]), Bh[1]) for i in (0, 1)]
    YB = [c(1, Bh[0], c(0, al[i], r[1])) for i in (0, 1)]
    for j in (0, 1):
        assert infer(m, XA[j])[2:] == (X(0, j), X(1, j)) and infer(m, YA[j])[2:] == (Y(0, j), Y(1, j))
    for i in (0, 1):
        assert infer(m, XB[i])[2:] == (X(i, 0), X(i, 1)) and infer(m, YB[i])[2:] == (Y(i, 0), Y(i, 1))

    paste, exchange, _ = wire.check_generic_exchange()
    from catt import sub_from
    tile = lambda x, y: subst_tm(exchange, sub_from(paste, m, dict(zip(maximal_vars(paste), (x, y)))))
    tiles = {'X tile': tile(c(0, A, r[0]), Bh[1]), 'Y tile': tile(Bh[0], c(0, A, r[1]))}
    for t in tiles.values():
        infer(m, t)
    # Squares comparing the two diagonals along the perimeter: (route, route) of 3-cells.
    A_edges = [(c(2, XA[j], corner[1, j]), c(2, corner[0, j], YA[j])) for j in (0, 1)]
    B_edges = [(c(2, XB[i], corner[i, 1]), c(2, corner[i, 0], YB[i])) for i in (0, 1)]
    for s, t in A_edges + B_edges:
        assert infer(m, s) == infer(m, t)
    return corner, tiles, A_edges, B_edges


def report(name, nf, ctx, lift, parts):
    corner, tiles, A_edges, B_edges = parts
    env = nf.context(ctx)
    ev = lambda t: nf.ev(lift(t), env)
    trivial = lambda t: not ev(t)[3]
    res = {
        'corners are identities': all(trivial(t) for t in corner.values()),
        'both exchange tiles are identities': all(trivial(t) for t in tiles.values()),
        'A-edge squares have equal sides': [ev(s) == ev(t) for s, t in A_edges],
        'B-edge squares have equal sides': [ev(s) == ev(t) for s, t in B_edges],
    }
    print(name)
    for k, x in res.items():
        print('   ', k + ':', x)
    return res


def main():
    m = wire.check_context()
    parts = data(m)
    out = [report('Plain CaTT, middle wire M', Raw(True), m, lambda t: t, parts)]
    c, mc = chk.ordinary(m)
    g, cg = chk.gray(c)
    lift = lambda t: subst_tm(susp_tm(subst_tm(susp_tm(t), mc)), cg)
    for t in parts[1].values():
        infer(g, lift(t))
    out.append(report('Gray kernel, 25-variable context', Raw(False), g, lift, parts))
    for r in out:
        assert r['both exchange tiles are identities'] and r['corners are identities']
        # So a cell filling any perimeter square has a nonempty normal form.
        assert r['A-edge squares have equal sides'] == [False, False]
        assert r['B-edge squares have equal sides'] == [False, False]


if __name__ == '__main__':
    main()
