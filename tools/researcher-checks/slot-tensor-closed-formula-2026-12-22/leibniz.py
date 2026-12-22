"""The repaired shapes of slot-coherence.md §2.7 (PR 1881): Leibniz (Gray) products with one
generator (a, b) for every pair of generators. We add the 3-cells (σ, c) and (a, τ) for 2-cells
σ, τ and arrows a, c, with their Leibniz boundaries (σ then the squares of q, against the squares
of p then σ), and the factors' own 3-cells at each level. 4-cells (3-cell × arrow) affect only H₂
and are not modelled. We compute (π₀, H₁) of homs of Π ⊗ J for small trees, including Π = (x)
alone (the tree L), where the hom is |J|(bottom, top) itself."""
import itertools
from tensor_homs import Shape, analyse, S, TREES, tree_leaves

def product(A, B):
    nm = lambda a, b: f'{a}{b}'
    objs = [nm(a, b) for a in A.objs for b in B.objs]
    arrows, cells, cells3 = {}, {}, []
    LA = lambda n, b: f'{n}@{b}'          # A-arrow n at B-object b
    RA = lambda a, n: f'{a}@{n}'          # B-arrow n at A-object a
    for n, (s, t) in A.arrows.items():
        for b in B.objs:
            arrows[LA(n, b)] = (nm(s, b), nm(t, b))
    for n, (s, t) in B.arrows.items():
        for a in A.objs:
            arrows[RA(a, n)] = (nm(a, s), nm(a, t))
    for n, (p, q) in A.cells.items():
        for b in B.objs:
            cells[f'L[{n}]@{b}'] = (tuple(LA(x, b) for x in p), tuple(LA(x, b) for x in q))
    for n, (p, q) in B.cells.items():
        for a in A.objs:
            cells[f'R{a}@[{n}]'] = (tuple(RA(a, x) for x in p), tuple(RA(a, x) for x in q))
    sq = lambda m, n: f'sq[{m}|{n}]'
    for m, (s, t) in A.arrows.items():
        for n, (u, v) in B.arrows.items():
            # moving a B-arrow before an A-arrow
            cells[sq(m, n)] = ((LA(m, u), RA(t, n)), (RA(s, n), LA(m, v)))
    # factors' 3-cells at each level
    for (w0, pA, pB) in A.cells3:
        for b in B.objs:
            ren = lambda path: [(f'L[{jn}]@{b}', o, d) for (jn, o, d) in path]
            cells3.append((tuple(LA(x, b) for x in w0), ren(pA), ren(pB)))
    for (w0, pA, pB) in B.cells3:
        for a in A.objs:
            ren = lambda path: [(f'R{a}@[{jn}]', o, d) for (jn, o, d) in path]
            cells3.append((tuple(RA(a, x) for x in w0), ren(pA), ren(pB)))
    # (σ, c): σ : p ⇒ q a 2-cell of A from x to x′, c : u → v an arrow of B
    for sn, (p, q) in A.cells.items():
        x, x2 = A.arrows[p[0]][0], A.arrows[p[-1]][1]
        for cn, (u, v) in B.arrows.items():
            w0 = tuple(LA(a, u) for a in p) + (RA(x2, cn),)
            pA = [(f'L[{sn}]@{u}', 0, '+')] + [(sq(q[k], cn), k, '+') for k in reversed(range(len(q)))]
            pB = [(sq(p[k], cn), k, '+') for k in reversed(range(len(p)))] + [(f'L[{sn}]@{v}', 1, '+')]
            cells3.append((w0, pA, pB))
    # (a, τ): a : x → x′ an arrow of A, τ : p ⇒ q a 2-cell of B from u to v
    for an, (x, x2) in A.arrows.items():
        for tn, (p, q) in B.cells.items():
            u = B.arrows[p[0]][0]
            w0 = (LA(an, u),) + tuple(RA(x2, c) for c in p)
            pA = [(f'R{x2}@[{tn}]', 1, '+')] + [(sq(an, q[k]), k, '+') for k in range(len(q))]
            pB = [(sq(an, p[k]), k, '+') for k in range(len(p))] + [(f'R{x}@[{tn}]', 0, '+')]
            cells3.append((w0, pA, pB))
    return Shape(objs, arrows, cells, cells3)

if __name__ == '__main__':
    I = S['[1]']; two = S['[2] with inv 2-cell']
    I2 = product(I, I); I3 = product(I2, I); I4 = product(I3, I)
    cases = [('[1]^3 (Leibniz)', I3, '000', '111'), ('[2]x[1] (Leibniz)', product(two, I), '00', '21'),
             ('[1]x[2] (Leibniz)', product(I, two), '00', '12'), ('[1]^4 (Leibniz)', I4, '0000', '1111')]
    trees = [('L (Π = (x))', ('L',)), ('g(L)', ('g', 1, [('L',)])), ('m(L,L)', TREES['m(L,L)']), ('m(u,L)', TREES['m(u,L)'])]
    for name, J, lo, hi in cases:
        print('==', name, 'objects', len(J.objs), '2-cells', len(J.cells), '3-cells', len(J.cells3))
        for tn, T in trees:
            if name.startswith('[1]^4') and tn.startswith('m('):
                continue
            nl = max(1, len(tree_leaves(T)))
            print(f'   {tn:12s} {lo} -> {hi}: (π0, H1) =', analyse(J, T, [lo] * nl, hi)[3][None])
    # the old counterexample: the hexagon over Π = (x) at [1]^3 without the cube cell
    from cube import J as J3old
    print('== [1]^3 without the cube 3-cell (old definition), Π = (x):',
          analyse(J3old, ('L',), ['000'], '111')[3][None])
    print('== parallel pair, Π = (x):', analyse(S['parallel pair (not generated)'], ('L',), ['0'], '1')[3][None])
