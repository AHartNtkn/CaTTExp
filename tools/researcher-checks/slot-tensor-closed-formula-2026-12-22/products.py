"""Products as §2.7 defines them: arrows of the factors at each level, an inv square for each pair
of arrows, and the factors' own cells at each level of the other factor. No higher product cells.
We compute (π0, H1) of the hom of Π ⊗ J for Π = one unary node g, at (input bottom; output top):
the formula predicts |J|(bottom, top), contractible if |J| is the poset."""
import itertools
from tensor_homs import Shape, analyse, S

def product(A, B):
    objs = [(a, b) for a in A.objs for b in B.objs]
    nm = lambda o: f'{o[0]}{o[1]}'
    arrows, cells = {}, {}
    for (n, (s, t)) in A.arrows.items():
        for b in B.objs:
            arrows[f'{n}@{b}'] = (nm((s, b)), nm((t, b)))
    for (n, (s, t)) in B.arrows.items():
        for a in A.objs:
            arrows[f'{a}@{n}'] = (nm((a, s)), nm((a, t)))
    for (n, (p, q)) in A.cells.items():
        for b in B.objs:
            cells[f'{n}@{b}'] = (tuple(f'{x}@{b}' for x in p), tuple(f'{x}@{b}' for x in q))
    for (n, (p, q)) in B.cells.items():
        for a in A.objs:
            cells[f'{a}@{n}'] = (tuple(f'{a}@{x}' for x in p), tuple(f'{a}@{x}' for x in q))
    for (m, (s, t)) in A.arrows.items():
        for (n, (u, v)) in B.arrows.items():
            cells[f'sq{m}{n}'] = ((f'{m}@{u}', f'{t}@{n}'), (f'{s}@{n}', f'{m}@{v}'))
    return Shape([nm(o) for o in objs], arrows, cells)

I = S['[1]']
two = S['[2] with inv 2-cell']
Lam = S['Lambda']
T = ('g', 1, [('L',)])
cases = {
    '[1]x[1]': (product(I, I), '00', '11'),
    'Lambda x Lambda': (product(Lam, Lam), 'rr', '11'),
    '[2]x[1]': (product(two, I), '00', '21'),
    '([1]x[1])x[1]': (product(product(I, I), I), '000', '111'),
}
for name, (J, lo, hi) in cases.items():
    print(f'{name:16s} g(L) {lo} -> {hi}: (π0, H1) =', analyse(J, T, [lo], hi)[3][None])
