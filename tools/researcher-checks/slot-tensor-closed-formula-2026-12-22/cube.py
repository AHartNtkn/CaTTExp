"""[1]^3 as §2.7 defines products: the 12 arrows and one inv square per face, no 3-cell.
Its hom |J|(000, 111) is the realization of the 6 paths and 6 whiskered squares: a hexagon, S^1.
So |J| is not the poset [1]^3, and the hom of Π ⊗ J at (inputs at 000; output 111) is not 𝓔."""
import itertools
from tensor_homs import Shape, analyse, tree_leaves, TREES

objs = [''.join(b) for b in itertools.product('01', repeat=3)]
arrows = {}
for o in objs:
    for i in range(3):
        if o[i] == '0':
            t = o[:i] + '1' + o[i + 1:]
            arrows[f'{o}>{t}'] = (o, t)
cells = {}
for o in objs:
    for i, j in itertools.combinations(range(3), 2):
        if o[i] == '0' and o[j] == '0':
            oi = o[:i] + '1' + o[i + 1:]; oj = o[:j] + '1' + o[j + 1:]
            oij = oi[:j] + '1' + oi[j + 1:]
            cells[f'sq{o}{i}{j}'] = ((f'{o}>{oi}', f'{oi}>{oij}'), (f'{o}>{oj}', f'{oj}>{oij}'))
J = Shape(objs, arrows, cells)
print('faces', len(cells), 'paths 000->111', len(J.paths('000', '111')))
if __name__ == "__main__":
  for tn in ('m(L,L)', 'm(u,L)', 'g(m(L,L))'):
      T = TREES[tn]
      print(tn, '000 -> 111: (π0, H1) =', analyse(J, T, ['000'] * len(tree_leaves(T)), '111')[3][None])
# with the cube 3-cell added (the hexagon filled), the loop goes away: emulate by a shape whose
# hom is filled -- not expressible with 2-cells only; we report the unfilled case.
  T = ('g', 1, [('L',)])
  print('g(L) 000 -> 111: (π0, H1) =', analyse(J, T, ['000'], '111')[3][None])
  for lo, hi in (('000', '110'), ('100', '111')):
      print('g(L)', lo, '->', hi, analyse(J, T, [lo], hi)[3][None])
