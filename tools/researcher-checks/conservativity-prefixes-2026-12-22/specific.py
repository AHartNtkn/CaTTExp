"""The scalar word (α ▹ 1_f) ; (1_f ◃ β) of the checks, and the (S) data relating it to α ; β."""
from prefixes import *

G, _ = ctxs()['scalar3']
v = lambda n: ('v', n)
one_f = ('id', v('f'))
A = ('c', 1, v('a'), one_f)          # α ▹ 1_f  =  α ∗₁ 1_f
B = ('c', 1, one_f, v('b'))          # 1_f ◃ β
w = ('c', 2, A, B)
w2 = ('c', 2, v('a'), v('b'))
assert G.typed(A) and G.typed(B) and G.typed(w) and G.typed(w2)
print('t(A) =', G.bd(A, 1), ' s(B) =', G.bd(B, 0))
for P in prefixes(w):
    print(sorted(P), 'typable' if typable(G, w, P) else '-', 'criterion' if criterion(G, w, P) else '-')
# (P)-steps used by (S): A -> α (right unit at ∗₁), B -> β (left unit), 1_f ∗₁ 1_f -> 1_f (unit)
for name, t in [('A', A), ('B', B), ('1_f*1_f', ('c', 1, one_f, one_f))]:
    full = frozenset(nodes(t))
    print(name, 'finest presentation typable:', typable(G, t, full))
# (S) at the node x ;₂ y over D(3,3;2): tau = (A, B, c -> 1_f*1_f), tau' = (α, β, c -> 1_f)
print('tau : D(3,3;2) -> Gamma is a substitution:', G.bd(A, 1) == G.bd(B, 0))
print("tau': D(3,3;2) -> Gamma is a substitution:", G.bd(v('a'), 1) == G.bd(v('b'), 0))
print('remaining boundary values agree pointwise up to (P):',
      G.bd(A, 0), '~', G.bd(v('a'), 0), ';', G.bd(B, 1), '~', G.bd(v('b'), 1))
