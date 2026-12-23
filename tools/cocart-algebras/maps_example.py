"""The example of notes/cocart-as-comma-algebras.md section 2.6, and its repair.

X is the walking 2-cell f => g : 0 -> 1. E' has fibre a point over 0, and over 1
one object with endomorphisms 1 and e (e idempotent). The 1-cells over f and g
are (f, m) and (g, m), m an endomorphism. The cartesian lift of f => g at (g, n)
has source (f, n e). E = X. A map h : E -> E' over X that keeps the cocartesian
1-cells sends f and g to (f, 1) and (g, 1), so it needs a 2-cell (f,1) => (g,1).
Run: python3 maps_example.py
"""
from itertools import product

M, K = (0, 1), "fg"                 # 0 is the unit, 1 is e; composition is max

def example(le):
    """le(m, n): there is a (unique) 2-cell m => n between endomorphisms."""
    H = list(product(K, M))
    def cell(a, b):
        (k, m), (l, n) = a, b
        return le(m, n) if k == l else (k, l) == ("f", "g") and le(m, max(n, 1))
    act = lambda m, h: (h[0], max(m, h[1]))
    for a, b, c in product(H, repeat=3):
        assert not (cell(a, b) and cell(b, c)) or cell(a, c)
    for m, n, a, b in product(M, M, H, H):
        assert not (le(m, n) and cell(a, b)) or cell(act(m, a), act(n, b))
    cart = {}
    for n in M:                     # greatest (f, m) with a cell to (g, n)
        below = [m for m in M if cell(("f", m), ("g", n))]
        top = [m for m in below if all(le(x, m) for x in below)]
        assert len(top) == 1
        cart[n] = top[0]
    for m, n in product(M, M):      # whiskering keeps cartesian cells
        assert max(m, cart[n]) == cart[max(m, n)]
    h_exists = cell(("f", 0), ("g", 0))
    return h_exists, h_exists and cart[0] == 0

print("no 2-cell 1 => e :  h exists: %s" % example(lambda m, n: m == n)[0])
print("a 2-cell 1 => e  :  h exists: %s, keeps cartesian 2-cells: %s" % example(lambda m, n: m <= n))
assert example(lambda m, n: m == n) == (False, False)
assert example(lambda m, n: m <= n) == (True, False)
