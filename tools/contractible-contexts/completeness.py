"""What the one operation eqv gives, together with the coherence rule.

    eqv  : x == y        for t : x -> y, s : y -> x, l : s;t == 1_y, r : t;s == 1_x
    eqv0 : |eqv| == t

Run: python3 completeness.py
"""
from check import *

O = None
x, y, z, s, t, c, d, j, l, r, w = map(V, ("x", "y", "z", "s", "t", "c", "d", "j", "l", "r", "w"))

def arrow(u, v, m): return coh([("x", O), ("y", O), ("c", eq(x, y))], ar(x, y), u, v, m)
def inv(u, v, m): return coh([("x", O), ("y", O), ("c", eq(x, y))], eq(y, x), u, v, m)
def show(name, G, tm, A):
    got = infer(G, tm)
    print("%-4s %s" % ("ok" if got == A else "FAIL", name))
    if got != A:
        raise SystemExit(1)

DATA = (("x", O), ("y", O), ("t", ar(x, y)), ("s", ar(y, x)),
        ("l", eq(comp(y, x, y, s, t), ident(y), ar(y, y))),
        ("r", eq(comp(x, y, x, t, s), ident(x), ar(x, x))))
HEADS["eqv"] = (DATA, eq(x, y))
me = tuple(V(n) for n, _ in DATA)
E = ("k", "eqv", me)
HEADS["eqv0"] = (DATA, eq(arrow(x, y, E), t, ar(x, y)))
E0 = ("k", "eqv0", me)
G = dict(DATA)

# s : z -> x is general, so that the contracted context is z, x, s
CTX = (("z", O), ("x", O), ("s", ar(z, x)), ("y", O), ("c", eq(x, y)),
       ("t", ar(x, y)), ("d", eq(arrow(x, y, c), t, ar(x, y))), ("j", ar(z, y)))
back = arrow(y, x, inv(x, y, c))
W = eq(comp(z, x, y, s, t), j, ar(z, y))                 # s;t == j
N = eq(comp(z, y, x, j, back), s, ar(z, x))              # j;|c^-1| == s
M = lambda *a: coh(CTX + (("w", W),), N, *a)
# for the way back, j;|c^-1| == s eliminates s, so z -> y is the base
L = lambda *a: coh((("z", O), ("y", O), ("j", ar(z, y)), ("x", O), ("c", eq(x, y)),
                    ("t", ar(x, y)), ("d", eq(arrow(x, y, c), t, ar(x, y))), ("s", ar(z, x)), ("n", N)),
                   W, *a)

# instance z := y, j := 1_y
m = M(y, x, s, y, E, t, E0, ident(y), l)
show("from l : s;t == 1 get 1;|eqv^-1| == s", G, m,
     eq(comp(y, y, x, ident(y), arrow(y, x, inv(x, y, E))), s, ar(y, x)))
f = V("f")
unit = coh([("y", O), ("x", O), ("f", ar(y, x))], eq(f, comp(y, y, x, ident(y), f), ar(y, x)),
           y, x, arrow(y, x, inv(x, y, E)))
f1, f2, k1, k2 = map(V, ("f1", "f2", "k1", "k2"))
P = ar(y, x)
trans = lambda a, b, e, p, q: coh([("y", O), ("x", O), ("f", P), ("f1", P), ("k1", eq(f, f1, P)),
                                   ("f2", P), ("k2", eq(f1, f2, P))], eq(f, f2, P), y, x, a, b, p, e, q)
bk = arrow(y, x, inv(x, y, E))
show("so the inverse of eqv is the given s", G,
     trans(bk, comp(y, y, x, ident(y), bk), s, unit, m), eq(bk, s, P))

# the round trip: l is recovered, so nothing is lost by passing to (c, d, m)
full = CTX + (("w", W),)
a = [V(n) for n, _ in full]
show("round trip: L(M(w)) == w, for w : s;t == j", dict(full),
     coh(full, eq(L(z, y, j, x, c, t, d, s, M(*a)), w, W), *a),
     eq(L(z, y, j, x, c, t, d, s, M(*a)), w, W))

# c == ê(|c|), where ê is eqv corrected to be refl at the identity
Cx = (("x", O), ("y", O), ("c", eq(x, y)))
bc = arrow(y, x, inv(x, y, c))
fwd = arrow(x, y, c)
lc = coh(Cx, eq(comp(y, x, y, bc, fwd), ident(y), ar(y, y)), x, y, c)
rc = coh(Cx, eq(comp(x, y, x, fwd, bc), ident(x), ar(x, x)), x, y, c)
Ec = ("k", "eqv", (x, y, fwd, bc, lc, rc))
E1 = stm(Ec, {"y": x, "c": refl(x, O)})                   # eqv at the identity: a loop
def tr(a, b, e, p, q):
    return coh(Cx + (("z", O), ("d", eq(y, z))), eq(x, z), a, b, p, e, q)
hat = tr(x, x, y, inv(x, x, E1), Ec)
x1 = V("x1")
theta = (("x", O), ("x1", O), ("m", eq(x, x1)))
A0 = eq(refl(x1, O), tr(x1, x, x1, inv(x, x1, V("m")), V("m")), eq(x1, x1))
A = eq(c, hat, eq(x, y))
show("c == ê(|c|)", dict(Cx), ("c", Cx, A, (x, y, c), (theta, A0, (x, x, E1))), A)

# without eqv the data does not give x == y
try:
    rule(DATA, eq(x, y)); print("FAIL accepted"); raise SystemExit(1)
except Bad as e:
    print("ok   x == y from the data alone is refused (%s)" % e)
print("all as expected")
