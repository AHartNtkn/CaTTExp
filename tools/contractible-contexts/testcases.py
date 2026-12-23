"""The cases of notes/invertible-coherence-test-cases.md. Run: python3 testcases.py

whisker and along are single coherences. In cancel and Lemma R some ends are
composites or identities. There the composite is named by a variable, the cell is
one coherence, and the case is an instance of it followed by unit laws.
"""
from check import *

O = None
def N(s): return [V(n) for n in s.split()]
def arrow(a, b, m):
    x, y, c = N("x y c")
    return coh([("x", O), ("y", O), ("c", eq(x, y))], ar(x, y), a, b, m)
def arrow1(u, v, a, b, m):
    x, y, f, g, c = N("x y f g c")
    return coh([("x", O), ("y", O), ("f", ar(x, y)), ("g", ar(x, y)), ("c", eq(f, g, ar(x, y)))],
               ar(f, g, ar(x, y)), u, v, a, b, m)
def inv(a, b, m):
    x, y, c = N("x y c")
    return coh([("x", O), ("y", O), ("c", eq(x, y))], eq(y, x), a, b, m)
def case(name, ctx, A, want="coherence"):
    try:
        got = rule(tuple(ctx), A)
    except Bad as e:
        got = "refused"
    print("%-4s %-52s %s" % ("ok" if got == want else "FAIL", name, got))
    if got != want:
        raise SystemExit(1)

# whisker: s : P -> Q, phi : f => g with Inv(phi) = (c, w)
P, Q, R, s, f, g, phi, c, w = N("P Q R s f g phi c w")
H = ar(Q, R)
ctx = [("P", O), ("Q", O), ("s", ar(P, Q)), ("R", O), ("f", H), ("g", H), ("c", eq(f, g, H)),
       ("phi", ar(f, g, H)), ("w", eq(arrow1(Q, R, f, g, c), phi, ar(f, g, H)))]
sf, sg = comp(P, Q, R, s, f), comp(P, Q, R, s, g)
def whisk(p):
    x, y, z, k, a, b, q = N("x y z k a b q")
    return coh([("x", O), ("y", O), ("k", ar(x, y)), ("z", O), ("a", ar(y, z)), ("b", ar(y, z)),
                ("q", ar(a, b, ar(y, z)))], ar(comp(x, y, z, k, a), comp(x, y, z, k, b), ar(x, z)),
               P, Q, s, R, f, g, p)
case("whisker: s;f == s;g", ctx, eq(sf, sg, ar(P, R)))
cw = coh(ctx, eq(sf, sg, ar(P, R)), *[V(n) for n, _ in ctx])
case("whisker: its arrow is s <| phi", ctx,
     eq(arrow1(P, R, sf, sg, cw), whisk(phi), ar(sf, sg, ar(P, R))))

# along: e : x == x', F x := (k ; x) for a cell x : Q -> R, Inv(F x) given at a general target
x, x1, e, j, c0, w0 = N("x x1 e j c0 w0")
ctx = [("P", O), ("Q", O), ("s", ar(P, Q)), ("R", O), ("x", H), ("x1", H), ("e", eq(x, x1, H)),
       ("j", ar(P, R)), ("c0", eq(comp(P, Q, R, s, x), j, ar(P, R)))]
case("along: F x == j gives F x' == j", ctx, eq(comp(P, Q, R, s, x1), j, ar(P, R)))

# cancel: phi : a -> b, psi : b -> z with Inv(psi), and phi ; psi == j
a, b, z, psi, c2, w2, w1 = N("a b z psi c2 w2 w1")
ctx = [("a", O), ("b", O), ("phi", ar(a, b)), ("z", O), ("c2", eq(b, z)), ("psi", ar(b, z)),
       ("w2", eq(arrow(b, z, c2), psi, ar(b, z))), ("j", ar(a, z)),
       ("w1", eq(comp(a, b, z, phi, psi), j, ar(a, z)))]
case("cancel, step 1: phi == j ; |c2^-1|", ctx,
     eq(phi, comp(a, z, b, j, arrow(z, b, inv(b, z, c2))), ar(a, b)))
c1, v1 = N("c1 v1")
ctx = [("a", O), ("z", O), ("c1", eq(a, z)), ("j", ar(a, z)), ("v1", eq(arrow(a, z, c1), j, ar(a, z))),
       ("b", O), ("c2", eq(b, z)), ("phi", ar(a, b)),
       ("w", eq(comp(a, z, b, j, arrow(z, b, inv(b, z, c2))), phi, ar(a, b)))]
case("cancel, step 2: a == b", ctx, eq(a, b))
cab = coh(ctx, eq(a, b), *[V(n) for n, _ in ctx])
case("cancel, step 2: its arrow is phi", ctx, eq(arrow(a, b, cab), phi, ar(a, b)))

# Lemma R: s ; d == j, d ; r == k give j ; r == s ; k. Then take j, k identities.
A, B, C, D, d, r, k, zeta = N("A B C D d r k zeta")
ctx = [("A", O), ("B", O), ("s", ar(A, B)), ("C", O), ("d", ar(B, C)), ("D", O), ("r", ar(C, D)),
       ("j", ar(A, C)), ("c", eq(comp(A, B, C, s, d), j, ar(A, C))),
       ("k", ar(B, D)), ("zeta", eq(comp(B, C, D, d, r), k, ar(B, D)))]
case("Lemma R: j ; r == s ; k", ctx, eq(comp(A, C, D, j, r), comp(A, B, D, s, k), ar(A, D)))

# inverse data is never contracted, with one inverse or with two
x, y, t, s, s2, l, r = N("x y t s s2 l r")
one = [("x", O), ("y", O), ("t", ar(x, y)), ("s", ar(y, x))]
L = lambda s: eq(comp(y, x, y, s, t), ident(y), ar(y, y))
Rr = lambda s: eq(comp(x, y, x, t, s), ident(x), ar(x, x))
case("one inverse, two cancellations", one + [("l", L(s)), ("r", Rr(s))], eq(x, y), "refused")
case("two inverses", one + [("s2", ar(y, x)), ("l", L(s)), ("r", Rr(s2))], eq(x, y), "refused")
print("all as expected")
