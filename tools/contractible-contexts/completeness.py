"""What the one operation eqv gives, together with the coherence rule.

    eqv  : x == y        for t : x -> y,  s, s2 : y -> x,  l : s;t == 1_y,  r : t;s2 == 1_x
    eqv0 : |eqv| == t

Run: python3 completeness.py
"""
from check import *

O = None
x, y, z, s, s2, t, c, d, j, l, r, w, n, f = map(V, "x y z s s2 t c d j l r w n f".split())

def arrow(u, v, m): return coh([("x", O), ("y", O), ("c", eq(x, y))], ar(x, y), u, v, m)
def inv(u, v, m): return coh([("x", O), ("y", O), ("c", eq(x, y))], eq(y, x), u, v, m)
def show(name, G, tm, A):
    got = infer(G, tm)
    print("%-4s %s" % ("ok" if got == A else "FAIL", name))
    if got != A:
        raise SystemExit(1)

DATA = (("x", O), ("y", O), ("t", ar(x, y)), ("s", ar(y, x)),
        ("l", eq(comp(y, x, y, s, t), ident(y), ar(y, y))), ("s2", ar(y, x)),
        ("r", eq(comp(x, y, x, t, s2), ident(x), ar(x, x))))
HEADS["eqv"] = (DATA, eq(x, y))
me = tuple(V(a) for a, _ in DATA)
E = ("k", "eqv", me)
HEADS["eqv0"] = (DATA, eq(arrow(x, y, E), t, ar(x, y)))
E0 = ("k", "eqv0", me)
G = dict(DATA)
CTD = (("c", eq(x, y)), ("t", ar(x, y)), ("d", eq(arrow(x, y, c), t, ar(x, y))))
back = arrow(y, x, inv(x, y, c))

def names(ctx): return [V(a) for a, _ in ctx]

# Each side of the inverse data is treated once: (s, l), and (s2, r), which is
# the same with all arrows turned round. In the turned reading t goes from q to p.
def side_of_data(turned):
    p, q = (y, x) if turned else (x, y)
    P, Q = p[1], q[1]
    A = (lambda u, v: ar(v, u)) if turned else ar
    def C(u, v, k, a, b): return comp(k, v, u, b, a) if turned else comp(u, v, k, a, b)
    def pt(u, v, name):                    # objects and arrow in pasting order
        first, second = (v, u) if turned else (u, v)
        return ((first[1], O), (second[1], O), (name, A(u, v)))
    say = lambda text: text + (" (the side s2, r)" if turned else " (the side s, l)")

    # s : z -> p is general, so that the contracted context is z, p, s
    W = eq(C(z, p, q, s, t), j, A(z, q))                 # s;t == j
    N = eq(C(z, q, p, j, back), s, A(z, p))              # j;|c^-1| == s
    MC = pt(z, p, "s") + ((Q, O),) + CTD + (("j", A(z, q)), ("w", W))
    M = coh(MC, N, *names(MC))
    # for the way back, j;|c^-1| == s eliminates s, so z -> q is the base
    LC = pt(z, q, "j") + ((P, O),) + CTD + (("s", A(z, p)), ("n", N))
    L = coh(LC, W, *names(LC))

    g, h = (s2, r) if turned else (s, l)
    at = {"z": q, "j": ident(q), "s": g, "c": E, "d": E0, "w": h}
    m, bk, B = stm(M, at), arrow(y, x, inv(x, y, E)), A(q, p)
    unit = coh(pt(q, p, "f"), eq(f, C(q, q, p, ident(q), f), B), *(
        [y, x, bk]))
    show(say("the inverse of eqv is the given one"), G,
         trans(bk, C(q, q, p, ident(q), bk), g, unit, m), eq(bk, g, ar(y, x)))

    # the round trip: nothing is lost by passing from w to n
    LM = stm(L, {"n": M})
    show(say("round trip: L(M(w)) == w"), dict(MC),
         coh(MC, eq(LM, w, W), *names(MC)), eq(LM, w, W))

    # (s, L(n)) is joined to the standard pair (s0, L(refl)), which depends on
    # c, t, d only. The cell between the first entries is n, and the second
    # entries agree over it.
    s0 = C(z, q, p, j, back)
    L0 = stm(L, {"s": s0, "n": refl(s0, A(z, p))})
    f1, k = V("f1"), V("k")
    WC = pt(z, p, "f") + (("f1", A(z, p)), ("k", eq(f, f1, A(z, p))), (Q, O), ("t", A(p, q)))
    if turned:
        WC = (("x", O), ("y", O), ("t", ar(x, y)), ("z", O), ("f", ar(y, z)),
              ("f1", ar(y, z)), ("k", eq(f, f1, ar(y, z))))
    wh = stm(coh(WC, eq(C(z, p, q, f, t), C(z, p, q, f1, t), A(z, q)), *names(WC)),
             {"f": s0, "f1": s, "k": n})
    over = cancel(z, q, A, C(z, p, q, s0, t), C(z, p, q, s, t), j, wh, L0)
    show(say("the second entries agree over n"), dict(LC),
         coh(LC, eq(L, over, W), *names(LC)), eq(L, over, W))

P = ar(y, x)
def trans(a, b, e, p, q):
    f1, f2, k1, k2 = map(V, ("f1", "f2", "k1", "k2"))
    return coh([("y", O), ("x", O), ("f", P), ("f1", P), ("k1", eq(f, f1, P)),
                ("f2", P), ("k2", eq(f1, f2, P))], eq(f, f2, P), y, x, a, b, p, e, q)
def cancel(u, v, A, a, b, e, p, q):
    """from p : a == b and q : a == e, the cell b == e"""
    f1, f2, k1, k2 = map(V, ("f1", "f2", "k1", "k2"))
    T = A(x, y)
    lo, hi = (T[2], T[3])
    real = A(u, v)
    return coh([(lo[1], O), (hi[1], O), ("f", T), ("f1", T), ("k1", eq(f, f1, T)),
                ("f2", T), ("k2", eq(f, f2, T))], eq(f1, f2, T), real[2], real[3], a, b, p, e, q)

side_of_data(False)
side_of_data(True)

# c == ê(|c|), where ê is eqv corrected to be refl at the identity
Cx = (("x", O), ("y", O), ("c", eq(x, y)))
bc = arrow(y, x, inv(x, y, c))
fwd = arrow(x, y, c)
lc = coh(Cx, eq(comp(y, x, y, bc, fwd), ident(y), ar(y, y)), x, y, c)
rc = coh(Cx, eq(comp(x, y, x, fwd, bc), ident(x), ar(x, x)), x, y, c)
Ec = ("k", "eqv", (x, y, fwd, bc, lc, bc, rc))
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
