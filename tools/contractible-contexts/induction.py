"""The induction rule for ==, derived from the coherence rule.

A(y, c) is a cell type over Gamma, y : *, c : x == y whose ends are arbitrary
heads. From d : A(x, refl) we build ind : A(y, c), and comp : ind(x, refl) == d.
Checked for motives of dimension 1 and 2, of both kinds. Run: python3 induction.py
"""
from check import *
import check

x, y, c = V("x"), V("y"), V("c")
CTX = (("x", None), ("y", None), ("c", eq(x, y)))
AT = {"y": x, "c": refl(x, None)}
def head(name, A):
    HEADS[name] = (CTX, A)
    return ("k", name, (x, y, c))
def at(t): return stm(t, AT)
def idx(ctx): return tuple(V(n) for n, _ in ctx)

p, q = head("p", None), head("q", None)
a, b = head("a", ar(p, q)), head("b", ar(p, q))

def general(ctx, A, theta, A0, rho):
    return ("c", tuple(ctx), A, idx(ctx), (tuple(theta), A0, tuple(rho)))

INV = lambda u, v, m: coh(CTX, eq(y, x), u, v, m)
TR = lambda u, v, w, m, n: coh(CTX + (("z", None), ("d", eq(y, V("z")))), eq(x, V("z")), u, v, m, w, n)
ARR = lambda u, v, m: coh(CTX, ar(x, y), u, v, m)

# step 0: objects. e_p : p(x,refl) == p(y,c), then normalised at refl
def e0(p):
    e = general(CTX, eq(at(p), p), [("x", None)], eq(x, x), [at(p)])
    loop = at(e)                                   # p(x,refl) == p(x,refl)
    return TR(at(p), at(p), p, INV(at(p), at(p), loop), e)

# conjugation of f : u -> v by m : u == u', n : v == v'
CONJ_CTX = (("u", None), ("v", None), ("f", ar(V("u"), V("v"))),
            ("u'", None), ("m", eq(V("u"), V("u'"))),
            ("v'", None), ("n", eq(V("v"), V("v'"))))
def conj(kind, u, v, f, u1, m, v1, n):
    ctx = tuple((k, (kind,) + T[1:] if k == "f" else T) for k, T in CONJ_CTX)
    return coh(ctx, (kind, None, V("u'"), V("v'")), u, v, f, u1, m, v1, n)

G = dict(CTX)
def show(name, G, t, A):
    got = infer(G, t)
    print("%-4s %s" % ("ok" if got == A else "FAIL", name))
    if got != A: raise SystemExit(1)

show("e_p : p(x,refl) = p(y,c)", G, e0(p), eq(at(p), p))

# the loop context: conjugating f by two comparisons normalised at refl gives f
def loops(kind):
    U, W, V_, W2, f, m, n = map(V, ("u", "u1", "v", "v1", "f", "m", "n"))
    th = (("u", None), ("v", None), ("f", (kind, None, U, V_)),
          ("u1", None), ("m", eq(W, U)), ("v1", None), ("n", eq(W2, V_)))
    return th

def tr1(kind, z, p, q):
    return conj(kind, at(p), at(q), z, p, e0(p), q, e0(q))

for kind in ("ar", "eq"):
    d = V("d")
    A = (kind, None, p, q)
    G1 = {"x": None, "d": sty(A, AT), "y": None, "c": eq(x, y)}
    ind = tr1(kind, d, p, q)
    show("ind at p %s q" % kind, G1, ind, A)
    # comp: over Theta with free loops  m : u == u1, n : v == v1  and f : u1 -> v1
    U, U1, W, W1, f, m, n = map(V, ("u", "u1", "v", "v1", "f", "m", "n"))
    th = (("u", None), ("u1", None), ("m", eq(U, U1)), ("v", None), ("v1", None), ("n", eq(W, W1)),
          ("f", (kind, None, U1, W1)))
    norm = lambda s, t, l: TR(t, s, t, INV(s, t, l), l)       # l^-1 . l : t == t
    lhs = conj(kind, U1, W1, f, U1, norm(U, U1, m), W1, norm(W, W1, n))
    B0 = eq(lhs, f, (kind, None, U1, W1))
    lp = lambda p: at(general(CTX, eq(at(p), p), [("x", None)], eq(x, x), [at(p)]))
    rho = (at(p), at(p), lp(p), at(q), at(q), lp(q), d)
    comp_ = ("c", th, B0, rho)
    G0 = {"x": None, "d": sty(A, AT)}
    show("comp at p %s q: ind at refl = d" % kind, G0, comp_, eq(at(ind), d, sty(A, AT)))

    if kind == "ar":
        # step 1: e_a : tr(a(x,refl)) == a(y,c), by the same coherence as centre
        def e1(a):
            B = eq(tr1("ar", at(a), p, q), a, ar(p, q))
            e = general(CTX, B, th, B0, rho[:-1] + (at(a),))
            return e
        show("e_a : tr(a(x,refl)) = a(y,c)", G, e1(a), eq(tr1("ar", at(a), p, q), a, ar(p, q)))

# ---------- a motive of dimension 2: a(y,c) -> b(y,c), and a(y,c) == b(y,c) ----------
# The comparison e_a : tr(a(x,refl)) == a(y,c) is normalised so that at refl it
# is joined to the coherence r used in comp. Every cell below is a coherence.
u, v, f, f1, u1, v1, m, n = map(V, ("u", "v", "f", "f1", "u'", "v'", "m", "n"))
UV = ar(u, v)

def on_eq(K, s, t, l):
    """Conjugation by K applied to l : s == t, for s, t : u -> v."""
    ctx = CONJ_CTX[:2] + (("f", UV), ("f1", UV), ("l", eq(f, f1, UV))) + CONJ_CTX[3:]
    cj = lambda z: conj("ar", u, v, z, u1, m, v1, n)
    return coh(ctx, eq(cj(f), cj(f1), ar(u1, v1)), K[0], K[1], s, t, l, *K[2:])

def inv1(U, W, s, t, l):
    ctx = (("u", None), ("v", None), ("f", UV), ("f1", UV), ("l", eq(f, f1, UV)))
    return coh(ctx, eq(f1, f, UV), U, W, s, t, l)

def tr2(U, W, s, t, r, l, k):
    g = V("g")
    ctx = (("u", None), ("v", None), ("f", UV), ("f1", UV), ("l", eq(f, f1, UV)),
           ("g", UV), ("k", eq(f1, g, UV)))
    return coh(ctx, eq(f, g, UV), U, W, s, t, l, r, k)

# Theta: two loops m, n (kept apart as u == u1, v == v1) and f : u1 -> v1
U, U1, W, W1, M, N = map(V, ("u", "u1", "v", "v1", "m", "n"))
T1 = ar(U1, W1)
nm = lambda s, t, l: TR(t, s, t, INV(s, t, l), l)
K1 = (U1, W1, U1, nm(U, U1, M), W1, nm(W, W1, N))
LHS = lambda z: conj("ar", K1[0], K1[1], z, *K1[2:])
TH = (("u", None), ("u1", None), ("m", eq(U, U1)), ("v", None), ("v1", None), ("n", eq(W, W1)),
      ("f", T1))
B0 = eq(LHS(V("f")), V("f"), T1)
lp = lambda p: at(general(CTX, eq(at(p), p), [("x", None)], eq(x, x), [at(p)]))
RHO = (at(p), at(p), lp(p), at(q), at(q), lp(q))
P0, Q0 = at(p), at(q)
KA = (P0, Q0, p, e0(p), q, e0(q))             # conjugation data over Delta

def raw(a):
    return general(CTX, eq(tr1("ar", at(a), p, q), a, ar(p, q)), TH, B0, RHO + (at(a),))

def normal(a):
    """raw(a), corrected by the loop raw(a)(refl)^-1 . r on a(x,refl)."""
    a0, t0 = at(a), tr1("ar", at(a), p, q)
    r = ("c", TH, B0, RHO + (a0,))
    l = tr2(P0, Q0, a0, at(t0), a0, inv1(P0, Q0, at(t0), a0, at(raw(a))), r)
    return tr2(p, q, t0, t0, a, on_eq(KA, a0, a0, l), raw(a))

show("normalised e_a", G, normal(a), eq(tr1("ar", at(a), p, q), a, ar(p, q)))

def conj2(kind, *args):
    g, f2, g2 = map(V, ("g", "f'", "g'"))
    cj = lambda z: conj("ar", u, v, z, u1, m, v1, n)
    ctx = (CONJ_CTX[:2] + (("f", UV), ("g", UV), ("d", (kind, UV, f, g))) + CONJ_CTX[3:]
           + (("f'", ar(u1, v1)), ("j", eq(cj(f), f2, ar(u1, v1))),
              ("g'", ar(u1, v1)), ("k", eq(cj(g), g2, ar(u1, v1)))))
    return coh(ctx, (kind, ar(u1, v1), f2, g2), *args)

for kind in ("ar", "eq"):
    A = (kind, ar(p, q), a, b)
    A0, d = sty(A, AT), V("d")
    ind2 = conj2(kind, P0, Q0, at(a), at(b), d, p, e0(p), q, e0(q), a, normal(a), b, normal(b))
    show("ind at a %s b (dimension 2)" % kind, {"x": None, "d": A0, "y": None, "c": eq(x, y)}, ind2, A)

    # comp, first step: normal(a)(refl) is joined to r. Here raw(a)(refl) is a
    # variable i : LHS(f0) == f, so that f0 := f is not assumed.
    f0, f_, g_, i, wa, wb = map(V, ("f0", "f", "g", "i", "wa", "wb"))
    r_ = lambda z: ("c", TH, B0, (U, U1, M, W, W1, N, z))
    th1 = TH[:-1] + (("f0", T1), ("f", T1), ("i", eq(LHS(f0), f_, T1)))
    l = tr2(U1, W1, f_, LHS(f0), f0, inv1(U1, W1, LHS(f0), f_, i), r_(f0))     # f == f0
    fixed = tr2(U1, W1, LHS(f_), LHS(f0), f_, on_eq(K1, f_, f0, l), i)
    S = eq(r_(f_), fixed, eq(LHS(f_), f_, T1))
    s_ = lambda a: ("c", th1, S, RHO + (at(a), at(a), at(raw(a))))
    show("  r == normalised e_a at refl", {"x": None}, s_(a),
         eq(("c", TH, B0, RHO + (at(a),)), at(normal(a)), eq(at(tr1("ar", at(a), p, q)), at(a), ar(P0, Q0))))

    # second step: conjugation by cells wa == r, wb == r gives back d
    th2 = TH[:-1] + (("f", T1), ("g", T1), ("d", (kind, T1, f_, g_)),
                     ("wa", eq(LHS(f_), f_, T1)), ("sa", eq(r_(f_), wa, eq(LHS(f_), f_, T1))),
                     ("wb", eq(LHS(g_), g_, T1)), ("sb", eq(r_(g_), wb, eq(LHS(g_), g_, T1))))
    lhs2 = conj2(kind, U1, W1, f_, g_, d, *K1[2:], f_, wa, g_, wb)
    rho2 = RHO + (at(a), at(b), d, at(normal(a)), s_(a), at(normal(b)), s_(b))
    show("comp at a %s b: ind at refl = d" % kind, {"x": None, "d": A0},
         ("c", th2, eq(lhs2, d, (kind, T1, f_, g_)), rho2), eq(at(ind2), d, A0))
print("all as expected")
