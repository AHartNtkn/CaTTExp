"""What canonicity needs from the general form of the rule
(notes/canonicity-one-coherence-rule.md). Run: python3 canonical.py

1. ind is one instance of the general form, over a disk.
2. Without a comparison cell, the general form does not fix its own value at refl: q : x = y over
   (x, w : x = x, y, c : x = y) is accepted, and q(x, refl) = refl is refused.
3. With the comparison cell (beta) as a second conclusion of the rule, comp of
   ind is beta followed by the unary-composite coherence.
"""
from check import *
import check

def show(name, ok):
    print("%-4s %s" % ("ok" if ok else "FAIL", name))
    if not ok: raise SystemExit(1)

def refused(f):
    try: f()
    except Bad: return True
    return False

x, y, c, w, d = map(V, "xycwd")
idx = lambda ctx: tuple(V(n) for n, _ in ctx)

def general(ctx, A, theta, A0, rho):
    return ("c", tuple(ctx), A, idx(ctx), (tuple(theta), A0, tuple(rho)))

def beta(t):
    """The type of the comparison cell of t, over the contracted context."""
    ctx, A, _, via = t[1:]
    base, _ = contract(ctx, *via[3:])
    return infer(dict(base), ("beta", ctx, A, idx(base), via))

# ---- 1. ind as one instance, for arbitrary heads p, q, a, b, u, v over (x, y, c)
CTX = (("x", None), ("y", None), ("c", eq(x, y)))
AT = {"y": x, "c": refl(x, None)}
def head(name, A):
    HEADS[name] = (CTX, A)
    return ("k", name, (x, y, c))
p, q = head("p", None), head("q", None)
a, b = head("a", ar(p, q)), head("b", ar(p, q))
u, v = head("u", ar(a, b, ar(p, q))), head("v", ar(a, b, ar(p, q)))
m, n = head("m", eq(a, b, ar(p, q))), head("n", eq(a, b, ar(p, q)))

def disk(A):
    """The disk context with one top cell of the shape of A, its type, and the
    arguments given by the ends of A."""
    ctx, args = [], []
    def go(B, pre):
        if B is None: return None
        C = go(B[1], pre + "'")
        s, t = pre + "0", pre + "1"
        ctx.extend([(s, C), (t, C)]); args.extend([B[2], B[3]])
        return (B[0], C, V(s), V(t))
    T = go(A, "p")
    return ctx + [("top", T)], T, args

def ind(A):
    A0 = sty(A, AT)
    th, T, args = disk(A0)
    return general((("x", None), ("d", A0)) + CTX[1:], A, th, T, args + [d])

for name, A in [("p -> q", ar(p, q)), ("p = q", eq(p, q)),
                ("a -> b", ar(a, b, ar(p, q))), ("a = b", eq(a, b, ar(p, q))),
                ("u -> v", ar(u, v, ar(a, b, ar(p, q)))), ("u = v", eq(u, v, ar(a, b, ar(p, q)))),
                ("m = n over a = b", eq(m, n, eq(a, b, ar(p, q))))]:
    t = ind(A)
    G = {"x": None, "d": sty(A, AT), "y": None, "c": eq(x, y)}
    show("ind at %s is one coherence" % name, infer(G, t) == A)
    E = beta(t)
    # beta : ind(x, refl) == (unary composite of d);  then unary composite == d
    th, T, args = disk(sty(A, AT))
    un = coh(th, eq(coh(th, T, *idx(th)), V("top"), T), *args, d)
    G0 = {"x": None, "d": sty(A, AT)}
    show("  comp: beta, then the unary composite",
         infer(G0, un) == eq(E[3], d, sty(A, AT)))
    refuse = lambda: infer(G0, coh((("x", None), ("d", sty(A, AT))), eq(E[2], d, sty(A, AT)), x, d))
    show("  not available without beta (as a plain coherence)", refused(refuse))

# ---- ind at p = q over (x, y, c), with q0 a variable: d must stay in the context
q0 = V("q0")
D1 = (("x", None), ("q0", None), ("d", eq(x, q0)), ("y", None), ("c", eq(x, y)))
A1 = eq(y, q0)
th, T, args = disk(eq(x, q0))
keep = ("c", D1, A1, idx(D1), (tuple(th), T, tuple(args + [d]), ("c",)))
show("ind at y = q, q a variable, with d kept", infer(dict(D1), keep) == A1)
b1 = beta(keep)
show("  its comparison speaks about d", b1[2] != b1[3] and "d" in fv_tm(b1[3]))
allc = ("c", D1, A1, idx(D1), (tuple(th), T, tuple(args + [d])))
show("  with d contracted too, that is refused", refused(lambda: infer(dict(D1), allc)))
loop = (("x", None), ("w", eq(x, x)))
show("a listed loop is refused", refused(lambda: contract(loop, ("w",))))

# ---- 2. the undetermined instance
D = (("x", None), ("w", eq(x, x)), ("y", None), ("c", eq(x, y)))
pt, U = (("u", None),), V("u")
qD = general(D, eq(x, y), pt, eq(U, U), (x,))
GD = dict(D)
show("q : x = y over (x, w, y, c)", infer(GD, qD) == eq(x, y))
G0 = {"x": None, "w": eq(x, x)}
q0 = stm(qD, {"y": x, "c": refl(x, None)})
show("q(x, refl) : x = x", infer(G0, q0) == eq(x, x))
TR = coh(CTX + (("z", None), ("d", eq(y, V("z")))), eq(x, V("z")), x, x, w, y, c)
show("w . c has the same type as q", infer(GD, TR) == eq(x, y))
L0 = tuple(G0.items())
goal = eq(q0, refl(x, None), eq(x, x))
show("q(x, refl) = refl is refused, plain form", refused(lambda: rule(L0, goal)))
# general form: every pattern has q(x, refl) either as a variable (then it is
# 'a loop is refl') or as a coherence with the impure index D
lo = (("x", None), ("l", eq(x, x)))
show("  ... with q(x, refl) as a variable",
     refused(lambda: rule(L0, goal, (lo, eq(V("l"), refl(x, None), eq(x, x)), (x, q0)))))
show("  ... with q(x, refl) in the pattern",
     refused(lambda: rule(L0, goal, (L0, goal, (x, w)))))
E = beta(qD)
show("beta : q(x, refl) = refl types", E == goal)
print("all as expected")
