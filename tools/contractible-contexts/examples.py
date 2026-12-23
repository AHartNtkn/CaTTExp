"""Examples and non-examples for check.py. Run: python3 examples.py"""
from check import *

x, y, z, w = map(V, "xyzw")
O = None
ok = bad = 0

def good(name, ctx, A, want):
    global ok, bad
    try:
        got = rule(tuple(ctx), A)
    except Bad as e:
        got = "rejected (%s)" % e
    flag = got == want
    ok, bad = ok + flag, bad + (not flag)
    print("%-4s %-58s %s" % ("ok" if flag else "FAIL", name, got))
    return lambda *a: coh(ctx, A, *a)

def reject(name, ctx, A):
    global ok, bad
    try:
        got = rule(tuple(ctx), A)
        flag = False
    except Bad as e:
        got, flag = "rejected (%s)" % e, True
    ok, bad = ok + flag, bad + (not flag)
    print("%-4s %-58s %s" % ("ok" if flag else "FAIL", name, got))

C, P = "coherence", "operation"
c, d, f, g, t = map(V, "cdfgt")
c1 = [("x", O), ("y", O), ("c", eq(x, y))]
c2 = c1 + [("z", O), ("d", eq(y, z))]

# O1, O2
arrow = good("|c| : x -> y", c1, ar(x, y), C)
inv = good("inverse: y = x", c1, eq(y, x), C)
trans = good("composite: x = z", c2, eq(x, z), C)
good("c = c", c1, eq(c, c, eq(x, y)), C)
good("cancel: c.c^-1 = refl", c1, eq(trans(x, y, c, x, inv(x, y, c)), refl(x, O), eq(x, x)), C)
good("involution: (c^-1)^-1 = c", c1, eq(inv(y, x, inv(x, y, c)), c, eq(x, y)), C)
good("(c.d)^-1 = d^-1.c^-1", c2,
     eq(inv(x, z, trans(x, y, c, z, d)),
        trans(z, y, inv(y, z, d), x, inv(x, y, c)), eq(z, x)), C)
good("|c.d| = |c|;|d|", c2,
     eq(arrow(x, z, trans(x, y, c, z, d)),
        comp(x, y, z, arrow(x, y, c), arrow(y, z, d)), ar(x, z)), C)
good("|refl| = 1", [("x", O)], eq(arrow(x, x, refl(x, O)), ident(x), ar(x, x)), C)

# mixed contexts
m = [("x", O), ("z", O), ("f", ar(x, z)), ("y", O), ("c", eq(x, y))]
move = good("move f : x -> z to y -> z along c", m, ar(y, z), P)
good("  the moved f at refl is f", [("x", O), ("z", O), ("f", ar(x, z))],
     eq(move(x, z, f, x, refl(x, O)), f, ar(x, z)), C)
good("  the moved f is |c^-1| ; f", m,
     eq(move(x, z, f, y, c), comp(y, x, z, arrow(y, x, inv(x, y, c)), f), ar(y, z)), C)
f2 = V("f2")
wh = [("x", O), ("y", O), ("f", ar(x, y)), ("f2", ar(x, y)), ("c", eq(f, f2, ar(x, y))),
      ("z", O), ("g", ar(y, z))]
good("whisker: f;g = f';g for c : f = f'", wh,
     eq(comp(x, y, z, f, g), comp(x, y, z, f2, g), ar(x, z)), C)

# coherences of CaTT are invertible at once
h = V("h")
a3 = [("x", O), ("y", O), ("f", ar(x, y)), ("z", O), ("g", ar(y, z)), ("w", O), ("h", ar(z, w))]
L = comp(x, z, w, comp(x, y, z, f, g), h)
R = comp(x, y, w, f, comp(y, z, w, g, h))
as_eq = good("associator as a cell of type =", a3, eq(L, R, ar(x, w)), C)
good("associator as an arrow", a3, ar(L, R, ar(x, w)), C)

# a hypothesis "t is invertible" is two groups (E)
e = V("e")
hyp = c1 + [("t", ar(x, y)), ("e", eq(arrow(x, y, c), t, ar(x, y)))]
t2, q = V("t2"), V("q")
good("t = t', t invertible => t' invertible (cell)",
     hyp + [("t2", ar(x, y)), ("q", eq(t, t2, ar(x, y)))], eq(x, y), C)
good("  its arrow is t'",
     hyp + [("t2", ar(x, y)), ("q", eq(t, t2, ar(x, y)))],
     eq(arrow(x, y, c), t2, ar(x, y)), C)

# inverse data (see completeness.py for the operation that uses it)
s, s2 = V("s"), V("s2")
B = [("x", O), ("y", O), ("t", ar(x, y)), ("s", ar(y, x)), ("s2", ar(y, x)),
     ("l", eq(comp(y, x, y, s, t), ident(y), ar(y, y))),
     ("r", eq(comp(x, y, x, t, s2), ident(x), ar(x, x)))]

# what must fail
reject("inverse of a plain arrow", [("x", O), ("y", O), ("f", ar(x, y))], ar(y, x))
reject("a plain arrow gives x = y", [("x", O), ("y", O), ("f", ar(x, y))], eq(x, y))
reject("a loop c : x = x is refl", [("x", O), ("c", eq(x, x))], eq(c, refl(x, O), eq(x, x)))
reject("two cells c, d : x = y are joined", c1 + [("d", eq(x, y))], eq(c, d, eq(x, y)))
la = [("x", O), ("y", O), ("t", ar(x, y)), ("s", ar(y, x)), ("s2", ar(y, x)),
      ("l", ar(comp(y, x, y, s, t), ident(y), ar(y, y))),
      ("r", ar(comp(x, y, x, t, s2), ident(x), ar(x, x)))]
reject("inverse data with arrows for l, r (an adjunction)", la, eq(x, y))
reject("inverse data by coherence alone", B, eq(x, y))
reject("only one side of the inverse data", B[:4] + [B[5]], eq(x, y))
reject("move f backwards to its other end", m, ar(z, y))
al, be, g2 = V("al"), V("be"), V("g2")
two = [("x", O), ("y", O), ("f", ar(x, y)), ("f2", ar(x, y)), ("al", ar(f, f2, ar(x, y))),
       ("z", O), ("g", ar(y, z)), ("g2", ar(y, z)), ("be", ar(g, g2, ar(y, z)))]
fg, fg2 = comp(x, y, z, f, g), comp(x, y, z, f2, g2)
reject("two cells that could be interchanged: not decided", two, ar(fg, fg2, ar(x, z)))
print("%d as expected, %d not" % (ok, bad))
raise SystemExit(bad != 0)
