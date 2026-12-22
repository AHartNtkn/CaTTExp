"""Syntactic steps of the counterexample in
semistrict-surface-heads-r7-final-reading-2026-12-22.md, section 1.

Raw terms are nested tuples.  Substitution replaces a variable together with
its evidence.  With display on, evidence of a marked variable carries the
variable and the boundary at which it is used.  This checks raw syntax only:
it does not check typing in T, or the interpretation."""

TOP = ("top",)
ONE = ("id", TOP)


def subst(t, s):
    if isinstance(t, str):
        return s.get(t, t)
    if t[0] in ("var", "hyp") and (t[0], t[1]) in s:
        return s[(t[0], t[1])]
    return (t[0],) + tuple(subst(x, s) for x in t[1:])


def var(x):
    return ("var", x)


def hyp(x, src, tgt, display):
    return ("ev", var(x), src, tgt, ("hyp", x)) if display else ("hyp", x)


def Z(e):
    return ("O", TOP, ONE, ("inst", e, TOP))


for display in (False, True):
    f, u = var("f"), var("u")
    f1 = ("comp", f, ("id", var("y")))
    clause = Z(hyp("a", u, u, display))          # a : u => u
    goal = Z(hyp("alpha", f1, f, display))       # alpha : f;1 => f
    delta = {("var", "i"): var("x"), ("var", "k"): var("y"), ("var", "u"): f,
             ("var", "a"): var("alpha"), ("hyp", "a"): ("hyp", "alpha")}
    assert (subst(clause, delta) == goal) == (not display)
    # For no value of u is the parameter's boundary (u, u) equal to (f;1, f).
    assert f1 != f
    print("display", display, ": instance identical to goal:", subst(clause, delta) == goal)
