"""Finite checks for the two notes. Python 3.10+, no packages.

First-order presentation with explicit pure tuples. A type is a flat globe
listing source and target in increasing dimension. A label includes its
generic data, dependent arity and computed output. The checks below use
one-sort, one-arrow telescopes and beta through dimension two. They test
the mathematical constructions, not a declaration serialization or Agda.
"""
from dataclasses import dataclass


@dataclass(frozen=True)
class Head:
    name: str
    slots: tuple
    result: tuple
    index: tuple = ()

    def __call__(self, *args):
        assert len(args) == len(self.slots)
        return App(self, args)


@dataclass(frozen=True)
class App:
    head: Head
    args: tuple


def sub(t, env):
    if isinstance(t, tuple):
        return tuple(sub(a, env) for a in t)
    if isinstance(t, App):
        return t.head(*sub(t.args, env))
    return env.get(t, t)


def support(t):
    if isinstance(t, App):
        return support(t.args)
    if isinstance(t, tuple):
        return set().union(*(support(a) for a in t))
    return {t}


def equal(a, b):
    assert a == b, "boundary mismatch"


def infer(g, t, match=equal):
    if not isinstance(t, App):
        return g[t]
    env = {}
    for (v, ty), a in zip(t.head.slots, t.args, strict=True):
        match(infer(g, a, match), sub(ty, env))
        env[v] = a
    return sub(t.head.result, env)


def check_type(g, ty):
    for i, t in enumerate(ty):
        equal(infer(g, t), ty[:i - i % 2])


def check_context(slots):
    g = {}
    for v, ty in slots:
        assert v not in g
        check_type(g, ty)
        g[v] = ty
    return g


A, B, C, f, h, k, i, j = "ABCfhkij"
objs = ((A, ()), (B, ()))
maps = objs + ((f, (A, B)), (h, (A, B)))
identity = Head("id", ((A, ()),), (A, A))
comp = Head(";", objs + ((f, (A, B)), (C, ()), (h, (B, C))), (A, C))
vertical = Head("*", maps + ((i, (A, B, f, h)), (k, (A, B)), (j, (A, B, h, k))),
                (A, B, f, k))
whisker = Head("whisker", maps + ((i, (A, B, f, h)), (C, ()), (k, (B, C))),
               (A, C, comp(A, B, f, C, k), comp(A, B, h, C, k)))
all1 = Head("all", ((A, ()),), ())
all2 = Head("all", objs, ())
pi = Head("pi", objs + ((f, (A, B)),), (all1(A), B))
X, x = "@X", "@x"


def model(s):
    return ((X, ()), (x, (s, X)))


def factor(g, s, bound, d):
    """Cut independent terms, give each a fresh globe, solve incidence equations."""
    y, z = bound
    actual = dict(g) | {y: (), z: (s, y)}
    ty = infer(actual, d)
    assert len(ty) >= 2 and ty[1] == y
    slots, witness = {}, {}

    def fresh(t, boundary):
        v = f"?{len(slots)}"
        slots[v] = boundary
        witness[v] = t
        return v

    def cut(t):
        if not support(t).intersection(bound):
            ends = ()
            for n, a in enumerate(infer(actual, t)):
                ends += (fresh(a, ends[:n - n % 2]),)
            return fresh(t, ends)
        if isinstance(t, App):
            return t.head(*(cut(a) for a in t.args))
        return {y: X, z: x}[t]

    data = tuple(map(cut, (s, *ty, d)))

    # Restart after a solution, so no pending equation retains stale variables.
    class Solved(Exception):
        pass

    def match(a, b):
        nonlocal data, slots
        if a == b:
            return
        if isinstance(a, tuple):
            for l, r in zip(a, b, strict=True):
                match(l, r)
        elif isinstance(a, str) and a in slots:
            needs = support(b)
            for v in reversed(slots):
                if v in needs:
                    needs |= support(slots[v])
            assert needs <= slots.keys() and a not in needs
            # Put the independent prerequisites of b first, in context order.
            order = sorted(slots, key=lambda v: v not in needs)
            slots = {v: sub(slots[v], {a: b}) for v in order if v != a}
            data = sub(data, {a: b})
            raise Solved
        elif isinstance(b, str) and b in slots:
            match(b, a)
        else:
            assert isinstance(a, App) and isinstance(b, App) and a.head == b.head
            match(a.args, b.args)

    while True:
        source, *ends, body = data
        scope = check_context(tuple(slots.items()) + model(source))
        try:
            for n, a in enumerate(ends):
                match(infer(scope, a, match), tuple(ends[:n - n % 2]))
            match(infer(scope, body, match), tuple(ends))
            break
        except Solved:
            continue
    rho = {v: witness[v] for v in slots}
    equal(sub(data, rho | {X: y, x: z}), (s, *ty, d))
    return tuple(slots.items()), tuple(rho.values()), data


def lift(g, s, bound, d, at=None):
    """Lambda or beta. Build the generic template before applying the witness."""
    params, rho, data = factor(g, s, bound, d)
    source, w, target, *faces, body = data
    assert target == X
    p = dict(params)
    b = all1(source)
    if at is None:
        out = (w, b) + tuple(lift(p, source, (X, x), a) for a in faces)
        label = Head("lambda", params, out, data)
        args = rho
    else:
        lam = lift(p, source, (X, x), body)
        proj = pi(source, X, x)
        if not faces:
            out = (w, X, comp(w, b, lam, X, proj), body)
        else:
            a, c = faces
            la, lc = infer(p, lam)[-2:]
            m, n = comp(w, b, la, X, proj), comp(w, b, lc, X, proj)
            ba, bc = (lift(p, source, (X, x), t, (X, x)) for t in faces)
            wh = whisker(w, b, la, lc, lam, X, proj)
            left = vertical(w, X, m, n, wh, c, bc)
            right = vertical(w, X, m, a, ba, c, body)
            out = (w, X, m, c, left, right)
        label = Head("beta", params + model(source), out, data)
        args = rho + at
    check_type(check_context(label.slots), out)
    return label(*args)


def test_unique():
    # S=(X,x:A->X), W=U2. Dictionary keys here are open syntax.
    g = {A: (), "Z": ()}
    u2 = all2(A, "Z")
    g[f] = (u2, A)
    generic = g | dict(model(A))
    body = comp(u2, A, f, X, x)
    equal(infer(generic, body), (u2, X))

    def lookup(entries, default):
        matches = {t for t in entries if isinstance(t, App) and t.head in (all1, all2)
                   and t.args[0] == A}
        assert len(matches) <= 1
        return next(iter(matches), default)

    entries = (A, X, u2, *body.args, body)
    middle = lookup(entries, all1(A))
    lam_end = lookup(entries, all1(A))
    pi_start = lookup((A, X), all1(A))
    assert middle == lam_end == u2 != pi_start
    lam = Head("lambda", tuple(g.items()), (u2, lam_end), (body,))(*g)
    proj = pi(A, A, identity(A))
    equal(infer(g, lam), (u2, middle))
    equal(infer(g, proj), (pi_start, A))
    try:
        infer(g, comp(u2, middle, lam, A, proj))
    except AssertionError as err:
        assert str(err) == "boundary mismatch"
    else:
        raise AssertionError("Stored accepted the incompatible composite")
    # Position's common choice of middle object makes the beta type form.
    good = lift(g, A, (X, x), body, (A, identity(A)))
    check_type(g, infer(g, good))


def test_nested():
    # K1/K2 and its direct instance after identifying the ambient objects.
    g = {A: ()}
    gx = g | dict(model(A))
    Y, y, Z, z = "YyZz"
    gy = gx | {Y: (), y: (X, Y)}
    yz = comp(X, Y, y, Z, z)
    inner = lift(gy, Y, (Z, z), yz)
    c = comp(A, X, x, Y, comp(X, all1(Y), inner, Y, pi(Y, Y, identity(Y))))
    tau = (X, identity(X))
    d = lift(gx, X, (Y, y), c, tau)
    b = infer(gx, d)[-1]
    equal(b, sub(c, dict(zip((Y, y), tau))))
    direct = lift(gx, X, (Z, z), comp(X, X, identity(X), Z, z))
    equal(sub(inner, {Y: X, y: identity(X)}), direct)
    sigma = (A, identity(A))
    outer = lift(g, A, (X, x), d, sigma)
    ty = infer(g, outer)
    check_type(g, ty)
    assert len(ty) == 6
    equal(ty[3], sub(b, {X: A, x: identity(A)}))
    for face in ty[-2:]:
        equal(infer(g, face), ty[:4])
    c0 = sub(c, {X: A, x: identity(A)})
    d0 = lift(g, A, (Y, y), c0, sigma)
    equal(sub(d, {X: A, x: identity(A)}), d0)


def test_substitutions():
    g = dict(objs) | {f: (A, B)}
    body = comp(A, B, f, X, x)
    for obj in (A, all1(A), all1(all1(A))):
        for r in (identity(obj), comp(obj, obj, identity(obj), obj, identity(obj))):
            env = {A: obj, B: obj, f: r}
            for at in (None, (B, identity(B))):
                before = lift(g, B, (X, x), body, at)
                after = lift({A: ()}, obj, (X, x), sub(body, env),
                             None if at is None else sub(at, env))
                equal(sub(before, env), after)
                check_type({A: ()}, infer({A: ()}, after))


def test_cell_parameter():
    # A 2-cell must be abstracted with its entire globe. Substitute a raw
    # beta for it, specializing both map faces to compound terms.
    g = dict(maps) | {i: (A, B, f, h)}
    d = whisker(A, B, f, h, i, X, x)
    base = {A: ()}
    unit = identity(A)
    composite = comp(A, A, unit, X, x)
    beta = lift(base, A, (X, x), composite, (A, unit))
    _, _, source, target = infer(base, beta)
    env = {A: A, B: A, f: source, h: target, i: beta}
    for at in (None, (B, identity(B))):
        generic = lift(g, B, (X, x), d, at)
        actual = lift(base, A, (X, x), sub(d, env),
                      None if at is None else sub(at, env))
        equal(sub(generic, env), actual)
        check_type(base, infer(base, actual))


if __name__ == "__main__":
    test_unique()
    test_nested()
    test_substitutions()
    test_cell_parameter()
    print("Passed unique-lookup counterexample, nested beta cylinder and 14 substitution checks")
