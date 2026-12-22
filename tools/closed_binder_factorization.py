"""Randomized check of the factorization lemma for closed binders.

Object: conjectures/answered/closed-binder-stored-outputs-translation-2026-12-22.md, section 2.
Written independently of the response's script. That script covers one sort and
one arrow; this one covers telescopes with several sorts and arrows, bodies of
dimension 1 and 2, nested applications with dependent types, and demanded marks.

A term is a variable (str) or (label, args). A type is a tuple listing
source, target in increasing dimension. For random typed data D over G, Delta it
computes the generic data D*, the context P and rho, and checks that
  1. P and D* type-check, marks included;
  2. D*[rho] = D literally;
  3. for a random typed u : H -> G, D[u] has the same P and D*, and tuple rho u;
  4. the solving step never meets a dependency cycle or a bound variable.
"""
import random
import sys

# label -> (formal context, result type, mark rule)
# mark rule: None = never, True = always, tuple = positions that must be marked
SIG = {}


def app(l, *a):
    assert len(a) == len(SIG[l][0]), l
    return (l, a)


def sub(t, e):
    if isinstance(t, str):
        return e.get(t, t)
    return (t[0], tuple(sub(a, e) for a in t[1]))


def subty(ty, e):
    return tuple(sub(t, e) for t in ty)


def fv(t):
    return {t} if isinstance(t, str) else set().union(set(), *map(fv, t[1]))


def ty_of(g, t):
    if isinstance(t, str):
        return g[t]
    ctx, res, _ = SIG[t[0]]
    return subty(res, {v: a for (v, _), a in zip(ctx, t[1])})


DEMAND = {"inv": 5}          # inverse of a 2-cell: its last argument is marked


def marked(t):
    if isinstance(t, str):
        return False
    m = SIG[t[0]][2]
    return m is True or (m is not None and all(marked(t[1][i]) for i in m))


def check(g, t):
    """Full type check; returns the type."""
    if isinstance(t, str):
        return g[t]
    ctx, res, _ = SIG[t[0]]
    e = {}
    for (v, ty), a in zip(ctx, t[1]):
        assert check(g, a) == subty(ty, e), "ill-typed"
        e[v] = a
    if t[0] in DEMAND:
        assert marked(t[1][DEMAND[t[0]]]), "unmarked"
    return subty(res, e)


def check_ty(g, ty):
    for i, t in enumerate(ty):
        assert check(g, t) == ty[: i - i % 2]


def comp(a, b, f, c, h):
    return app(";", a, b, f, c, h)


O2 = [("a", ()), ("b", ())]
F = [("f", ("a", "b")), ("h", ("a", "b"))]
SIG["id"] = ([("a", ())], ("a", "a"), None)
SIG[";"] = (O2 + [("f", ("a", "b")), ("c", ()), ("h", ("b", "c"))], ("a", "c"), None)
SIG["all"] = ([("a", ())], (), None)
SIG["all2"] = (O2, (), None)
SIG["pi"] = (O2 + [("f", ("a", "b"))], (app("all", "a"), "b"), None)
SIG["lam"] = (O2 + [("f", ("a", "b"))], ("a", app("all2", "b", "a")), None)
SIG["*"] = (O2 + F + [("i", ("a", "b", "f", "h")), ("k", ("a", "b")),
                      ("j", ("a", "b", "h", "k"))], ("a", "b", "f", "k"), (4, 6))
SIG["wr"] = (O2 + F + [("i", ("a", "b", "f", "h")), ("c", ()), ("k", ("b", "c"))],
             ("a", "c", comp("a", "b", "f", "c", "k"), comp("a", "b", "h", "c", "k")), (4,))
SIG["wl"] = ([("c", ())] + O2 + [("k", ("c", "a"))] + F + [("i", ("a", "b", "f", "h"))],
             ("c", "b", comp("c", "a", "k", "b", "f"), comp("c", "a", "k", "b", "h")), (6,))
SIG["ru"] = (O2 + [("f", ("a", "b"))],
             ("a", "b", comp("a", "b", "f", "b", app("id", "b")), "f"), True)
SIG["inv"] = (O2 + F + [("_", ()), ("i", ("a", "b", "f", "h"))], ("a", "b", "h", "f"), True)
# "inv" carries a spare object argument, a hidden parameter that no type mentions.


class Cycle(Exception):
    pass


class Restart(Exception):
    pass


def factor(g, delta, data, demands=True):
    """delta: list of (name, type), bound. data: list of (term, prescribed type or None);
    a prescribed type is a tuple of terms over g, delta. Returns P, rho, pattern."""
    bound = [v for v, _ in delta]
    full = dict(g) | dict(delta)
    ren = {v: f"@{i}" for i, v in enumerate(bound)}
    P, wit, n = [], {}, [0]

    def new(t, ty):
        v = f"?{n[0]}"
        n[0] += 1
        P.append((v, ty))
        wit[v] = t
        return v

    def cut(t, dem=False):
        if not fv(t) & set(bound) and not (dem and demands):
            ends = ()
            for i, a in enumerate(ty_of(full, t)):
                ends += (new(a, ends[: i - i % 2]),)
            return new(t, ends)
        if isinstance(t, str):
            assert not dem, "demand at a variable"
            return ren[t]
        rule = SIG[t[0]][2]
        need = set(rule) if dem and isinstance(rule, tuple) else set()
        if t[0] in DEMAND:
            need.add(DEMAND[t[0]])
        return (t[0], tuple(cut(a, i in need) for i, a in enumerate(t[1])))

    st = {"D": [(ren[v], tuple(map(cut, ty))) for v, ty in delta],
          "B": [(cut(t), tuple(map(cut, ty))) for t, ty in data]}

    def solve(p, t):
        flex = dict(P)
        need = fv(t)
        if not need <= set(flex) or p in need:
            raise Cycle
        for v, ty in reversed(P):
            if v in need:
                need |= set().union(set(), *map(fv, ty))
        if p in need:
            raise Cycle
        e = {p: t}
        P[:] = [(v, subty(ty, e)) for v, ty in
                [x for x in P if x[0] in need] + [x for x in P if x[0] not in need and x[0] != p]]
        for k in st:
            st[k] = [(sub(a, e), subty(ty, e)) for a, ty in st[k]]
        raise Restart

    def eq(a, b):
        if a == b:
            return
        fa, fb = (isinstance(x, str) and x[0] == "?" for x in (a, b))
        if fa and fb and int(b[1:]) > int(a[1:]):
            a, b = b, a
        if fa:
            solve(a, b)
        if fb:
            solve(b, a)
        assert not isinstance(a, str) and not isinstance(b, str) and a[0] == b[0], "clash"
        for x, y in zip(a[1], b[1]):
            eq(x, y)

    def eqty(a, b):
        assert len(a) == len(b)
        for x, y in zip(a, b):
            eq(x, y)

    def fit(sc, t):
        if isinstance(t, str):
            return sc[t]
        ctx, res, _ = SIG[t[0]]
        e = {}
        for (v, ty), a in zip(ctx, t[1]):
            eqty(fit(sc, a), subty(ty, e))
            e[v] = a
        return subty(res, e)

    def pass_():
        sc = dict(P)
        for v, ty in st["D"]:
            for i, a in enumerate(ty):
                eqty(fit(sc, a), ty[: i - i % 2])
            sc[v] = ty
        for t, ty in st["B"]:
            for i, a in enumerate(ty):
                eqty(fit(sc, a), ty[: i - i % 2])
            eqty(fit(sc, t), ty)

    steps = 0
    while True:
        try:
            pass_()
            break
        except Restart:
            steps += 1
            assert steps <= n[0]
    rho = {v: wit[v] for v, _ in P}
    back = rho | {b: a for a, b in ren.items()}
    assert [(sub(t, back), subty(ty, back)) for t, ty in st["B"]] == [(t, tuple(ty)) for t, ty in data]
    assert [subty(ty, back) for _, ty in st["D"]] == [tuple(ty) for _, ty in delta]
    sc = {}
    for v, ty in P + st["D"]:
        check_ty(sc, ty)
        sc[v] = ty
    for t, ty in st["B"]:
        check_ty(sc, ty)
        assert check(sc, t) == ty
    return tuple(P), tuple(rho.values()), repr(st), steps


# Random typed terms

def objects(g):
    return [v for v, ty in g.items() if ty == ()]


def rand_obj(r, obs, d=1):
    if d == 0 or r.random() < .6:
        return r.choice(obs)
    if r.random() < .5:
        return app("all", rand_obj(r, obs, d - 1))
    return app("all2", rand_obj(r, obs, d - 1), rand_obj(r, obs, d - 1))


def rand_map(r, g, d):
    """A random map (term, source, target) in scope g."""
    ms = [(v, *ty) for v, ty in g.items() if len(ty) == 2]
    k = r.random()
    if d and k < .5:
        f, a, b = rand_map(r, g, d - 1)
        for _ in range(12):
            h, b2, c = rand_map(r, g, d - 1)
            if b2 == b:
                return comp(a, b, f, c, h), a, c
        return comp(a, b, f, b, app("id", b)), a, b
    if d and k < .62:
        f, a, b = rand_map(r, g, d - 1)
        return app("pi", a, b, f), app("all", a), b
    if d and k < .74:
        f, a, b = rand_map(r, g, d - 1)
        return app("lam", a, b, f), a, app("all2", b, a)
    if ms and k < .95:
        return r.choice(ms)
    a = rand_obj(r, objects(g))
    return app("id", a), a, a


def rand_cell(r, g, d, mk=False):
    cs = [(v, *ty) for v, ty in g.items() if len(ty) == 4]
    k = r.random()
    if d and k < .25:
        i, a, b, f, h = rand_cell(r, g, d - 1, mk)
        m, _, c = next(((m, x, y) for m, x, y in (rand_map(r, g, 1) for _ in range(12)) if x == b),
                       (app("id", b), b, b))
        return (app("wr", a, b, f, h, i, c, m), a, c, comp(a, b, f, c, m), comp(a, b, h, c, m))
    if d and k < .45:
        i, a, b, f, h = rand_cell(r, g, d - 1, mk)
        m, c, _ = next(((m, x, y) for m, x, y in (rand_map(r, g, 1) for _ in range(12)) if y == a),
                       (app("id", a), a, a))
        return (app("wl", c, a, b, m, f, h, i), c, b, comp(c, a, m, b, f), comp(c, a, m, b, h))
    if d and k < .65:
        i, a, b, f, h = rand_cell(r, g, d - 1, True)
        return app("inv", a, b, f, h, rand_obj(r, objects(g)), i), a, b, h, f
    if d and k < .8:
        i, a, b, f, h = rand_cell(r, g, d - 1, True)
        j = app("inv", a, b, f, h, r.choice(objects(g)), i)
        return app("*", a, b, f, h, i, f, j), a, b, f, f
    if cs and not mk and k < .95:
        return r.choice(cs)
    f, a, b = rand_map(r, g, 1)
    return app("ru", a, b, f), a, b, comp(a, b, f, b, app("id", b)), f


def rand_ctx(r, tag, nobj, nmap, ncell):
    g = {f"{tag}{i}": () for i in range(nobj)}
    for i in range(nmap):
        obs = objects(g)
        g[f"{tag}m{i}"] = (rand_obj(r, obs), rand_obj(r, obs))
    for i in range(ncell):
        ms = [ty for ty in g.values() if len(ty) == 2]
        if ms:
            a, b = r.choice(ms)
            ps = [v for v, ty in g.items() if ty == (a, b)]
            g[f"{tag}c{i}"] = (a, b, r.choice(ps), r.choice(ps))
    return g


def rand_sub(r, g, h):
    """A random typed u : h -> g, or None. Objects are often identified."""
    e = {}
    obs = objects(h)
    for v, ty in g.items():
        ty = subty(ty, e)
        if ty == ():
            e[v] = rand_obj(r, obs[: 1 + (r.random() < .5)])
            continue
        for _ in range(60):
            t = rand_map(r, h, 2) if len(ty) == 2 else rand_cell(r, h, 1)
            if t[1:] == ty:
                break
        else:
            if len(ty) == 2 and ty[0] == ty[1]:
                t = (app("id", ty[0]),)
            else:
                return None
        e[v] = t[0]
    return e


def main(seed, trials):
    r = random.Random(seed)
    st = dict(data=0, subs=0, collapse=0, solved=0, marks=0, control=0)
    while st["data"] < trials:
        g = rand_ctx(r, "g", r.randint(1, 3), r.randint(0, 3), r.randint(0, 2))
        ns = r.randint(1, 3)
        delta = [(f"X{i}", ()) for i in range(ns)]
        for i in range(r.randint(1, 3)):
            s = r.choice([rand_obj(r, objects(g)), f"X{r.randrange(ns)}"])
            delta.append((f"x{i}", (s, f"X{r.randrange(ns)}")))
        full = g | dict(delta)
        two = r.random() < .6
        for _ in range(80):
            t = rand_cell(r, full, 3) if two else rand_map(r, full, 3)
            w, x = t[1:3]
            if not fv(w) & set(dict(delta)) and x in dict(delta):
                break
        else:
            continue
        check(full, t[0])
        data = [(w, ()), (t[0], t[1:])]
        P, rho, D, steps = factor(g, delta, data)
        st["data"] += 1
        st["solved"] += steps
        if "'inv'" in repr(D):
            st["marks"] += 1
            try:
                factor(g, delta, data, demands=False)
            except AssertionError as err:
                assert str(err) == "unmarked"
                st["control"] += 1
        for _ in range(3):
            h = rand_ctx(r, "h", r.randint(1, 2), r.randint(0, 3), r.randint(0, 2))
            u = rand_sub(r, g, h)
            if u is None:
                continue
            for v, ty in g.items():
                assert check(h, u[v]) == subty(ty, u)
            P2, rho2, D2, _ = factor(h, [(v, subty(ty, u)) for v, ty in delta],
                                     [(sub(a, u), subty(ty, u)) for a, ty in data])
            assert (P2, D2) == (P, D) and rho2 == tuple(sub(a, u) for a in rho)
            st["subs"] += 1
            obs = [u[v] for v in objects(g)]
            st["collapse"] += len(set(obs)) < len(obs)
    print(st)


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1,
         int(sys.argv[2]) if len(sys.argv) > 2 else 3000)
