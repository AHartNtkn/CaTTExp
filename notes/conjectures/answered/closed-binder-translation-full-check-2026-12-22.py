"""Compute the disputed argument of the outer beta cylinder in the paper.

This tests the shortest-prefix and substitution calculation only. Each telescope
is (X, x : source -> X). Nested binders have distinct bound names. The
model is outside its binder's scope. Indices are stored in reopened form.
"""

from dataclasses import dataclass, replace


@dataclass(frozen=True)
class Pure:
    operation: str
    args: tuple


@dataclass(frozen=True)
class Binder:
    operation: str
    source: object
    bound: tuple
    weight: object = None
    body: object = None
    model: tuple = ()


@dataclass(frozen=True)
class Closed:
    head: Binder
    prefix: tuple
    parameters: tuple
    model: tuple


def free(term):
    if term is None:
        return set()
    if isinstance(term, str):
        return {term}
    if isinstance(term, Pure):
        return set().union(*(free(t) for t in term.args))
    assert isinstance(term, Binder)
    index = free(term.source) | free(term.weight) | (free(term.body) - set(term.bound))
    return index.union(*(free(t) for t in term.model))


def subst(term, env):
    def apply(t):
        return subst(t, env)

    if term is None or isinstance(term, str):
        return env.get(term, term)
    if isinstance(term, Pure):
        return replace(term, args=tuple(map(apply, term.args)))
    model = tuple(map(apply, term.model))
    if isinstance(term, Closed):
        return replace(term, parameters=tuple(map(apply, term.parameters)), model=model)
    local = {name: t for name, t in env.items() if name not in term.bound}
    return replace(term, source=apply(term.source), weight=apply(term.weight),
                   body=subst(term.body, local), model=model)


def close(term, scope, declarations=()):
    if isinstance(term, str):
        assert term in scope
        return term
    if isinstance(term, Pure):
        return replace(term, args=tuple(close(t, scope, declarations) for t in term.args))
    head = replace(term, model=())
    length = max((scope.index(name) + 1 for name in free(head)), default=0)
    prefix = scope[:length]
    for declared, params in declarations:
        if term == declared:
            assert prefix == params[:length] and scope[:len(params)] == params
            prefix = params
    model = tuple(close(t, scope, declarations) for t in term.model)
    return Closed(head, prefix, prefix, model)


def erase(term):
    if isinstance(term, str):
        return term
    if isinstance(term, Pure):
        return replace(term, args=tuple(map(erase, term.args)))
    env = dict(zip(term.prefix, map(erase, term.parameters), strict=True))
    return replace(subst(term.head, env), model=tuple(map(erase, term.model)))


def beta_target(cell):
    if isinstance(cell, Binder):
        return subst(cell.body, dict(zip(cell.bound, cell.model, strict=True)))
    slots = cell.prefix + cell.head.bound
    template = close(cell.head.body, slots)
    return subst(template, dict(zip(slots, cell.parameters + cell.model, strict=True)))


def identity(obj):
    return Pure("id", (obj,))


def compose(a, b, c, f, g):
    return Pure("compose", (a, b, f, c, g))


def vertical(f, g, h, first, second):
    # Two 2-disks joined along the map g, in the hom from A to X.
    return Pure("vertical", ("A", "X", f, g, first, h, second))


def check(extra, nested):
    scope = ("A",) + tuple(f"P{i}" for i in range(extra))
    outer = ("X", "x")
    inner = ("Y", "y")
    last = ("Z", "z")
    body = compose("A", "X", "Y", "x", "y")
    if nested:
        u = Binder("forall", "Y", last)
        g = Binder("lambda", "Y", last, "X", compose("X", "Y", "Z", "y", "z"))
        leg = Binder("pi", "Y", last, model=("Y", identity("Y")))
        body = compose("A", "X", "Y", "x", compose("X", u, "Y", g, leg))
    d = Binder("beta", "X", inner, "A", body, ("X", identity("X")))
    b = beta_target(d)
    a = compose("A", Binder("forall", "X", inner), "X",
                Binder("lambda", "X", inner, "A", body),
                Binder("pi", "X", inner, model=d.model))
    left = compose("A", Binder("forall", "A", outer), "X",
                   Binder("lambda", "A", outer, "A", a),
                   Binder("pi", "A", outer, model=outer))
    beta_a = Binder("beta", "A", outer, "A", a, outer)
    # The identity stands for an adjacent comparison. Only its source
    # enters the check of the preceding disk.
    pastes = (vertical(left, a, b, beta_a, d), vertical(a, b, b, d, identity(b)))
    args = {name: "A" for name in scope + ("X",)}
    args["x"] = identity("A")
    for paste in pastes:
        # The lower beta can be declared over all of P, even when some
        # parameters are unused. Its body binds X,x. The index of d cannot.
        generic = close(paste, scope + outer, ((beta_a, scope),))
        for env in ({}, args):
            inst = subst(generic, env)
            assert erase(inst) == subst(paste, env)
            _, _, _, middle, first, target, second = inst.args
            if paste.args[4] == beta_a:
                assert beta_target(first) == middle
                explicit, actual = target, second
            else:
                explicit, actual = middle, first
            assert erase(actual) == subst(d, env)
            inferred = beta_target(actual)
            assert erase(inferred) == erase(explicit) == subst(b, env)
            assert (inferred != explicit) == nested
            if nested:
                legs = [t.args[-1].args[-1] for t in (explicit, inferred)]
                assert all(leg.head.operation == "pi" for leg in legs)
                lengths = [len(leg.parameters) for leg in legs]
                assert lengths == [len(scope) + 1, len(scope) + 3]
                assert legs[0].model == legs[1].model


if __name__ == "__main__":
    for extra in range(64):
        check(extra, nested=False)
        check(extra, nested=True)
    print("64 prefixes: equal faces for x;y, unequal faces with the nested projection")
    print("Both paste positions checked before and after instantiation")
