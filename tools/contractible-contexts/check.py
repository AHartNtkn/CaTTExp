"""Small checker for the coherence rule over contractible contexts
(notes/invertible-cells-by-coherence.md).

It covers the bare core only: variables, objects, arrows, cells of type "eq",
and the one rule (coh) with its comparison cell. After contraction it uses
CaTT's own side condition on variables. That agrees with the kernel's condition
on strict images as long as at most one hom of the context has cells of
dimension 2 or more, since nothing can then be interchanged. A context with two
such homs is refused as "not decided here", so nothing is accepted wrongly.

    ty  = None | (kind, base, src, tgt)      kind in {"ar", "eq"}
    tm  = ("v", name) | ("c", ctx, ty, args)     args: one term per entry of ctx
    ctx = tuple of (name, ty)

("beta", ctx, ty, args, via) is the comparison cell of the general form below:
args is a substitution for the contracted context, and the type is
    coh_{ctx,ty}[kappa] eq coh_{theta,ty0}[rho],  substituted.
"via" may have a fourth part, a tuple of the names of the cells to contract. The
others stay. This is needed when an entry d : p eq q has a variable as an end and
is to be kept, as in ind at the motive p eq q.

The second form of the rule ("via") allows heads other than coherences in the
type: ("c", ctx, ty, args, (theta, ty0, rho)). The contracted type must be
literally ty0[rho], where (theta, ty0) is valid by the first form. A head is
("k", name, args), with its arity and type in HEADS. The checker knows nothing
else about it, so it stands for any former of the kernel.
"""

HEADS = {}

class Bad(Exception):
    pass

def need(ok, msg):
    if not ok:
        raise Bad(msg)

def V(n): return ("v", n)

# ---------- substitution (indices of coherences are closed) ----------
def stm(t, s):
    if t[0] == "v":
        return s.get(t[1], t)
    if t[0] == "k":
        return ("k", t[1], tuple(stm(a, s) for a in t[2]))
    return t[:3] + (tuple(stm(a, s) for a in t[3]),) + t[4:]

def sty(A, s):
    return None if A is None else (A[0], sty(A[1], s), stm(A[2], s), stm(A[3], s))

def fv_tm(t):
    if t[0] == "v":
        return {t[1]}
    return set().union(*[fv_tm(a) for a in t[2 if t[0] == "k" else 3]], set())

def fv_ty(A):
    return set() if A is None else fv_ty(A[1]) | fv_tm(A[2]) | fv_tm(A[3])

def dim(A):
    return 0 if A is None else 1 + dim(A[1])

# ---------- the contraction ----------
def contract(ctx, only=None):
    """Return (base context, kappa). "only" lists the cells to contract, each
    of which must be contractible; by default every cell that can be is.
     An entry c : u eq y or c : y eq u, with y
    a variable on which u does not depend, is contracted: y := u and c := refl.
    Of two variables the later one goes."""
    base, k, i = [], {}, 0
    def put(y, u):
        one = {y: u}
        for n in k:
            k[n] = stm(k[n], one)
        k[y] = u
        base[:] = [(n, sty(T, one)) for n, T in base if n != y]
    def free(y, u):
        names = [n for n, _ in base]
        return y[0] == "v" and y[1] in names and y[1] not in closure(base, fv_tm(u))
    def pos(t):
        return [n for n, _ in base].index(t[1]) if t[0] == "v" else -1
    while i < len(ctx):
        c, T = ctx[i][0], sty(ctx[i][1], k)
        i += 1
        if T is not None and T[0] == "eq" and (only is None or c in only):
            a, b = T[2], T[3]
            if free(a, b) and (not free(b, a) or pos(a) > pos(b)):
                a, b = b, a
            if free(b, a):
                put(b[1], a)
                k[c] = refl(a, sty(T[1], {b[1]: a}))
                continue
            need(only is None, "a listed cell cannot be contracted")
        base.append((c, T))
    return tuple(base), k

# ---------- pasting contexts and the side condition ----------
def pasting(ctx):
    if not ctx or ctx[0][1] is not None:
        return False
    cur, i = (V(ctx[0][0]), None), 1
    while i < len(ctx):
        if i + 1 >= len(ctx):
            return False
        (y, Y), (f, F) = ctx[i], ctx[i + 1]
        while cur[1] != Y or F != ("ar", Y, cur[0], V(y)):
            if cur[1] is None:
                return False
            cur = (cur[1][3], cur[1][1])
        cur, i = (V(f), F), i + 2
    return True

def boundary(ctx, sign):
    n = max(dim(A) for _, A in ctx)
    out, drop = {x for x, A in ctx if dim(A) < n}, set()
    for x, A in ctx:
        if dim(A) == n:
            drop |= fv_tm(A[3] if sign < 0 else A[2])
    if sign < 0:                      # source: drop targets of top cells
        return out - drop
    keep = {x for x in out}
    for x, A in ctx:                  # target: drop sources, keep final targets
        if dim(A) == n:
            keep -= fv_tm(A[2])
    return keep

def closure(ctx, vs):
    T, out, todo = dict(ctx), set(), list(vs)
    while todo:
        x = todo.pop()
        if x not in out:
            out.add(x)
            todo += list(fv_ty(T[x]))
    return out

def hom(A):
    """the two objects between which a cell of type A lies"""
    while A[1] is not None:
        A = A[1]
    return A[2:]

def side(ctx, A):
    need(A is not None, "a coherence needs a cell type")
    need(len({hom(X) for _, X in ctx if dim(X) >= 2}) <= 1,
         "not decided here: two homs with cells of dimension 2 or more")
    vs = {x for x, _ in ctx}
    s = closure(ctx, fv_tm(A[2]) | fv_ty(A[1]))
    t = closure(ctx, fv_tm(A[3]) | fv_ty(A[1]))
    if s == vs == t:
        return "coherence"
    if (A[0] == "ar" and len(ctx) > 1 and s == closure(ctx, boundary(ctx, -1))
            and t == closure(ctx, boundary(ctx, 1))):
        return "operation"
    raise Bad("side condition fails")

# ---------- typing ----------
SEEN = {}

def wf_ty(G, A):
    if A is None:
        return
    kind, B, a, b = A
    wf_ty(G, B)
    need(not (kind == "ar" and B is not None and B[0] == "eq"), "no arrows over eq")
    need(infer(G, a) == B and infer(G, b) == B, "ends have the wrong type")

def wf_ctx(ctx):
    G = {}
    for x, A in ctx:
        need(x not in G, "name used twice")
        wf_ty(G, A)
        G[x] = A
    return G

def pure_tm(t):                # a comparison cell is not pure
    return t[0] == "v" or (t[0] == "c" and len(t) == 4 and all(map(pure_tm, t[3])))

def pure_ty(A):
    return A is None or (pure_ty(A[1]) and pure_tm(A[2]) and pure_tm(A[3]))

def check_sub(G, ctx, args):
    need(len(ctx) == len(args), "wrong number of arguments")
    s = {}
    for (x, X), a in zip(ctx, args):
        need(infer(G, a) == sty(X, s), "argument for %s has the wrong type" % x)
        s[x] = a
    return s

def rule(ctx, A, via=None):
    """Validity of the closed index; returns the case that applies."""
    if via is not None:
        if (ctx, A, via) not in SEEN:
            theta, A0, rho = via[:3]
            wf_ty(wf_ctx(ctx), A)
            base, k = contract(ctx, *via[3:])
            case = rule(theta, A0)
            r = check_sub(wf_ctx(base), theta, rho)
            need(sty(A, k) == sty(A0, r), "the contracted type is not the given instance")
            SEEN[ctx, A, via] = case
        return SEEN[ctx, A, via]
    need(pure_ty(A) and all(pure_ty(X) for _, X in ctx), "a head in a plain coherence")
    if (ctx, A) not in SEEN:
        wf_ty(wf_ctx(ctx), A)
        base, k = contract(ctx)
        wf_ctx(base)
        need(pasting(base), "the contracted context is not a pasting context")
        A0 = sty(A, k)
        wf_ty(dict(base), A0)
        SEEN[ctx, A] = side(base, A0)
    return SEEN[ctx, A]

def infer(G, t):
    if t[0] == "v":
        need(t[1] in G, "unknown variable " + str(t[1]))
        return G[t[1]]
    if t[0] == "k":
        ctx, A = HEADS[t[1]]
        return sty(A, check_sub(G, ctx, t[2]))
    ctx, A, args = t[1:4]
    rule(ctx, A, *t[4:])
    if t[0] == "beta":
        base, k = contract(ctx, *t[4][3:])
        theta, A0, rho = t[4][:3]
        l = ("c", ctx, A, tuple(k.get(n, V(n)) for n, _ in ctx), t[4])
        s = check_sub(G, base, args)
        return sty(eq(l, ("c", theta, A0, rho), sty(A, k)), s)
    return sty(A, check_sub(G, ctx, args))

# ---------- the few terms that the rule itself mentions ----------
def coh(ctx, A, *args): return ("c", tuple(ctx), A, tuple(args))
def ar(a, b, B=None): return ("ar", B, a, b)
def eq(a, b, B=None): return ("eq", B, a, b)

def ident(u):
    x = V("x")
    return coh([("x", None)], ar(x, x), u)

def comp(a, b, c, f, g):
    x, y, z = V("x"), V("y"), V("z")
    return coh([("x", None), ("y", None), ("f", ar(x, y)), ("z", None), ("g", ar(y, z))],
               ar(x, z), a, b, f, c, g)

def refl(u, B):
    """refl_u : u eq_B u, a coherence over the generic cell of the shape of B."""
    ctx, args = [], []
    def go(B, pre):
        if B is None:
            return None
        C = go(B[1], pre + "'")
        a, b = pre + "0", pre + "1"
        ctx.extend([(a, C), (b, C)])
        args.extend([B[2], B[3]])
        return (B[0], C, V(a), V(b))
    X = go(B, "p")
    ctx.append(("u", X))
    args.append(u)
    # order entries so that every (y, c) pair is adjacent: sphere cells first
    return coh(ctx, eq(V("u"), V("u"), X), *args)
