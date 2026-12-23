"""The recursion of section 4 of notes/invertible-cells-by-coherence.md in any dimension.

The motive A(y, c) has dimension n, and all its ends are unknown heads. For each
n and each choice of kinds (arrows first, then levels of ==), this builds ind(d)
and comp(d) and types every cell on the way with check.py. Seven families of
coherences are enough, one of each per dimension:
    C     conjugation of a cell by comparisons at the ends of its boundary
    Ceq   the same on a cell l : s == t
    inv, tr   inverse and composite of == on the generic sphere
    nn    conjugation by loops that are joined to nn one dimension lower is trivial
    raw   C(P at refl) == P, for an end P of the motive
    w     the normalised comparison at refl is joined to nn
Terms are hash-consed, since written out they grow exponentially.

Run: python3 any_dimension.py [n]      (default 4)
"""
import sys
sys.setrecursionlimit(100000)
import check
from check import *

# --- hash-consing and memo, so that shared terms are visited once -----------
TAB = {}
class N(tuple):
    __slots__ = ()
    def __hash__(s): return id(s)
    def __eq__(s, o): return s is o if isinstance(o, N) else tuple.__eq__(s, o)
    def __ne__(s, o): return not s == o
def mk(t):
    """intern a tuple tree"""
    if isinstance(t, N) or not isinstance(t, tuple): return t
    k = tuple(mk(a) for a in t)
    key = tuple(("#", id(a)) if isinstance(a, N) else a for a in k)
    r = TAB.get(key)
    if r is None: r = TAB[key] = N(k)
    return r
MEMO = {}
def fz(s): return tuple(sorted((k, id(mk(v))) for k, v in s.items()))
def stm(t, s, key=None):
    t = mk(t)
    if key is None:
        s = {k: mk(v) for k, v in s.items()}; key = fz(s)
    if t[0] == "v": return s.get(t[1], t)
    m = (id(t), key)
    if m in MEMO: return MEMO[m]
    if t[0] == "k": r = mk(("k", t[1], tuple(stm(a, s, key) for a in t[2])))
    else: r = mk(tuple(t[:3]) + (tuple(stm(a, s, key) for a in t[3]),) + tuple(t[4:]))
    MEMO[m] = r
    return r
def sty(A, s):
    return None if A is None else mk((A[0], sty(A[1], s), stm(A[2], s), stm(A[3], s)))
FV = {}
def fv_tm(t):
    t = mk(t)
    if id(t) not in FV:
        FV[id(t)] = frozenset([t[1]]) if t[0] == "v" else frozenset().union(*[fv_tm(a) for a in t[2 if t[0] == "k" else 3]])
    return set(FV[id(t)])
PU = {}
def pure_tm(t):
    t = mk(t)
    if id(t) not in PU:
        PU[id(t)] = t[0] == "v" or (t[0] == "c" and len(t) == 4 and all(map(pure_tm, t[3])))
    return PU[id(t)]
INF = {}
_inf = check.infer
def infer(G, t):
    t = mk(t); g = tuple(sorted((k, id(mk(v))) for k, v in G.items() if k in fv_tm(t)))
    m = (id(t), g)
    if m not in INF: INF[m] = mk(_inf(G, t))
    return INF[m]
def ident(u): return mk(_ident(u))
_ident = check.ident
_rule = check.rule
def rule(ctx, A, via=None): return _rule(mk(ctx), mk(A), mk(via) if via is not None else None)
_wf = check.wf_ctx
def wf_ctx(ctx): return _wf(mk(tuple(ctx)))
_contract, _refl = check.contract, check.refl
def refl(u, B): return mk(_refl(mk(u), mk(B) if B is not None else None))
def contract(ctx):
    b, k = _contract(mk(tuple(ctx)))
    return mk(tuple(b)), {n: mk(v) for n, v in k.items()}
for n in "stm sty fv_tm pure_tm infer rule wf_ctx refl contract".split(): setattr(check, n, globals()[n])

def coh(ctx, A, args): return mk(("c", tuple(ctx), A, tuple(args)))
def gen(ctx, A, th, A0, rho): return mk(("c", tuple(ctx), A, tuple(V(n) for n, _ in ctx), (tuple(th), A0, tuple(rho))))
def ty(kinds, lo, hi):            # type of a cell on the sphere (lo_i, hi_i)
    A = None
    for k, a, b in zip(kinds, lo, hi): A = (k, A, a, b)
    return mk(A)

# C_i(z; data): data = per level i: (a, b, a', ea, b', eb)
def cyl(ks):
    ctx, data = [], []
    for i in range(len(ks)):
        n = [V("%s%d" % (s, i)) for s in ("a", "b", "a'", "ea", "b'", "eb")]
        S = ty(ks[:i], [d[0] for d in data], [d[1] for d in data])
        T = ty(ks[:i], [d[2] for d in data], [d[4] for d in data])
        a, b, a1, ea, b1, eb = n
        ctx += [(a[1], S), (b[1], S), (a1[1], T), (ea[1], ("eq", T, C(ks[:i], a, data), a1)),
                (b1[1], T), (eb[1], ("eq", T, C(ks[:i], b, data), b1))]
        data = data + [tuple(n)]
    return ctx, data
def src(ks, D): return ty(ks, [d[0] for d in D], [d[1] for d in D])
def tgt(ks, D): return ty(ks, [d[2] for d in D], [d[4] for d in D])
def C(ks, z, D):
    if not ks: return z
    ctx, G = cyl(ks)
    return coh(ctx + [("z", src(ks, G))], tgt(ks, G), [x for d in D for x in d] + [z])
def Ceq(ks, s, t, l, D):          # action on l : s == t
    ctx, G = cyl(ks); S = src(ks, G)
    x, y = V("s"), V("t")
    return coh(ctx + [("s", S), ("t", S), ("l", ("eq", S, x, y))], ("eq", tgt(ks, G), C(ks, x, G), C(ks, y, G)),
               [x for d in D for x in d] + [s, t, l])
def ball(ks):
    ctx, lo, hi = [], [], []
    for i in range(len(ks)):
        S = ty(ks[:i], lo, hi); a, b = V("a%d" % i), V("b%d" % i)
        ctx += [(a[1], S), (b[1], S)]; lo.append(a); hi.append(b)
    return ctx, ty(ks, lo, hi)
def inv(ks, L, s, t, l):
    ctx, S = ball(ks)
    return coh(ctx + [("s", S), ("t", S), ("l", ("eq", S, V("s"), V("t")))], ("eq", S, V("t"), V("s")), L + [s, t, l])
def tr(ks, L, s, t, r, l, k):
    ctx, S = ball(ks)
    return coh(ctx + [("s", S), ("t", S), ("l", ("eq", S, V("s"), V("t"))), ("r", S), ("k", ("eq", S, V("t"), V("r")))],
               ("eq", S, V("s"), V("r")), L + [s, t, l, r, k])

# loops: per level (a, b, va, wa, vb, wb),  va : C(a) == a,  wa : n(a) == va
def loopdata(D): return [(a, b, a, va, b, vb) for a, b, va, wa, vb, wb in D]
def loops(ks):
    ctx, D = [], []
    for i in range(len(ks)):
        k = ks[:i]; a, b, va, wa, vb, wb = n = tuple(V("%s%d" % (s, i)) for s in ("a", "b", "va", "wa", "vb", "wb"))
        S = src(k, loopdata(D)); c = lambda z: ("eq", S, C(k, z, loopdata(D)), z)
        ctx += [(a[1], S), (b[1], S), (va[1], c(a)), (wa[1], ("eq", c(a), nn(k, a, D), va)),
                (vb[1], c(b)), (wb[1], ("eq", c(b), nn(k, b, D), vb))]
        D = D + [n]
    return ctx, D
def nn(ks, z, D):
    ctx, G = loops(ks); S = src(ks, loopdata(G))
    return coh(ctx + [("z", S)], ("eq", S, C(ks, V("z"), loopdata(G)), V("z")), [x for d in D for x in d] + [z])

x, y, c = V("x"), V("y"), V("c")
CTX = (("x", None), ("y", None), ("c", eq(x, y)))
AT = {"y": x, "c": refl(x, None)}
at = lambda t: stm(t, AT)
flat = lambda D: [z for d in D for z in d]
def run(ks):
    n = len(ks); E, W, lo, hi = [], [], [], []      # E: cylinder data, W: loop data at refl
    tag = "".join(">" if k == "ar" else "=" for k in ks)
    def step(P, i):
        k = tuple(ks[:i]); P0 = at(P); T = ty(k, lo, hi)
        ctx, G = loops(k); S = src(k, loopdata(G)); z = V("z")
        raw = gen(CTX, ("eq", T, C(k, P0, E), P), ctx + [("z", S)], ("eq", S, C(k, z, loopdata(G)), z), flat(W) + [P0])
        L0 = [v for d in W for v in d[:2]]; L = [v for a, b in zip(lo, hi) for v in (a, b)]
        g0, cz = at(raw), at(C(k, P0, E))
        lam = tr(k, L0, P0, cz, P0, inv(k, L0, cz, P0, g0), nn(k, P0, W))
        CC = C(k, P0, E)
        e = tr(k, L, CC, CC, P, Ceq(k, P0, P0, lam, E) if k else lam, raw)
        # w : n(P0) == e at refl, with raw at refl a variable g : C(f) == h
        f, h, g = V("f"), V("h"), V("g"); LD = loopdata(G); B = [v for d in G for v in d[:2]]
        cf, ch = C(k, f, LD), C(k, h, LD)
        la = tr(k, B, h, cf, f, inv(k, B, cf, h, g), nn(k, f, G))
        fix = tr(k, B, ch, cf, h, Ceq(k, h, f, la, LD) if k else la, g)
        w = coh(ctx + [("f", S), ("h", S), ("g", ("eq", S, cf, h))], ("eq", ("eq", S, ch, h), nn(k, h, G), fix), flat(W) + [P0, P0, g0])
        assert infer(dict(CTX), e) == mk(("eq", T, C(k, P0, E), P)), "e"
        assert infer({"x": None}, w) == mk(("eq", ("eq", sty(T, AT), cz, P0), nn(k, P0, W), at(e))), "w"
        return e, w
    for i in range(n):
        T = ty(ks[:i], lo, hi); P = []
        for s in "ab":
            nm = tag + s + str(i); HEADS[nm] = (mk(CTX), T); P.append(mk(("k", nm, (x, y, c))))
        r = [step(p, i) for p in P]
        E = E + [(at(P[0]), at(P[1]), P[0], r[0][0], P[1], r[1][0])]
        W = W + [(at(P[0]), at(P[1]), at(r[0][0]), r[0][1], at(r[1][0]), r[1][1])]
        lo, hi = lo + [P[0]], hi + [P[1]]
    A = ty(ks, lo, hi); d = V("d"); G = {"x": None, "d": sty(A, AT)}
    ind = C(tuple(ks), d, E); G1 = dict(G, y=None, c=mk(eq(x, y)))
    assert infer(G1, ind) == A
    cm = nn(tuple(ks), d, W)
    assert infer(G, cm) == mk(("eq", sty(A, AT), at(ind), d))
    print("ok", tag, "ind and comp; distinct terms so far", len(TAB))
if __name__ == "__main__":
    for n in range(1, int((sys.argv + ["4"])[1]) + 1):
        for j in range(0, n + 1):               # j arrows, then n-j levels of ==
            run(["ar"] * j + ["eq"] * (n - j))
    print("all as expected")
