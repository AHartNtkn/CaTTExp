"""Critical pairs of the reduction steps of Lemma P_C (syn-pair-algebraic-gluing.md §10.2).

A first-order model: each step cell that the normalization fires is a rewrite rule
lhs -> rhs.  Binders (Lambda, the cut's multimap) are modelled by application symbols
(app, happ); substitution into a term body is the symbol app, which has its own
functoriality rule.  The eta-steps have a bare variable as source and are fired by
type, not by shape, so they are listed separately (ETA) and their overlaps are the
"beta against eta" kind by construction.  `coh` is modelled by comp and id with the
unit rules; associativity is taken modulo (a coh), so comp is treated as a binary
symbol and its associativity overlaps are reported as coh.

Every overlap of two rules is computed by unification at every non-variable position.
Each critical pair is then normalized with all rules and reported as joinable or not,
together with the rows of the two rules, which gives its kind in §10.3.
"""
import itertools, sys

COH_BETA = "--coh-beta" in sys.argv
FIRST_LAST = "--first-last" in sys.argv   # the first-or-last rule: (lift), (unit), (nat), (nat-beta), with nat at [sigma] as the beta atom
ARROW_LIFT = "--arrow-lift" in sys.argv   # (lift) and (unit) at arrows between structures (cells-of-structures.md §5): [κ, m] with its two projections, the unit, and g ; [κ, m] compared with [g ; κ, g ; m]
CELLS = "--cells" in sys.argv   # (lift) and (unit) at a 1-cell of cones (cells-of-structures.md §5): the old shape-pair / Lambda-on-cells row, restored
NAT_CONTRACT = "--nat-contract" in sys.argv   # (nat) by contraction (sheet §6 since PR 3488): p<h> with (nat-beta) p<1> == p; the naturality cell of a term is p<h> at its unit cell
SHAPE = "--shape" in sys.argv   # inputs beside the carrier (sheet §6 since PR 3488): (shape) at k-cells, and a cone of operations on a list
ASSOC = "--assoc" in sys.argv   # orient L's associativity as a rule (a coh step), to close the associativity pairs   # the kernel with the coherence rule and (coh-beta)

# ---- terms: tuples (f, args...) ; variables: strings starting with uppercase
def is_var(t): return isinstance(t, str)

def rename(t, suf):
    if is_var(t): return t + suf
    return (t[0],) + tuple(rename(a, suf) for a in t[1:])

def walk(t, s):
    while is_var(t) and t in s: t = s[t]
    return t

def occurs(v, t, s):
    t = walk(t, s)
    if is_var(t): return t == v
    return any(occurs(v, a, s) for a in t[1:])

def unify(a, b, s):
    a, b = walk(a, s), walk(b, s)
    if a == b: return s
    if is_var(a):
        if occurs(a, b, s): return None
        s = dict(s); s[a] = b; return s
    if is_var(b): return unify(b, a, s)
    if a[0] != b[0] or len(a) != len(b): return None
    for x, y in zip(a[1:], b[1:]):
        s = unify(x, y, s)
        if s is None: return None
    return s

def subst(t, s):
    t = walk(t, s)
    if is_var(t): return t
    return (t[0],) + tuple(subst(a, s) for a in t[1:])

def positions(t, p=()):
    if is_var(t): return
    yield p, t
    for i, a in enumerate(t[1:]):
        yield from positions(a, p + (i,))

def replace(t, p, u):
    if not p: return u
    i = p[0]
    args = list(t[1:]); args[i] = replace(args[i], p[1:], u)
    return (t[0],) + tuple(args)

def match(pat, t, s):
    if is_var(pat):
        if pat in s: return s if s[pat] == t else None
        s = dict(s); s[pat] = t; return s
    if is_var(t) or pat[0] != t[0] or len(pat) != len(t): return None
    for x, y in zip(pat[1:], t[1:]):
        s = match(x, y, s)
        if s is None: return None
    return s

def V(*names): return names
def T(f, *a): return (f,) + a

# ---- the rules: (name, row, lhs, rhs)
R = []
def rule(name, row, lhs, rhs): R.append((name, row, lhs, rhs))

# L's coh: units (associativity modulo, see the docstring)
rule("unit-l", "coh", T("comp", T("id"), "A"), "A")
rule("unit-r", "coh", T("comp", "A", T("id")), "A")
# residual row: beta
rule("res-beta", "res", T("ev", T("lam", "B"), "X"), T("app", "B", "X"))
# lim at shapes: beta on legs
rule("lim-beta1", "lim", T("pi1", T("tup", "A", "B")), "A")
rule("lim-beta2", "lim", T("pi2", T("tup", "A", "B")), "B")
# pair row: cut beta at the universal multimap p
rule("cut-beta", "pair", T("cutap", "H", T("p", "X", "Y")), T("happ", "H", "X", "Y"))
# shape-pair row: p at generic cells is the generic tensor cell
rule("pair-gen", "shape-pair", T("p", T("gen", "I"), T("gen", "J")), T("g", "I", "J"))
# unit row
rule("unit-beta", "unit", T("ttap", "X"), T("tt"))
# (CEN) and its inverse
rule("cen-kappa", "cen", T("cen", T("kappa", "X")), "X")
rule("kappa-cen", "cen", T("kappa", T("cen", "X")), "X")
# (DES): inverse laws
rule("des-l", "des", T("comp", T("inv", "C"), "C"), T("id"))
rule("des-r", "des", T("comp", "C", T("inv", "C")), T("id"))
# comp of (ind)
if COH_BETA:
    # ind is an instance of the coherence rule (cohg); comp is (coh-beta) followed by a unit coherence
    rule("coh-beta", "coh-beta", T("cohg", "D", T("refl")), "D")
else:
    rule("ind-comp", "ind", T("ind", "D", T("refl")), "D")
# (SLOT-coh) head at generic data: slot action on a generic cell is the head's output
rule("head", "head", T("slot", "F", T("gen", "I")), T("headout", "F", "I"))
# functoriality (clause 5): maps applied to composites
rule("cut-fun", "pair", T("cutap", "H", T("comp", "A", "B")), T("comp", T("cutap", "H", "A"), T("cutap", "H", "B")))
rule("ev-fun", "res", T("ev", "F", T("comp", "A", "B")), T("comp", T("ev", "F", "A"), T("ev", "F", "B")))
rule("slot-fun", "head", T("slot", "F", T("comp", "A", "B")), T("comp", T("slot", "F", "A"), T("slot", "F", "B")))
rule("p-fun1", "pair", T("p", T("comp", "A", "B"), "Y"), T("comp", T("p", "A", "Y"), T("p", "B", "Y")))
rule("p-fun2", "pair", T("p", "X", T("comp", "A", "B")), T("comp", T("p", "X", "A"), T("p", "X", "B")))
rule("happ-fun1", "pair", T("happ", "H", T("comp", "A", "B"), "Y"), T("comp", T("happ", "H", "A", "Y"), T("happ", "H", "B", "Y")))
rule("happ-fun2", "pair", T("happ", "H", "X", T("comp", "A", "B")), T("comp", T("happ", "H", "X", "A"), T("happ", "H", "X", "B")))
rule("app-fun", "res", T("app", "B", T("comp", "X", "Y")), T("comp", T("app", "B", "X"), T("app", "B", "Y")))
if not COH_BETA:
    # transport along a composite is the composite of transports
    rule("ind-fun", "ind", T("ind", "D", T("comp", "A", "B")), T("ind", T("ind", "D", "A"), "B"))
# with (coh-beta) there is no such step: cohg(D, e) at a non-refl e is normalized by Lemma OTS (conjugation), not rewritten
# identities are preserved (unit case of functoriality, §9.5 degeneracies)
for f, row, pat in [("cutap", "pair", T("cutap", "H", T("id"))), ("ev", "res", T("ev", "F", T("id"))),
                    ("slot", "head", T("slot", "F", T("id"))), ("app", "res", T("app", "B", T("id"))),
                    ("p1", "pair", T("p", T("id"), "Y")), ("p2", "pair", T("p", "X", T("id"))),
                    ("happ1", "pair", T("happ", "H", T("id"), "Y")), ("happ2", "pair", T("happ", "H", "X", T("id")))]:
    rule(f + "-id", row, pat, T("id"))
# comp against refl: refl is the identity path
rule("refl-id", "ind", T("refl"), T("id"))

# rules found missing by the first run (see the note, §10.8)
rule("inv-id", "des", T("inv", T("id")), T("id"))
IND = "cohg" if COH_BETA else "ind"
rule(IND + "-id", "coh-beta" if COH_BETA else "ind", T(IND, "D", T("id")), "D")
rule("cut-gen", "pair", T("cutap", "H", T("g", "I", "J")), T("happ", "H", T("gen", "I"), T("gen", "J")))
for f, row, mk in [("cutap", "pair", lambda c: T("cutap", "H", c)), ("ev", "res", lambda c: T("ev", "F", c)),
                   ("slot", "head", lambda c: T("slot", "F", c)), ("app", "res", lambda c: T("app", "B", c)),
                   ("p1", "pair", lambda c: T("p", c, "Y")), ("p2", "pair", lambda c: T("p", "X", c)),
                   ("happ1", "pair", lambda c: T("happ", "H", c, "Y")), ("happ2", "pair", lambda c: T("happ", "H", "X", c))]:
    rule(f + "-inv", row, mk(T("inv", "C")), T("inv", mk("C")))
rule("inv-comp", "des", T("inv", T("comp", "A", "B")), T("comp", T("inv", "B"), T("inv", "A")))
rule("inv-inv", "des", T("inv", T("inv", "A")), "A")

# Q3 (second reading): functoriality of the remaining formers with a cell argument
rule("des-fun", "des", T("dest", T("comp", "A", "B")), T("comp", T("dest", "A"), T("dest", "B")))
rule("des-beta", "des", T("dest", T("gen", "I")), T("destout", "I"))
rule("sp-fun", "shape-pair", T("spair", T("comp", "A", "B")), T("comp", T("spair", "A"), T("spair", "B")))
rule("sp-beta", "shape-pair", T("spair", T("g", "I", "J")), T("gen", T("tens", "I", "J")))
rule("indd-fun", "ind", T(IND, T("comp", "A", "B"), "E"), T("comp", T(IND, "A", "E"), T(IND, "B", "E")))
for f, row, mk in [("dest", "des", lambda c: T("dest", c)), ("spair", "shape-pair", lambda c: T("spair", c))]:
    rule(f + "-id", row, mk(T("id")), T("id"))
    rule(f + "-inv", row, mk(T("inv", "C")), T("inv", mk("C")))
rule("indd-id", "ind", T(IND, T("id"), "E"), T("id"))
rule("indd-inv", "ind", T(IND, T("inv", "C"), "E"), T("inv", T(IND, "C", "E")))

if ASSOC:
    rule("assoc", "coh", T("comp", T("comp", "A", "B"), "C"), T("comp", "A", T("comp", "B", "C")))
    # the inverse laws under a right-associated composite (the completion that associativity needs)
    rule("des-l2", "des", T("comp", T("inv", "C"), T("comp", "C", "D")), "D")
    rule("des-r2", "des", T("comp", "C", T("comp", T("inv", "C"), "D")), "D")

if FIRST_LAST:
    # at(C, S): the open term C at the structure S (a substitution); lift(S): the morphism [S]; ups: the universal
    # structure; post(H, X): X postcomposed with the morphism H (whiskering by a map, not the vertical comp of cells);
    # natc(C, H): the naturality cell of C at a morphism H.  nat at a lift is the beta atom, so it has no rule of its own.
    rule("fl-beta", "first-last", T("post", T("lift", "S"), T("at", "C", T("ups"))), T("at", "C", "S"))
    rule("fl-unit", "first-last", T("lift", T("ups")), T("id"))
    rule("post-id", "first-last", T("post", T("id"), "X"), "X")
    rule("post-comp", "first-last", T("post", T("comp", "H", "K"), "X"), T("post", "K", T("post", "H", "X")))
    # whiskering by a morphism respects inverses (functoriality of post, a coherence): the completion the inverse laws need
    rule("post-cancel-l", "first-last", T("post", "C", T("post", T("inv", "C"), "X")), "X")
    rule("post-cancel-r", "first-last", T("post", T("inv", "C"), T("post", "C", "X")), "X")
    # beta read backwards along an invertible lift (only formed when [S] is invertible): fl-beta followed by post-cancel-r
    rule("fl-beta-inv", "first-last", T("post", T("inv", T("lift", "S")), T("at", "C", "S")), T("at", "C", T("ups")))
    if NAT_CONTRACT:
        # tr(P, H) = P<H>: the datum P over (sigma, 1_sigma) carried to (tau, H).  unitc(C): the unit cell of C at 1_sigma.
        # natc(C, H) is the case where C is the naturality type of a term: the unit cell carried along H.
        rule("natc-def", "nat", T("natc", "C", "H"), T("tr", T("unitc", "C"), "H"))
        rule("unitc-id", "nat", T("unitc", "C"), T("id"))
        rule("tr-beta", "nat", T("tr", "P", T("id")), "P")
        # derived, as composition of transports for (coh'): carrying along H then K is carrying along H ; K
        rule("tr-comp", "nat", T("tr", T("tr", "P", "H"), "K"), T("tr", "P", T("comp", "H", "K")))
        # carrying an identity cell along any morphism is the identity at the new end (the unit-cell instance of p<h>)
        rule("tr-id", "nat", T("tr", T("id"), "H"), T("id"))
    else:
        rule("nat-beta", "first-last", T("natc", "C", T("id")), T("id"))
        rule("nat-comp", "first-last", T("natc", "C", T("comp", "A", "B")), T("comp", T("natc", "C", "A"), T("natc", "C", "B")))
        rule("nat-inv", "first-last", T("natc", "C", T("inv", "A")), T("inv", T("natc", "C", "A")))
if SHAPE:
    # rlift(A) = [alpha] for a k-cell alpha between multimaps; restr(F) = F|_{D^k}; llift(S) = [sigma] on a list for a cone
    # of operations, with proj(D, F) = F ; upsilon_d
    rule("shape-beta", "shape", T("restr", T("rlift", "A")), "A")
    rule("shape-unit", "shape", T("rlift", T("restr", "F")), "F")
    # projall(F) = F ; upsilon, the structure on the list that F gives; F ; upsilon_d is at(D, projall(F))
    rule("list-beta", "shape", T("projall", T("llift", "S")), "S")
    rule("list-unit", "shape", T("llift", T("projall", "F")), "F")
    # restriction and lift commute with composites of cells (the shape is a first structure, so this is (nat) at its entries)
    rule("restr-comp", "shape", T("restr", T("comp", "F", "G")), T("comp", T("restr", "F"), T("restr", "G")))
    rule("restr-id", "shape", T("restr", T("id")), T("id"))
    rule("restr-inv", "shape", T("restr", T("inv", "F")), T("inv", T("restr", "F")))
    # the same for the lift: derived, since restr is invertible with inverse rlift (the completion shape-unit needs)
    rule("rlift-comp", "shape", T("rlift", T("comp", "A", "B")), T("comp", T("rlift", "A"), T("rlift", "B")))
    rule("rlift-id", "shape", T("rlift", T("id")), T("id"))
    rule("rlift-inv", "shape", T("rlift", T("inv", "A")), T("inv", T("rlift", "A")))
if ARROW_LIFT:
    # whiskering by a map is post(map, cell), as for (lift) at maps: post(P, X) = X ; P.
    # pp forgets r, ur projects to r; pre(G, X) = G ; X for a map G into the source W
    rule("al-p", "arrow-lift", T("post", T("pp"), T("alift", "K", "M")), "K")
    rule("al-r", "arrow-lift", T("post", T("ur"), T("alift", "K", "M")), "M")
    rule("al-unit", "arrow-lift", T("alift", T("post", T("pp"), "L"), T("post", T("ur"), "L")), "L")
    # g ; [κ, m] compared with [g ; κ, g ; m], oriented towards g ; [–], and the
    # associativity of whiskering G ; L ; P oriented with the precomposition outside
    rule("al-nat", "arrow-lift", T("alift", T("pre", "G", "K"), T("pre", "G", "M")), T("pre", "G", T("alift", "K", "M")))
    rule("pre-post", "coh", T("post", "P", T("pre", "G", "L")), T("pre", "G", T("post", "P", "L")))

if CELLS:
    # liftc(K): the cell [K] between lifts, for a 1-cell of cones K; upsc(F): the cell of cones upsilon o F of a cell F
    # between maps W -> U; postc(F, X): the term X over U whiskered by the cell F (X o F); atc(C, K): the open term C at the
    # cell of cones K, i.e. C's interchange cell with kappa (the type of C (x) kappa).  Cells of cones have their own
    # vertical composite compc, identity idc and inverse invc (for cells of type ==), kept apart from comp of cells.
    rule("flc-beta", "cells", T("postc", T("liftc", "K"), T("at", "C", T("ups"))), T("atc", "C", "K"))   # (lift) at a cell: upsilon o [K] == K, read at C
    rule("flc-unit", "cells", T("liftc", T("upsc", "F")), "F")                                          # (unit) at a cell: [upsilon o f] == f
    rule("atc-ups", "cells", T("atc", "C", T("upsc", "F")), T("postc", "F", T("at", "C", T("ups"))))   # C at the cell of cones of f is C[upsilon] whiskered by f
    rule("postc-id", "cells", T("postc", T("id"), "X"), T("id"))
    rule("postc-comp", "cells", T("postc", T("comp", "F", "G"), "X"), T("comp", T("postc", "F", "X"), T("postc", "G", "X")))
    rule("postc-inv", "cells", T("postc", T("inv", "F"), "X"), T("inv", T("postc", "F", "X")))
    rule("upsc-id", "cells", T("upsc", T("id")), T("idc"))
    rule("upsc-comp", "cells", T("upsc", T("comp", "F", "G")), T("compc", T("upsc", "F"), T("upsc", "G")))
    rule("upsc-inv", "cells", T("upsc", T("inv", "F")), T("invc", T("upsc", "F")))
    rule("liftc-id", "cells", T("liftc", T("idc")), T("id"))
    rule("liftc-comp", "cells", T("liftc", T("compc", "K", "L")), T("comp", T("liftc", "K"), T("liftc", "L")))
    rule("liftc-inv", "cells", T("liftc", T("invc", "K")), T("inv", T("liftc", "K")))
    rule("atc-id", "cells", T("atc", "C", T("idc")), T("id"))
    rule("atc-comp", "cells", T("atc", "C", T("compc", "K", "L")), T("comp", T("atc", "C", "K"), T("atc", "C", "L")))
    rule("atc-inv", "cells", T("atc", "C", T("invc", "K")), T("inv", T("atc", "C", "K")))
    # cells of cones form a groupoid on their == part and a category in general: the laws of compc, as for comp
    rule("compc-unit-l", "cells", T("compc", T("idc"), "K"), "K")
    rule("compc-unit-r", "cells", T("compc", "K", T("idc")), "K")
    rule("compc-des-l", "cells", T("compc", T("invc", "K"), "K"), T("idc"))
    rule("compc-des-r", "cells", T("compc", "K", T("invc", "K")), T("idc"))
    rule("invc-idc", "cells", T("invc", T("idc")), T("idc"))
    rule("invc-invc", "cells", T("invc", T("invc", "K")), "K")
    rule("invc-compc", "cells", T("invc", T("compc", "K", "L")), T("compc", T("invc", "L"), T("invc", "K")))
    if ASSOC:
        rule("compc-assoc", "cells", T("compc", T("compc", "K", "L"), "M"), T("compc", "K", T("compc", "L", "M")))
        rule("compc-des-l2", "cells", T("compc", T("invc", "K"), T("compc", "K", "M")), "M")
        rule("compc-des-r2", "cells", T("compc", "K", T("compc", T("invc", "K"), "M")), "M")

ETA = [("res-eta", "res"), ("lim-eta", "lim"), ("shape-pair-eta", "shape-pair"), ("unit-eta", "unit")]

def inst(t, s):
    # instantiate a rule side by a match (no chasing of bindings)
    if is_var(t): return s.get(t, t)
    return (t[0],) + tuple(inst(a, s) for a in t[1:])

def step(t):
    for name, row, l, r in R:
        for p, sub in positions(t):
            s = match(l, sub, {})
            if s is not None:
                return replace(t, p, inst(r, s))
    return None

def nf(t, limit=60):
    for _ in range(limit):
        u = step(t)
        if u is None: return t
        t = u
    return None  # no normal form within the limit

def show(t):
    if is_var(t): return t
    if len(t) == 1: return t[0]
    return t[0] + "(" + ", ".join(show(a) for a in t[1:]) + ")"

def leaves(t):
    # the comp-leaves of a term, as a sorted list: equal leaves = same pasting up to L's coh
    if not is_var(t) and t[0] == "comp": return sorted(leaves(t[1]) + leaves(t[2]))
    return [show(t)]

NONINV = {("pp",), ("ur",)}
def contains_inv_of(t, bad):
    if is_var(t): return False
    if t[0] == "inv" and t[1] in bad: return True
    return any(contains_inv_of(a, bad) for a in t[1:])


MIRROR = "--mirror" in sys.argv   # both sides of ⊗ at once (kernel-soundness.md S.6): a copy of every rule with its side-specific symbols renamed, so that mixed overlaps are computed
if MIRROR:
    SIDE = {"alift","pp","ur","lam","ev","app","happ","tens","spair","liftc","postc","atc","upsc","compc","idc","invc","natc","unitc","llift","rlift","cutap","restr","projall"}
    def mir(t):
        if isinstance(t,str): return t
        f=t[0]; return ((f+"_m") if f in SIDE else f,)+tuple(mir(a) for a in t[1:])
    R.extend([(n+"^M", r+"^M", mir(l), mir(rh)) for (n,r,l,rh) in list(R)])
pairs = []
for (n1, r1, l1, rh1), (n2, r2, l2, rh2) in itertools.product(R, R):
    l2r, rh2r = rename(l2, "'"), rename(rh2, "'")
    for p, sub in positions(l1):
        if n1 == n2 and p == (): continue
        s = unify(sub, l2r, {})
        if s is None: continue
        peak = subst(l1, s)
        # inv is formed only at invertible cells; the projections of a cone are not
        if contains_inv_of(peak, NONINV | {( (x[0]+"_m",)+x[1:] if isinstance(x,tuple) else x+"_m") for x in NONINV}): continue
        a = subst(rh1, s)
        b = subst(replace(l1, p, rh2r), s)
        na, nb = nf(a), nf(b)
        pairs.append((n1, r1, n2, r2, p, peak, a, b, na, nb))

print(f"{len(R)} rules, {len(ETA)} eta-steps (by type), {len(pairs)} critical pairs\n")
unjoined = 0
for n1, r1, n2, r2, p, peak, a, b, na, nb in pairs:
    ok = na is not None and na == nb
    inter = (not ok) and na is not None and nb is not None and leaves(na) == leaves(nb)
    if not ok and not inter: unjoined += 1
    kind = ("same row" if r1 == r2 else "two rows") + (": " + r1 if r1 == r2 else f": {r1} / {r2}")
    print(f"[{'join' if ok else ('INTERCHANGE' if inter else 'OPEN')}] {n1} x {n2} at {p}  ({kind})")
    print(f"    peak  {show(peak)}")
    if not ok:
        print(f"    left  {show(na) if na else 'diverges'}")
        print(f"    right {show(nb) if nb else 'diverges'}")
print(f"\n{unjoined} critical pairs neither joined by the rules nor an interchange of the same pasting")
