#!/usr/bin/env python3
"""Generate scaling inputs for kcheck. Usage: gen.py OUTDIR"""
import sys, os
out = sys.argv[1]
os.makedirs(out, exist_ok=True)

def chain_ctx(n, prime=()):
    s = "(x0 : *)"
    for i in range(1, n + 1):
        s += f" (x{i} : *) (f{i} : x{i-1} -> x{i})"
    return s

# A. associativity of an n-fold composite: left-nested ⇒ right-nested, one
# coherence over an n-chain
def nest_l(n):
    t = "f1"
    for i in range(2, n + 1):
        t = f"comp({t}, f{i})"
    return t
def nest_r(n):
    t = f"f{n}"
    for i in range(n - 1, 0, -1):
        t = f"comp(f{i}, {t})"
    return t
for n in [4, 8, 16, 32, 64, 128]:
    with open(f"{out}/assoc-{n}.ktt", "w") as f:
        f.write('coh comp (x y : *) (f : x -> y) (z : *) (g : y -> z) : x -> z\n')
        f.write(f"coh big_assoc {chain_ctx(n)} : {nest_l(n)} -> {nest_r(n)}\n")

# B. the coherence-case clause on deep terms: the interchanger's source
# padded by k identities, related to the unpadded one by one coherence
def pad(k):
    L = ['import "../../vignettes/prelude.ktt"']
    ctx = "(x y : *) (f f2 : x -> y) (a : f -> f2) (z : *) (g g2 : y -> z) (b : g -> g2)"
    t = "vcomp(whiskL(f, b), whiskR(a, g2))"
    for _ in range(k):
        t = f"vcomp(id2(comp(f, g)), {t})"
    L.append(f"coh padk {ctx} : vcomp(whiskL(f, b), whiskR(a, g2)) -> {t}")
    L.append(f"coh ichk {ctx} : {t} -> vcomp(whiskR(a, g), whiskL(f2, b))")
    return "\n".join(L) + "\n"
for k in [1, 4, 16, 64, 256]:
    with open(f"{out}/pad-{k}.ktt", "w") as f:
        f.write(pad(k))

# C. computing m + b ⇒ m ; succ^b in ℕ, one β step per successor
def nat(b):
    L = ['import "../../vignettes/prelude.ktt"',
         'let top := Lim{ | }',
         'let N := First{ (X : *) (z : top -> X) (s : X -> X) }',
         'let zero : top -> N := Lam(N; top; z)',
         'let succ : N -> N := Lam(N; N; comp(rec(N; X, z, s), s))',
         'let add (m : top -> N) : N -> N := rec(N; N, m, succ)',
         'let add_z (m : top -> N) : comp(zero, add(m)) -> m := beta(N; N, m, succ; top; z)',
         'let add_s (m : top -> N) : comp(succ, add(m)) -> comp(add(m), succ) := beta(N; N, m, succ; N; comp(rec(N; X, z, s), s))',
         'let num0 : top -> N := zero',
         'let res0 (m : top -> N) : top -> N := m',
         'let P0 (m : top -> N) : comp(num0, add(m)) -> res0(m) := add_z(m)']
    for k in range(1, b + 1):
        L.append(f'let num{k} : top -> N := comp(num{k-1}, succ)')
        L.append(f'let res{k} (m : top -> N) : top -> N := comp(res{k-1}(m), succ)')
        L.append(f'let P{k} (m : top -> N) : comp(num{k}, add(m)) -> res{k}(m) := '
                 f'vcomp3(assoc(num{k-1}, succ, add(m)), whiskL(num{k-1}, add_s(m)), '
                 f'vcomp(assoc\'(num{k-1}, add(m), succ), whiskR(P{k-1}(m), succ)))')
    L.append(f'check "m + {b}" (m : top -> N) : comp(num{b}, add(m)) -> res{b}(m) := P{b}(m)')
    return "\n".join(L) + "\n"
for b in [10, 100, 1000, 3000, 10000]:
    with open(f"{out}/nat-{b}.ktt", "w") as f:
        f.write(nat(b))
