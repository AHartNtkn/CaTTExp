# Checks the lemma behind unitality of the transposed cocone complex K (unified-engine.md §5.3,
# "Unitality proved"): for every basis element a = q_t (x) c of K, the image under the quotient map
# p : (Gamma * D^0) (x) D^n -> K of the tensor atom <a>^alpha_j equals the K-atom <a>^alpha_j, and the
# supports of <q_t>^+_j and <q_t>^-_j in the join are disjoint for j < |q_t|.
# Run from the repository root: python3 tools/transposed_cocone_unital_lift.py
import types
_src = open('tools/transposed_cocone_steiner.py').read()
T = types.SimpleNamespace()
_ns = {}; exec(_src.split("\nfor name,Gf in")[0], _ns)
T.__dict__.update(_ns)
_tsrc = open('tools/transposed_cocone_steiner_trees.py').read().split('ok=0; bad=[]')[0]
_tsrc = _tsrc.split("exec(open('tools/transposed_cocone_steiner.py').read().split('# test Gammas')[0])")[1]
_tns = {}; exec(_tsrc, _tns)
trees, lam = _tns['trees'], _tns['lam']
add, pos, neg, globe = T.add, T.pos, T.neg, T.globe

def join_point(G, Gd):
    B = {('g', t): G[t] for t in G}; B[('X',)] = 0
    d = {('g', t): {('g', u): v for u, v in Gd[t].items()} for t in G}; d[('X',)] = {}
    for t in G:
        B[('q', t)] = G[t] + 1
        r = {('X',): 1} if G[t] == 0 else {('q', u): v for u, v in Gd[t].items()}
        d[('q', t)] = add(r, {('g', t): (-1) ** (G[t] + 1)})
    return B, d

def tensor(B1, d1, B2, d2):
    B = {(a, b): B1[a] + B2[b] for a in B1 for b in B2}; d = {}
    for a in B1:
        for b in B2:
            r = {}
            for x, v in d1[a].items(): r = add(r, {(x, b): 1}, v)
            for y, v in d2[b].items(): r = add(r, {(a, y): 1}, v * (-1) ** B1[a])
            d[(a, b)] = r
    return B, d

def atoms(B, d, b):
    k = B[b]; up = {b: 1}; dn = {b: 1}; out = {k: ({b: 1}, {b: 1})}
    for i in range(k, 0, -1):
        dp = {}; dm = {}
        for x, v in up.items(): dp = add(dp, d[x], v)
        for x, v in dn.items(): dm = add(dm, d[x], v)
        up = pos(dp); dn = neg(dm); out[i - 1] = (up, dn)
    return out

def run(G, Gd, n):
    J, Jd = join_point(G, Gd)
    D, Dd = globe(n)
    TB, Td = tensor(J, Jd, D, Dd)
    KB, Kd = T.build(G, Gd, n)
    def p(ch):
        r = {}
        for (a, c), v in ch.items():
            if a[0] == 'q': r = add(r, {('q', a[1], c): 1}, v)
            elif D[c] == 0: r = add(r, {a: 1}, v)
        return r
    for t in G:  # disjointness in the join
        at = atoms(J, Jd, ('q', t))
        for j in range(G[t] + 1):
            assert not (set(at[j][0]) & set(at[j][1])), ('join', t, j)
    for t in G:
        for c in D:
            ta = atoms(TB, Td, (('q', t), c)); ka = atoms(KB, Kd, ('q', t, c))
            for j in ka:
                assert p(ta[j][0]) == ka[j][0] and p(ta[j][1]) == ka[j][1], (t, c, j)
                if j == 0: assert sum(ka[0][0].values()) == 1 == sum(ka[0][1].values())
    return True

if __name__ == '__main__':
    cnt = 0
    for name, Gf in [('arrow', T.arrow), ('gamma0', T.gamma0), ('pair2', T.comp_pair_2),
                     ('disk3', T.disk3), ('triangle', T.triangle)]:
        for n in range(0, 4):
            G, Gd = Gf(); run(G, Gd, n); cnt += 1
    for tr in trees(6):
        G, Gd = lam(tr)
        for n in range(0, 3): run(G, Gd, n); cnt += 1
    print('ok', cnt)
