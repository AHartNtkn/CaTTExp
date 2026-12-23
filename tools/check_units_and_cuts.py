"""Finite check for the repaired Lemma U (G-1): the counting maps commute strictly
with step maps and coarsenings, and hulls of letter-free rectangles stay letter-free."""
import random, itertools
random.seed(1)
M = 2

def vmap_from_rank(d, r_src, r_tgt):
    # arrow G_src -> G_tgt of (Δ^op), given on ranks 1..r_src by d (monotone into 1..r_tgt);
    # its vertex map [r_tgt] -> [r_src]: j -> #{ranks r with d(r) <= j}
    return [sum(1 for r in range(1, r_src + 1) if d[r] <= j) for j in range(r_tgt + 1)]

def count_map(used, r):
    # canonical counting map [r] -> [#used]: j -> #{used ranks <= j}
    return [sum(1 for u in used if u <= j) for j in range(r + 1)]

def compose(f, g):  # (f after g) on vertex lists: g:[a]->[b], f:[b]->[c]
    return [f[x] for x in g]

def rand_level(ranks_t, letters_t):
    # build an earlier level mapping into (ranks_t, letters_t)
    for _ in range(200):
        rs = [random.randint(0, 3) for _ in range(M)]
        ds = []
        for a in range(M):
            vals = sorted(random.randint(1, ranks_t[a]) for _ in range(rs[a])) if ranks_t[a] else []
            if rs[a] and not ranks_t[a]:
                break
            ds.append({i + 1: v for i, v in enumerate(vals)})
        if len(ds) < M:
            continue
        cells = list(itertools.product(*[range(1, rs[a] + 1) for a in range(M)]))
        k = random.randint(0, len(cells))
        S = set(random.sample(cells, k))
        if any(tuple(ds[a][c[a]] for a in range(M)) not in letters_t for c in S):
            continue
        if any(set(range(1, rs[a] + 1)) != {c[a] for c in S} for a in range(M)):
            continue
        return rs, ds, S
    return None

checks = 0
for trial in range(3000):
    rt = [random.randint(1, 3) for _ in range(M)]
    cells_t = list(itertools.product(*[range(1, rt[a] + 1) for a in range(M)]))
    St = set(random.sample(cells_t, random.randint(1, len(cells_t))))
    if any(set(range(1, rt[a] + 1)) != {c[a] for c in St} for a in range(M)):
        continue
    lev = rand_level(rt, St)
    if not lev:
        continue
    rs, ds, Ss = lev
    av = [vmap_from_rank(ds[a], rs[a], rt[a]) for a in range(M)]
    # fact 1 / hull condition: inverse rectangle of a letter-free rectangle is letter-free
    for Q in itertools.product(*[[(i, j) for i in range(rt[a] + 1) for j in range(i, rt[a] + 1)] for a in range(M)]):
        free = not any(all(Q[a][0] < c[a] <= Q[a][1] for a in range(M)) for c in St)
        if free:
            H = [(av[a][Q[a][0]], av[a][Q[a][1]]) for a in range(M)]
            assert not any(all(H[a][0] < c[a] <= H[a][1] for a in range(M)) for c in Ss)
            checks += 1
    # cut at level t: components are letters of level t; compare counting maps with steps
    for lt in St:
        comp_s = {c for c in Ss if tuple(ds[a][c[a]] for a in range(M)) == lt}
        for a in range(M):
            used_s = sorted({c[a] for c in comp_s}); used_t = [lt[a]]
            ws = count_map(used_s, rs[a]); wt = count_map(used_t, rt[a])
            dbar = {i + 1: 1 for i in range(len(used_s))}
            abar = vmap_from_rank(dbar, len(used_s), 1)
            assert compose(ws, av[a]) == compose(abar, wt), (ws, av[a], abar, wt)
            checks += 1
    # coarsening at level s: tie adjacent ranks r, r+1 in an axis when d(r) = d(r+1) and letters stay distinct
    for a in range(M):
        for r in range(1, rs[a]):
            if ds[a][r] != ds[a][r + 1]:
                continue
            tie = lambda x: x if x <= r else x - 1
            Sc = {tuple(tie(c[b]) if b == a else c[b] for b in range(M)) for c in Ss}
            if len(Sc) != len(Ss):
                continue
            gv = [sum(1 for x in range(1, rs[a] + 1) if tie(x) <= j) for j in range(rs[a])]  # vertex map coarse -> fine
            for lt in St:
                comp_f = {c for c in Ss if tuple(ds[b][c[b]] for b in range(M)) == lt}
                comp_c = {tuple(tie(c[b]) if b == a else c[b] for b in range(M)) for c in comp_f}
                uf = sorted({c[a] for c in comp_f}); uc = sorted({c[a] for c in comp_c})
                wf = count_map(uf, rs[a]); wc = count_map(uc, rs[a] - 1)
                # compressed grids: tie may merge two used ranks of the component
                merged = len(uf) - len(uc)
                # the induced coarsening of compressed grids: rank i of R̄_f goes to the index of tie(uf[i]) in uc
                tb = {i + 1: uc.index(tie(uf[i])) + 1 for i in range(len(uf))}
                tbv = vmap_from_rank(tb, len(uf), len(uc))  # vertex map [R̄_c] -> [R̄_f]
                assert compose(wf, gv) == compose(tbv, wc), (wf, gv, tbv, wc)
                checks += 1
print("checks passed:", checks)
