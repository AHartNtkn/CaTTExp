"""The rule (coh!) of notes/three-simplifications.md: a type is accepted iff the free
structure has exactly one cell of that type.

1. Uniqueness by one move: is a witness w unique exactly when no generator g of the next
   dimension has its source or its target inside w? (One direction is clear.)
2. Sub-contexts of contexts with cells of type =: the entries of T whose value lies over a
   sub-context S of the contracted context form a context that contracts to S.

python3 tools/gray/unique_witness.py   (about 20 s)"""
import collections, itertools, random, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from chain_witness import K, C, add, all_cells, disk, chain1, vert2, whisk2, horiz2

def moves(k, w, n):
    if n + 1 > k.top: return False
    ws = {t for t, _ in w}
    for g in k.by[n + 1]:
        for sg in (1, -1):
            if all(t in ws for t, v in k.d[g].items() if v == sg): return True
    return False

def part1():
    tests = {'cube3': [disk(1)]*3, 'D2*D1': [disk(2), disk(1)], 'D1*D2': [disk(1), disk(2)], 'vert2*D1': [vert2(2), disk(1)],
             'whisk2*D1': [whisk2(), disk(1)], 'D1*whisk2': [disk(1), whisk2()], 'D2*D2': [disk(2)]*2, 'horiz2*D1': [horiz2(), disk(1)],
             'chain2*D1*D1': [chain1(2), disk(1), disk(1)], 'D1*chain2*D1': [disk(1), chain1(2), disk(1)], 'D3*D1': [disk(3), disk(1)],
             'chain3*chain2': [chain1(3), chain1(2)], 'D2*D1*D1': [disk(2), disk(1), disk(1)], 'cube4 (dim <= 2)': [disk(1)]*4}
    for nm, fs in tests.items():
        k = K(fs); bad = one = many = 0
        if nm.startswith('cube4'):
            cells = square_paths(k)
        else:
            cells, _, _ = all_cells(k, 1)
        gr = collections.defaultdict(set)
        for c in cells:
            c = tuple(c)
            if len(c) >= 2: gr[c[:-1]].add(c[-1][0])
        for low, ws in gr.items():
            n = len(low)
            for w in ws:
                u = len(ws) == 1; one += u; many += not u
                bad += (moves(k, w, n) == u)
        print(f'{nm}: witnesses alone {one}, with another {many}, one-move test wrong {bad}', flush=True)

def square_paths(k):
    """cells of dimension 1 only (all paths between all points)"""
    out = set(); nxt = collections.defaultdict(list)
    for t in k.by[1]:
        s = [f for f, v in k.d[t].items() if v == -1][0]; e = [f for f, v in k.d[t].items() if v == 1][0]
        nxt[s].append((t, e))
    for a in k.by[0]:
        st = [(a, ())]
        while st:
            p, w = st.pop()
            if w: c = C({t: 1 for t in w}); out.add(((C({a: 1}), C({p: 1})), (c, c)))
            for t, e in nxt[p]: st.append((e, w + (t,)))
    return out

# ---- part 2: contexts as lists (name, dim, type); a type is None (object) or (rel, s, t), rel in '>='
# a term is a variable name or ('op', arg, ...), an opaque composite
def vs(t): return {t} if isinstance(t, str) else set().union(*map(vs, t[1:]))
def sub(t, s): return s.get(t, t) if isinstance(t, str) else (t[0],) + tuple(sub(a, s) for a in t[1:])
def tysub(a, s): return None if a is None else (a[0], sub(a[1], s), sub(a[2], s))
def contract(ctx):
    s = {x: x for x, _, _ in ctx}; pos = {x: i for i, (x, _, _) in enumerate(ctx)}
    for c, d, a in sorted((e for e in ctx if e[2] and e[2][0] == '='), key=lambda e: -e[1]):
        if s[c] != c: continue
        l, r = sub(a[1], s), sub(a[2], s)
        cand = [(y, u) for y, u in ((l, r), (r, l)) if isinstance(y, str) and y not in vs(u)]
        if not cand: return None
        y, u = max(cand, key=lambda p: pos[p[0]])
        m = {y: u, c: ('refl', u)}
        s = {x: sub(t, m) for x, t in s.items()}
    return s
def closed(ctx, S):
    ty = {x: a for x, _, a in ctx}; todo = list(S); S = set(S)
    while todo:
        a = ty[todo.pop()]
        for v in (vs(a[1]) | vs(a[2]) if a else ()):
            if v not in S: S.add(v); todo.append(v)
    return S
def rand_ctx(R):
    n = R.randint(1, 3); ctx = [('o0', 0, None)]
    for i in range(n):
        ctx.append((f'o{i+1}', 0, None)); m = R.randint(1, 3)
        for j in range(m): ctx.append((f'f{i}{j}', 1, ('>', f'o{i}', f'o{i+1}')))
        for j in range(m - 1): ctx.append((f'a{i}{j}', 2, ('>', f'f{i}{j}', f'f{i}{j+1}')))
    base = [x for x, _, _ in ctx]
    for q in range(R.randint(1, 4)):          # expand: a new y with c : u = y, and some later uses of u become y
        d = R.choice([0, 0, 1, 1, 2]); xs = [x for x, e, a in ctx if e == d and not (a and a[0] == '=')]
        if not xs: continue
        u = R.choice(xs); A = dict((x, a) for x, _, a in ctx)[u]
        if d and R.random() < .4: u = ('op', u, u) if R.random() < .5 else ('op', u)
        y, c = f'y{q}', f'c{q}'
        ends = ('=', u, y) if R.random() < .5 else ('=', y, u)
        new = []
        for x, e, a in ctx:
            if a and e == d + 1:
                a = (a[0],) + tuple(y if t == u and R.random() < .5 else t for t in a[1:])
            new.append((x, e, a))
        i = max(k for k, (x, _, _) in enumerate(new) if x in vs(u))
        ctx = new[:i+1] + [(y, d, A), (c, d + 1, ends)] + new[i+1:]
    return ctx, base
def part2(N=60000):
    R = random.Random(1); used = proper = bad = 0
    for _ in range(N):
        ctx, base = rand_ctx(R); s = contract(ctx)
        if s is None: continue
        left = [(x, d, tysub(a, s)) for x, d, a in ctx if s[x] == x]
        if any(a and a[0] == '=' for _, _, a in left): continue
        used += 1
        S = closed(left, R.sample([x for x, _, _ in left], R.randint(1, len(left))))
        T = [e for e in ctx if vs(s[e[0]]) <= S and vs_ty(e[2], s) <= S]
        names = {x for x, _, _ in T}; proper += len(T) < len(ctx)
        ok = all(e[2] is None or (vs(e[2][1]) | vs(e[2][2])) <= names for e in T)
        r = contract(T) if ok else None
        if r is None or {x for x in r if r[x] == x} != {x for x in S if s[x] == x} or any(r[x] != s[x] for x in r): bad += 1
    print(f'sub-contexts: {used} contexts that contract, {proper} proper sub-contexts, failures {bad}')
def vs_ty(a, s): return set() if a is None else vs(sub(a[1], s)) | vs(sub(a[2], s))
if __name__ == '__main__':
    part1(); part2()
