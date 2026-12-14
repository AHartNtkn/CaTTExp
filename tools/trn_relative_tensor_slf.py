# B23-n check (limits-free-soundness.md §11.11): the chain complex
#   Q_n = D^n (x) (c * Gamma)  relative to (c, Gamma)
# (e (x) x = 0 for positive e and x in {c} + Gamma; s0 (x) x = t0 (x) x = x)
# is a Steiner basis (dd = 0, augmentation 1 on atoms' 0-faces) and strongly
# loop-free, for small n and small strong-Steiner Gamma.
# Gamma: dict gen -> (dim, {gen: coef}).  Convention d(c*v) = v - c*dv, d(c*x) = x - c.
# (add, slf and the examples are copied from tr1_partial_cylinder_slf.py)
def add(d,k,v):
    d[k]=d.get(k,0)+v
    if d[k]==0: del d[k]
def slf(B):
    nodes=list(B); E={k:set() for k in nodes}
    for b,(n,d) in B.items():
        for a,v in d.items():
            if v<0: E[a].add(b)     # a in d^- b : a < b
            else: E[b].add(a)       # a in d^+ b : b < a
    col={}
    def dfs(u):
        col[u]=1
        for w in E[u]:
            if col.get(w)==1: return True
            if w not in col and dfs(w): return True
        col[u]=2; return False
    return not any(dfs(u) for u in nodes if u not in col)
ex={
 'arrow':{'x':(0,{}),'y':(0,{}),'f':(1,{'y':1,'x':-1})},
 'two arrows':{'x':(0,{}),'y':(0,{}),'z':(0,{}),'f':(1,{'y':1,'x':-1}),'g':(1,{'z':1,'y':-1})},
 '2-globe':{'x':(0,{}),'y':(0,{}),'f':(1,{'y':1,'x':-1}),'g':(1,{'y':1,'x':-1}),'a':(2,{'g':1,'f':-1})},
 'triangle':{'x':(0,{}),'y':(0,{}),'z':(0,{}),'f':(1,{'y':1,'x':-1}),'g':(1,{'z':1,'y':-1}),'h':(1,{'z':1,'x':-1}),'a':(2,{'h':1,'f':-1,'g':-1})},
 'span':{'x':(0,{}),'y':(0,{}),'z':(0,{}),'f':(1,{'y':1,'x':-1}),'g':(1,{'z':1,'x':-1})},
 '3-globe':{'x':(0,{}),'y':(0,{}),'f':(1,{'y':1,'x':-1}),'g':(1,{'y':1,'x':-1}),'a':(2,{'g':1,'f':-1}),'b':(2,{'g':1,'f':-1}),'A':(3,{'b':1,'a':-1})},
}

def globe(n):
    D = {}
    for j in range(n):
        for s in 'st':
            d = {}
            if j > 0: add(d, ('t', j-1), 1); add(d, ('s', j-1), -1)
            D[(s, j)] = (j, d)
    d = {}
    if n > 0: add(d, ('t', n-1), 1); add(d, ('s', n-1), -1)
    D[('top', n)] = (n, d)
    return D

def join(G):
    K = {t: (m, dict(bd)) for t, (m, bd) in G.items()}
    K['c'] = (0, {})
    for t, (m, bd) in G.items():
        d = {}; add(d, t, 1)
        if m == 0: add(d, 'c', -1)
        else:
            for u, a in bd.items(): add(d, ('p', u), -a)
        K[('p', t)] = (m + 1, d)
    return K

def Qn(n, G):
    D, K = globe(n), join(G)
    fixed = set(G) | {'c'}
    def name(e, y):          # image of e (x) y in Q_n, or None if killed
        if y in fixed:
            return y if D[e][0] == 0 else None
        return (e, y)
    Q = {}
    for x in fixed: Q[x] = (K[x][0], dict(K[x][1]))
    for e, (de, bde) in D.items():
        for y, (dy, bdy) in K.items():
            if y in fixed: continue
            d = {}
            for e2, a in bde.items():
                nm = name(e2, y)
                if nm is not None: add(d, nm, a)
            for y2, b in bdy.items():
                nm = name(e, y2)
                if nm is not None: add(d, nm, (-1) ** de * b)
            Q[(e, y)] = (de + dy, d)
    return Q

def dd_zero(Q):
    for b, (m, d) in Q.items():
        tot = {}
        for a, v in d.items():
            for a2, w in Q[a][1].items(): add(tot, a2, v * w)
        if tot: return False
    return True

def unital(Q):
    # each atom's 0-dimensional faces have augmentation 1 (iterate d^- / d^+ on the atom)
    def part(c, sgn):
        out = {}
        for a, v in c.items():
            for a2, w in Q[a][1].items():
                if (v * w > 0) == (sgn > 0): add(out, a2, v * w * sgn)
        return out
    for b, (m, d) in Q.items():
        for sgn in (1, -1):
            c = {b: 1}
            for _ in range(m):
                # the sgn-face of a sum: positive part of d c with sign sgn
                dc = {}
                for a, v in c.items():
                    for a2, w in Q[a][1].items(): add(dc, a2, v * w)
                c = {a: v * sgn for a, v in dc.items() if v * sgn > 0}
            if sum(c.values()) != 1: return False
    return True

ok = True
for n in range(0, 5):
    for k, G in ex.items():
        Q = Qn(n, G)
        r = (dd_zero(Q), unital(Q), slf(Q))
        ok &= all(r)
        print(f'n={n} {k:10s} dd=0 {r[0]}  unital {r[1]}  SLF {r[2]}  ({len(Q)} cells)')
print('ALL OK' if ok else 'FAILURE')
