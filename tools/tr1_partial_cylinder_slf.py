# Strong loop-freeness of Tr1(Gamma;c) = partial cylinder over p's of the join c*Gamma (Gamma, c fixed),
# and of Gamma itself, on chain level. Gamma given as dict gen -> (dim, {gen:coef} boundary).
import itertools
def add(d,k,v):
    d[k]=d.get(k,0)+v
    if d[k]==0: del d[k]
def build(G):
    B={}
    for t,(n,bd) in G.items(): B[t]=(n,dict(bd))
    B['c']=(0,{})
    for t,(n,bd) in G.items():
        # p_t = c*t, dim n+1, d = t - p_{dt}  (d(c*t)= t - c*dt, with c*vertex boundary: d(c*x)= x - c)
        for s in '-+':
            d={}; add(d,t,1)
            if n==0: add(d,'c',-1)
            else:
                for u,a in bd.items(): add(d,('p'+s,u),-a)
            B[('p'+s,t)]=(n+1,d)
        d={}; add(d,('p+',t),1); add(d,('p-',t),-1)
        for u,a in bd.items(): add(d,('m',u),a)   # i(x)p_{dt}: d m_t = p+ - p- - i(x)dp_t,  dp_t = t - p_dt
        B[('m',t)]=(n+2,d)
    return B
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
for k,G in ex.items(): print(k, 'Gamma SLF', slf({t:(n,bd) for t,(n,bd) in G.items()}), 'Tr1 SLF', slf(build(G)))
