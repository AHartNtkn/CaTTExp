# Independent check of the loop-free tensor counterexample.
from itertools import product
V=['x','y','z']; E={'a':('x','y'),'c':('x','y'),'b':('y','z'),'d':('y','z')}
# 2-cell A: a;b => c;d
# strict Gray tensor 2-skeleton: paths in 3x3 grid of words of edges
# edge in product: ('H',e,w) : (s(e),w)->(t(e),w) ; ('V',w,f): (w,s(f))->(w,t(f))
def src(ed):
    if ed[0]=='H': return (E[ed[1]][0],ed[2])
    return (ed[1],E[ed[2]][0])
def tgt(ed):
    if ed[0]=='H': return (E[ed[1]][1],ed[2])
    return (ed[1],E[ed[2]][1])
rules=[]
for w in V:
    rules.append(((('H','a',w),('H','b',w)),(('H','c',w),('H','d',w))))  # A (x) w
    rules.append(((('V',w,'a'),('V',w,'b')),(('V',w,'c'),('V',w,'d'))))  # w (x) A
for e,f in product(E,E):
    # e (x) f : (s(e) (x) f);(e (x) t(f)) => (e (x) s(f));(t(e) (x) f)
    lhs=(('V',E[e][0],f),('H',e,E[f][1])); rhs=(('H',e,E[f][0]),('V',E[e][1],f))
    rules.append((lhs,rhs))
assert len(rules)==22
u=(('V','x','a'),('H','a','y'),('V','y','b'),('H','b','z'))
v=(('H','c','x'),('V','y','c'),('H','d','y'),('V','z','d'))
for p in (u,v):
    for i in range(3): assert tgt(p[i])==src(p[i+1])
    assert src(p[0])==('x','x') and tgt(p[-1])==('z','z')
seen={u}; todo=[u]
while todo:
    p=todo.pop()
    for i in range(len(p)-1):
        for l,r in rules:
            if p[i:i+2]==l:
                q=p[:i]+r+p[i+2:]
                if q not in seen: seen.add(q); todo.append(q)
print('reachable from u:',len(seen),'v reachable:',v in seen)
# chain-level 2-cell: T = yA + b(x)d + A(x)y + c(x)a ; compute boundary in product complex
def bd1(e): s,t=E[e]; return {t:1,s:-1}
from collections import Counter
def tens_bd(p,q):
    # degrees: vertices 0, edges 1, A 2
    deg=lambda g: 0 if g in V else (1 if g in E else 2)
    out=Counter()
    def bd(g):
        if g in V: return {}
        if g in E: return bd1(g)
        return {'c':1,'d':1,'a':-1,'b':-1}
    for g,cf in bd(p).items(): out[(g,q)]+=cf
    for g,cf in bd(q).items(): out[(p,g)]+=cf*(-1)**deg(p)
    return {k:c for k,c in out.items() if c}
T=[('y','A'),('b','d'),('A','y'),('c','a')]
tot=Counter()
for p,q in T:
    for k,c in tens_bd(p,q).items(): tot[k]+=c
tot={k:c for k,c in tot.items() if c}
def chain(path):
    out=Counter()
    for ed in path:
        out[(ed[1],ed[2])]+=1
    return out
exp=Counter(chain(v)); 
for k,c in chain(u).items(): exp[k]-=c
print('dT == [v]-[u]:', tot=={k:c for k,c in exp.items() if c})
# level-1 cycle
def faces(g):
    b=tens_bd(*g); return {k for k,c in b.items() if c<0},{k for k,c in b.items() if c>0}
cyc=[('y','A'),('b','d'),('A','y'),('c','a')]
print('cycle:',all(faces(cyc[i])[1] & faces(cyc[(i+1)%4])[0] for i in range(4)))
