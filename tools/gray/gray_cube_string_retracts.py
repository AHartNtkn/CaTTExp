"""Strings of suspended cubes are pointed retracts of cubes.

Computes the section and retraction of notes/conjectures/outbox/
directed-universe-rigidity.md, section 4, on Steiner's augmented directed
complexes, for the string W(m, a) of m copies of the suspension of the a-cube.
Checks that both are positive chain maps, that the section keeps bottom and top,
and that they compose to the identity. The appending step needs the contraction
in the left gap; in the right gap the retraction is not a chain map.

A chain is a dict from basis elements to nonzero coefficients. A cube cell is a
tuple over 0, 1, 'i'. A string has vertices ('v', j) and cells ('s', j, c), with
c a cell of the a-cube, from vertex j-1 to vertex j.
"""
from itertools import product
def add(x,y,c=1):
    z=dict(x)
    for k,v in y.items():
        z[k]=z.get(k,0)+c*v
        if not z[k]: del z[k]
    return z
def lin(f,x):
    z={}
    for k,v in x.items(): z=add(z,f(k),v)
    return z
# cube basis: tuples over 0,1,'i'
qd=lambda c:sum(s=='i' for s in c)
def dq(c):
    z={};sg=1
    for j,s in enumerate(c):
        if s=='i':
            z=add(z,{c[:j]+(1,)+c[j+1:]:sg}); z=add(z,{c[:j]+(0,)+c[j+1:]:-sg}); sg=-sg
    return z
cube=lambda n:list(product((0,1,'i'),repeat=n))
# contraction bottom -> id of a cube, as h_R : B*I -> B or h_L : I*B -> B, on [01]
def hR(c):                       # degree +1 on basis c
    if not c: return {}
    C,x=c[:-1],c[-1]
    z={}
    if x!='i' : z={k+(0,):v for k,v in hR(C).items()}      # C contracted, last ignored
    if x==1: z=add(z,{C+('i',):1})                          # then min(x,t)
    return z
def hL(c):
    if not c: return {}
    x,C=c[0],c[1:]
    z={}
    if x!='i': z={(0,)+k:v for k,v in hL(C).items()}
    if x==1: z=add(z,{('i',)+C:1})                          # min(t,x)
    return z
eps=lambda x:sum(v for k,v in x.items())
def wd(b): return 0 if b[0]=='v' else 1+qd(b[2])
def dw(b):
    if b[0]=='v': return {}
    _,j,c=b
    if qd(c)==0: return {('v',j):1,('v',j-1):-1}
    return {('s',j,k):v for k,v in dq(c).items()}
W=lambda m,a:[('v',j) for j in range(m+1)]+[('s',j,c) for j in range(1,m+1) for c in cube(a)]
# suspension: s : SQ_a -> Q_a*I , cell c -> (contract from bottom at 0);[01];(contract to top at 1)
def kR(c):                       # id -> top, right gap: max(x,t), then preceding at 1
    if not c: return {}
    C,x=c[:-1],c[-1]; z={}
    if x==0: z={C+('i',):1}
    if x!='i': z=add(z,{k+(1,):v for k,v in kR(C).items()})
    return z
def susp(c):
    z={k+(0,):v for k,v in hR(c).items()}
    z=add(z,{c+('i',):1}); return add(z,{k+(1,):v for k,v in kR(c).items()})
def coll(c):                     # Q_{a+1} -> SQ_a
    C,x=c[:-1],c[-1]
    if x=='i': return {('s',1,C):1}
    return {('v',x):1} if qd(C)==0 else {}
def build(m,a,h):
    """Section S : W(m,a) -> Q_{m(a+1)} and retraction R, appending one suspension
    B at a time to the string A of the first m-1. h is the contraction used on B."""
    if m==1:
        S=lambda b:{(0,)*(a+1):1} if b==('v',0) else {(1,)*(a+1):1} if b==('v',1) else susp(b[2])
        return S,coll
    Sa,Ra=build(m-1,a,h); S1,R1=build(1,a,h); n1=(m-1)*(a+1)
    sh=lambda b:('v',b[1]+m-1) if b[0]=='v' else ('s',b[1]+m-1,b[2])
    def S(b):
        if b[1]<=m-1: return {k+(0,)*(a+1):v for k,v in Sa(b).items()}
        u=('v',b[1]-m+1) if b[0]=='v' else ('s',b[1]-m+1,b[2])
        return {(1,)*n1+k:v for k,v in S1(u).items()}
    hB=lambda b:lin(lambda k:lin(R1,h(k)),S1(b))     # contraction passed to the retract B
    def r0(x,y):                 # A*B -> A v B
        if x==('v',m-1): return {sh(y):1}
        z={x:1} if wd(y)==0 else {}
        if x[0]=='s' and x[1]==m-1 and qd(x[2])==0:
            z=add(z,{sh(k):v for k,v in hB(y).items()})
        return z
    def R(c):
        z={}
        for x,p in Ra(c[:n1]).items():
            for y,q in R1(c[n1:]).items(): z=add(z,r0(x,y),p*q)
        return z
    return S,R
def faults(m,a,h):
    S,R=build(m,a,h); n=m*(a+1); bad=[]
    for b in W(m,a):
        x=S(b)
        if any(v<0 for v in x.values()): bad.append('S sign')
        if lin(dq,x)!=lin(S,dw(b)): bad.append('S chain')
        if lin(R,x)!={b:1}: bad.append('RS')
    for c in cube(n):
        x=R(c)
        if any(v<0 for v in x.values()): bad.append('R sign')
        if lin(dw,x)!=lin(R,dq(c)): bad.append('R chain')
    if S(('v',0))!={(0,)*n:1} or S(('v',m))!={(1,)*n:1}: bad.append('ends')
    return sorted(set(bad))
def check():
    sizes=((1,0),(2,0),(3,0),(4,0),(1,1),(1,2),(1,3),(2,1),(3,1),(2,2),(4,1),(2,3))
    for m,a in sizes:
        assert not faults(m,a,hL),(m,a)
        wrong=faults(m,a,hR)
        assert wrong==(['R chain'] if m>1 and a>0 else []),(m,a,wrong)
    print(f"{len(sizes)} strings are pointed retracts of cubes; the wrong gap is detected.")


if __name__=='__main__':
    check()
