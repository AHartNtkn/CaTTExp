# Strong loop-freeness / unitality check of the transposed cocone context:
# ((Gamma * X) (x) D^n) modulo (Gamma + X) (x) (reduced D^n), basis: Gamma, X, q_t(x)c.
import itertools, sys
from collections import defaultdict
def add(a,b,k=1):
    r=defaultdict(int,a)
    for x,v in b.items(): r[x]+=k*v
    return {x:v for x,v in r.items() if v}
def globe(n):
    B={}; d={}
    for k in range(n):
        for s in '-+':
            B[('c',k,s)]=k
    B[('c',n,'')]=n
    def dd(c):
        k=c[1]
        if k==0: return {}
        return {('c',k-1,'+'):1,('c',k-1,'-'):-1}
    return B,{c:dd(c) for c in B}
def build(G,Gd,n):
    # G: dict basis->dim, Gd: basis->chain (dict)
    D,Dd=globe(n); verts=[c for c in D if D[c]==0]
    B={}; d={}
    for t in G: B[('g',t)]=G[t]; d[('g',t)]={('g',u):v for u,v in Gd[t].items()}
    B[('X',)]=0; d[('X',)]={}
    def proj(t,c):  # image of t (x) c, t in Gamma or 'X'
        if D[c]>0: return {}
        return {('X',):1} if t=='X' else {('g',t):1}
    def qd(t):  # boundary of q_t = t*X, as chain over 'q' symbols and Gamma
        r={}
        if G[t]==0: r=add(r,{'X':1})
        else:
            for u,v in Gd[t].items(): r=add(r,{('q',u):v})
        r=add(r,{('g',t):(-1)**(G[t]+1)})
        return r
    for t in G:
        for c in D:
            B[('q',t,c)]=G[t]+1+D[c]
            r={}
            for x,v in qd(t).items():   # (dq_t) (x) c
                if x=='X': r=add(r,proj('X',c),v)
                elif x[0]=='q': r=add(r,{('q',x[1],c):1},v)
                else: r=add(r,proj(x[1],c),v)
            for c2,w in Dd[c].items():  # (-1)^{|q_t|} q_t (x) dc
                r=add(r,{('q',t,c2):1},w*(-1)**(G[t]+1))
            d[('q',t,c)]=r
    return B,d
def pos(ch): return {x:v for x,v in ch.items() if v>0}
def neg(ch): return {x:-v for x,v in ch.items() if v<0}
def check(B,d):
    # d^2=0
    for b in B:
        dd={}
        for x,v in d[b].items(): dd=add(dd,d[x],v)
        assert not dd,(b,dd)
    # strong loop-free: a<b if a in supp d^- b, or b in supp d^+ a
    E=defaultdict(set)
    for b in B:
        for a in neg(d[b]): E[a].add(b)
        for c in pos(d[b]): E[b].add(c)
    col={};
    def dfs(u):
        col[u]=1
        for w in E[u]:
            if col.get(w)==1: return False
            if w not in col and not dfs(w): return False
        col[u]=2; return True
    slf=all(dfs(u) for u in B if u not in col)
    # unital: atoms
    def atom(b):
        k=B[b]; up={b:1}; dn={b:1}; 
        for i in range(k,0,-1):
            dp={}; dm={}
            for x,v in up.items(): dp=add(dp,d[x],v)
            for x,v in dn.items(): dm=add(dm,d[x],v)
            up=pos(dp); dn=neg(dm)
        return up,dn
    un=all(sum(atom(b)[0].values())==1 and sum(atom(b)[1].values())==1 for b in B if B[b]>0)
    return slf,un
# test Gammas
def arrow():
    return {'x':0,'y':0,'f':1},{'x':{},'y':{},'f':{'y':1,'x':-1}}
def gamma0():
    G={'w':0,'x':0,'y':0,'g':1,'h':1,'f':1,'a':2}
    Gd={'w':{},'x':{},'y':{},'g':{'x':1,'w':-1},'h':{'x':1,'w':-1},'f':{'y':1,'x':-1},'a':{'h':1,'g':-1}}
    return G,Gd
def comp_pair_2():  # alpha: g=>g' : w->x, beta: f=>f' : x->y
    G={'w':0,'x':0,'y':0,'g':1,'h':1,'f':1,'k':1,'a':2,'b':2}
    Gd={'w':{},'x':{},'y':{},'g':{'x':1,'w':-1},'h':{'x':1,'w':-1},'f':{'y':1,'x':-1},'k':{'y':1,'x':-1},'a':{'h':1,'g':-1},'b':{'k':1,'f':-1}}
    return G,Gd
def disk3():
    G={'x':0,'y':0,'f':1,'g':1,'a':2,'b':2,'m':3}
    Gd={'x':{},'y':{},'f':{'y':1,'x':-1},'g':{'y':1,'x':-1},'a':{'g':1,'f':-1},'b':{'g':1,'f':-1},'m':{'b':1,'a':-1}}
    return G,Gd
def triangle(): # alpha: f;g => h
    G={'x':0,'y':0,'z':0,'f':1,'g':1,'h':1,'a':2}
    Gd={'x':{},'y':{},'z':{},'f':{'y':1,'x':-1},'g':{'z':1,'y':-1},'h':{'z':1,'x':-1},'a':{'h':1,'f':-1,'g':-1}}
    return G,Gd
for name,Gf in [('arrow',arrow),('gamma0',gamma0),('pair2',comp_pair_2),('disk3',disk3),('triangle',triangle)]:
    for n in range(0,4):
        G,Gd=Gf(); B,d=build(G,Gd,n)
        print(name,n,len(B),check(B,d))
