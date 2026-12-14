import sys, itertools

exec(open('tools/transposed_cocone_steiner.py').read().split('# test Gammas')[0])
def trees(maxnodes):
    # rooted plane trees with up to maxnodes non-root nodes
    from functools import lru_cache
    @lru_cache(None)
    def forests(n):
        if n==0: return [()]
        res=[]
        for k in range(1,n+1):  # first tree uses k nodes (root + k-1)
            for t in forests(k-1):
                for rest in forests(n-k):
                    res.append((t,)+rest)
        return res
    out=[]
    for n in range(0,maxnodes+1): out+=forests(n)
    return out
cnt=[0]
def fresh(p): cnt[0]+=1; return f"{p}{cnt[0]}"
def lam(forest):
    # forest = list of child trees of root; returns (G,Gd,src,tgt) as pasting diagram Σ-wedge
    G={}; Gd={}
    v0=fresh('v'); G[v0]=0; Gd[v0]={}; prev=v0
    for child in forest:
        v1=fresh('v'); G[v1]=0; Gd[v1]={}
        sub=lamsusp(child)  # cells of child pasting diagram (as hom), suspended
        H,Hd,s0,t0=sub
        ren={}
        for c in H:
            nc=fresh('c'); ren[c]=nc; G[nc]=H[c]+1
        for c in H:
            if H[c]==0: Gd[ren[c]]={v1:1,prev:-1}
            else: Gd[ren[c]]={ren[u]:k for u,k in Hd[c].items()}
        prev=v1
    return G,Gd
def lamsusp(child):
    G,Gd=lam(child); return G,Gd,None,None
ok=0; bad=[]
for f in trees(6):
    G,Gd=lam(f)
    for n in range(0,3):
        B,d=build(G,Gd,n); r=check(B,d)
        if r!=(True,True): bad.append((f,n,r))
        else: ok+=1
print(ok,len(bad),bad[:3])
