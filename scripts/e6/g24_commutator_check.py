"""Reproduce the Gamma_{2,4} commutator obstruction (free-model-invertibility r4, Part G).

Builds the finite presentation of r4 Part N section 2 for width n (default 4):
schedules modulo (K15) (from grid_loop_words.py), contextual tiles (P,F,G,Q),
the two split relations; collapses a spanning tree, runs elementary Tietze
eliminations, and reports the images of the records X and Y. Then checks the
homomorphism to S3 (X -> (0 1), Y -> (1 2), every other tile -> 1) used in
archive/agda/src/CaTTExp/Uniform/G24Commutator.agda.
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from grid_loop_words import schedules, classes, states
n=int(sys.argv[1]) if len(sys.argv)>1 else 4
S,E=(n,n),(0,0)
allw=schedules(S,E)
print("schedules",len(allw))
cl=classes(S,E)
verts=sorted(set(cl.values()))
print("vertices",len(verts))
def valid(start,w):
    st=list(start)
    for a,b in w:
        if st[a]!=b or (a==1 and not st[0]<b): return None
        st[a]-=1
    return tuple(st)
# edges: (cls(P),F,G,cls(Q)); enumerate via all schedules w=P G F Q
edges={}
for w in allw:
    sts=states(S,w)
    L=len(w)
    for i in range(L+1):
        for j in range(i+1,L+1):
            G=w[i:j]
            if any(e[0]!=1 for e in G): continue
            for k in range(j+1,L+1):
                F=w[j:k]
                if any(e[0]!=0 for e in F): continue
                # disjoint spatial intervals
                if set(b for _,b in F)&set(b for _,b in G): continue
                P,Q=w[:i],w[k:]
                tgt=P+F+G+Q
                if valid(S,tgt)!=E: continue
                pc=classes(S,sts[i])[P]; qc=classes(sts[k],E)[Q]
                key=(sts[i],pc,F,G,qc)
                src=cl[w]; dst=cl[tgt]
                if key in edges: assert edges[key]==(src,dst)
                edges[key]=(src,dst)
print("edges",len(edges))
# splits


key_of={}
def mk(P,F,G,Q):
    stP=valid(S,P)
    if stP is None: return None
    w=P+G+F+Q
    if valid(S,w)!=E or valid(S,P+F+G+Q)!=E: return None
    sts=states(S,w)
    stQ=sts[len(P)+len(G)+len(F)]
    key=(stP,classes(S,stP)[P],F,G,classes(stQ,E)[Q])
    assert key in edges,(P,F,G,Q)
    return key
rels=set()
for key in edges:
    stP,P,F,G,Q=key
    for s in range(1,len(F)):
        F1,F2=F[:s],F[s:]
        a=mk(P,F1,G,F2+Q); b=mk(P+F1,F2,G,Q)
        assert a and b
        rels.add((a,b,key))
    for s in range(1,len(G)):
        G1,G2=G[:s],G[s:]
        a=mk(P+G1,F,G2,Q); b=mk(P,F,G1,G2+Q)
        assert a and b
        rels.add((a,b,key))
print("rels",len(rels))
X=mk(((0,4),),((0,3),),((1,4),),((1,3),(0,2),(0,1),(1,2),(1,1)))
Y=mk(((0,4),(0,3),(1,4),(1,3),(0,2)),((0,1),),((1,2),),((1,1),))
print("X",edges[X]); print("Y",edges[Y])
print("X or Y occurs in a relation:", any(X in r or Y in r for r in rels))
E=list(edges); idx={e:i for i,e in enumerate(E)}
# spanning tree via BFS on undirected graph
adj={}
for e,(s,t) in edges.items():
    adj.setdefault(s,[]).append((e,t)); adj.setdefault(t,[]).append((e,s))
root=verts[0]; seen={root}; tree=set(); q=[root]
while q:
    u=q.pop()
    for e,v in adj[u]:
        if v not in seen: seen.add(v); tree.add(e); q.append(v)
assert len(seen)==len(verts)
gens=[idx[e] for e in E if e not in tree]
# relators as words over gens (int i, sign)
def w(e,s=1): return [] if e in tree else [(idx[e],s)]
R=[w(a)+w(b)+w(c,-1) for a,b,c in rels]
def red(word):
    out=[]
    for x in word:
        if out and out[-1][0]==x[0] and out[-1][1]==-x[1]: out.pop()
        else: out.append(x)
    return out
R=[red(r) for r in R]
sub={}
def inv(word): return [(g,-s) for g,s in reversed(word)]
def apply(word,g,rep):
    out=[]
    for x in word:
        if x[0]==g: out+= rep if x[1]==1 else inv(rep)
        else: out.append(x)
    return red(out)
changed=True
while changed:
    changed=False
    R=[r for r in R if r]
    for r in R:
        cnt={}
        for g,s in r: cnt[g]=cnt.get(g,0)+1
        once=[g for g in cnt if cnt[g]==1]
        if once:
            g=once[0]; i=[k for k,x in enumerate(r) if x[0]==g][0]; s=r[i][1]
            # r = A g^s B = 1 -> g^s = A^-1 B^-1
            rep=inv(r[:i])+inv(r[i+1:])
            if s==-1: rep=inv(rep)
            rep=red(rep)
            sub={h:apply(v,g,rep) for h,v in sub.items()}; sub[g]=rep
            R=[apply(rr,g,rep) for rr in R if rr is not r]
            changed=True; break
R=[r for r in R if r]
surv=[g for g in gens if g not in sub]
print("survivors",len(surv),"relators left",len(R))
def img(e): 
    if e in tree: return []
    i=idx[e]; return sub.get(i,[(i,1)])
print("X ->",img(X),"Y ->",img(Y))
idx={e:i for i,e in enumerate(E)}
def mul(p,q): return tuple(q[p[i]] for i in range(3))  # p then q (diagrammatic)
def inv(p):
    r=[0]*3
    for i,x in enumerate(p): r[x]=i
    return tuple(r)
ID=(0,1,2); A=(1,0,2); B=(0,2,1)
gx=idx[X]; gy=idx[Y]
def gim(g): return A if g==gx else B if g==gy else ID
def img(e):
    if e in tree: return ID
    word=sub.get(idx[e],[(idx[e],1)])
    r=ID
    for g,s in word: r=mul(r,gim(g) if s==1 else inv(gim(g)))
    return r
phi={e:img(e) for e in E}
for a,b,c in rels: assert mul(phi[a],phi[b])==phi[c]
assert mul(phi[X],phi[Y])!=mul(phi[Y],phi[X])
from collections import Counter
print(Counter(phi.values()))
