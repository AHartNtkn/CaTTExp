"""Independent finite check of the tree-level lemmas of Finster-Rice-Vicary (arXiv 2302.05303v2)
as cited by R3.6-R3.10.  Trees are nested tuples; a position is (path, gap): node at path, gap index.
Labels/exteriors are compared on locally maximal positions, as syntactic terms."""
import itertools,sys
from functools import lru_cache
@lru_cache(None)
def trees(n):                      # rooted planar trees with n edges
    if n==0: return ((),)
    return tuple((a,)+b for k in range(n) for a in trees(k) for b in trees(n-1-k))
def dim(T): return 0 if not T else 1+max(map(dim,T))
def lin(T): return len(T)==0 or (len(T)==1 and lin(T[0]))
def th(T): return 1+th(T[0]) if len(T)==1 else 0
def D(n): return () if n==0 else (D(n-1),)
def bd(n,T): return () if n==0 else tuple(bd(n-1,x) for x in T)
def sub(T,P):
    for k in P: T=T[k]
    return T
def branches(T,p=()):
    for k,x in enumerate(T):
        if lin(x): yield p+(k,)
        yield from branches(x,p+(k,))
def leaf(T,P):                     # path of the leaf node
    x=sub(T,P); return P+(0,)*dim(x)
def leaves(T,p=()):
    if not T: yield p
    for k,x in enumerate(T): yield from leaves(x,p+(k,))
def lh(T,P): return len(leaf(T,P))
def bh(P): return len(P)-1
def ins(S,P,T):
    k=P[0]
    if len(P)==1: return S[:k]+T+S[k+1:]
    assert len(T)==1
    return S[:k]+(ins(S[k],P[1:],T[0]),)+S[k+1:]
def point(S,P,T): return bh(P)<=th(T) and lh(S,P)>=dim(T)
# node maps.  An n-cell variable = node path p (n=len p) with gap g in 0..arity(p) at dimension len(p).
# We only track leaves (one gap, 0), and, for images of outer/inner nodes, (path,gap) shifts.
def iota(S,P,T):                   # (path,gap) of T -> (path,gap) of S<<T
    b=bh(P);k=P[-1];pre=P[:-1]
    def f(v):
        p,g=v
        if len(p)<b: return (P[:len(p)], P[len(p)]+g)   # trunk node, gap 0/1 around column
        if len(p)==b: return (pre,k+g)
        return (pre+(k+p[b],)+p[b+1:],g)
    return f
def kap(S,P,T):                    # on nodes/gaps other than the disc below P
    b=bh(P);k=P[-1];pre=P[:-1];m=len(sub(T,(0,)*b))
    def f(v):
        p,g=v
        if p==pre: return (p,g if g<=k else g+m-1)
        if len(p)>b and p[:b]==pre:
            assert p[b]!=k
            return (pre+(p[b] if p[b]<k else p[b]+m-1,)+p[b+1:],g)
        return v
    return f
def leafmap(f,l): return f((l,0))
def lastbranch(T,l):               # depth of last branching vertex on the path to l, else 0
    r=0
    for i in range(len(l)):
        if len(sub(T,l[:i]))>=2: r=i
    return r
def minbh(T,l): return min(bh(P) for P in branches(T) if leaf(T,P)==l)
c=dict.fromkeys("points L53 L50 L52 L58 R36 bd45 bd47 erase tot".split(),0)
N,M=(int(a) for a in (sys.argv[1:3] or (5,4)))  # max edges of S; of T and U
Ts=[t for n in range(1,N+1) for t in trees(n)]
Us=[t for n in range(0,M+1) for t in trees(n)]
for S in Ts:
  Bs=list(branches(S))
  for P in Bs:
    l=leaf(S,P)
    for T in Us:
      if not point(S,P,T): continue
      c["points"]+=1
      J=ins(S,P,T); i=iota(S,P,T)
      others=[x for x in leaves(S) if x!=l]
      K=kap(S,P,T)
      # every leaf of J is a leaf of S other than P or a leaf of T (or T=() gap edge case)
      im={leafmap(K,x) for x in others}|({leafmap(i,x) for x in leaves(T)})
      JL={(x,0) for x in leaves(J)}
      assert JL<=im, (S,P,T)
      # L53: alternative branch addresses
      for Q in Bs:
        if Q!=P and leaf(S,Q)==l and point(S,Q,T):
          assert ins(S,Q,T)==J; c["L53"]+=1
          KQ=kap(S,Q,T); iQ=iota(S,Q,T)
          assert all(leafmap(KQ,x)==leafmap(K,x) for x in others)
          assert all(leafmap(iQ,x)==leafmap(i,x) for x in leaves(T))
      if not lin(S): assert th(J)>=th(S); c["L50"]+=1
      # L45/L47 boundary shapes, all n
      for n in range(0,dim(S)+2):
        if n<lh(S,P) and n<=th(T): assert bd(n,S)==bd(n,J); c["bd45"]+=1
        else:
          assert (n>th(T) and n<=lh(S,P)) or n>=lh(S,P)
          assert n>bh(P) and lin(sub(bd(n,S),P))
          assert point(bd(n,S),P,bd(n,T))
          assert ins(bd(n,S),P,bd(n,T))==bd(n,J); c["bd47"]+=1
      # R3.6 / R3.8 / R3.10: positive splice
      r=dim(S)
      if len(l)==r==dim(T) and not lin(S) and not lin(T) and bh(P)==minbh(S,l):
        assert not lin(J) and dim(J)==r and th(J)==th(S)
        for x in leaves(S): assert minbh(S,x)==lastbranch(S,x)
        for x in others: y=leafmap(K,x)[0]; assert minbh(J,y)==minbh(S,x) and y in set(leaves(J))
        for x in leaves(T): y=leafmap(i,x)[0]; assert minbh(J,y)==minbh(T,x) and y in set(leaves(J))
        c["R36"]+=1
        d=r-1                      # erase all rank-r leaves = truncate at depth d
        if d<=th(T): assert bd(d,J)==bd(d,S)
        else: assert ins(bd(d,S),P,bd(d,T))==bd(d,J)
        c["erase"]+=1
      # L52 nested
      if not lin(T):
        for Q in branches(T):
          SQ=i((Q,0))[0]
          assert SQ in set(branches(J)) and len(SQ)==len(Q)
          for U in Us:
            if point(T,Q,U):
              TU=ins(T,Q,U)
              assert point(S,P,TU) and ins(S,P,TU)==ins(J,SQ,U); c["L52"]+=1
              K1=kap(S,P,TU);K2=kap(J,SQ,U)
              assert all(leafmap(K1,x)==K2(leafmap(K,x)) for x in others)
      # L58 distinct
      for Q in Bs:
        if leaf(S,Q)==l: continue
        q2=None
        # branch Q<<T: same height, same leaf
        tgt=leafmap(K,leaf(S,Q))
        if tgt[0] in set(leaves(J)): 
          cand=[R for R in branches(J) if leaf(J,R)==tgt[0] and len(R)==len(Q)]
          assert cand,(S,P,T,Q); q2=cand[0]
        else: assert False,(S,P,T,Q,tgt)
        for U in Us:
          if point(S,Q,U):
            J2=ins(S,Q,U);KQ=kap(S,Q,U)
            p2=[R for R in branches(J2) if leaf(J2,R)==leafmap(KQ,l)[0] and len(R)==len(P)]
            assert p2
            assert ins(J,q2,U)==ins(J2,p2[0],T); c["L58"]+=1
            A=kap(J,q2,U);B=kap(J2,p2[0],T)
            for x in leaves(S):
              if x!=l and x!=leaf(S,Q): assert A(leafmap(K,x))==B(leafmap(KQ,x))
print({k:v for k,v in c.items() if v})
