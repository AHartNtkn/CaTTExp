"""rewrite(R) in random pictures with loose vertices. usage: loose_rewrites.py SEED N M COUNT OUT"""
import random,sys
from loose_drags import pic,rows,nest
import re
seed,n,m,C,out=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),sys.argv[5]; rng=random.Random(seed); body=['import "prelude.ktt"']; k=0
while k<C:
    src,V,ctx=pic(rng,n)
    if not any(not v[0] or not v[1] for v in V): continue
    h=rng.randint(0,n-m); cur=list(src); R=[]
    for v in V: R.append(list(cur)); cur[v[3]:v[3]+len(v[0])]=v[1]
    R.append(cur)
    lo=V[h][3]; hi=lo+len(V[h][0]); hi0=hi; 
    for v in V[h:h+m]:
        p,i,o=v[3],len(v[0]),len(v[1])
        if p<lo: lo=p
        if p+i>hi: hi0+=p+i-hi; hi=p+i
        hi+=o-i
    S=R[h][lo:hi0]; T=R[h+m][lo:hi]
    ends=dict((w,(a,b)) for w,a,b in re.findall(r'\((w\d+) : (x\d+) -> (x\d+)\)',ctx))
    x=ends[S[0]][0] if S else None
    if x is None:
        w=R[h]; x=ends[w[lo]][0] if lo<len(w) else (ends[w[lo-1]][1] if w else re.match(r'\((x\d+)',ctx) and f'x{V[h][2]}')
        if x not in ctx.split(':')[0].replace('(',' ').split(): continue
    k+=1
    A=tuple((v,V[v][3]-lo) for v in range(h,h+m)); W=V+[(S,T,None,lo)]
    ctx+=f' (v{n} : {nest(S,x)} -> {nest(T,x)}) (R : {rows(S,V,A)} -> layers{{ v{n} }})'
    P=[(v,V[v][3]) for v in range(n)]; Q=P[:h]+[(n,lo)]+P[h+m:]
    body.append(f'check "rw {k}" {ctx} : {rows(src,W,P)} -> {rows(src,W,Q)} := rewrite(R)')
open(out,'w').write('\n'.join(body)+'\n')
