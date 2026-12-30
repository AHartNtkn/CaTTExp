"""rewrite(R) inside random pictures. usage: rewrites.py SEED PRE POST M COUNT OUT"""
import random, sys
def nest(ws):
    t=ws[0]
    for w in ws[1:]: t=f'comp({t}, {w})'
    return t
class G:
    def __init__(s,rng): s.rng=rng; s.no=0; s.end={}; s.maps=[]; s.v2=[]; s.k=0
    def obj(s): s.no+=1; return f'x{s.no-1}'
    def word(s,a,b,n):
        o=[]
        for i in range(n):
            c=b if b is not None and i==n-1 else s.obj()
            w=f'w{len(s.end)}'; s.end[w]=(a,c); s.maps.append(f'({w} : {a} -> {c})'); o.append(w); a=c
        return o
    def vert(s,i,o):
        v=f'v{s.k}'; s.k+=1; s.v2.append(f'({v} : {nest(i)} -> {nest(o)})'); return v
    def step(s,cur,ar=2):
        i=s.rng.randint(1,min(ar,len(cur))); k=s.rng.randint(0,len(cur)-i); n=s.rng.randint(1,ar) if len(cur)-i<5 else 1
        ins=cur[k:k+i]; outs=s.word(s.end[ins[0]][0],s.end[ins[-1]][1],n)
        return (s.vert(ins,outs),ins,outs)
def run(cur,vs):
    rows=[]; cur=list(cur)
    for v,i,o in vs:
        k=cur.index(i[0]); assert cur[k:k+len(i)]==i
        rows.append(' '.join(cur[:k]+[v]+cur[k+len(i):])); cur[k:k+len(i)]=o
    return rows,cur
def one(rng,pre,post,m,c):
    g=G(rng); src=g.word(g.obj(),None,rng.randint(1,3)); P=[]; cur=src
    for _ in range(pre): P.append(g.step(cur)); cur=run(cur,P[-1:])[1]
    a=rng.randint(0,len(cur)-1); b=rng.randint(a+1,min(len(cur),a+3)); S=cur[a:b]; ob=lambda w:(g.end[w[0]][0],g.end[w[-1]][1])
    kind=rng.choice(['one','two','par','id'])
    if kind=='id':
        M=g.word(*ob(S),rng.randint(1,2)); A=[(g.vert(S,M),S,M),(g.vert(M,S),M,S)]; T=S; B=[]
    else:
        A=[]; T=S
        for _ in range(m): A.append(g.step(T)); T=run(T,A[-1:])[1]
        B=[]
        if kind=='par':
            sp=[(i,j) for i in range(1,len(S)) for j in range(1,len(T)) if g.end[S[i]][0]==g.end[T[j]][0]]
            if sp:
                i,j=rng.choice(sp); B=[(g.vert(S[i:],T[j:]),S[i:],T[j:]),(g.vert(S[:i],T[:j]),S[:i],T[:j])]
                if rng.random()<.5: B.reverse()
        if not B and kind=='one': B=[(g.vert(S,T),S,T)]
        if not B: M=g.word(*ob(S),rng.randint(1,2)); B=[(g.vert(S,M),S,M),(g.vert(M,T),M,T)]
    cur=run(cur,A)[1]; Q=[]
    for _ in range(post): Q.append(g.step(cur)); cur=run(cur,Q[-1:])[1]
    ctx=f'({" ".join(f"x{i}" for i in range(g.no))} : *) '+' '.join(g.maps)+' '+' '.join(g.v2)
    lay=lambda s,vs: 'layers{ '+' ; '.join(run(s,vs)[0])+' }' if vs else f'id2({nest(s)})'
    ctx+=f' (R : {lay(S,A)} -> {lay(S,B)})'
    p,q=P+A+Q,P+B+Q
    return kind,f'check "rw {c} {kind}" {ctx} : {lay(src,p)} -> {lay(src,q)} := rewrite(R)'
if __name__=='__main__':
    s,pre,post,m,n=map(int,sys.argv[1:6]); rng=random.Random(s)
    open(sys.argv[6],'w').write('import "prelude.ktt"\n'+'\n'.join(one(rng,pre,post,m,c)[1] for c in range(n))+'\n')
