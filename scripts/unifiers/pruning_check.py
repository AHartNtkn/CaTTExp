"""Exhaustive test: the mgu of two full coherence words over a pasting context is a pruning.

Prompt: notes/conjectures (unifiers-of-coherence-words-are-prunings).  Review: notes/reviews/
unifiers-are-prunings-check-2026-12-23.md.  Words use every binary composite comp^{d,e}_k and all
identities.  Unification is first-order on raw terms with all displayed faces as arguments, and it uses
the root equation only.  For each unifiable pair: (a), (b), (c), the target recognised as a pasting context by an
independent recogniser, the first-representative order, typing of every image, and equality of the
strict images (Steiner tables).  Size = number of heads, displayed faces not counted.
Usage: python3 pruning_check.py            (about 2 minutes on 4 cores)
A context is given by its moves: e = extend, d = step down.
"""
import sys, random, itertools, time
from functools import lru_cache
sys.setrecursionlimit(100000)
# ---------- pasting contexts: list of (name, dim, src, tgt)
def ps(moves):
    """moves: string of 'e' (extend) and 'd' (step down)"""
    ctx=[('x0',0,None,None)]; D={'x0':(0,None,None)}; cur='x0'; n=1
    for m in moves:
        if m=='e':
            d,s,t=D[cur]; y='x%d'%n; f='x%d'%(n+1); n+=2
            D[y]=(d,s,t); D[f]=(d+1,cur,y); ctx+=[(y,d,s,t),(f,d+1,cur,y)]; cur=f
        else: cur=D[cur][2]
    return ctx
def is_ps(ctx):
    """independent recogniser on list of (name,dim,src,tgt)"""
    if not ctx or ctx[0][1]!=0: return False
    D={ctx[0][0]:ctx[0][1:]}; cur=ctx[0][0]; i=1
    if len(ctx)%2==0: return False
    while i<len(ctx):
        y,f=ctx[i],ctx[i+1]
        while D[cur][0]>y[1]: cur=D[cur][2]
        if D[cur]!=y[1:] or f[1:]!=(y[1]+1,cur,y[0]) or y[0] in D or f[0] in D: return False
        D[y[0]]=y[1:]; D[f[0]]=f[1:]; cur=f[0]; i+=2
    return True
class W:  # words over one context, hash-consed, computed faces
    def __init__(s,ctx):
        s.ctx=ctx; s.V={c[0]:c for c in ctx}; s.T={}; s.L=[]
        for c in ctx: s.mk(('v',c[0]))
    def mk(s,t):
        if t in s.T: return s.T[t]
        s.T[t]=i=len(s.L); s.L.append([t,None,None,None,None])
        h=t[0]
        if h=='v': d=s.V[t[1]][1]; sup=frozenset([t[1]])
        elif h=='id': d=t[1]; sup=None
        else: d=max(t[1],t[2]); sup=None
        s.L[i][1]=d
        return i
    def dim(s,i): return s.L[i][1]
    def faces(s,i):
        e=s.L[i]
        if e[2] is not None: return e[2]
        t=e[0]
        if e[1]==0: r=()
        elif t[0]=='v': c=s.V[t[1]]; r=(s.mk(('v',c[2])),s.mk(('v',c[3])))
        elif t[0]=='id': r=(t[2],t[2])
        else:
            _,d,ee,k,a,b=t
            if d==ee==k+1: r=(s.faces(a)[0],s.faces(b)[1])
            elif d==ee: r=tuple(s.comp(s.faces(a)[j],s.faces(b)[j],k) for j in(0,1))
            elif d>ee: r=tuple(s.comp(s.faces(a)[j],b,k) for j in(0,1))
            else: r=tuple(s.comp(a,s.faces(b)[j],k) for j in(0,1))
        e[2]=r; return r
    def face(s,i,k,eps):
        while s.dim(i)>k: i=s.faces(i)[eps]
        return i
    def comp(s,a,b,k):
        assert s.dim(a)>k and s.dim(b)>k and s.face(a,k,1)==s.face(b,k,0)
        return s.mk(('c',s.dim(a),s.dim(b),k,a,b))
    def ident(s,a): return s.mk(('id',s.dim(a)+1,a))
    def head(s,i):
        t=s.L[i][0]; return t if t[0]=='v' else t[:2] if t[0]=='id' else t[:4]
    def children(s,i):
        e=s.L[i]
        if e[3] is not None: return e[3]
        t=e[0]; r=[]
        if t[0]!='v':
            for p in ([t[2]] if t[0]=='id' else [t[4],t[5]]):
                for k in range(s.dim(p)): r+=[s.face(p,k,0),s.face(p,k,1)]
                r.append(p)
        e[3]=tuple(r); return e[3]
    def supp(s,i):
        e=s.L[i]
        if e[4] is None:
            t=e[0]; e[4]=frozenset([t[1]]) if t[0]=='v' else frozenset().union(*[s.supp(c) for c in s.children(i)])
        return e[4]
def mgu(w,a,b):
    """congruence closure on explicit raw terms, roots only. returns dict var->raw term or None"""
    par={}
    def find(x):
        while par.setdefault(x,x)!=x: par[x]=par[par[x]]; x=par[x]
        return x
    rep={}  # class -> compound node
    st=[(a,b)]
    seen=[]
    while st:
        x,y=st.pop(); x,y=find(x),find(y)
        if x==y: continue
        cx=rep.get(x, x if w.L[x][0][0]!='v' else None); cy=rep.get(y, y if w.L[y][0][0]!='v' else None)
        if cx is not None and cy is not None:
            if w.head(cx)!=w.head(cy): return None
            st+=zip(w.children(cx),w.children(cy))
        par[x]=y
        c=cy if cy is not None else cx
        if c is not None: rep[y]=c
    order={c[0]:n for n,c in enumerate(w.ctx)}
    first={}
    for c in w.ctx:
        r=find(w.T[('v',c[0])]); first.setdefault(r,c[0])
    val={}; busy=set()
    def ev(n):
        r=find(n)
        if r in val: return val[r]
        if r in busy: raise ValueError
        busy.add(r)
        c=rep.get(r, r if w.L[r][0][0]!='v' else None)
        v=('v',first[r]) if c is None else (w.head(c),tuple(ev(z) for z in w.children(c)))
        busy.discard(r); val[r]=v; return v
    try: 
        P={c[0]:ev(w.T[('v',c[0])]) for c in w.ctx}
        ra,rb=ev(a),ev(b)
    except ValueError: return None
    return P
def degen(t):
    if t[0]=='v': return False
    h,ch=t
    if h[0]=='id': return True
    _,d,e,k=h
    pb=ch[-1]; pa=ch[2*d]   # children: 2d faces of a, a, 2e faces of b, b
    if d==e: return degen(pa) and degen(pb)
    return degen(pa if d>e else pb)
class Raw: # type checking of raw explicit terms over a context D
    def __init__(s,D): s.D=D; s.m={}
    def comp(s,a,b,da,db,k):
        fa,fb=s.allf(a,da),s.allf(b,db)
        return (('c',da,db,k),tuple(fa)+(a,)+tuple(fb)+(b,))
    def allf(s,t,d):
        out=[]; lo=hi=t
        for j in range(d): lo=s.faces(lo)[0]; hi=s.faces(hi)[1]; out=[lo,hi]+out
        return out
    def dim(s,t): return s.D[t[1]][0] if t[0]=='v' else t[0][1] if t[0][0]=='id' else max(t[0][1:3])
    def faces(s,t):
        """faces of t, checking t"""
        if t in s.m: return s.m[t]
        if t[0]=='v':
            d,a,b=s.D[t[1]]; r=() if d==0 else (('v',a),('v',b)) if isinstance(a,str) else (a,b)
        elif t[0][0]=='id':
            d=t[0][1]; u=t[1][-1]; assert s.dim(u)==d-1; assert list(t[1][:-1])==s.allf(u,d-1); r=(u,u); s.faces(u)
        else:
            _,d,e,k=t[0]; ch=t[1]; a=ch[2*d]; b=ch[-1]; assert len(ch)==2*d+2*e+2
            assert s.dim(a)==d and s.dim(b)==e
            fa,fb=s.allf(a,d),s.allf(b,e)
            assert list(ch[:2*d])==fa and list(ch[2*d+1:-1])==fb
            assert fa[2*k+1]==fb[2*k]
            A,B=s.faces(a),s.faces(b)
            if d==e==k+1: r=(A[0],B[1])
            elif d==e: r=tuple(s.comp(A[j],B[j],d-1,e-1,k) for j in(0,1))
            elif d>e: r=tuple(s.comp(A[j],b,d-1,e,k) for j in(0,1))
            else: r=tuple(s.comp(a,B[j],d,e-1,k) for j in(0,1))
        s.m[t]=r; return r
def table(t,R):
    """strict image as Steiner table, list per dim of (src chain,tgt chain) as sorted tuples"""
    m=R.__dict__.setdefault('tb',{})
    if t in m: return m[t]
    if t[0]=='v':
        d=R.D[t[1]][0]
        if d==0: r=((((t[1],1),),)*2,)
        else:
            a,b=R.faces(t); A,B=table(a,R),table(b,R); r=A[:-1]+((A[-1][0],B[-1][0]),)+((((t[1],1),),)*2,)
    elif t[0][0]=='id': r=table(t[1][-1],R)+(((),()),)
    else:
        _,d,e,k=t[0]; A=table(t[1][2*d],R); B=table(t[1][-1],R)
        def add(x,y):
            z=dict(x)
            for g,n in y: z[g]=z.get(g,0)+n
            return tuple(sorted(z.items()))
        n=max(d,e); A=A+(((),()),)*(n+1-len(A)); B=B+(((),()),)*(n+1-len(B))
        r=A[:k]+((A[k][0],B[k][1]),)+tuple((add(A[i][0],B[i][0]),add(A[i][1],B[i][1])) for i in range(k+1,n+1))
    m[t]=r; return r
def check(w,a,b,P):
    """returns list of failed claims"""
    bad=[]; ctx=w.ctx; names=[c[0] for c in ctx]
    C={x for x in names if degen(P[x])}
    for x in names:
        if P[x][0]!='v' and x not in C: bad.append('a')
    for x,d,u,v in ctx:
        if d==0:
            if x in C: bad.append('C0')
            continue
        if (u in C or v in C) and x not in C: bad.append('up')
        if x in C and d>=2 and (u in C)!=(v in C): bad.append('b')
    p={x:x for x in names}
    def f(x):
        while p[x]!=x: x=p[x]
        return x
    for x,d,u,v in ctx:
        if x in C and u not in C and v not in C: 
            i,j=f(u),f(v)
            if i!=j:
                if names.index(i)>names.index(j): i,j=j,i
                p[j]=i
    out=[x for x in names if x not in C]
    for x in out:
        for y in out:
            if (P[x]==P[y])!=(f(x)==f(y)): bad.append('c')
    if bad: return bad,C
    fixed=[x for x in names if P[x]==('v',x)]
    G=[]
    for x,d,u,v in ctx:
        if x in fixed:
            if d==0: G.append((x,0,None,None))
            else:
                if P[u][0]!='v' or P[v][0]!='v': return ['type'],C
                G.append((x,d,P[u][1],P[v][1]))
    if not is_ps(G): bad.append('ps')
    if fixed!=[x for x in out if f(x)==x]: bad.append('rep')
    R=Raw({g[0]:g[1:] for g in G})
    try:
        for x,d,u,v in ctx:
            assert R.dim(P[x])==d
            fc=R.faces(P[x])
            if d: assert fc==(P[u],P[v])
    except AssertionError: bad.append('typing'); return bad,C
    pc={}
    for x,d,u,v in sorted(ctx,key=lambda c:c[1]):
        if x in C:
            t=pc[u]; pc[x]=(('id',d),tuple(R.allf(t,d-1))+(t,))
        else: pc[x]=('v',f(x))
    for x in names:
        if table(P[x],R)!=table(pc[x],R): bad.append('strict')
    return bad,C
def words(w,size,maxdim,cap,rng):
    """by number of heads; if a level exceeds cap keep a random sample"""
    lev=[[w.T[('v',c[0])] for c in w.ctx]]; exact=True
    for n in range(1,size+1):
        new=set()
        for a in lev[n-1]:
            if w.dim(a)<maxdim: new.add(w.ident(a))
        for i in range(n):
            A,B=lev[i],lev[n-1-i]
            idx={}
            for b in B:
                for k in range(w.dim(b)): idx.setdefault((k,w.face(b,k,0)),[]).append(b)
            for a in A:
                for k in range(w.dim(a)):
                    for b in idx.get((k,w.face(a,k,1)),[]): new.add(w.comp(a,b,k))
        new=sorted(new)
        if len(new)>cap: new=rng.sample(new,cap); exact=False
        lev.append(new)
    return [x for l in lev for x in l],exact
def run(moves,size,maxdim,cap=10**9,pairs=10**9,seed=0,full=True):
    rng=random.Random(seed); w=W(ps(moves)); ws,exact=words(w,size,maxdim,cap,rng)
    N=len(w.ctx)
    F=[x for x in ws if (len(w.supp(x))==N)==full]
    memo={}
    def compat(a,b):
        if a==b: return True
        ta,tb=w.L[a][0],w.L[b][0]
        if ta[0]=='v' or tb[0]=='v': return w.dim(a)==w.dim(b)
        if w.head(a)!=w.head(b): return False
        key=(a,b) if a<b else (b,a)
        if key not in memo: memo[key]=all(compat(x,y) for x,y in zip(w.children(a),w.children(b)))
        return memo[key]
    B={}
    for x in F: B.setdefault(w.head(x),[]).append(x)
    npair=uni=mv=mixed=0; bad={}; ex=None
    allp=[(x,y) for l in B.values() if len(l)<3000 for x,y in itertools.combinations(l,2)] if sum(len(l)**2 for l in B.values())<8e6 else None
    if allp is None:
        exact=False; ls=[l for l in B.values() if len(l)>1]; wt=[len(l)**1 for l in ls]
        allp=(tuple(rng.sample(rng.choices(ls,wt)[0],2)) for _ in range(min(pairs,3000000)))
    for x,y in allp:
        npair+=1
        if not compat(x,y): continue
        P=mgu(w,x,y)
        if P is None: continue
        uni+=1; r,C=check(w,x,y,P)
        if any(P[v]!=('v',v) for v in P): mv+=1
        if len({w.V[c][1] for c in C})>1: mixed+=1
        for q in set(r): bad[q]=bad.get(q,0)+1
        if r and ex is None: ex=(x,y,r)
    print(moves or '-',f'size<={size} dim<={maxdim} words={len(F)} pairs={npair} unify={uni} moving={mv} multi-dim C={mixed} exhaustive={exact} bad={bad}',flush=True)
    return w,ex
def show(w,i):
    t=w.L[i][0]
    return t[1] if t[0]=='v' else f'1({show(w,t[2])})' if t[0]=='id' else f'({show(w,t[4])} *{t[3]} {show(w,t[5])})'

from multiprocessing import Pool
J=[('ede',8,2),('ede',7,3),('edede',7,2),('ee',8,2),('ee',7,3),('ee',6,4),('eede',8,2),('eede',7,3),('eedde',7,3),('edee',8,2),('edee',7,3),('eee',7,3),('eee',6,4),('eeede',7,3),('eeedde',7,3),('eeeddde',7,3),('edeee',7,3),('eeddee',7,3),('eeddee',8,2),('ededee',8,2),('eededde',8,2),('eedede',8,2),('eeddeee',7,3),('eeeddee',7,3),('eeeddeee',7,3),('eeedee',7,3),('eeededde',7,3),('eeee',6,4),('eeeedd',6,4),('eeeeddde',6,4),('eeddeedde',8,2)]
def f(j):
    import io,contextlib
    b=io.StringIO(); t=time.time()
    with contextlib.redirect_stdout(b):
        try: w,ex=run(j[0],j[1],j[2],cap=60000)
        except Exception as e: import traceback; print(j,'ERR',traceback.format_exc()[-400:]); ex=None
        if ex: print('   EX',show(w,ex[0]),'|',show(w,ex[1]),ex[2])
    print(b.getvalue().strip(),'%.0fs'%(time.time()-t),flush=True)
if __name__=='__main__':
    with Pool(4) as p: list(p.imap_unordered(f,J,chunksize=1))
    print("control: words that are not full, where the claim should fail")
    for m,s,d in [("ede",4,2),("ee",4,2)]: run(m,s,d,full=False)
