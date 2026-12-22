import sys; import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import itertools
from collections import defaultdict
import unifenum_lib as B
def vars_of(t,acc):
    if t[0]=='v': acc.add(t[1]); return acc
    for x in t[1:]:
        if isinstance(x,tuple): vars_of(x,acc)
    return acc
def is_line(nodes, edges):
    # edges: list of (s,t); must form a single directed path through all nodes, each consecutive pair joined by >=1 edge
    if not nodes: return False
    if len(nodes)==1: return all(False for _ in edges) or not edges
    out=defaultdict(set); indeg=defaultdict(int)
    for s,t in edges:
        if s==t: return False
        out[s].add(t)
    for s in out:
        if len(out[s])!=1: return False
    for s in out:
        for t in out[s]: indeg[t]+=1
    starts=[n for n in nodes if indeg[n]==0]
    if len(starts)!=1: return False
    cur=starts[0]; seen=[cur]
    while cur in out:
        (cur,)=out[cur]; 
        if cur in seen: return False
        seen.append(cur)
    return set(seen)==set(nodes)
def pasting(G):
    # G: dict var -> (dim, src, tgt) with src,tgt raw terms
    for v,(d,s,t) in G.items():
        if d>0 and (s[0]!='v' or t[0]!='v'): return False,"face not a variable: %s"%v
    objs=[v for v,(d,s,t) in G.items() if d==0]
    e1={v:(s[1],t[1]) for v,(d,s,t) in G.items() if d==1}
    e2={v:(s[1],t[1]) for v,(d,s,t) in G.items() if d==2}
    if not is_line(objs,list(e1.values())): return False,"objects"
    seg=defaultdict(list)
    for v,(s,t) in e1.items(): seg[(s,t)].append(v)
    for k,es in seg.items():
        ed=[e for e in e2.values() if e[0] in es]
        if any(e[1] not in es for e in ed): return False,"2-cell across segments"
        if not is_line(es,ed): return False,"hom of segment %s"%(k,)
    return True,""
def run(label,cls,ctx):
    bad=0;n=0
    for key,ts in cls.items():
        ts=sorted(ts,key=lambda t:(B.size(t),repr(t)))
        for w,w2 in itertools.combinations(ts,2):
            s=B.unify(w,w2,{})
            if s is None: continue
            n+=1
            occ=vars_of(w,set())|vars_of(w2,set())
            # close under faces
            ch=True
            while ch:
                ch=False
                for v in list(occ):
                    d,a,b=ctx[v]
                    for f in ([a[1],b[1]] if d>0 else []):
                        if f not in occ: occ.add(f); ch=True
            U=[v for v in occ if B.resolve(('v',v),s)==('v',v)]
            G={v:(ctx[v][0],B.resolve(ctx[v][1],s) if ctx[v][0]>0 else None,B.resolve(ctx[v][2],s) if ctx[v][0]>0 else None) for v in U}
            ok,why=pasting(G)
            if not ok:
                bad+=1
                if bad<=3: print("  NOT PASTING",label,why,w,w2)
    print(label,"unifiable",n,"image context not pasting",bad)
def mkctx(objs,cells1,cells2):
    c={o:(0,None,None) for o in objs}
    for (n,s,t) in cells1: c[n]=(1,('v',s),('v',t))
    for (n,f,g) in cells2: c[n]=(2,f,g)
    return c
for name,objs,cells1,maxs in [("chain3",['a','b','c','d'],[('f','a','b'),('g','b','c'),('h','c','d')],14),("chain2",['a','b','c'],[('f','a','b'),('g','b','c')],17)]:
    w1=B.enum1(objs,cells1,maxs); cls=defaultdict(set)
    for (s_,t),ws in w1.items():
        for w in ws: cls[(s_,t,B.nf1(w))].add(w)
    run("dim1 "+name,cls,mkctx(objs,cells1,[]))
for name,objs,cells1,cells2,m1,m2 in [("disk2+right",['x','y','z'],[('f','x','y'),('f2','x','y'),('g','y','z')],[('al',('v','f'),('v','f2'))],7,21),("disk2+left",['w','x','y'],[('u','w','x'),('f','x','y'),('f2','x','y')],[('al',('v','f'),('v','f2'))],7,21),("vchain2",['x','y'],[('f','x','y'),('f2','x','y'),('f3','x','y')],[('al',('v','f'),('v','f2')),('be',('v','f2'),('v','f3'))],7,20),("two-sided",['w','x','y','z'],[('u','w','x'),('f','x','y'),('f2','x','y'),('g','y','z')],[('al',('v','f'),('v','f2'))],7,20)]:
    w1=B.enum1(objs,cells1,m1); items=B.enum2(objs,cells1,cells2,w1,m2); cls=defaultdict(set)
    for (tm,f,g,s_,t) in items: cls[(f,g,B.nf2(tm))].add(tm)
    run("dim2 "+name,cls,mkctx(objs,cells1,cells2))
