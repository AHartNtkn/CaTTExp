import sys; import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import itertools
from collections import defaultdict
import unifenum_lib as B
def faces_of(objs,cells1,cells2):
    F={o:[] for o in objs}
    for (n,s,t) in cells1: F[n]=[s,t]
    for (n,f,g) in cells2: F[n]=[f[1],g[1]]
    return F
def vars_of(t,acc):
    if t[0]=='v': acc.add(t[1]); return acc
    for x in t[1:]:
        if isinstance(x,tuple): vars_of(x,acc)
    return acc
def run(label,cls,F):
    bad=0;n=0
    for key,ts in cls.items():
        ts=sorted(ts,key=lambda t:(B.size(t),repr(t)))
        for w,w2 in itertools.combinations(ts,2):
            s=B.unify(w,w2,{})
            if s is None: continue
            n+=1
            occ=vars_of(w,set())|vars_of(w2,set())
            img={v:B.resolve(('v',v),s) for v in occ}
            coll={v for v in occ if img[v][0]!='v'}
            for x in coll:
                for y in occ:
                    if x in F[y] and y not in coll:
                        bad+=1; print("  (N) FAILS",label,"collapsed",x,"face of surviving",y,w,w2); break
    print(label,"unifiable",n,"(N) violations",bad)
for name,objs,cells1,maxs in [("chain3",['a','b','c','d'],[('f','a','b'),('g','b','c'),('h','c','d')],14),("chain2",['a','b','c'],[('f','a','b'),('g','b','c')],17),("par2",['a','b'],[('f','a','b'),('k','a','b')],17)]:
    w1=B.enum1(objs,cells1,maxs); cls=defaultdict(set)
    for (s_,t),ws in w1.items():
        for w in ws: cls[(s_,t,B.nf1(w))].add(w)
    run("dim1 "+name,cls,faces_of(objs,cells1,[]))
for name,objs,cells1,cells2,m1,m2 in [("disk2+right",['x','y','z'],[('f','x','y'),('f2','x','y'),('g','y','z')],[('al',('v','f'),('v','f2'))],7,21),("disk2+left",['w','x','y'],[('u','w','x'),('f','x','y'),('f2','x','y')],[('al',('v','f'),('v','f2'))],7,21),("vchain2",['x','y'],[('f','x','y'),('f2','x','y'),('f3','x','y')],[('al',('v','f'),('v','f2')),('be',('v','f2'),('v','f3'))],7,20),("two-sided",['w','x','y','z'],[('u','w','x'),('f','x','y'),('f2','x','y'),('g','y','z')],[('al',('v','f'),('v','f2'))],7,20)]:
    w1=B.enum1(objs,cells1,m1); items=B.enum2(objs,cells1,cells2,w1,m2); cls=defaultdict(set)
    for (tm,f,g,s_,t) in items: cls[(f,g,B.nf2(tm))].add(tm)
    run("dim2 "+name,cls,faces_of(objs,cells1,cells2))
