# Enumerate ≈-related word pairs (A, U, D0) over small pasting contexts,
# compute the most general unifier of the two raw sides (with displayed
# boundaries), and check that every variable it moves goes to an object
# variable (identification of 0-cells) or to a literal identity term.
import itertools, sys
from collections import defaultdict

# Raw terms: tuples. ('v',name) variable; ('id0',x) identity 1-cell on object term x;
# ('c1',x,y,z,a,b) composite of 1-cells a:x->y, b:y->z;
# ('id1',x,y,f) identity 2-cell on 1-cell f:x->y;
# ('c2',x,y,f,g,h,a,b) vertical composite a:f=>g, b:g=>h (f,g,h:x->y);
# ('wl',w,x,y,u,f,g,a) left whisker u:w->x then a:f=>g:x->y  (u ; a);
# ('wr',x,y,z,f,g,a,u) right whisker a:f=>g:x->y then u:y->z (a ; u).

def size(t):
    return 1 if t[0]=='v' else 1+sum(size(s) for s in t[1:] if isinstance(s,tuple))

# ---------- typing / enumeration ----------
def enum1(objs, cells1, maxsize):
    # returns dict: (src,tgt) -> set of 1-cell words, by size
    by = defaultdict(set)  # (s,t,size) -> terms
    for x in objs: by[(x,x,2)].add(('id0',('v',x)))
    for (n,s,t) in cells1: by[(s,t,1)].add(('v',n))
    for sz in range(2, maxsize+1):
        for s1 in range(1, sz):
            s2 = sz-1-s1-3   # 'c1' node + 3 object leaves
            if s2 < 1: continue
            for (a,b,c) in itertools.product(objs, repeat=3):
                for t1 in list(by.get((a,b,s1),())):
                    for t2 in list(by.get((b,c,s2),())):
                        by[(a,c,sz)].add(('c1',('v',a),('v',b),('v',c),t1,t2))
    out = defaultdict(set)
    for (s,t,z),ts in by.items(): out[(s,t)] |= ts
    return out

def nf1(t):
    if t[0]=='v': return (t[1],)
    if t[0]=='id0': return ()
    if t[0]=='c1': return nf1(t[4])+nf1(t[5])
    raise ValueError(t)

def src_tgt1(t, cells1):
    if t[0]=='v':
        for (n,s,tt) in cells1:
            if n==t[1]: return (s,tt)
    if t[0]=='id0': return (t[1][1],t[1][1])
    if t[0]=='c1': return (t[1][1],t[3][1])

def enum2(objs, cells1, cells2, w1, maxsize):
    # cells2: (name, f, g) with f,g raw 1-cell terms (variables); w1: 1-cell words by (s,t)
    items = []  # (term, f, g, s, t)
    for (n,f,g) in cells2:
        s,t = src_tgt1(f, cells1); items.append((('v',n),f,g,s,t))
    for (s,t),ws in w1.items():
        for f in ws:
            if size(f)<=maxsize-4: items.append((('id1',('v',s),('v',t),f),f,f,s,t))
    frontier = list(items); seen = set(x[0] for x in items)
    allitems = list(items)
    changed = True
    while changed:
        changed = False
        new = []
        for (a,f,g,s,t) in allitems:
            # whiskers
            for (s2,t2),us in w1.items():
                for u in us:
                    if t2==s:
                        tm=('wl',('v',s2),('v',s),('v',t),u,f,g,a)
                        if size(tm)<=maxsize and tm not in seen:
                            seen.add(tm); fn=('c1',('v',s2),('v',s),('v',t),u,f); gn=('c1',('v',s2),('v',s),('v',t),u,g)
                            new.append((tm,fn,gn,s2,t))
                    if s2==t:
                        tm=('wr',('v',s),('v',t),('v',t2),f,g,a,u)
                        if size(tm)<=maxsize and tm not in seen:
                            seen.add(tm); fn=('c1',('v',s),('v',t),('v',t2),f,u); gn=('c1',('v',s),('v',t),('v',t2),g,u)
                            new.append((tm,fn,gn,s,t2))
            for (b,f2,g2,s2,t2) in allitems:
                if f2==g and s2==s and t2==t:
                    tm=('c2',('v',s),('v',t),f,g,g2,a,b)
                    if size(tm)<=maxsize and tm not in seen:
                        seen.add(tm); new.append((tm,f,g2,s,t))
        if new:
            allitems += new; changed=True
    return allitems

def nf2(t):
    # strict 2-category normal form: list of (left 1-word, gen, right 1-word); identities vanish
    k=t[0]
    if k=='v': return ((( ),t[1],( )),)
    if k=='id1': return ()
    if k=='c2': return nf2(t[6])+nf2(t[7])
    if k=='wl':
        u=nf1(t[4]); return tuple((u+l,g,r) for (l,g,r) in nf2(t[7]))
    if k=='wr':
        u=nf1(t[7]); return tuple((l,g,r+u) for (l,g,r) in nf2(t[6]))
    raise ValueError(t)

# ---------- unification ----------
def walk(t, s):
    while t[0]=='v' and t[1] in s: t = s[t[1]]
    return t
def occurs(n, t, s):
    t = walk(t, s)
    if t[0]=='v': return t[1]==n
    return any(occurs(n,x,s) for x in t[1:] if isinstance(x,tuple))
def unify(a, b, s):
    stack=[(a,b)]
    while stack:
        x,y = stack.pop(); x=walk(x,s); y=walk(y,s)
        if x==y: continue
        if x[0]=='v':
            if occurs(x[1],y,s): return None
            s[x[1]]=y; continue
        if y[0]=='v':
            if occurs(y[1],x,s): return None
            s[y[1]]=x; continue
        if x[0]!=y[0] or len(x)!=len(y): return None
        stack.extend(zip(x[1:],y[1:]))
    return s
def resolve(t,s):
    t=walk(t,s)
    if t[0]=='v': return t
    return (t[0],)+tuple(resolve(x,s) if isinstance(x,tuple) else x for x in t[1:])

def is_identity(t): return t[0] in ('id0','id1')

def nf_any(t):
    try: return nf1(t)
    except Exception: return nf2(t)
def check(pairs_by_class, objset, label, faces):
    npairs=nunif=bad=0; examples=[]; kinds=defaultdict(int)
    for key, ts in pairs_by_class.items():
        ts=sorted(ts, key=lambda t:(size(t),repr(t)))
        for w,w2 in itertools.combinations(ts,2):
            npairs+=1
            s=unify(w,w2,{})
            if s is None: continue
            nunif+=1
            moved={n:resolve(('v',n),s) for n in s}
            collapsed={n for n,r in moved.items() if n not in objset and r[0]!='v'}
            for n,r in moved.items():
                if n in objset:
                    if r[0]!='v': bad+=1; examples.append((w,w2,n,r))
                    else: kinds['object identified']+=1
                elif r[0]!='v':
                    if nf_any(r)==(): kinds['cell to identity' if is_identity(r) else 'cell to unit word']+=1
                    else: bad+=1; examples.append((w,w2,n,r))
                else:
                    if any(n in faces.get(c,()) or r[1] in faces.get(c,()) for c in collapsed): kinds['face of a collapsed cell identified']+=1
                    else: bad+=1; examples.append((w,w2,n,r))
    print(f"{label}: pairs {npairs}, unifiable {nunif}, violations {bad}, kinds {dict(kinds)}", flush=True)
    for e in examples[:3]: print("  VIOLATION", e)
    return bad

total_bad=0
# ---- dimension 1: chains and a loop-free fork of 1-cells
for name,objs,cells1,maxs in [
    ("chain3", ['a','b','c','d'], [('f','a','b'),('g','b','c'),('h','c','d')], 14),
    ("chain2", ['a','b','c'], [('f','a','b'),('g','b','c')], 17),
    ("par2",   ['a','b'], [('f','a','b'),('k','a','b')], 17)]:
    w1=enum1(objs,cells1,maxs)
    cls=defaultdict(set)
    for (s,t),ws in w1.items():
        for w in ws: cls[(s,t,nf1(w))].add(w)
    total_bad+=check(cls,set(objs),f"dim1 {name} size≤{maxs}",{})
# ---- dimension 2
for name,objs,cells1,cells2,m1,m2 in [
    ("disk2+right", ['x','y','z'], [('f','x','y'),('f2','x','y'),('g','y','z')], [('al',('v','f'),('v','f2'))], 7, 21),
    ("disk2+left",  ['w','x','y'], [('u','w','x'),('f','x','y'),('f2','x','y')], [('al',('v','f'),('v','f2'))], 7, 21),
    ("vchain2",     ['x','y'], [('f','x','y'),('f2','x','y'),('f3','x','y')], [('al',('v','f'),('v','f2')),('be',('v','f2'),('v','f3'))], 7, 20),
    ("two-sided",   ['w','x','y','z'], [('u','w','x'),('f','x','y'),('f2','x','y'),('g','y','z')], [('al',('v','f'),('v','f2'))], 7, 20)]:
    w1=enum1(objs,cells1,m1)
    items=enum2(objs,cells1,cells2,w1,m2)
    cls=defaultdict(set)
    for (tm,f,g,s,t) in items: cls[(f,g,nf2(tm))].add(tm)
    total_bad+=check(cls,set(objs),f"dim2 {name} size≤{m2} ({len(items)} words)",{n:(f[1],g[1]) for (n,f,g) in cells2})
print("TOTAL violations", total_bad)
