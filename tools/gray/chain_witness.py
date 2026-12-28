"""Cells of a hom of F(Delta) as chains: is every positive witness a composite of
generators, is the witness unique, and are its coefficients 0 or 1?

A globular pasting diagram is a list of cells (name, dim, src, tgt); a hom of F(Delta)
is the tensor of the diagrams of the homs. Usage: python3 tools/gray/chain_witness.py (2 s)
Used by notes/three-simplifications.md section 1.5."""
import itertools, collections
def disk(n, p=''):
    c=[]
    for k in range(n):
        for e in '-+': c.append((f'{p}{k}{e}',k,f'{p}{k-1}-' if k else None,f'{p}{k-1}+' if k else None))
    c.append((f'{p}{n}',n,f'{p}{n-1}-' if n else None,f'{p}{n-1}+' if n else None)); return c
def chain1(n):   # n composable arrows
    return [(f'o{i}',0,None,None) for i in range(n+1)]+[(f'a{i}',1,f'o{i}',f'o{i+1}') for i in range(n)]
def vert2(n):    # n vertically composable 2-cells
    return [('x',0,None,None),('y',0,None,None)]+[(f'f{i}',1,'x','y') for i in range(n+1)]+[(f'A{i}',2,f'f{i}',f'f{i+1}') for i in range(n)]
def whisk2():    # a 2-cell, then an arrow
    return [('x',0,None,None),('y',0,None,None),('z',0,None,None),('f',1,'x','y'),('g',1,'x','y'),('A',2,'f','g'),('h',1,'y','z')]
def horiz2():
    return whisk2()+[('k',1,'y','z'),('B',2,'h','k')]
class K:
    def __init__(s,fs):
        s.dim={}; s.d={}
        info=[{c[0]:c for c in f} for f in fs]
        for t in itertools.product(*info):
            ds=[info[i][x][1] for i,x in enumerate(t)]
            s.dim[t]=sum(ds); b=collections.Counter(); sg=1
            for i,x in enumerate(t):
                if ds[i]:
                    for f,e in ((info[i][x][3],1),(info[i][x][2],-1)):
                        b[t[:i]+(f,)+t[i+1:]]+=sg*e
                if ds[i]%2: sg=-sg
            s.d[t]={k:v for k,v in b.items() if v}
        s.top=max(s.dim.values()); s.by=[[t for t in s.dim if s.dim[t]==k] for k in range(s.top+1)]
    def bd(s,w):
        b=collections.Counter()
        for t,m in w:
            for k,v in s.d[t].items(): b[k]+=m*v
        return {k:v for k,v in b.items() if v}
def C(d): return frozenset((k,v) for k,v in d.items() if v)
def add(a,b,sg=1):
    r=collections.Counter(dict(a))
    for k,v in dict(b).items(): r[k]+=sg*v
    return C(r)
# a cell of dim n: tuple ((x0-,x0+),...,(xn,xn))
def atoms(k):
    out=set()
    for t in k.dim:
        n=k.dim[t]; tab=[(C({t:1}),)*2]
        for i in range(n-1,-1,-1):
            m=k.bd(tab[0][0]); p=k.bd(tab[0][1])
            tab.insert(0,(C({a:-v for a,v in m.items() if v<0}),C({a:v for a,v in p.items() if v>0})))
        out.add(tuple(tab))
    return out
def comp(x,y,j):
    n=max(len(x),len(y)); pad=lambda c:c+((frozenset(),)*2,)*(n-len(c)); x=pad(x);y=pad(y)
    if x[:j]!=y[:j] or x[j][1]!=y[j][0]: return None
    return x[:j]+((x[j][0],y[j][1]),)+tuple((add(a[0],b[0]),add(a[1],b[1])) for a,b in zip(x[j+1:],y[j+1:]))
def trim(c):
    while len(c)>1 and not c[-1][0] and not c[-1][1]: c=c[:-1]
    return c
def closure(k,limit):
    S=set(atoms(k)); new=set(S)
    while new:
        nx=set()
        for a in new:
            for b in list(S):
                for u,v in ((a,b),(b,a)):
                    for j in range(min(len(u),len(v))-(0 if len(u)!=len(v) else 1)):
                        if j>=len(u) or j>=len(v): continue
                        c=comp(u,v,j)
                        if c is not None:
                            c=trim(c)
                            if c not in S: nx.add(c)
        S|=nx; new=nx
        if len(S)>limit: return None
    return S
def witnesses(k,n,target,cmax):
    """all chains w >= 0 of degree n with coefficients <= cmax and boundary target"""
    gens=k.by[n]; res=[]
    last={}
    for i,g in enumerate(gens):
        for f in k.d[g]: last[f]=i
    if any(f not in last for f in target): return []
    def rec(i,b,w):
        if i==len(gens):
            if not b: res.append(C(w))
            return
        g=gens[i]
        for m in range(cmax+1):
            b2=dict(b)
            if m:
                for f,v in k.d[g].items():
                    b2[f]=b2.get(f,0)-m*v
                    if not b2[f]: del b2[f]
            if any(last[f]==i for f in b2): continue
            rec(i+1,b2,{**w,g:m} if m else w)
    rec(0,dict(target),{})
    return res
def all_cells(k,cmax=2):
    """cells by the rule: a cell of dim n+1 is a parallel pair of n-cells and a witness w"""
    lev=[{((C({t:1}),)*2,) for t in k.by[0]}]
    stats=collections.Counter(); mult=0
    allc=set(lev[0])
    for n in range(k.top):
        groups=collections.defaultdict(list); nxt=set()
        cur=lev[n]|{c+((frozenset(),)*2,)*(n+1-len(c)) for l in lev[:n] for c in l}
        for c in cur: groups[c[:-1]].append(c)
        for low,cs in groups.items():
            for s in cs:
                for t in cs:
                    ws=witnesses(k,n+1,dict(add(t[-1][0],s[-1][0],-1)),cmax)
                    if s==t: stats['closed nonzero']+=sum(1 for w in ws if w); ws=[w for w in ws if w]
                    if ws: stats[f'dim {n+1}: pairs with {len(ws)} witness(es)']+=1
                    for w in ws:
                        mult=max(mult,max(v for _,v in w))
                        nxt.add(low+((s[-1][0],t[-1][0]),(w,w)))
        lev.append(nxt); allc|=nxt
    return allc,stats,mult
if __name__=='__main__':
    tests={'D2':[disk(2)],'D1*D1':[disk(1)]*2,'D1*D1*D1':[disk(1)]*3,'D2*D1':[disk(2),disk(1)],'D1*D2':[disk(1),disk(2)],
     '(a;b)*D1':[chain1(2),disk(1)],'(a;b)*(c;d)':[chain1(2),chain1(2)],'vert2*D1':[vert2(2),disk(1)],'whisk2':[whisk2()],'horiz2':[horiz2()],'D2*D2':[disk(2)]*2,'whisk2*D1':[whisk2(),disk(1)]}
    for nm,fs in tests.items():
        k=K(fs); c,st,m=all_cells(k); g=closure(k,6000)
        print(nm,'| generators',len(k.dim),'| cells by the rule',len(c),'| composites of generators',None if g is None else len(g),'| equal' if g==c else '| DIFFERENT','| max coeff',m)
        for a in sorted(st): print('     ',a,st[a])
