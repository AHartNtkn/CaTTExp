"""Independent test of drawn-two-cells.md section 2 (shares no code with tools/picture_layouts.py).
Random positive pictures. Sides are read from non-crossing boundary paths; layouts by listing linear extensions."""
import random, sys, itertools, time
def gen(rng, n, ar):
    w = rng.randint(1, 4); src=[('s',i) for i in range(w)]; cur=list(src); V=[]
    for v in range(n):
        i=rng.randint(1,min(ar,len(cur))); o=rng.randint(1,ar)
        if len(cur)-i+o>7: o=1
        k=rng.randint(0,len(cur)-i); ins=cur[k:k+i]; outs=[(v,j) for j in range(o)]
        V.append((ins,outs)); cur[k:k+i]=outs
    return src,V
def slices(src,V,order):
    cur=list(src); S=[list(cur)]
    for v in order:
        ins,outs=V[v]
        try: k=cur.index(ins[0])
        except ValueError: return None
        if cur[k:k+len(ins)]!=ins: return None   # inputs not contiguous
        cur[k:k+len(ins)]=outs; S.append(list(cur))
    return S
def rel(V):
    n=len(V); lt=[[False]*n for _ in V]
    for b,(ins,_) in enumerate(V):
        for e in ins:
            if e[0]!='s': lt[e[0]][b]=True
    for c in range(n):
        for a in range(n):
            for b in range(n):
                if lt[a][c] and lt[c][b]: lt[a][b]=True
    return lt
def path(src,V,a,rng):
    cons={e:v for v,(i,_) in enumerate(V) for e in i}
    e=rng.choice(V[a][0]); P=[e]
    while e[0]!='s': e=rng.choice(V[e[0]][0]); P.append(e)
    e=rng.choice(V[a][1]); P.append(e)
    while e in cons: e=rng.choice(V[cons[e]][1]); P.append(e)
    return set(P)
def side(S,order,V,p,b):
    """position of b against path p in this layout"""
    t=order.index(b); row=S[t]; x=[i for i,e in enumerate(row) if e in p]; assert len(x)==1
    k=row.index(V[b][0][0]); n=len(V[b][0])
    assert not k<=x[0]<k+n
    return 'R' if k>x[0] else 'L'
def exts(lt,n):
    def go(d,r):
        if not r: yield tuple(d); return
        for v in r:
            if not any(lt[u][v] for u in r if u!=v): yield from go(d+[v],[u for u in r if u!=v])
    return list(go([],list(range(n))))
def main(seed,T):
    rng=random.Random(seed); t0=time.time(); cnt=[0]*5
    while time.time()-t0<T:
        n=rng.randint(2,7); src,V=gen(rng,n,rng.choice([1,2,3])); lt=rel(V); E=exts(lt,n)
        if len(E)>400: continue
        Sl={o:slices(src,V,o) for o in E}
        assert all(Sl.values()),('an extension is not a layout',src,V)
        un=[(a,b) for a in range(n) for b in range(n) if a<b and not lt[a][b] and not lt[b][a]]
        sd={}
        for a,b in un:
            for o in rng.sample(E,min(len(E),12)):
                for _ in range(3):
                    s=side(Sl[o],o,V,path(src,V,a,rng),b); t=side(Sl[o],o,V,path(src,V,b,rng),a)
                    assert s!=t; assert sd.setdefault((a,b),s)==s
        left={(a,b) if s=='R' else (b,a) for (a,b),s in sd.items()}
        inv={o:frozenset((l,r) for l,r in left if o.index(r)<o.index(l)) for o in E}
        assert len(set(inv.values()))==len(E); assert frozenset(left) in inv.values() and frozenset() in inv.values()
        # drags computed geometrically
        succ={}
        for o in E:
            succ[o]=[]
            for i in range(n-1):
                x,y=o[i],o[i+1]; row=Sl[o][i+1]
                if set(V[x][1])&set(V[y][0]): continue
                if row.index(V[x][1][0])>row.index(V[y][0][0]): succ[o].append(o[:i]+(y,x)+o[i+2:])
        for o in rng.sample(E,min(len(E),25)):
            seen={o}; todo=[o]
            while todo:
                for q in succ[todo.pop()]:
                    if q not in seen: seen.add(q); todo.append(q)
            assert seen=={q for q in E if inv[q]<=inv[o]}
        # separation: for each left pair non-crossing paths p<=q with a on p, b on q; every vertex but a, b is flat
        for a,b in list(left)[:6]:
            o=rng.choice(E); S=Sl[o]; p,q=path(src,V,a,rng),path(src,V,b,rng)
            P2,Q2=set(),set()
            for row in S:
                i=[k for k,e in enumerate(row) if e in p][0]; j=[k for k,e in enumerate(row) if e in q][0]
                P2.add(row[min(i,j)]); Q2.add(row[max(i,j)])
            assert set(V[a][0])&P2 and not set(V[a][0])&Q2 and set(V[b][0])&Q2 and not set(V[b][0])&P2
            for c,(ins,outs) in enumerate(V):
                for X in (P2,Q2): assert len(set(ins)&X)==len(set(outs)&X)<=1
            cnt[4]+=1
        cnt[0]+=1; cnt[1]+=len(E)>1; cnt[2]=max(cnt[2],len(E)); cnt[3]+=len(un)
    print('seed',seed,'pictures',cnt[0],'several layouts',cnt[1],'max layouts',cnt[2],'pairs',cnt[3],'separations',cnt[4])
if __name__=="__main__": main(int(sys.argv[1]),float(sys.argv[2]))
