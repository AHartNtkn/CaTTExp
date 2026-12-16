# Ledger S58(i), notes/dj-over-l.md §5.1: is the Riehl-Verity h = t . l_q . (e x_C 1) : a|C -> E strongly
# cocartesian?  For small locally posetal antisymmetric E over the base C = (0 =f,F=> 1 -s-> 2, f <= F):
# compute every lax left adjoint l of r : [D1,E] -> p|C with identity unit (as in dj_uni_lax_counterexample.py),
# check the marked clause of CF-L, build h on the lax slice a|C and test that the counit's naturality is an
# equality along h of every lax square between cocartesian cells.  Part A: a hand-built E (in which l on lax
# squares would be the greatest filler) is not CF-L.  Part B: random oplax Grothendieck constructions of
# poset-valued 2-functors C -> Pos and all their sub-2-categories with fewer 2-cells.  Run: python3 -I this-file.
# Locally posetal, antisymmetric 2-categories. A 2-cat: objs, hom[(x,y)] = list of arrows,
# le(f,g) partial order, comp(g,f), idn(x). Arrows are hashable; src/tgt via dicts.
import itertools
class Cat2:
    def __init__(s,objs,arrows,src,tgt,idn,comp,le):
        s.objs,s.arrows,s.src,s.tgt,s.idn,s._comp,s._le=objs,arrows,src,tgt,idn,comp,le
    def hom(s,x,y): return [a for a in s.arrows if s.src[a]==x and s.tgt[a]==y]
    def comp(s,g,f):
        assert s.tgt[f]==s.src[g]; return s._comp(g,f)
    def le(s,f,g): return s._le(f,g)
    def check(s):
        for f in s.arrows:
            assert s.comp(s.idn[s.tgt[f]],f)==f and s.comp(f,s.idn[s.src[f]])==f
        for x,y,z in itertools.product(s.objs,repeat=3):
            for f in s.hom(x,y):
                for g in s.hom(y,z):
                    h=s.comp(g,f); assert s.src[h]==x and s.tgt[h]==z
                    for f2 in s.hom(x,y):
                        for g2 in s.hom(y,z):
                            if s.le(f,f2) and s.le(g,g2): assert s.le(h,s.comp(g2,f2))
        for x,y in itertools.product(s.objs,repeat=2):
            H=s.hom(x,y)
            for a,b,c in itertools.product(H,repeat=3):
                assert s.le(a,a)
                if s.le(a,b) and s.le(b,a): assert a==b
                if s.le(a,b) and s.le(b,c): assert s.le(a,c)
        for w,x,y,z in itertools.product(s.objs,repeat=4):
            for f in s.hom(w,x):
                for g in s.hom(x,y):
                    for h in s.hom(y,z): assert s.comp(h,s.comp(g,f))==s.comp(s.comp(h,g),f)

def mk(objs, gens, comptab, order):
    # gens: name->(src,tgt); identities 'id_x' auto
    src={};tgt={};idn={}
    for x in objs: a='id_'+x; src[a]=tgt[a]=x; idn[x]=a
    for a,(x,y) in gens.items(): src[a]=x;tgt[a]=y
    arrows=list(src)
    def comp(g,f):
        if g.startswith('id_'): return f
        if f.startswith('id_'): return g
        return comptab[(g,f)]
    le=lambda f,g: f==g or (f,g) in order
    return Cat2(objs,arrows,src,tgt,idn,comp,le)

def check_functor(A,B,Fo,Fa):
    for a in A.arrows:
        assert B.src[Fa[a]]==Fo[A.src[a]] and B.tgt[Fa[a]]==Fo[A.tgt[a]],a
    for x in A.objs: assert Fa[A.idn[x]]==B.idn[Fo[x]]
    for x,y,z in itertools.product(A.objs,repeat=3):
        for f in A.hom(x,y):
            for g in A.hom(y,z): assert Fa[A.comp(g,f)]==B.comp(Fa[g],Fa[f]),(g,f)
    for a in A.arrows:
        for b in A.arrows:
            if A.src[a]==A.src[b] and A.tgt[a]==A.tgt[b] and A.le(a,b): assert B.le(Fa[a],Fa[b]),(a,b)
def is_functor(A,B,Fo,Fa):
    try: check_functor(A,B,Fo,Fa); return True
    except AssertionError: return False
def cot(E):
    objs=list(E.arrows); ar=[]
    for z1 in objs:
        for z2 in objs:
            for u in E.hom(E.src[z1],E.src[z2]):
                for ub in E.hom(E.tgt[z1],E.tgt[z2]):
                    if E.le(E.comp(ub,z1),E.comp(z2,u)): ar.append((z1,z2,u,ub))
    return objs,ar
def comma(E,X,po,pa):
    objs=[(e,s) for e in E.objs for s in X.arrows if X.src[s]==po[e]]; ar=[]
    for (e1,s1) in objs:
        for (e2,s2) in objs:
            for u in E.hom(e1,e2):
                for w in X.hom(X.tgt[s1],X.tgt[s2]):
                    if X.le(X.comp(w,s1),X.comp(s2,pa[u])): ar.append(((e1,s1),(e2,s2),u,w))
    return objs,ar

def search_adj(E,C,pob,par):
    cO,cA=cot(E); mO,mA=comma(E,C,pob,par)
    r_ob=lambda z:(E.src[z],par[z])
    r_ar=lambda V:(r_ob(V[0]),r_ob(V[1]),V[2],par[V[3]])
    sols=[]
    lob_choices={y:[z for z in cO if r_ob(z)==y] for y in mO}
    def has_eps(l,z):
        return any(E.le(E.comp(ub,l),z) for ub in E.hom(E.tgt[l],E.tgt[z]) if par[ub]==C.idn[C.tgt[par[z]]])
    lob_choices={y:[l for l in v if all(has_eps(l,z) for z in v)] for y,v in lob_choices.items()}
    for lob in itertools.product(*[lob_choices[y] for y in mO]):
        L=dict(zip(mO,lob))
        ch={Y:[V for V in cA if V[0]==L[Y[0]] and V[1]==L[Y[1]] and r_ar(V)==Y] for Y in mA}
        if any(not v for v in ch.values()): continue
        for y in mO:
            e,s=y; Y=(y,y,E.idn[e],C.idn[C.tgt[s]])
            ch[Y]=[V for V in ch[Y] if V==(L[y],L[y],E.idn[e],E.idn[E.tgt[L[y]]])]
        keys=sorted(mA,key=lambda Y:len(ch[Y]))
        comps=[]
        for Y1 in mA:
            for Y2 in mA:
                if Y1[1]==Y2[0]:
                    comps.append((Y1,Y2,(Y1[0],Y2[1],E.comp(Y2[2],Y1[2]),C.comp(Y2[3],Y1[3]))))
        monos=[(Y1,Y2) for Y1 in mA for Y2 in mA if Y1!=Y2 and Y1[:2]==Y2[:2] and E.le(Y1[2],Y2[2]) and C.le(Y1[3],Y2[3])]
        idx={Y:i for i,Y in enumerate(keys)}
        cons={Y:[] for Y in keys}
        for (Y1,Y2,Y) in comps:
            last=max([Y1,Y2,Y],key=lambda k:idx[k]); cons[last].append(('c',Y1,Y2,Y))
        for (Y1,Y2) in monos:
            last=max([Y1,Y2],key=lambda k:idx[k]); cons[last].append(('m',Y1,Y2))
        La={}
        def ok(Y):
            for c in cons[Y]:
                if c[0]=='c':
                    _,Y1,Y2,Y3=c; V1,V2=La[Y1],La[Y2]
                    if La[Y3]!=(V1[0],V2[1],E.comp(V2[2],V1[2]),E.comp(V2[3],V1[3])): return False
                else:
                    _,Y1,Y2=c
                    if not E.le(La[Y1][3],La[Y2][3]): return False
            return True
        def bt(i):
            if i==len(keys):
                yield dict(La); return
            Y=keys[i]
            for V in ch[Y]:
                La[Y]=V
                if ok(Y): yield from bt(i+1)
            del La[Y]
        for Lad in bt(0):
            ech={z:[V for V in cA if V[0]==L[r_ob(z)] and V[1]==z and V[2]==E.idn[E.src[z]] and par[V[3]]==C.idn[C.tgt[par[z]]]] for z in cO}
            for y in mO: ech[L[y]]=[V for V in ech[L[y]] if V[3]==E.idn[E.tgt[L[y]]]]
            if any(not v for v in ech.values()): continue
            # naturality is a constraint between pairs of eps components: backtrack
            zs=list(cO); ep={}
            def bt2(j):
                if j==len(zs): yield dict(ep); return
                z=zs[j]
                for V in ech[z]:
                    ep[z]=V
                    good=True
                    for W in cA:
                        if W[0] in ep and W[1] in ep and (W[0]==z or W[1]==z):
                            if not E.le(E.comp(W[3],ep[W[0]][3]),E.comp(ep[W[1]][3],Lad[r_ar(W)][3])): good=False;break
                    if good: yield from bt2(j+1)
                del ep[z]
            for epd in bt2(0): sols.append((L,Lad,epd))
    return sols

def report(E,C,pob,par,sols,a):
    cO,cA=cot(E); mO,mA=comma(E,C,pob,par)
    r_ob=lambda z:(E.src[z],par[z]); r_ar=lambda V:(r_ob(V[0]),r_ob(V[1]),V[2],par[V[3]])
    pseudoC=lambda V: E.comp(V[3],V[0])==E.comp(V[1],V[2])
    pseudoM=lambda Y: C.comp(Y[3],Y[0][1])==C.comp(Y[1][1],par[Y[2]])
    print("lax left adjoints (identity unit):",len(sols))
    Ls=set(tuple(sorted((k,v) for k,v in L.items())) for L,_,_ in sols)
    print(" distinct object maps:",len(Ls)," distinct (L,La):",len(set((tuple(sorted(L.items())),tuple(sorted(La.items()))) for L,La,_ in sols)))
    out=[]
    for n,(L,La,ep) in enumerate(sols):
        marked=all(pseudoC(La[Y]) for Y in mA if pseudoM(Y)) and all(pseudoC(ep[z]) for z in cO) and \
            all(E.comp(V[3],ep[V[0]][3])==E.comp(ep[V[1]][3],La[r_ar(V)][3]) for V in cA if pseudoC(V))
        # RV h on lax slice a|C
        c0=pob[a]
        So=[(C.tgt[p],p) for p in C.arrows if C.src[p]==c0]
        Sa=[(x,y,k) for x in So for y in So for k in C.hom(x[0],y[0]) if C.le(C.comp(k,x[1]),y[1])]
        S=Cat2(So,Sa,{s:s[0] for s in Sa},{s:s[1] for s in Sa},{x:(x,x,C.idn[x[0]]) for x in So},
               lambda g,f:(f[0],g[1],C.comp(g[2],f[2])),lambda u,v:C.le(u[2],v[2]))
        Ho={x:E.tgt[L[(a,x[1])]] for x in So}
        Ha={s:La[((a,s[0][1]),(a,s[1][1]),E.idn[a],s[2])][3] for s in Sa}
        hf=is_functor(S,E,Ho,Ha)
        coc=[s for s in Sa if C.comp(s[2],s[0][1])==s[1][1]]
        bad=[]
        for t1 in coc:
            for t2 in coc:
                for u in S.hom(t1[0],t2[0]):
                    for ub in S.hom(t1[1],t2[1]):
                        if S.le(S.comp(ub,t1),S.comp(t2,u)):
                            V=(Ha[t1],Ha[t2],Ha[u],Ha[ub])
                            if E.comp(V[3],ep[V[0]][3])!=E.comp(ep[V[1]][3],La[r_ar(V)][3]): bad.append((t1,t2,u,ub,V))
        pw=all(ep[Ha[s]][3]==E.idn[E.tgt[Ha[s]]] for s in coc)
        print(f" sol {n}: CF-L marked={marked} h functor={hf} h pointwise-cocart={pw} strong-cocart failures={len(bad)}")
        for b in bad[:6]: print("    ",b)
        out.append((marked,hf,pw,bad))
    return out

print("Part A: hand-built E")
# base C: 0 -f,f'-> 1 -s-> 2, f<=f'
C=mk(['0','1','2'],{'f':('0','1'),'F':('0','1'),'s':('1','2'),'sf':('0','2'),'sF':('0','2')},
     {('s','f'):'sf',('s','F'):'sF'},{('f','F'),('sf','sF')})
C.check()
gens={'pf':('e','tf'),'pF':('e','tF'),'Apf':('e','tF'),'A':('tf','tF'),'x':('tf','T'),'X':('tF','Tp'),
 'K0':('T','Tp'),'K1':('T','Tp'),'K0x':('tf','Tp'),'K1x':('tf','Tp'),'c':('e','T'),'K0c':('e','Tp'),'K1c':('e','Tp'),'cF':('e','Tp')}
ct={('A','pf'):'Apf',('X','A'):'K0x',('K0','x'):'K0x',('K1','x'):'K1x',('x','pf'):'c',('K0x','pf'):'K0c',('K1x','pf'):'K1c',
    ('X','Apf'):'K0c',('X','pF'):'cF',('K0','c'):'K0c',('K1','c'):'K1c'}
order={('K0','K1'),('K0x','K1x'),('K0c','K1c'),('K1c','cF'),('K0c','cF'),('Apf','pF')}
E=mk(['e','tf','tF','T','Tp'],gens,ct,order); E.check()
pob={'e':'0','tf':'1','tF':'1','T':'2','Tp':'2'}
par={'pf':'f','pF':'F','Apf':'f','A':'id_1','x':'s','X':'s','K0':'id_2','K1':'id_2','K0x':'s','K1x':'s','c':'sf','K0c':'sf','K1c':'sf','cF':'sF'}
for o in E.objs: par['id_'+o]='id_'+pob[o]
check_functor(E,C,pob,par)
print(' lax left adjoints with identity unit:',len(search_adj(E,C,pob,par)))

print("Part B: Grothendieck constructions and 2-cell-deleted variants")
import random, io, contextlib
def posets(n):
    # random poset on range(n): random DAG transitive closure respecting index order
    rel={(i,i) for i in range(n)}
    for i in range(n):
        for j in range(i+1,n):
            if random.random()<0.4: rel.add((i,j))
    ch=True
    while ch:
        ch=False
        for (a,b) in list(rel):
            for (c,d) in list(rel):
                if b==c and (a,d) not in rel: rel.add((a,d)); ch=True
    return rel
def monos(P,Q,n,m):
    for t in itertools.product(range(m),repeat=n):
        if all((t[a],t[b]) in Q for (a,b) in P): yield t
def build(sz,F):
    # F: dict arrow-> tuple map
    objs=[(c,x) for c in C.objs for x in range(sz[c])]
    name=lambda o:f"{o[0]}.{o[1]}"
    gens={};src={};tgt={}
    arrows=[]
    for o1 in objs:
        for o2 in objs:
            for g in C.hom(o1[0],o2[0]):
                if (F[g][o1[1]],o2[1]) in Pc[o2[0]]: arrows.append((name(o1),name(o2),g))
    src={a:a[0] for a in arrows}; tgt={a:a[1] for a in arrows}
    idn={name(o):(name(o),name(o),C.idn[o[0]]) for o in objs}
    comp=lambda b,a:(a[0],b[1],C.comp(b[2],a[2]))
    le=lambda a,b: C.le(a[2],b[2])
    E=Cat2([name(o) for o in objs],arrows,src,tgt,idn,comp,le)
    pob={name(o):o[0] for o in objs}; par={a:a[2] for a in arrows}
    return E,pob,par

for seed in [1,2,3]:
    random.seed(seed); trials=15
    found=0; cfl=0; tested=0
    for t in range(trials):
        sz={'0':1,'1':random.randint(1,3),'2':random.randint(1,3)}
        Pc={c:posets(sz[c]) for c in C.objs}
        cand=[]
        for Ff in monos(Pc['0'],Pc['1'],1,sz['1']):
            for FF in monos(Pc['0'],Pc['1'],1,sz['1']):
                if (Ff[0],FF[0]) in Pc['1']:
                    for Fs in monos(Pc['1'],Pc['2'],sz['1'],sz['2']): cand.append((Ff,FF,Fs))
        Ff,FF,Fs=random.choice(cand)
        F={'f':Ff,'F':FF,'s':Fs,'sf':(Fs[Ff[0]],),'sF':(Fs[FF[0]],)}
        for c in C.objs: F['id_'+c]=tuple(range(sz[c]))
        E0,pob,par=build(sz,F)
        rels=[(a,b) for a in E0.arrows for b in E0.arrows if a!=b and a[:2]==b[:2] and E0.le(a,b)]
        if len(rels)>12: continue
        for mask in range(1<<len(rels)):
            R={rels[i] for i in range(len(rels)) if mask>>i&1}
            E=Cat2(E0.objs,E0.arrows,E0.src,E0.tgt,E0.idn,E0._comp,lambda a,b,R=R:a==b or (a,b) in R)
            try: E.check()
            except AssertionError: continue
            tested+=1
            sols=search_adj(E,C,pob,par)
            if not sols: continue
            import io,contextlib
            for a in [o for o in E.objs if pob[o]=='0']:
                buf=io.StringIO()
                with contextlib.redirect_stdout(buf): out=report(E,C,pob,par,sols,a)
                for (marked,hf,pw,bad) in out:
                    if marked:
                        cfl+=1
                        if bad or not hf:
                            found+=1; print("FOUND",sz,F,sorted(R)); print(buf.getvalue()); raise SystemExit(1)
    print("tested 2-cats",tested,"CF-L instances",cfl,"failures",found)
