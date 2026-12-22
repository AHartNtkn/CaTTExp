# Ledger S58 review (notes/archive/reviews/dj-over-l-2026-12-16.md, §3): exhaustive check that
# E -> D2 below satisfies CF-L (unique lax left adjoint, marked clause), that h0, h1 : 0|D2 -> E
# both preserve cocartesian cells in the sense of spec 9.2 (pointwise and along pseudo squares),
# and that no lax transformation h0 => h1 over D2 extends 1_s.  Run: python3 -I this-file.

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

# D2: walking 2-cell alpha: f<=g : 0 -> 1
D2=mk(['0','1'],{'f':('0','1'),'g':('0','1')},{},{('f','g')})
# E over D2
E=mk(['s','tf','tg'],{'pf':('s','tf'),'a0':('s','tg'),'a1':('s','tg'),'q':('s','tg'),'A0':('tf','tg'),'A1':('tf','tg')},
     {('A0','pf'):'a0',('A1','pf'):'a1'},{('a0','a1'),('a0','q'),('a1','q'),('A0','A1')})
pob={'s':'0','tf':'1','tg':'1'}
par={'pf':'f','a0':'f','a1':'f','q':'g','A0':'id_1','A1':'id_1','id_s':'id_0','id_tf':'id_1','id_tg':'id_1'}
D2.check(); E.check()
def check_functor(A,B,Fo,Fa):
    for a in A.arrows:
        assert B.src[Fa[a]]==Fo[A.src[a]] and B.tgt[Fa[a]]==Fo[A.tgt[a]]
    for x in A.objs: assert Fa[A.idn[x]]==B.idn[Fo[x]]
    for x,y,z in itertools.product(A.objs,repeat=3):
        for f in A.hom(x,y):
            for g in A.hom(y,z): assert Fa[A.comp(g,f)]==B.comp(Fa[g],Fa[f])
    for a in A.arrows:
        for b in A.arrows:
            if A.src[a]==A.src[b] and A.tgt[a]==A.tgt[b] and A.le(a,b): assert B.le(Fa[a],Fa[b])
check_functor(E,D2,pob,par)

# lax cotensor [D1,E] and comma p|X
def cot(E):
    objs=list(E.arrows)
    ar=[]
    for z1 in objs:
        for z2 in objs:
            for u in E.hom(E.src[z1],E.src[z2]):
                for ub in E.hom(E.tgt[z1],E.tgt[z2]):
                    if E.le(E.comp(ub,z1),E.comp(z2,u)): ar.append((z1,z2,u,ub))
    return objs,ar
def comma(E,X,po,pa):
    objs=[(e,s) for e in E.objs for s in X.arrows if X.src[s]==po[e]]
    ar=[]
    for (e1,s1) in objs:
        for (e2,s2) in objs:
            for u in E.hom(e1,e2):
                for w in X.hom(X.tgt[s1],X.tgt[s2]):
                    if X.le(X.comp(w,s1),X.comp(s2,pa[u])): ar.append(((e1,s1),(e2,s2),u,w))
    return objs,ar
cO,cA=cot(E); mO,mA=comma(E,D2,pob,par)
def r_ob(z): return (E.src[z],par[z])
def r_ar(V): z1,z2,u,ub=V; return (r_ob(z1),r_ob(z2),u,par[ub])
pseudoC=lambda V: E.comp(V[3],V[0])==E.comp(V[1],V[2])
pseudoM=lambda Y: D2.comp(Y[3],Y[0][1])==D2.comp(Y[1][1],par[Y[2]])

def search():
    sols=[]
    # l on objects: arrow z with src = e, par z = sigma
    lob_choices={y:[z for z in cO if r_ob(z)==y] for y in mO}
    for lob in itertools.product(*[lob_choices[y] for y in mO]):
        L=dict(zip(mO,lob))
        lar_choices={Y:[V for V in cA if V[0]==L[Y[0]] and V[1]==L[Y[1]] and r_ar(V)==Y] for Y in mA}
        if any(not v for v in lar_choices.values()): continue
        keys=list(mA)
        for lar in itertools.product(*[lar_choices[Y] for Y in keys]):
            La=dict(zip(keys,lar))
            ok=True
            # identities and composition
            for y in mO:
                e,s=y; Y=(y,y,E.idn[e],D2.idn[D2.tgt[s]])
                if La[Y]!=(L[y],L[y],E.idn[e],E.idn[E.tgt[L[y]]]): ok=False;break
            if not ok: continue
            for Y1 in keys:
                for Y2 in keys:
                    if Y1[1]==Y2[0]:
                        Y=(Y1[0],Y2[1],E.comp(Y2[2],Y1[2]),D2.comp(Y2[3],Y1[3]))
                        V1,V2=La[Y1],La[Y2]
                        if La[Y]!=(V1[0],V2[1],E.comp(V2[2],V1[2]),E.comp(V2[3],V1[3])): ok=False;break
                if not ok: break
            if not ok: continue
            # monotone on 2-cells
            for Y1 in keys:
                for Y2 in keys:
                    if Y1[:2]==Y2[:2] and E.le(Y1[2],Y2[2]) and D2.le(Y1[3],Y2[3]):
                        if not E.le(La[Y1][3],La[Y2][3]): ok=False;break
                if not ok: break
            if not ok: continue
            # counit: eps_z = (L r z) -> z with source id, target eb
            ech={z:[V for V in cA if V[0]==L[r_ob(z)] and V[1]==z and V[2]==E.idn[E.src[z]] and par[V[3]]==D2.idn[D2.tgt[par[z]]]] for z in cO}
            if any(not v for v in ech.values()): continue
            for eps in itertools.product(*[ech[z] for z in cO]):
                ep=dict(zip(cO,eps))
                # triangle: eps at L y is identity
                if any(ep[L[y]][3]!=E.idn[E.tgt[L[y]]] for y in mO): continue
                # lax naturality: ub o eb(z1) <= eb(z2) o (L r V)bar
                nat=all(E.le(E.comp(V[3],ep[V[0]][3]),E.comp(ep[V[1]][3],La[r_ar(V)][3])) for V in cA)
                if not nat: continue
                sols.append((L,La,ep))
    return sols
sols=search()
print("lax left adjoints with identity unit:",len(sols))
for L,La,ep in sols:
    nat_ok=all(pseudoC(La[Y]) for Y in mA if pseudoM(Y))
    comp_ok=all(pseudoC(ep[z]) for z in cO)
    natinv=all(E.comp(V[3],ep[V[0]][3])==E.comp(ep[V[1]][3],La[r_ar(V)][3]) for V in cA if pseudoC(V))
    print(" restricts to marked:",nat_ok," eps pseudo comps:",comp_ok," eps natural-inv on pseudo:",natinv,
          " l(1s,id1,alpha) target:",La[(('s','f'),('s','g'),'id_s','id_1')][3])

L,La,ep=sols[0]
# lax slice 0|D2 as a 2-category: objects (c,phi), arrows (k,theta) with theta: k.phi <= phi' (posetal: k.phi<=phi')
S_objs=[('0','id_0'),('1','f'),('1','g')]
S_ar={}
for x in S_objs:
    for y in S_objs:
        for k in D2.hom(x[0],y[0]):
            if D2.le(D2.comp(k,x[1]),y[1]): S_ar[(x,y,k)]=(x,y)
names={x:n for x,n in zip(S_objs,['i','F','G'])}
srcS={a:a[0] for a in S_ar}; tgtS={a:a[1] for a in S_ar}
idS={x:(x,x,D2.idn[x[0]]) for x in S_objs}
compS=lambda g,f:(f[0],g[1],D2.comp(g[2],f[2]))
leS=lambda a,b: D2.le(a[2],b[2])   # 2-cell beta:k=>k' with theta'.(beta phi)=theta: posetal -> k<=k'
S=Cat2(S_objs,list(S_ar),srcS,tgtS,idS,compS,leS); S.check()
pi_o={x:x[0] for x in S_objs}; pi_a={a:a[2] for a in S.arrows}
check_functor(S,D2,pi_o,pi_a)
i,F,G=S_objs
def hmap(Aimg):
    Fo={i:'s',F:'tf',G:'tg'}
    Fa={idS[i]:'id_s',idS[F]:'id_tf',idS[G]:'id_tg',(i,F,'f'):'pf',(i,G,'g'):'q',(F,G,'id_1'):Aimg,
        (i,G,'f'):{'A0':'a0','A1':'a1'}[Aimg]}
    assert set(Fa)==set(S.arrows),set(S.arrows)-set(Fa)
    check_functor(S,E,Fo,Fa)
    assert all(par[Fa[a]]==pi_a[a] for a in S.arrows) and all(pob[Fo[x]]==pi_o[x] for x in S_objs)
    return Fo,Fa
h0=hmap('A0'); h1=hmap('A1')
print("h0,h1 are 2-functors over D2")
# cocartesian cells of S: arrows with invertible filler (k.phi == phi')
cocS=[a for a in S.arrows if D2.comp(a[2],a[0][1])==a[1][1]]
isCocE=lambda z: ep[z][3]==E.idn[E.tgt[z]]   # eps component identity (antisymmetric: iso=identity)
for nm,(Fo,Fa) in [('h0',h0),('h1',h1)]:
    print(nm,"pointwise preserves cocartesian:",all(isCocE(Fa[a]) for a in cocS))
# squares in [D1,S] between cocartesian cells, image under h, eps_q naturality equal (pseudo-family) / <= (lax)
def sq_S():
    out=[]
    for t1 in cocS:
        for t2 in cocS:
            for u in S.hom(t1[0],t2[0]):
                for ub in S.hom(t1[1],t2[1]):
                    if S.le(S.comp(ub,t1),S.comp(t2,u)): out.append((t1,t2,u,ub,S.comp(ub,t1)==S.comp(t2,u)))
    return out
for nm,(Fo,Fa) in [('h0',h0),('h1',h1)]:
    bad_pseudo=[];bad_lax=[]
    for (t1,t2,u,ub,ps) in sq_S():
        V=(Fa[t1],Fa[t2],Fa[u],Fa[ub])
        eq=E.comp(V[3],ep[V[0]][3])==E.comp(ep[V[1]][3],La[r_ar(V)][3])
        if not eq: (bad_pseudo if ps else bad_lax).append((names[t1[0]],names[t1[1]],'->',names[t2[0]],names[t2[1]],V))
    print(nm,"eps_q naturality non-invertible at images of pseudo squares:",bad_pseudo)
    print(nm,"   ... at images of lax squares:",bad_lax)
# lax transformations kappa: h0 => h1 over D2 with kappa_i = id_s (rho = 1)
def kappas(hA,hB):
    (Fo,Fa),(Go,Ga)=hA,hB
    out=[]
    ch=[[a for a in E.hom(Fo[x],Go[x]) if par[a]==D2.idn[x[0]]] for x in S_objs]
    for comps in itertools.product(*ch):
        k=dict(zip(S_objs,comps))
        if k[i]!='id_s': continue
        if all(E.le(E.comp(Ga[a],k[a[0]]),E.comp(k[a[1]],Fa[a])) for a in S.arrows): out.append(k)
    return out
print("kappa h0=>h1 extending 1_s:",kappas(h0,h1))
print("kappa h1=>h0 extending 1_s:",kappas(h1,h0))
print("kappa h1=>h1 extending 1_s:",kappas(h1,h1))
