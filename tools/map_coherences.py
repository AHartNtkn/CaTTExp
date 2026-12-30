"""S168: which coherences t == u about strings of maps follow from (nat) and (con), as terms for the checker.

usage: python3 tools/map_coherences.py [VIGNETTE] [OUT.ktt]      (default: 179, a temporary file)

Takes the equations of (coh) in the files that VIGNETTE imports whose maps are in three or more homs of objects. For each
one, c, it writes
  c_n0            c with its entries of type == contracted, a coherence with no such entry,
  c_N(i)          (nat): the equation at a generic map k from the equation at k = 1. k is the last map, or the map before
                  a last factor that is a map with inputs or an arrow u -> v of maps. In the second case the signature is
                  Any{ (X) (u : X -> Y) } or Any{ (X) (u v : X -> Y) (c : u -> v) }, also with a second input. The
                  components of its morphism are gA_Ku, gA_Kv, gA_Kc below (gM_, gN_ for maps with two inputs),
  c_r             the coherence that is left. Its string of maps is shorter, and it is the only one that is used,
  c_C(i), c_F     (con) at each ==, back to c.
The terms and types mention lower coherences, such as the associator asE, as they are. All of it is written after the
definitions that it needs, in one file, and checked. Prints how many equations come down to how many homs.
"""
import re,sys,os,glob,subprocess,tempfile
from collections import Counter,defaultdict
ROOT=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..')
V=os.path.join(ROOT,'checker','vignettes')
AR=['->[%d]'%i for i in range(10)]+['->']
TOK=re.compile(r"[A-Za-z_\u00c0-\uffff][\w'\u00c0-\uffff]*")

def split(s):
    out=[];d=0
    for i,c in enumerate(s):
        if c in '({[':
            d+=1
            if d==1: st=i+1
        elif c in ')}]':
            d-=1
            if d==0: out.append(s[st:i])
        elif d==0 and c==':': return out,s[i+1:]
    return out,''
def top(t,ops):
    d=0
    for i,c in enumerate(t):
        if c in '([{': d+=1
        elif c in ')]}': d-=1
        elif d==0:
            for o in ops:
                if t.startswith(' '+o+' ',i): return t[:i].strip(),o,t[i+len(o)+2:].strip()
def names(t): return TOK.findall(t)
def fv(t): return set(names(t))
def sub(t,m): return TOK.sub(lambda x:m.get(x.group(0),x.group(0)),t)
def parse(l):
    m=re.match(r'coh (\S+) (.*)',l); bs,con=split(m.group(2))
    return m.group(1),[[v,b.split(':',1)[1].strip()] for b in bs for v in b.split(':',1)[0].split()],con.strip()
def show(E): return ' '.join(f"({v} : {t})" for v,t in E)
def eqn(t): return top(t,['=='])

def ordered(E):
    """each entry after what it mentions, each object just before its first use"""
    left=list(E); N={w for w,_ in E}; done=[]; put=set()
    while left:
        for x in left:
            if fv(x[1])&N<=put: done.append(x); put.add(x[0]); left.remove(x); break
        else: raise ValueError(E)
    ob=[w for w,t in done if t=='*']; r=[]; put=set()
    for w,t in done:
        if t=='*': continue
        for o in ob:
            if o in fv(t) and o not in put: r.append([o,'*']); put.add(o)
        r.append([w,t])
    return r
def homs(E):
    """the homs of objects that maps of E are in, each once"""
    D=dict(map(tuple,E)); h=set()
    for w,t in E:
        a=top(t,AR)
        if not a and t.startswith('('): h.add(t)
        elif a and a[1]=='->' and D.get(a[0])=='*': h.add(t)
    return len(h)

def contract(E,A):
    E=[list(x) for x in E]; steps=[]
    while any(eqn(t) for _,t in E):
        best=None; D=dict(map(tuple,E))
        for v,t in reversed(E):
            e=eqn(t)
            if not e: continue
            for y,a,turn in ((e[2],e[0],0),(e[0],e[2],1)):
                if D.get(y,'*')=='*' or y in fv(a): continue
                rest=[x for x in E if x[0] not in (y,v)]
                key=(2 if any({y,v}&fv(t) for _,t in rest) else 0)+turn
                if best is None or key<best[0]: best=(key,v,y,a,turn,rest)
        if best is None: return None
        key,v,y,a,turn,rest=best
        if key>1: return None
        steps.append((y,v,D[y],D[v],turn,a,rest,A))
        A=sub(A,{y:a if TOK.fullmatch(a) or not top(a,AR+['==']) else f'({a})',v:f"refl({a})"}); E=rest
    return ordered(E),A,steps

# the morphism of (X; u : X -> Y), (X; u, v : X -> Y; c : u -> v) that a map k : J -> J' gives, for maps out of J with no
# other input (gA_), a second one (gM_) or a first one (gN_)
def library(p,mt,cm,wk,T,F,A):
    o=[]; ob=f"J {T}Y"; ja=ob.replace(' ',', '); i="id(J)"; H=f"({A} : *) "; J="J'"; O='First{ (X_ : *) }'
    coh=lambda n,s: o.append(f"coh {p}{n} {s}"); let=lambda n,s: o.append(f"let {p}{n} {s}")
    m=mt('J'); m2=mt(J); si,ti,wi=cm(i,'s'),cm(i,'t'),wk(i,'w')
    coh('sM',f"{H}(a b : {F}) (p : a == b) : b == a")
    coh('aM',f"{H}(a b : {F}) (p : a == b) (c : {F}) (q : b == c) : a == c")
    coh('cM',f"{H}(f g f2 g2 : {F}) (p : f == f2) (q : g == g2) (a : f ->[0] g) : f2 ->[0] g2")
    coh('tM',f"{H}(a b : {F}) (p : a == b) (c : {F}) (q : b == c) (r : a == c) (e : r == {p}aM(p, q)) : {p}aM({p}sM(p), r) == q")
    coh('tc',f"{H}(f g : {F}) (a b : f ->[0] g) (p : a == b) (c : f ->[0] g) (q : b == c) : a == c")
    coh('r1',f"{H}(f g : {F}) (n : f ->[0] g) (f2 : {F}) (P0 : f == f2) (g2 : {F}) (Q0 : g == g2) (w : f2 ->[0] g2) (z : {p}cM(P0, Q0, n) == w) : n == {p}cM({p}sM(P0), {p}sM(Q0), w)")
    coh('r2',f"{H}(f g : {F}) (w : f ->[0] g) (P : f == f) (e : P == refl(f)) (Q : g == g) (d : Q == refl(g)) : {p}cM({p}sM(P), {p}sM(Q), w) == w")
    coh('e1',f"{H}(n s : {F}) (r : n == s) : {p}aM({p}sM({p}aM(r, {p}sM(refl(s)))), r) == refl(s)")
    coh('rn',f"({ob} : *) (s : {m}) : {si} == s")
    coh('un',f"({ob} : *) (s : {m}) (P : {si} == s) (eP : P == {p}rn(s)) (t : {m}) (Q : {ti} == t) (eQ : Q == {p}rn(t)) (w : s ->[0] t) (n : {si} ->[0] {ti}) (en : n == {wi}) : {p}cM(P, Q, n) == w")
    x=mt('X_'); S1=f"Any{{ (X_ : *) (u0 : {x}) }}"; S2=f"Any{{ (X_ : *) (u0 v0 : {x}) }}"
    m0=f"[X_ ; a_ => {m}]"; m1=f"[X_ u_ ; a_ au => {m}]"
    bs=f"NatB{{ {O} | J | {m0} | {si} }}"; bt=f"NatB{{ {S1} | J, s | {m1} | {ti} }}"
    let('ns',f"({ob} : *) (s : {m}) (J' : *) (k : J -> J') : {m} := Nat{{ {O} | J | {m0} | J' | k | {si} }}")
    ms=f"[X_ ; a_ => {p}ns({ja}, s, X_, a_) == s]"
    let('cs',f"({ob} : *) (s : {m}) (J' : *) (k : J -> J') : {p}ns({ja}, s, J', k) == s := Nat{{ {O} | J | {ms} | J' | k | {p}aM({bs}, {p}rn(s)) }}")
    let('cs1',f"({ob} : *) (s : {m}) : {p}cs({ja}, s, J, {i}) == {p}aM({bs}, {p}rn(s)) := NatB{{ {O} | J | {ms} | {p}aM({bs}, {p}rn(s)) }}")
    g1=f"({ob} : *) (s t : {m}) (J' : *) (u : {m2}) (k ku : Mor{{ {S1} | J, s | J', u }})"
    let('nt',f"{g1} : {m} := Nat{{ {S1} | J, s | {m1} | J', u | k, ku | {ti} }}")
    mu=f"[X_ u_ ; a_ au => {p}nt({ja}, s, t, X_, u_, a_, au) == t]"
    let('ct',f"{g1} : {p}nt({ja}, s, t, J', u, k, ku) == t := Nat{{ {S1} | J, s | {mu} | J', u | k, ku | {p}aM({bt}, {p}rn(t)) }}")
    let('ct1',f"({ob} : *) (s t : {m}) : {p}ct({ja}, s, t, J, s, {i}, {bs}) == {p}aM({bt}, {p}rn(t)) := NatB{{ {S1} | J, s | {mu} | {p}aM({bt}, {p}rn(t)) }}")
    g2=f"({ob} : *) (s t : {m}) (w : s ->[0] t) (J' : *) (u v : {m2}) (k ku kv : Mor{{ {S2} | J, s, t | J', u, v }})"
    mw=f"[X_ u_ v_ ; a_ au av => {cm('a_','u_')} ->[0] {cm('a_','v_')}]"
    let('nw',f"{g2} : {cm('k','u')} ->[0] {cm('k','v')} := Nat{{ {S2} | J, s, t | {mw} | J', u, v | k, ku, kv | {wi} }}")
    st=lambda X,u,v,k,ku,kv: f"{p}cM({p}aM({p}sM({ku}), {p}cs({ja}, s, {X}, {k})), {p}aM({p}sM({kv}), {p}ct({ja}, s, t, {X}, {u}, {k}, {ku})), {p}nw({ja}, s, t, w, {X}, {u}, {v}, {k}, {ku}, {kv})) == w"
    let('cw',f"{g2} : {st(J,'u','v','k','ku','kv')} := Nat{{ {S2} | J, s, t | [X_ u_ v_ ; a_ au av => {st('X_','u_','v_','a_','au','av')}] | J', u, v | k, ku, kv | {p}un({p}tM({p}cs1({ja}, s)), {p}tM({p}ct1({ja}, s, t)), NatB{{ {S2} | J, s, t | {mw} | {wi} }}) }}")
    c=f"({ob} : *) (J' : *) (k : J -> J')"; su,sv,sw=cm('k','u'),cm('k','v'),wk('k','c')
    ku=f"{p}Ku({ja}, J', k, u)"; kv=f"{p}Kv({ja}, J', k, u, v)"
    cs=f"{p}cs({ja}, {su}, J', k)"; ct=f"{p}ct({ja}, {su}, {sv}, J', u, k, {ku})"
    let('Ku',f"{c} (u : {m2}) : {p}ns({ja}, {su}, J', k) == {su} := {p}aM({cs}, {p}sM(refl({su})))")
    let('Kv',f"{c} (u v : {m2}) : {p}nt({ja}, {su}, {sv}, J', u, k, {ku}) == {sv} := {p}aM({ct}, {p}sM(refl({sv})))")
    a=f"({ja}, {su}, {sv}, {sw}, J', u, v, k, {ku}, {kv})"
    let('Kc',f"{c} (u v : {m2}) (c : u ->[0] v) : {p}nw{a} == {sw} := {p}tc({p}r1({p}cw{a}), {p}r2({sw}, {p}e1({cs}), {p}e1({ct})))")
    return o
LIB=library('gA_',lambda J:f"{J} -> Y",lambda k,s:f"comp({k}, {s})",lambda k,w:f"whiskL({k}, {w})",'',"A -> Z","A Z")
LIB+=library('gM_',lambda J:f"({J}, T |> Y)",*2*[lambda k,s:f"mcomp({s}; {k}, id(T))"],'T ',"(A, B |> Z)","A B Z")
LIB+=library('gN_',lambda J:f"(T, {J} |> Y)",*2*[lambda k,s:f"mcomp({s}; id(T), {k})"],'T ',"(A, B |> Z)","A B Z")

def last_map(E):
    ob={w for w,t in E if t=='*'}
    for h,t in reversed(E):
        a=top(t,['->'])
        if a and {a[0],a[2]}<=ob and a[0]!=a[2] and not any(x!=h and a[2] in fv(s) for x,s in E): return h,a[0],a[2]
def middle_map(E):
    ob={w for w,t in E if t=='*'}
    for g,t in reversed(E):
        a=top(t,['->'])
        if not(a and {a[0],a[2]}<=ob and a[0]!=a[2]): continue
        b,c=a[0],a[2]; us=[w for w,s in E if w!=g and c in fv(s)]; ty={s for w,s in E if w in us}
        if len(ty)!=1 or len(us)>2: continue
        ty=ty.pop(); q=top(ty,['->']); m=re.fullmatch(r"\((\S+), (\S+) \|> (\S+)\)",ty)
        if q and q[0]==c and q[2] in ob-{c}: K=('gA_',None,q[2])
        elif m and m.group(1)==c and c not in m.groups()[1:]: K=('gM_',m.group(2),m.group(3))
        elif m and m.group(2)==c and c not in (m.group(1),m.group(3)): K=('gN_',m.group(1),m.group(3))
        else: continue
        cells=[(w,s) for w,s in E if fv(s)&set(us)]
        if len(cells)!=len(us)-1: continue
        if cells:
            w,s=cells[0]; z=top(s,['->[0]'])
            if not z or [z[0],z[2]]!=us or any(w in fv(s) for _,s in E): continue
            us.append(w)
        return g,b,c,K,us,ty
def reduce(n,E,A):
    """terms for the coherence E |- A from one with shorter strings of maps: lines, name of the result, homs left"""
    st=[]; stop=2
    while True:
        l=last_map(E)
        if l:
            h,Z,W=l; E2=[x for x in E if x[0] not in (h,W)]
            if all(t=='*' for _,t in E2): break
            E2=ordered(E2); arg={}
            nat=f"First{{ (X_ : *) }} | {Z} | [t_ ; k_ => {sub(A,{W:'t_',h:'k_'})}] | {W} | {h}"
            st.append((E,A,nat,arg)); E,A=E2,sub(A,{h:f"id({Z})",W:Z}); continue
        m=middle_map(E) if homs(E)>stop else None
        if not m: break
        g,b,c,(p,T,Y),us,ty=m
        cm={'gA_':lambda u:f"comp({g}, {u})",'gM_':lambda u:f"mcomp({u}; {g}, id({T}))",'gN_':lambda u:f"mcomp({u}; id({T}), {g})"}[p]
        src=[cm(u) for u in us[:2]]+[f"whiskL({g}, {w})" if p=='gA_' else cm(w) for w in us[2:]]
        pre=', '.join([b]+([T] if T else [])+[Y,c,g]); x=sub(ty,{c:'X_'})
        hs=[g,f"{p}Ku({pre}, {us[0]})"]+([f"{p}Kv({pre}, {us[0]}, {us[1]})",f"{p}Kc({pre}, {', '.join(us)})"] if len(us)>1 else [])
        sg=f"Any{{ (X_ : *) (u9_ : {x})"+(f" (v9_ : {x}) (c9_ : u9_ ->[0] v9_)" if len(us)>1 else '')+" }"
        vs=['t_','u_','v_','c_'][:len(us)+1]; ks=['k_','k1_','k2_','k3_'][:len(us)+1]
        mot=sub(A,dict(zip([c]+us,vs))|{g:'k_'})
        nat=f"{sg} | {', '.join([b]+src)} | [{' '.join(vs)} ; {' '.join(ks)} => {mot}] | {', '.join([c]+us)} | {', '.join(hs)}"
        st.append((E,A,nat,dict(zip(us,src))))
        E,A=ordered([[w,sub(t,{c:b})] for w,t in E if w not in (g,c)]),sub(A,{g:f"id({b})",c:b})
    o=[f"coh {n}_r {show(E)} : {A}"]; prev=f"{n}_r[%s]"; left=homs(E); cur=E
    for i in range(len(st)-1,-1,-1):
        E1,A1,nat,arg=st[i]
        o.append(f"let {n}_N{i} {show(E1)} : {A1} := Nat{{ {nat} | {prev%', '.join(arg.get(w,w) for w,_ in cur)} }}")
        prev=f"{n}_N{i}(%s)"; cur=E1
    return o,prev,left,len(st)

def ends(ty,E):
    """context and type of a generic entry of the kind of ty: for c == d turned round"""
    D=dict(map(tuple,E)); q=eqn(ty)
    if q:
        b=None
        for e in (q[0],q[2]):
            if D.get(e,'*')!='*': b=b or ends(D[e],E)
        if not b:
            h=(q[0] if '(' in q[0] else q[2]).split('(')[0]; m="(x_ z_ y_ : *)"; t="(x_, z_ |> y_)"
            b={'comp':("(x_ y_ : *)","x_ -> y_"),'mcomp':(m,t),'sc_cM':(f"{m} (f_ g_ : {t})","f_ ->[0] g_")}.get(h,("(x_ y_ : *) (f_ g_ : x_ -> y_)","f_ ->[0] g_"))
        k=len(b[0]); return b[0]+f" (p{k}_ q{k}_ : {b[1]})",f"p{k}_ == q{k}_"
    if ty.startswith('('):
        obs=[x for x in dict.fromkeys(names(ty))]; return f"({' '.join(obs)} : *)",ty
    a=top(ty,AR)
    if a[1]=='->' and D.get(a[0])=='*': return "(x_ y_ : *)","x_ -> y_"
    b=None
    for e in (a[0],a[2]):
        if e in D: b=b or ends(D[e],E)
    b=b or ("(x_ y_ : *)","x_ -> y_"); return f"{b[0]} (f_ g_ : {b[1]})",f"f_ {a[1]} g_"
def back(n,E,A,E0,steps,prev):
    """(con) at each ==, from the equation over E0 to the one over E"""
    o=[]; cur=E0; par=lambda t: f'({t})' if top(t,AR+['==']) else t
    for k in range(len(steps)-1,-1,-1):
        y,v,ty,te,turn,a,rest,Ak=steps[k]
        used=set().union(*[fv(t) for _,t in rest]); c=[x for x in rest if x[1]=='*' and x[0] not in used]+ordered(rest)
        q=f"{n}_C{k}"; pt=prev%', '.join(w for w,_ in cur); cur=c+[[y,ty],[v,te]]
        if not turn: o.append(f"con {q} {show(cur)} : {Ak} := {pt}"); prev=q+"[%s]"; continue
        G,g=ends(ty,rest+[[y,ty]]); at=lambda yy,vv: sub(Ak,{y:yy,v:vv}); j=lambda *x: ', '.join([w for w,_ in c]+list(x))
        o+=[f"coh {q}s {G} (a_ b_ : {g}) (c_ : a_ == b_) : b_ == a_",
            f"coh {q}t {G} (a_ : {g}) : refl(a_) == {q}s(refl(a_))",
            f"coh {q}u {G} (a_ b_ : {g}) (c_ : a_ == b_) : {q}s({q}s(c_)) == c_",
            f"con {q}1 {show(c)} (v1_ : {a} == {a}) (e_ : refl({a}) == v1_) : {at(par(a),'v1_')} := {pt}",
            f"con {q}2 {show(c)} ({y} : {ty}) (w_ : {a} == {y}) : {at(y,q+'s(w_)')} := {q}1[{j(f'{q}s(refl({a}))',f'{q}t({a})')}]",
            f"con {q}3 {show(cur)} (v2_ : {te}) (e_ : {q}s({q}s({v})) == v2_) : {at(y,'v2_')} := {q}2[{j(y,f'{q}s({v})')}]",
            f"let {q} {show(cur)} : {Ak} := {q}3[{j(y,v,v,f'{q}u({v})')}]"]
        prev=q+"(%s)"
    return o+[f"let {n}_F {show(E)} : {A} := {prev%', '.join(w for w,_ in cur)}"]

def strip(f): return re.sub(r'\n[ \t]+',' ',re.sub(r'--[^\n]*','',open(os.path.join(V,f)).read())).split('\n')
def closure(f,seen):
    for l in strip(f):
        m=re.match(r'import "([^"]+)"',l)
        if m and m.group(1) not in seen and os.path.exists(os.path.join(V,m.group(1))): closure(m.group(1),seen)
    if f not in seen: seen.append(f)
    return seen
def main():
    n0=sys.argv[1] if len(sys.argv)>1 else '179'
    files=[f for f in closure(os.path.basename(glob.glob(os.path.join(V,n0+'-*.ktt'))[0]),[]) if f!='prelude.ktt']
    lines=[(f,l) for f in files for l in strip(f) if re.match(r'(coh|con|let) ',l)]
    # the definitions that a coherence uses, each name read where it stands
    env={}; use=[]
    for i,(f,l) in enumerate(lines):
        bound=set(names(' '.join(re.findall(r"[({]([^(){}:]*?) :",l))))
        me=re.match(r'\w+ ([^\s({\[]+)',l).group(1)
        use.append({env[x] for x in fv(l)-bound-{me} if x in env}); env[me]=i
    keep=set(); todo=[i for i,(f,l) in enumerate(lines) if l.startswith('coh ')]
    while todo:
        i=todo.pop()
        if i not in keep: keep.add(i); todo+=use[i]
    out=['import "prelude.ktt"']+LIB; res=Counter(); left=defaultdict(list); eq=0
    for i in sorted(keep):
        f,l=lines[i]; out.append(l)
        if not l.startswith('coh '): continue
        n,E,A=parse(l)
        if not eqn(A): continue
        eq+=1; r=contract(E,A)
        if r is None:
            if homs([x for x in E if not eqn(x[1])])>2: print('an entry A == B of objects, not done:',f[:3]+':'+n)
            continue
        E0,A0,steps=r; h=homs(E0)
        if h<3: continue
        o,prev,k,_=reduce(n,E0,A0); out+=o+back(n,E,A,E0,steps,prev)
        res[h,k]+=1
        if k>2: left[k].append(f[:3]+':'+n)
    p=sys.argv[2] if len(sys.argv)>2 else os.path.join(tempfile.mkdtemp(),'maps.ktt')
    open(p,'w').write('\n'.join(out)+'\n')
    pre=os.path.join(os.path.dirname(os.path.abspath(p)),'prelude.ktt')
    if not os.path.lexists(pre): os.symlink(os.path.abspath(os.path.join(V,'prelude.ktt')),pre)
    print(eq,'equations;',sum(res.values()),'with maps in three or more homs')
    for (h,k),c in sorted(res.items()): print(f'  {c:4} from {h} homs to {k}')
    for k,x in left.items(): print(f'{len(x)} keep {k}:',' '.join(x))
    r=subprocess.run([os.path.join(ROOT,'checker','target','release','kcheck'),p],capture_output=True,text=True).stdout.split('\n')
    for i,l in enumerate(r):
        if ' FAILED ' in l: print(l[:120]); print(r[i+1][:300])
    print([l for l in r if ' items, ' in l][-1:]); print(sum(1 for l in r if re.match(r'let \S+_F .* ok ',l)),'equations derived')
if __name__=='__main__': main()
