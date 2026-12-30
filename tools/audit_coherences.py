# Lists the coherences t == u of vignettes 92 on, of prelude.ktt and of checker/src/core.ktt that keep arrows in two
# factors after their == entries are contracted (S162). A factor is a hom of maps with a gap: cells ->[n] and ->[m] of
# one hom are in two factors. A cell between cells is in the factor of its ends. The arrow i of I inside dmv or gmv, or
# written ups(I; i), counts as an arrow too.
import re,glob,os
V=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','checker','vignettes','')
def split(s):
    out=[];d=0;i=0
    while i<len(s):
        c=s[i]
        if c in '({[':
            d+=1
            if d==1: st=i+1
        elif c in ')}]':
            d-=1
            if d==0: out.append(s[st:i])
        elif d==0 and c==':': return out,s[i+1:]
        i+=1
    return out,''
def top(t,ops):
    d=0
    for i,c in enumerate(t):
        if c in '([{': d+=1
        elif c in ')]}': d-=1
        elif d==0:
            for o in ops:
                if t.startswith(' '+o+' ',i): return t[:i].strip(),o,t[i+len(o)+2:].strip()
def cell(a,typ):
    # is a = (source, arrow, target) the type of a cell, not of a map? Objects are entries of type *, or terms that start
    # with a capital letter (T0, Ten(A, B), F.E) or car(
    x=a[0]
    if a[1]!='->': return True
    if x in typ: return typ[x]!='*'
    return not re.match(r"[A-Z*]|car\(",x)
src=[(0,V+'prelude.ktt'),(0,os.path.join(V,'..','src','core.ktt'))]
src+=sorted((int(re.match(r'\d+',os.path.basename(f)).group()),f) for f in glob.glob(V+'[0-9]*.ktt'))
AR=['->[%d]'%i for i in range(10)]+['->']
n=0;bad=[]
for k,f in src:
    if 0<k<92: continue
    txt=re.sub(r'\n[ \t]+',' ',re.sub(r'--[^\n]*','',open(f).read()))
    for l in txt.split('\n'):
        m=re.match(r'coh (\S+) (.*)',l)
        if not m: continue
        n+=1; bs,con=split(m.group(2)); con=con.split(' := ')[0].strip(); c=top(con,['=='])
        ents=[(v,b.split(':',1)[1].strip()) for b in bs for v in b.split(':',1)[0].split()]
        typ=dict(ents); eq=[top(t,['==']) for v,t in ents]; eq=[(e[0],e[2]) for e in eq if e]
        arr={v:a for v,a in ((v,top(t,AR)) for v,t in ents if not top(t,['=='])) if a and cell(a,typ)}
        # contracted: arrows equated to a term by an entry, or by a chain of entries; keep one of a chain of variables
        root={v:v for v in arr}; done=set()
        def find(v):
            while root[v]!=v: v=root[v]
            return v
        for x,y in eq:
            if x in arr and y in arr: root[find(x)]=find(y)
        for x,y in eq:
            if (x in arr)!=(y in arr): done.add(find(x if x in arr else y))
        rem=[v for v in arr if find(v)==v and v not in done]
        def hom(v):
            a=arr[v]; x=a[0]; gap=a[1]
            while x in arr: gap=arr[x][1]; x=arr[x][0]
            return typ.get(x,x)+(' '+gap if gap not in ('->','->[0]') else '')
        fac={hom(v) for v in rem}
        if 'ups(I; i)' in con or 'dmv(' in con: rem.append('ups(I; i)'); fac.add('( |> I)')
        lam='LamC' in l
        if c and len(rem)>1 and len(fac)>1 or lam: bad.append((k,m.group(1),rem,sorted(fac),lam))
print(n,'coherences;',len(bad),'equations with arrows left in two factors')
for b in bad: print(b)
