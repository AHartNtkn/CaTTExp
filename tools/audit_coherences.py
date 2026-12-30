# Lists the coherences t == u of vignettes 92 on that keep arrows in two factors after their == entries are contracted (S162).
# Entries whose arrows are cells of different dimension in one hom are listed too; read those by hand.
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
n=0;bad=[]
for f in sorted(glob.glob(V+'[0-9]*.ktt'),key=lambda f:int(re.match(r'\d+',os.path.basename(f)).group())):
    k=int(re.match(r'\d+',os.path.basename(f)).group())
    if k<92: continue
    txt=re.sub(r'\n[ \t]+',' ',re.sub(r'--[^\n]*','',open(f).read()))
    for l in txt.split('\n'):
        m=re.match(r'coh (\S+) (.*)',l)
        if not m: continue
        n+=1; bs,con=split(m.group(2)); con=con.split(' := ')[0].strip(); c=top(con,['=='])
        ents=[(v,b.split(':',1)[1].strip()) for b in bs for v in b.split(':',1)[0].split()]
        typ=dict(ents); eq=[top(t,['==']) for v,t in ents]; eq=[e for e in eq if e]
        gone={x for e in eq for x in (e[0],e[2])}
        arr={}
        for v,t in ents:
            a=top(t,['->[0]','->'])
            if a and a[0] in typ and typ[a[0]]!='*': arr[v]=a       # a cell, not a map
            elif a and not re.fullmatch(r"[\w']+",a[0]) and a[1]=='->[0]': arr[v]=a
        # contracted: an arrow equated to a term by an entry; keep one of a var==var pair
        rem=[]; par={}
        for v in arr:
            es=[e for e in eq if v in (e[0],e[2])]
            if any((e[0] if e[2]==v else e[2]) not in arr for e in es): continue
            if any(e[2]==v for e in es): continue
            rem.append(v)
        def hom(v):
            t=arr[v]; x=t[0]
            while x in typ and not top(typ[x],['->']): return typ[x]
            y=typ.get(x,x); z=top(y,['->[0]'])
            return y if not z else 'cell:'+hom(x) if x in arr else y
        fac={hom(v).replace('cell:','') for v in rem}
        lam='LamC' in l
        if c and len(rem)>1 and len(fac)>1 or lam: bad.append((k,m.group(1),rem,sorted(fac),lam))
print(n,'coherences;',len(bad),'equations with arrows left in two factors')
for b in bad: print(b)
