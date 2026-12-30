"""drags in random pictures with vertices without inputs or outputs. usage: loose_drags.py SEED N COUNT OUT"""
import random, sys
def nest(ws,x):
    if not ws: return f'id({x})'
    t=ws[0]
    for w in ws[1:]: t=f'comp({t}, {w})'
    return t
def pic(rng,n):
    par={}
    def root(x):
        while par[x]!=x: x=par[x]
        return x
    def new():
        x=len(par); par[x]=x; return x
    def join(a,b): par[max(root(a),root(b))]=min(root(a),root(b))
    end={}; 
    def wires(a,b,k):
        o=[]
        if k==0: join(a,b); return o
        for i in range(k):
            c=b if i==k-1 else new(); w=f'w{len(end)}'; end[w]=(a,c); o.append(w); a=c
        return o
    a=new(); k=rng.randint(0,2); b=new() if k else a; src=wires(a,b,k); regs=[a]+[end[w][1] for w in src]; cur=list(src); V=[]
    for v in range(n):
        i=min(len(cur),rng.choice([0,0,1,1,2])); p=rng.randint(0,len(cur)-i); o=rng.choice([0,0,1,1,2]) if len(cur)<4 else 0
        x,y=regs[p],regs[p+i]; outs=wires(x,y,o); V.append((cur[p:p+i],outs,x,p)); cur[p:p+i]=outs; regs=regs[:p+1]+[end[w][1] for w in outs]+regs[p+i+1:]
        if not outs: regs[p]=x
    X=lambda x:f'x{root(x)}'
    objs=sorted({root(x) for x in par}); 
    ctx=f'({" ".join(f"x{x}" for x in objs)} : *) '+' '.join(f'({w} : {X(s)} -> {X(t)})' for w,(s,t) in end.items())+' '+' '.join(f'(v{k} : {nest(i,X(x))} -> {nest(o,X(x))})' for k,(i,o,x,p) in enumerate(V))
    return src,V,ctx
def rows(src,V,st):
    cur=list(src); out=[]
    for v,p in st:
        i,o=V[v][0],V[v][1]; assert cur[p:p+len(i)]==i
        out.append(' '.join(cur[:p]+[f'v{v}']+cur[p+len(i):])); cur[p:p+len(i)]=o
    return 'layers{ '+' ; '.join(out)+' }'
def moves(V,st,up):
    for h in range(len(st)-1):
        (b,bp),(a,ap)=st[h],st[h+1]
        if up:   # right one first -> left one first
            if ap+len(V[a][0])<=bp: yield st[:h]+((a,ap),(b,bp+len(V[a][1])-len(V[a][0])))+st[h+2:]
        else:    # b is left of a: undo a drag
            if ap>=bp+len(V[b][1]): yield st[:h]+((a,ap-len(V[b][1])+len(V[b][0])),(b,bp))+st[h+2:]
def reach(V,s,ups):
    seen={s}; todo=[s]
    while todo:
        x=todo.pop()
        for u in ups:
            for y in moves(V,x,u):
                if y not in seen: seen.add(y); todo.append(y)
    return seen
if __name__=='__main__':
    seed,n,C,out=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4]; rng=random.Random(seed); body=['import "prelude.ktt"']; k=0
    while k<C:
        src,V,ctx=pic(rng,n)
        if not any(not v[0] or not v[1] for v in V): continue
        s=tuple((v,V[v][3]) for v in range(n)); cls=sorted(reach(V,s,(True,False)))
        if not 1<len(cls)<=60: continue
        k+=1
        for j in range(6):
            p,q=rng.choice(cls),rng.choice(cls)
            if rng.random()<.5: q=rng.choice(sorted(reach(V,p,(True,))))
            if p==q: continue
            ok=q in reach(V,p,(True,))
            body.append(f'{"check" if ok else "fail"} "drag {k} {j}" {ctx} : {rows(src,V,p)} -> {rows(src,V,q)} := drag')
    open(out,'w').write('\n'.join(body)+'\n')
