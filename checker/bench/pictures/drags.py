"""kcheck files with layers{..}, draw{..} and drag for random positive pictures, all pairs of layouts.
usage: drags.py SEED N PICTURES OUT [ar]"""
import random, sys, re
from section2 import gen, slices, rel, path, side, exts
def nest(ws):
    t=ws[0]
    for w in ws[1:]: t=f'comp({t}, {w})'
    return t
def name(e): return f's{e[1]}' if e[0]=='s' else f'w{e[0]}_{e[1]}'
def ctx(src,V):
    objs=['x0']; maps=[]; ends={}
    def run(ws,a,b):
        for n,w in enumerate(ws):
            c=b if b and n==len(ws)-1 else f'x{len(objs)}'
            if c not in objs: objs.append(c)
            ends[w]=(a,c); maps.append(f'({name(w)} : {a} -> {c})'); a=c
    run(src,'x0',None)
    for i,o in V: run(o,ends[i[0]][0],ends[i[-1]][1])
    return f'({" ".join(objs)} : *) '+' '.join(maps)+' '+' '.join(f'(v{k} : {nest([name(e) for e in i])} -> {nest([name(e) for e in o])})' for k,(i,o) in enumerate(V))
def rows(S,V,o,blank):
    out=[]
    for k,v in enumerate(o):
        row=S[k]; p=row.index(V[v][0][0]); n=len(V[v][0])
        f=lambda e: name(e) if k==0 or not blank else '_'
        out.append(' '.join([f(e) for e in row[:p]]+[f'v{v}']+[f(e) for e in row[p+n:]]))
    return ' ; '.join(out)
if __name__=='__main__':
    seed,n,P,out=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4]
    rng=random.Random(seed); body=['import "prelude.ktt"']; k=0; seen=set()
    while k<P:
        src,V=gen(rng,n,2); lt=rel(V); E=exts(lt,n)
        if len(src)>3 or not 1<len(E)<=(8 if n<5 else 12) or repr((src,V)) in seen: continue
        seen.add(repr((src,V))); k+=1
        S={o:slices(src,V,o) for o in E}
        left=[]
        for a in range(n):
            for b in range(a):
                if not lt[a][b] and not lt[b][a]:
                    left.append((a,b) if side(S[E[0]],E[0],V,path(src,V,a,rng),b)=='R' else (b,a))
        inv={o:frozenset((l,r) for l,r in left if o.index(r)<o.index(l)) for o in E}
        c=ctx(src,V); ci=c.replace('(x0','{x0',1).replace(': *)',': *}',1); mi=ci.split(' (v0 ')[0]; ci=mi.replace('(','{').replace(')','}')+' (v0 '+ci.split(' (v0 ')[1]; ci=re.sub(r'\{(w|s)(\w+) : (\w+) -> (\w+)\}',r'{\1\2 : \3 -> \4}',ci); L={o:'layers{ '+rows(S[o],V,o,rng.random()<.5)+' }' for o in E}
        lo=next(o for o in E if len(inv[o])==len(left))
        any_=rng.choice(E)
        body.append(f'let d{k} {c} := draw{{ {rows(S[any_],V,any_,True)} }}')
        body.append(f'let e{k} {c} := {L[lo]}')
        body.append(f'check "canon {k}" {c} : d{k}({", ".join(re.findall(r"x[0-9]+(?=[ :])", c.split(":")[0])+re.findall(r"[(]([swv][0-9_]+) :", c))}) -> {L[lo]} := id3({L[lo]})')
        ps=[(p,q) for p in E for q in E if p!=q]
        for p,q in rng.sample(ps,min(len(ps),12)):
            body.append(f'{"check" if inv[q]<=inv[p] else "fail"} "drag {k} {"".join(map(str,p))} {"".join(map(str,q))}" {c} : {L[p]} -> {L[q]} := drag')
    open(out,'w').write('\n'.join(body)+'\n')
