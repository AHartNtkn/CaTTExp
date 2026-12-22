# Tr_n(Gamma; c) = D^n (x) (c * Gamma) rel {c}+Gamma is the odd dual (negate d on odd-dimensional
# generators) of the transposed cocone complex over Gamma^op, as based chain complexes.
# Uses trn_relative_tensor_slf.py and transposed_cocone_steiner.py. Control: without the dual, no iso.
import sys, itertools

src=open(__import__('os').path.dirname(__file__)+'/trn_relative_tensor_slf.py').read().split('\nok = True')[0]
T={}; exec(src,T)
src2=open(__import__('os').path.dirname(__file__)+'/transposed_cocone_steiner.py').read().split('# test Gammas')[0]
C={}; exec(src2,C)
def odd_dual(Q):  # Q: name->(dim,{name:coef}); negate d on odd-dim generators
    return {b:(m,{a:(-v if m%2 else v) for a,v in d.items()}) for b,(m,d) in Q.items()}
def iso(A,B):
    if len(A)!=len(B): return False
    names=sorted(A,key=lambda b:A[b][0]); Bn=list(B)
    m={}; used=set()
    def ok(a,b):
        if A[a][0]!=B[b][0]: return False
        da=A[a][1]; db=B[b][1]
        if len(da)!=len(db): return False
        for x,v in da.items():
            if m[x] not in db or db[m[x]]!=v: return False
        return True
    def bt(i):
        if i==len(names): return True
        a=names[i]
        for b in Bn:
            if b in used or not ok(a,b): continue
            m[a]=b; used.add(b)
            if bt(i+1): return True
            del m[a]; used.discard(b)
        return False
    return bt(0)
res=True
for n in range(0,4):
    for k,G in T['ex'].items():
        Q=odd_dual(T['Qn'](n,G))
        Gop=odd_dual(G)
        B,d=C['build']({t:Gop[t][0] for t in Gop},{t:Gop[t][1] for t in Gop},n)
        K={b:(B[b],d[b]) for b in B}
        r=iso(Q,K); res&=r
        print(n,k,len(Q),len(K),r)
print('ALL ISO' if res else 'MISMATCH')
# control: without the dual
bad=0
for n in range(1,3):
    for k,G in T['ex'].items():
        Q=T['Qn'](n,G)
        B,d=C['build']({t:G[t][0] for t in G},{t:G[t][1] for t in G},n)
        bad+= not iso(Q,{b:(B[b],d[b]) for b in B})
print('control non-iso count',bad)
