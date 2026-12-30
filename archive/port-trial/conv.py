"""Re-encode an Agda DAG certificate (Data + QTable modules) as flat streams for Rocq and Lean."""
import sys,re
def strs(src,name):
    m=re.search(r'^%s =\n((?:  ".*" ∷\n)*)'%name,src,re.M); return ''.join(re.findall(r'"(.*)"',m.group(1)))
def nums(s):
    out=[];a=0
    for ch in s.encode():
        if ch<80: out.append(a*32+ch-48);a=0
        else: a=a*32+ch-93
    return out
def numsfast(s):
    out=[]
    for m in re.finditer(rb'[\x5d-\x7c]*[0-O]',s.encode()):
        t=m.group();a=0
        # big packed numbers: int from base 32
        a=int(t.translate(TR),32); out.append(a)
    return out
TR=bytes.maketrans(bytes(range(93,125))+bytes(range(48,80)),b'0123456789abcdefghijklmnopqrstuv'*2)
def unpack(v):
    r=[]
    b=v.to_bytes((v.bit_length()+23)//24*3,'little')
    return [int.from_bytes(b[i:i+3],'little')-1 for i in range(0,len(b),3)]
def buckets(ns,i=0,m=None):
    d={};k=0
    while i<len(ns) and (m is None or k<m):
        q=ns[i]
        for r,v in enumerate(ns[i+1:i+17]):
            if v: d[q*16+r]=unpack(v)
        i+=17;k+=1
    return d,i
def lst(src,name): 
    m=re.search(r'^%s = (.*)$'%name,src,re.M); return [int(x) for x in re.findall(r'\d+',m.group(1))]
def enc(n):
    ds=[n&31]; n>>=5
    while n: ds.append(n&31); n>>=5
    return ''.join(chr(93+d) for d in ds[:0:-1])+chr(48+ds[0])
def load(data,qt):
    R,_=buckets(numsfast(strs(data,'itemsS'))); F,_=buckets(numsfast(strs(data,'fvS')))
    js=numsfast(strs(data,'claimsS')); J={}; i=0
    while i<len(js):
        c,m=js[i],js[i+1]; d,i=buckets(js,i+2,m)
        for n,v in d.items(): J.setdefault(n,[]).append((c,v[1:]))
    Q,_=buckets(numsfast(strs(qt,'queryS')))
    g=lst(data,'rootCtx')[0];n=lst(data,'rootTm')[0];A=lst(data,'rootTy');qg=lst(qt,'qCtx')[0];qA=lst(qt,'qTy')
    return R,J,F,Q,g,n,A,qg,qA
def istream(R):
    out=[]
    for k in range(max(R)+1):
        v=R[k]
        if v[0]==0: out+=[0,v[1]]
        elif v[0]==1: out+=[1,v[1],len(v)-2]+v[2:]
        elif v[0]==2: out+=[2]
        else: out+=[v[0],v[1],(len(v)-2)//2]+v[2:]
    return out
def streams(R,J,F,Q):
    N=max(R)+1; js=[];fs=[]
    for k in range(N):
        cl=J.get(k,[]); js.append(len(cl))
        for c,T in cl: js+=[c,len(T)//2]+T
        x=F.get(k); fs+=[0] if x is None else [len(x)]+x[1:]
    return N,istream(R),js,fs,max(Q)+1,istream(Q)
