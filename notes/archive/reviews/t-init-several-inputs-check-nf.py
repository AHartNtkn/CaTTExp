# Terms: ('v',name) | ('d',j,(args)) | ('c',j,i,t). Theory: d_j : X^{r_j} ~ X with inverse components c_{j,i}.
import itertools, sys
R={1:2,2:2,3:3}
def nf(t):
    if t[0]=='v': return t
    if t[0]=='c':
        _,j,i,u=t; u=nf(u)
        if u[0]=='d' and u[1]==j: return u[2][i]
        return ('c',j,i,u)
    _,j,args=t; args=tuple(nf(a) for a in args)
    a0=args[0]
    if a0[0]=='c' and a0[1]==j and a0[2]==0:
        p=a0[3]
        if all(a[0]=='c' and a[1]==j and a[2]==k and a[3]==p for k,a in enumerate(args)): return p
    return ('d',j,args)
def var(t):
    if t[0]=='v': return {t[1]}
    if t[0]=='c': return var(t[3])
    return set().union(*map(var,t[2]))
def ren(t,f):
    if t[0]=='v': return ('v',f[t[1]])
    if t[0]=='c': return ('c',t[1],t[2],ren(t[3],f))
    return ('d',t[1],tuple(ren(a,f) for a in t[2]))
def gen(vs,depth,js):
    out={('v',v) for v in vs}
    for _ in range(depth):
        new=set(out)
        L=list(out)
        for j in js:
            for i in range(R[j]):
                for u in L: new.add(nf(('c',j,i,u)))
            for args in itertools.product(L,repeat=R[j]):
                new.add(nf(('d',j,args)))
        out=new
        if len(out)>4000: break
    return out
if __name__=='__main__':
    # Section 2: the counterexample for two binary operations d1, d2.
    x,y,z,w=(('v',s) for s in 'xyzw')
    c=lambda j,i,u:('c',j,i,u); d=lambda j,*a:('d',j,tuple(a))
    t=c(2,0,d(1,c(1,0,d(2,x,y)),c(1,1,d(2,z,w))))
    assert nf(t)==t and var(t)=={'x','y','z','w'}
    f={'x':'a','y':'b','z':'a','w':'b'}; g={'x':'a','y':'a','z':'a','w':'a'}
    assert nf(ren(t,f))==('v','a')==nf(ren(t,g))
    def ix(j,i,k): return 2*k+i if j==1 else 4*(k//2)+(k%2)+2*i
    def inv(j,m): return (m%2, m//2) if j==1 else ((m%4)//2, 2*(m//4)+(m%4)%2)
    def ev(t,k):
        if t[0]=='v': return t[1]
        if t[0]=='c': return ev(t[3],ix(t[1],t[2],k))
        i,kk=inv(t[1],k); return ev(t[2][i],kk)
    print('t is normal with variables', sorted(var(t)), '; f_*t = g_*t = a')
    print('variables t reads in the model K = N:', sorted({ev(t,k) for k in range(4096)}))
    # Shallow enumeration (depth 2, three variables).
    for js in ([1],[1,2],[1,3]):
        T=[s for s in gen(['x','y','z'],2,js) if s==nf(s)]
        loss=sum(1 for s in T for img in itertools.product('abc',repeat=len(var(s)))
                 if var(nf(ren(s,dict(zip(sorted(var(s)),img)))))!=set(img))
        print(js, len(T), 'normal forms, renamings losing a variable:', loss)
