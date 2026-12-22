"""T23: hom-level table identity for B23 in two-tier L, single-suspension bases.

Compares, for Q = Sigma T and the parameter D = lambda D^n, the hom (x, X) of
  (Tr side)   H_x (x) D, with H_x = C(T) + T.q_y (base-fixing answer, section 3), and
  (cone side) the cocone over the Gray tensor K = Q (x) D, pulled back along pi.
The hom differential of K at a generator t(x)y is
  d(t(x)y) = dt(x)y + (-1)^(|t|+1) t(x)d_h y - (-1)^(|t||y|) (x(x)y).t + (-1)^|t| t.(y(x)y),
which is the unique choice of signs for this term shape that gives d^2 = 0 and agrees
with the Ara-Maltsiniotis orientation at n = 1 (derivation in notes/unified-engine.md 5.3).
Each output row is (generators, mismatches, cone-side d^2 failures, K-side d^2 failures);
all three counts must be 0.
"""
"""T23 check: cocone over Q (x) D pulled back along pi versus H_x (x) D, Q = Sigma T, hom level."""
from collections import Counter
import itertools, sys

def globe(k):
    cells=[]
    for j in range(k): cells += [('s',j),('t',j)]
    cells.append(('e',k))
    dim=lambda c:c[1]
    def d(c):
        j=c[1]
        if j==0: return {}
        lo=j-1
        if lo==k: return {}
        tgt=('t',lo) if lo<k else None
        if lo==k-0: pass
        # cells of dim lo: s_lo,t_lo unless lo==k (impossible here)
        return {('t',lo):1,('s',lo):-1}
    return cells,dim,d

def add(a,b,c=1):
    for k,v in b.items(): a[k]=a.get(k,0)+c*v
    return a
def clean(a): return {k:v for k,v in a.items() if v}

def run(k,n,Tspec=None):
    T,tdim,dT=globe(k) if Tspec is None else Tspec      # T as hom complex: degree = tdim
    D,ddim,dD=globe(n)      # D global
    Dpos=[y for y in D if ddim(y)>=1]
    s0,t0=('s',0),('t',0)
    eps=lambda t: 1 if tdim(t)==0 else 0
    # ---- Tr side: H_x (x) D. basis: ('q',y) deg |y|; ('qt',t,y) deg |t|+1+|y|; ('tq',t,y) deg |t|+|y|
    def dH(h):
        if h[0]=='q': return {}
        if h[0]=='qt':
            t=h[1]; r={}
            for u,c in dT(t).items(): add(r,{('qt',u):c})
            add(r,{('tq',t):(-1)**tdim(t)})
            if eps(t): add(r,{('q',):-1})
            return r
        if h[0]=='tq':
            t=h[1]; r={}
            for u,c in dT(t).items(): add(r,{('tq',u):c})
            return r
    def degH(h): return 0 if h[0]=='q' else (tdim(h[1])+1 if h[0]=='qt' else tdim(h[1]))
    def dTr(g):
        h=g[:-1]; y=g[-1]; r={}
        for hh,c in dH(h).items(): add(r,{hh+(y,):c})
        for yy,c in dD(y).items(): add(r,{h+(yy,):c*(-1)**degH(h)})
        return clean(r)
    # ---- cone side, pulled back. Generators: ('p',X,y) X in {'x'} or t ; words ('w',t,y) = t . p_{y(x)y}
    # K hom differential for generators t(x)y (|y|>=1), as dict over K-terms:
    # K-terms: ('g',t,y) generator; ('L',y1,t) word (x(x)y1).t_{t0}; ('R',t,y1) word t_{s0}.(y(x)y1)
    def dK(t,y):
        r={}
        for u,c in dT(t).items(): add(r,{('g',u,y):c})
        sg=(-1)**(tdim(t)+1)
        for yy,c in dD(y).items():
            if ddim(yy)>=1: add(r,{('g',t,yy):sg*c})
        add(r,{('L',y,t):-(-1)**(tdim(t)*ddim(y)),('R',t,y):(-1)**tdim(t)})
        return clean(r)
    # K-side d^2 check
    def dKterm(term):
        if term[0]=='g': return dK(term[1],term[2])
        r={}
        if term[0]=='L':   # (x(x)y1).t : d = (x(x)d_h y1).t + (-1)^{|y1|-1} (x(x)y1).dt
            y1,t=term[1],term[2]
            if ddim(y1)>=2:
                for yy,c in dD(y1).items(): add(r,{('L',yy,t):c})
            for u,c in dT(t).items(): add(r,{('L',y1,u):c*(-1)**(ddim(y1)-1)})
        else:              # t.(y(x)y1) : d = dt.(..) + (-1)^{|t|} t.(y(x)d_h y1)
            t,y1=term[1],term[2]
            for u,c in dT(t).items(): add(r,{('R',u,y1):c})
            if ddim(y1)>=2:
                for yy,c in dD(y1).items(): add(r,{('R',t,yy):c*(-1)**tdim(t)})
        return clean(r)
    kbad=0
    for t in T:
        for y in Dpos:
            r={}
            for term,c in dK(t,y).items(): add(r,dKterm(term),c)
            if clean(r): kbad+=1
    # q of K-terms, then pi:  q_{(x(x)y1).t} = (x(x)y1).q_t + eps(t) q_{x(x)y1};  q_{t.(y(x)y1)} = t.q_{y(x)y1} + eps(y(x)y1 deg0) q_{t_{s0}}
    def piq(term):
        r={}
        if term[0]=='g': add(r,{('p',term[1],term[2]):1})
        elif term[0]=='L':
            y1,t=term[1],term[2]
            if ddim(y1)==1: add(r,{('p',t,t0):1})       # unit of degree 0 drops
            if eps(t): add(r,{('p','x',y1):1})
        elif term[0]=='R':
            t,y1=term[1],term[2]
            add(r,{('w',t,y1):1})
            if ddim(y1)==1: add(r,{('p',t,s0):1})
        return r
    def dCone(g):
        r={}
        if g[0]=='p' and g[1]=='x':
            y=g[2]
            if ddim(y)==0: return {}
            for yy,c in dD(y).items():
                if ddim(yy)>=1: add(r,{('p','x',yy):c})
            if ddim(y)==1: add(r,{('p','x',t0):1, ('p','x',s0):-1})
            return clean(r)
        if g[0]=='p':
            t,y=g[1],g[2]
            if ddim(y)==0:
                for u,c in dT(t).items(): add(r,{('p',u,y):c})
                add(r,{('w',t,y):(-1)**tdim(t)})
                if eps(t): add(r,{('p','x',y):-1})
                return clean(r)
            for term,c in dK(t,y).items(): add(r,piq(term),c)
            return clean(r)
        if g[0]=='w':   # t . p_{y(x)y}
            t,y=g[1],g[2]
            for u,c in dT(t).items(): add(r,{('w',u,y):c})
            # t . d p_{y(x)y}: same shape as the x case
            if ddim(y)>=1:
                sg=(-1)**tdim(t)
                for yy,c in dD(y).items():
                    if ddim(yy)>=1: add(r,{('w',t,yy):sg*c})
                if ddim(y)==1: add(r,{('w',t,t0):sg,('w',t,s0):-sg})
            return clean(r)
    gens_tr=[('q',y) for y in D]+[('qt',t,y) for t in T for y in D]+[('tq',t,y) for t in T for y in D]
    f=lambda g: ('p','x',g[1]) if g[0]=='q' else (('p',g[1],g[2]) if g[0]=='qt' else ('w',g[1],g[2]))
    bad=0
    for g in gens_tr:
        a={f(k):v for k,v in dTr(g).items()}; b=dCone(f(g))
        if clean(a)!=clean(b): bad+=1; 
        if clean(a)!=clean(b) and '-v' in sys.argv: print(k,n,g,a,b)
    # d^2 on cone side
    d2=0
    for g in gens_tr:
        r={}
        for h,c in dCone(f(g)).items(): add(r,dCone(h),c)
        if clean(r): d2+=1
    return len(gens_tr),bad,d2,kbad


def complex_(cells,dims,bd): return cells,(lambda c:dims[c]),(lambda c:bd.get(c,{}))
EXTRA={
 'composable pair':complex_(['a','b','c','f','g'],{'a':0,'b':0,'c':0,'f':1,'g':1},{'f':{'b':1,'a':-1},'g':{'c':1,'b':-1}}),
 'vertical 2-pasting':complex_(['X0','Y0','u','v','w2','A','B'],{'X0':0,'Y0':0,'u':1,'v':1,'w2':1,'A':2,'B':2},
  {'u':{'Y0':1,'X0':-1},'v':{'Y0':1,'X0':-1},'w2':{'Y0':1,'X0':-1},'A':{'v':1,'u':-1},'B':{'w2':1,'v':-1}}),
 'whiskered 2-cell':complex_(['a','b','c','f','g','h','al'],{'a':0,'b':0,'c':0,'f':1,'g':1,'h':1,'al':2},
  {'f':{'b':1,'a':-1},'g':{'c':1,'b':-1},'h':{'c':1,'b':-1},'al':{'h':1,'g':-1}}),
 'vertical 3-pasting':complex_(['X0','Y0','u','v','A','B','C','P','R'],{'X0':0,'Y0':0,'u':1,'v':1,'A':2,'B':2,'C':2,'P':3,'R':3},
  {'u':{'Y0':1,'X0':-1},'v':{'Y0':1,'X0':-1},'A':{'v':1,'u':-1},'B':{'v':1,'u':-1},'C':{'v':1,'u':-1},'P':{'B':1,'A':-1},'R':{'C':1,'B':-1}}),
}
if __name__=="__main__":
    total=0; fails=0
    for k in range(5):
        for n in range(1,6):
            r=run(k,n); total+=1; fails+=any(r[1:])
    for name,T in EXTRA.items():
        for n in range(1,6):
            r=run(0,n,T); total+=1; fails+=any(r[1:])
    print(f"{total} cases (globes T = D^0..D^4 and four pasting T, n = 1..5): {fails} failing")
    assert fails==0
