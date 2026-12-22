"""Independent integer and quadratic-field checks. Not an analytic proof."""
from fractions import Fraction as F
from math import gcd, isqrt
from functools import lru_cache

I=(1,0,0,1)
A=(2,1,1,1)
B=(5,2,2,1)
def tr(m):return m[0]+m[3]
def det(m):return m[0]*m[3]-m[1]*m[2]
def adj(m):return (m[3],-m[1],-m[2],m[0])
def mul(x,y):
    a,b,c,d=x; e,f,g,h=y
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
def mpow(m,k):
    z=I
    while k:
        if k&1:z=mul(z,m)
        m=mul(m,m);k//=2
    return z
def prod(ms):
    z=I
    for m in ms:z=mul(z,m)
    return z
def mechanical(p,q):
    return tuple(i*p//q-(i-1)*p//q for i in range(1,q+1))
def literal_gaps(word, symbol):
    pp=[i for i,x in enumerate(word) if x==symbol]
    return [pp[0]+len(word)-pp[-1]-1]+[b-a-1 for a,b in zip(pp,pp[1:])]
def greedy_cf(m,n):
    a,b,c,d=m
    D=(a+d)**2-4
    isq=isqrt(D); assert isq*isq<D
    P=a-d; Q=2*c; start=P,Q
    digits=[]
    for step in range(n):
        ai=(isq+P)//Q
        digits.append(ai)
        P=ai*Q-P
        assert (D-P*P)%Q==0
        Q=(D-P*P)//Q
        assert Q>0
        if (P,Q)==start:
            return digits
    raise AssertionError("no exact CF return")
def minperiod(s):
    # Independent prefix-function check, not the parity/gcd proof.
    v=[0]*len(s)
    for j in range(1,len(s)):
        h=v[j-1]
        while h and s[j]!=s[h]: h=v[h-1]
        v[j]=h+(s[j]==s[h])
    d=len(s)-v[-1]
    return d if len(s)%d==0 else len(s)

N=112
def farey(a,b,old,out,cones):
    q0,p0,m0=a; q1,p1,m1=b
    q,p=q0+q1,p0+p1
    if q>N:return
    m=3*m0*m1-old
    assert m>max(m0,m1) and m0*m0+m1*m1+m*m==3*m0*m1*m
    assert (m0*m0+m1*m1)==m*old
    assert q0*p1-q1*p0==1 and (q,p) not in out
    out[q,p]=m
    cones.append((a,b))
    c=(q,p,m)
    farey(a,c,m1,out,cones)
    farey(c,b,m0,out,cones)
T={}; cones=[]
farey((1,0,1),(1,1,2),1,T,cones)
mats={}
ncf=ngaps=0
fib=[0,1]; pell=[0,1]
for _ in range(2*N+1):
    fib.append(fib[-1]+fib[-2]); pell.append(2*pell[-1]+pell[-2])
byq=[[] for _ in range(N+1)]
rows=[]
for q in range(2,N+1):
    for p in range(1,q):
        if gcd(p,q)!=1:continue
        word=mechanical(p,q)
        m=prod(B if x else A for x in word)
        mats[q,p]=m
        assert tr(m)==3*T[q,p] and det(m)==1
        for sym, cnt in [(0,q-p),(1,p)]:
            gaps=literal_gaps(word,sym)
            lo, rem=divmod(q-cnt,cnt)
            assert sorted(gaps)==[lo]*(cnt-rem)+[lo+1]*rem
            ngaps+=len(gaps)
        digits=[i for a in word for i in (a+1,a+1)]
        assert minperiod(digits)==2*q
        got=greedy_cf(m,2*q)
        assert got==digits
        ncf+=len(got)
        byq[q].append(T[q,p]); rows.append((T[q,p],p,q))
    assert min(byq[q])==T[q,1]==fib[2*q+1]
    assert max(byq[q])==T[q,q-1]==pell[2*q-1]
assert len(mats)==len(T)
first=[1,1]+[2*q for (_,_,q) in sorted(rows)[:38]]
assert first==[1,1,4,6,6,8,10,8,10,12,10,14,10,14,16,14,18,12,14,16,18,20,14,22,14,16,18,20,22,24,18,22,16,26,22,26,18,28,22,26]
print("Farey/Vieta labels",len(T),"exact CF digits",ncf,"integer gaps",ngaps,"Fibonacci/Pell extrema",2*(N-1),"published prefix",len(first))

def matrix_for(q,p):
    return mats.get((q,p)) or prod(B if x else A for x in mechanical(p,q))

nsub=0
for (q0,p0,_),(q1,p1,_) in cones:
    if q0+q1>25:continue
    wa=mechanical(p0,q0);wb=mechanical(p1,q1)
    for k in range(1,9):
        for r in range(1,7):
            if gcd(k,r)>1:continue
            q=k*q0+r*q1;p=k*p0+r*p1
            loc=mechanical(r,k+r)
            substitute=sum((wb if x else wa for x in loc),())
            assert substitute==mechanical(p,q)
            assert p*q0-p0*q==r and p1*q-p*q1==k
            nsub+=1
print("literal Farey substitutions",nsub)

class Quad:
    def __init__(self,D):self.D=D
    def n(self,u):return F(u),F(0)
    def add(self,x,y):return x[0]+y[0],x[1]+y[1]
    def sub(self,x,y):return x[0]-y[0],x[1]-y[1]
    def mul(self,x,y):return x[0]*y[0]+self.D*x[1]*y[1],x[0]*y[1]+x[1]*y[0]
    def div(self,x,y):
        a,b=y; d=a*a-self.D*b*b
        assert d
        return self.mul(x,(a/d,-b/d))
    def pow(self,x,k):
        if k<0:return self.pow(self.div(self.n(1),x),-k)
        z=self.n(1)
        while k:
            if k&1:z=self.mul(z,x)
            x=self.mul(x,x);k//=2
        return z
    def sign(self,x):
        a,b=x
        if not a:return (b>0)-(b<0)
        if not b or (a>0)==(b>0):return (a>0)-(a<0)
        v=a*a-self.D*b*b
        return ((v>0)-(v<0))*(1 if a>0 else -1)

checks=shift_checks=0
for (q0,p0,_),(q1,p1,_) in cones:
    if q0+q1>10:continue
    for reverse in (False,True):
        if reverse:
            Q0,P0,Q1,P1=q1,p1,q0,p0
        else:
            Q0,P0,Q1,P1=q0,p0,q1,p1
        Dm=matrix_for(Q0,P0); E=matrix_for(Q1,P1)
        t=tr(Dm); D=t*t-4
        K=Quad(D);n,add,sub,mulq,div,powq,sg=K.n,K.add,K.sub,K.mul,K.div,K.pow,K.sign
        lam=(F(t,2),F(1,2));li=powq(lam,-1)
        diff=sub(lam,li)
        u=div(sub(n(tr(mul(Dm,E))),mulq(li,n(tr(E)))),diff)
        z=sub(n(tr(E)),u)
        eta=div(n(4),mulq(powq(diff,2),powq(u,2)))
        assert sg(u)>0 and sg(z)>0 and sg(eta)>0
        assert tr(prod((Dm,E,adj(Dm),adj(E))))==-2
        for h in range(1,4):
            Ep=mul(mpow(Dm,h),E)
            up=div(sub(n(tr(mul(Dm,Ep))),mulq(li,n(tr(Ep)))),diff)
            assert up==mulq(powq(lam,h),u)
            etp=div(n(4),mulq(powq(diff,2),powq(up,2)))
            assert mulq(etp,powq(lam,2*h))==eta
            shift_checks+=1
        for k,r in [(1,1),(2,1),(3,2),(5,3),(7,5),(9,2),(12,5),(17,3),(30,7)]:
            q=k*Q0+r*Q1; p=k*P0+r*P1
            msg=matrix_for(q,p)
            a0,rem=divmod(k,r)
            gaps=literal_gaps(mechanical(r,k+r),1)
            assert sorted(gaps)==[a0]*(r-rem)+[a0+1]*rem
            scale=powq(lam,-k)
            actualT=mulq(n(tr(msg)),scale)
            actualD=powq(scale,2)
            lo=hi=powq(u,r)
            rs=[powq(lam,-2*g) for g in gaps]
            for i,ri in enumerate(rs):
                # The cyclic product convention could reverse the adjacency.
                # Using max of neighboring factors is a safe orientation-free upper check.
                neighbor=rs[i-1] if sg(sub(rs[i-1],rs[(i+1)%r]))>=0 else rs[(i+1)%r]
                x=add(n(1),mulq(eta,ri))
                y=add(x,mulq(div(z,powq(u,3)),mulq(ri,neighbor)))
                lo=mulq(lo,x);hi=mulq(hi,y)
            def poly(x):return add(sub(powq(x,2),mulq(actualT,x)),actualD)
            assert sg(sub(mulq(n(2),hi),actualT))>0 and sg(poly(hi))>=0
            assert sg(sub(mulq(n(2),lo),actualT))<=0 or sg(poly(lo))<=0
            checks+=1
print("exact quadratic-field Perron brackets",checks,"neighbor-shift invariance",shift_checks)

def mu(d):
    p=2;s=1
    while p*p<=d:
        if d%p==0:
            d//=p;s=-s
            if d%p==0:return 0
        p+=1
    return -s if d>1 else s
@lru_cache(None)
def mus(N):return tuple(mu(d) for d in range(1,N+1))
def ceil(q):return -((-q.numerator)//q.denominator)
def fl(q):return q.numerator//q.denominator
sl=0
for Q in range(21,170,4):
    for J in range(1,min(18,Q),2):
        for rho in (F(0),F(1,7),F(8,9)):
            for c in (F(2,7),F(5,4)):
                bound=F(Q)+rho
                qmin=ceil(bound-J)
                qmax=fl(bound)
                brute=sum(gcd(q,p)==1 for q in range(qmin,qmax+1)
                          for p in range(1,fl(c*(bound-q))+1))
                md=fl(c*J)
                got=0
                for d,mud in enumerate(mus(md),1):
                    if mud:
                        got+=mud*sum(fl(c*(bound-d*q)/d)
                                     for q in range(ceil((bound-J)/d),fl(bound/d)+1))
                assert got==brute
                sl+=1
print("exact translated thin-triangle Möbius fixtures",sl)
