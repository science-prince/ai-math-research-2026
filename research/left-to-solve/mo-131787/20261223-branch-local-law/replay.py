from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
from math import comb
from hashlib import sha256

# logarithmic derivative of multiset transform; (0,0) is empty
def logarithmic(N):
    bs=[{}]
    ms=[{0:1}]
    cs=[{}]
    for n in range(1,N+1):
        ct=Counter()
        for d in range(1,n):
            if n%d==0:
                for h,v in bs[d].items(): ct[n//d*h]+=d*v
        cs.append(dict(ct))
        out=Counter(ct)
        for i in range(1,n):
            for h,v in cs[i].items():
                for k,w in ms[n-i].items(): out[h+k]+=v*w
        assert all(v%n==0 for v in out.values())
        mult={h:v//n for h,v in out.items()}
        b=Counter(bs[n-1])
        if n==1: b[0]+=1
        for h,v in mult.items(): b[h+1]+=v
        assert all(0<=h<n for h in b)
        bs.append(dict(b))
        ms.append(dict(b+Counter(mult)))
        # this derivative row is complete when n arrives on the RHS at later n
        for h,v in b.items(): ct[h]+=n*v
        cs[n]=dict(ct)
    return bs

# direct bivariate product over multiplicities, independent of logarithmic derivative
def euler_product(N):
    out=[{}]
    prod={(0,0):1}
    for n in range(1,N+1):
        b=Counter(out[n-1])
        if n==1: b[0]+=1
        for (k,h),v in prod.items():
            if k==n: b[h+1]+=v
        out.append(dict(b))
        for h,v in b.items():
            p={}
            for (j,k),w in prod.items():
                for t in range((N-j)//n+1):
                    key=j+t*n,k+t*h
                    p[key]=p.get(key,0)+w*comb(v+t-1,t)
            prod=p
    return out

# explicit canonical sorted tuple of child shapes; enumerate by total vertices
@lru_cache(None)
def shapes(n):
    if n==1: return ((),)
    alls=tuple(t for i in range(1,n) for t in shapes(i))
    weights=tuple(sz(t) for t in alls)
    def multisets(rem,start):
        if rem==0:
            yield ()
            return
        for j in range(start,len(alls)):
            if weights[j]>rem: break
            for tail in multisets(rem-weights[j],j): yield (alls[j],)+tail
    return tuple(multisets(n-1,0))

@lru_cache(None)
def sz(t): return 1+sum(map(sz,t))

@lru_cache(None)
def br(t): return int(len(t)>=2)+sum(map(br,t))

def compare_shapes(bs):
    B=8
    count=Counter()
    act=Counter()
    total=0
    # n<=2b-1; for complete b<=8 rows enumerate all sizes <=15
    for n in range(1,2*B):
        for t in shapes(n):
            h=br(t)
            b=n-h
            total+=1
            assert b>=1 and h<b
            if b<=B: count[b,h]+=1
            for k in range(b,min(B,n)+1): act[k,h]+=1
    assert count==Counter({(n,h):v for n in range(1,B+1) for h,v in bs[n].items()})
    for k in range(1,B+1):
        for h in range(k):
            assert act[k,h]==sum(bs[b].get(h,0) for b in range(1,k+1) if b+h>=k)
    return total,len(count),len(act)

def log_bounds(y,L=36):
    v=(y-1)/(y+1)
    assert 0<v<1
    s=2*sum(v**(2*i+1)/F(2*i+1) for i in range(L))
    return s,s+2*v**(2*L+1)/F(2*L+1)/(1-v*v)

# log-coordinate derivatives s=log z and t=log u at u=1.
def tails(x,bs,J):
    N=len(bs)-1
    result={}
    for a,b in ((0,0),(1,0),(0,1),(2,0),(1,1),(0,2)):
        d=a+b
        # first aggregate h to keep rational arithmetic narrow
        moments=[sum(v*(n**a)*(h**b) for h,v in bs[n].items()) for n in range(N+1)]
        value=F(0)
        err=F(0)
        for j in range(2,J+1):
            w=x**j
            z=8*w
            assert z<=F(1,2)
            scale=F(j**d,j)
            value+=scale*sum(moments[n]*w**n for n in range(1,N+1))
            err+=scale*F((N+1)**d,5)*z**(N+1)
        err+=F(24,5)*x**(J+1)*(J+1-J*x)/(1-x)**2
        result[a,b]=I(value,value+err)
    return result

class I:
    def __init__(self,l,h=None):
        self.l=F(l); self.h=F(l if h is None else h)
        assert self.l<=self.h
    def __add__(a,b):
        b=b if isinstance(b,I) else I(b)
        return I(a.l+b.l,a.h+b.h)
    __radd__=__add__
    def __neg__(a): return I(-a.h,-a.l)
    def __sub__(a,b): return a+-as_interval(b)
    def __rsub__(a,b): return as_interval(b)+-a
    def __mul__(a,b):
        b=as_interval(b)
        v=(a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h)
        return I(min(v),max(v))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=as_interval(b)
        assert b.l*b.h>0
        return a*I(1/b.h,1/b.l)
    def __rtruediv__(a,b): return as_interval(b)/a
    def __pow__(a,n):
        z=I(1)
        for j in range(n): z=z*a
        return z
def as_interval(b): return b if isinstance(b,I) else I(b)

def intervals(bs):
    l=F('0.206244550340')
    h=F('0.206244550341')
    RL,RH=tails(l,bs,22),tails(h,bs,22)
    def g(x,r):
        D=2-x
        return I(*log_bounds(D))-1/D-r[0,0]
    gl,gh=g(l,RL),g(h,RH)
    assert gl.l>0>gh.h
    R={ab:I(RL[ab].l,RH[ab].h) for ab in RL}
    x=I(l,h)
    D=2-x
    c=1/D+1/(D**2)
    cp= -1/(D**2)-2/(D**3)
    S=-c*x-R[1,0]
    T=c-1-R[0,1]
    slope=-T/S
    numerator=cp*(1-x*slope)**2+c*(1-x*slope**2)-(
        R[2,0]*slope**2+2*R[1,1]*slope+R[0,2])
    var=numerator/S
    mu=-slope
    return gl,gh,mu,var

def digest(bs):
    return sha256(repr([sorted(x.items()) for x in bs]).encode()).hexdigest()

if __name__=='__main__':
    N=30
    bs=logarithmic(N)
    assert bs[:23]==euler_product(22)
    cases,moments,attain=compare_shapes(bs)
    gl,gh,mu,var=intervals(bs)
    assert F('0.55492032380')<mu.l<=mu.h<F('0.55492032382')
    assert F('0.19095215765')<var.l<=var.h<F('0.19095215771')
    def bracket(v): return f'[{float(v.l):.13f},{float(v.h):.13f}]'
    print(f'Logarithmic degrees {N}; independent Euler-product degrees 22; explicit unlabelled shapes {cases}; nonzero bivariate rows {moments}; attainable (k,h) cells {attain}.')
    print('bivariate rows digest',digest(bs))
    print('root signs',f'{float(gl.l):+.5e}',f'{float(gh.h):+.5e}')
    print('mu',bracket(mu),'variance',bracket(var),'vertex mean/k',bracket(1+mu))
