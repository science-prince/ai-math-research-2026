#!/usr/bin/env python3
"""CF bracket, Lambert, theta and nome checks for MO130638."""
from fractions import Fraction as Q
from hashlib import sha256
from math import comb,isqrt
from replay import IV, H_landen, g_i, quad
from replay2 import PI, agm_one, via_riccati

def alphas(j):
    k=j//2
    return Q(2*k+(1 if j%2==0 else 3),8*(k+1))

def cf(z,m,terminal):
    r=Q(terminal)
    for j in reversed(range(2*m)):
        r=1/(1-alphas(j)*z*r)
    return r

def cf_series(m):
    d=2*m-1
    v=[Q(1)]+[Q(0)]*d
    for j in reversed(range(2*m)):
        x=[Q(1)]
        for n in range(1,d+1):
            x.append(alphas(j)*sum(x[k]*v[n-1-k] for k in range(n)))
        v=x
    return v

def sigma(n):
    if n<1: return 0
    return sum(d+n//d if d*d!=n else d for d in range(1,isqrt(n)+1) if n%d==0)

def coefficient(n):
    n0=n
    factor=1
    while n%2==0:
        factor*=2
        n//=2
    y=factor*sigma(n)
    assert y==sigma(n0)-sigma(n0//2 if n0%2==0 else 0)
    return y

def theta_pair(q,n=30):
    tail=2*q**(n*n)/(1-q**(2*n+1))
    aa=1+2*sum(q**(j*j) for j in range(1,n))
    bb=1+2*sum((-1)**j*q**(j*j) for j in range(1,n))
    a,b=IV.bounds(aa,aa+tail).sq(),IV.bounds(bb-tail,bb+tail).sq()
    return a,b

def coefficient_series(q,sign,n=161):
    r=Q(0)
    for j in range(1,n):
        r+=coefficient(j)*(q*sign)**j
    tail=q**n*(n*n/(1-q)+2*n*q/(1-q)**2+q*(1+q)/(1-q)**3)
    return IV.bounds(r-tail,r+tail)

def lambert_direct(q,sign,n=161):
    r=IV.get(0)
    for j in range(1,n):
        r+=j*(q*sign)**j/(1-q**(2*j))
    tail=q**n*(n/(1-q)+q/(1-q)**2)/(1-q*q)
    return r + IV.bounds(-tail,tail)

def minus_log(q,n=128):
    x=(1-q)/(1+q)
    xx=x*x
    r=IV.get(0)
    p=Q(x)
    for j in range(n):
        r+=2*p/(2*j+1)
        p*=xx
    tail=2*p/((2*n+1)*(1-xx))
    return r+IV.bounds(0,tail)

def literal_r4(n):
    a=[0]*(n+1)
    a[0]=1
    for j in range(1,isqrt(n)+1): a[j*j]=2
    b=[1]+[0]*n
    for _ in range(4):
        c=[0]*(n+1)
        for i,ai in enumerate(a):
            if ai:
                for j,bj in enumerate(b[:n+1-i]):
                    c[i+j]+=ai*bj
        b=c
    return b

def main():
    base=[Q(a,16**(j+1)) for j,a in enumerate(via_riccati(95))]
    for j,p in enumerate(cf_series(32)):
        assert p==2*base[j]
    for n in range(1,len(base)):
        assert base[n]+sum((-1)**j*comb(n-1,j-1)*base[j] for j in range(1,n+1))==0

    grids=[Q(0),Q(1,100),Q(1,4),Q(1,2),Q(3,4),Q(9,10),Q(99,100),Q(999,1000),Q(9999,10000),Q(1)]
    h=Q(0)
    old=None
    bracket_count=0
    for m in range(65):
        h+=Q(1,2*m+1)
        e1=cf(Q(1),m,2)-cf(Q(1),m,1)
        assert e1==1/h
        cur=[]
        for z in grids:
            l,u=cf(z,m,1),cf(z,m,2)
            assert 0<=u-l<=z**(2*m)/h
            if z<1:
                val=1+H_landen(g_i(IV.get(z).sqrt()))
                assert val.hit(IV.bounds(l,u))
            cur.append((l,u))
            bracket_count+=1
        if old is not None:
            assert all(l0<=l1<=u1<=u0 for (l0,u0),(l1,u1) in zip(old,cur))
        old=cur
    r4=literal_r4(256)
    half_odd=0
    for n in range(1,257):
        o=n
        v=0
        while o%2==0:
            o//=2; v+=1
        assert r4[n]==8*sigma(o)*(1 if v==0 else 3)
        half_odd+=n%2
    nom=[Q(i,16) for i in range(2,13)]
    logs=[]
    for q in nom:
        a,b=theta_pair(q)
        a2,b2=theta_pair(q*q)
        assert a2.hit((a+b)/2) and b2.hit((a*b).sqrt())
        t=(a-b)/(a+b)
        z=4*t/(1+t).sq()
        z0=1-z
        ratio=agm_one(z0.sqrt())/agm_one(z.sqrt())
        mr=PI*ratio
        mlog=minus_log(q)
        assert mr.hit(mlog)
        u=coefficient_series(q,+1)
        v=coefficient_series(q,-1)
        assert u.hit(lambert_direct(q,+1))
        assert v.hit(lambert_direct(q,-1))
        d=(a.sq()-b.sq())/2
        assert (8*u).hit(d*(1+H_landen(t)))
        assert (-8*v).hit(d*(1-H_landen(t)))
        logs.append((str(q),str(mr.l),str(mr.h)))
    # Direct rational certified limits, independent of roots in bracket construction.
    for a,b in [(Q(5,4),Q(1)),(Q(2),Q(1)),(Q(5,2),Q(3,2)),(Q(7),Q(1)),(Q(1),Q(1,16))]:
        t=(a-b)/(a+b)
        c=(a*a-b*b)/2
        r0=cf(t*t,32,1); r1=cf(t*t,32,2)
        low=a*a-c*(1+t*r1/2)
        high=a*a-c*(1+t*r0/2)
        assert IV.bounds(low,high).hit(quad(a,b))
    print("CF coefficients matched through degree 63; binomial symmetry rows: 95")
    print("Exact bracket comparisons:",bracket_count,"; endpoint harmonic identities: 65")
    print("Literal four-square coefficient counts: 256, odd:",half_odd)
    print("Theta duplication / nome interval matches:",len(nom),"/",len(nom),"; Lambert pairs:",2*len(nom))
    print("Lambert vs original normalized error intervals:",2*len(nom),"; direct rational limit brackets: 5")
    print("Nome transcript SHA256:",sha256(repr(logs).encode()).hexdigest())
    print("PASS")

if __name__=="__main__":
    main()
