#!/usr/bin/env python3
"""Exact coefficient and CDF/moment replay for MO130638, v2."""
from fractions import Fraction as Q
from hashlib import sha256
from math import comb
from decimal import Decimal
from replay import IV, h_series

def via_ratio(n):
    c=[comb(2*j,j) for j in range(n+2)]
    k=[x*x for x in c]
    b=[]
    for j in range(n+1):
        b.append(4*c[j]*c[j+1]-sum(k[i]*b[j-i] for i in range(1,j+1)))
    return b

def via_riccati(n):
    b=[8]
    for j in range(1,n+1):
        v=32*(j-1)*b[-1]+sum(b[i]*b[j-1-i] for i in range(j))
        q,r=divmod(v,2*(j+1))
        assert r==0 and q>0
        b.append(q)
    return b

def atan_small(x):
    assert -Q(1,2) <= x.l and x.h <= Q(1,2)
    xx=x.sq()
    s=IV.get(0)
    for j in reversed(range(60)):
        s=s*xx+Q((-1)**j,2*j+1)
    s=s*x
    eps=Q(1,1<<121)/121
    return s+IV.bounds(-eps,eps)

PI=16*atan_small(IV.get(Q(1,5)))-4*atan_small(IV.get(Q(1,239)))

def atan_point(x):
    assert x>=0
    if x>1:
        return PI/2-atan_point(1/x)
    if x<=Q(1,2):
        return atan_small(IV.get(x))
    return PI/4+atan_small(IV.get((x-1)/(x+1)))

def atan_i(x):
    return IV.bounds(atan_point(x.l).l,atan_point(x.h).h)

def agm_one(b):
    a=IV.get(1)
    for _ in range(13):
        a,b=(a+b)/2,(a*b).sqrt()
    return IV.bounds(b.l,a.h)

def mix_cdf(u):
    if u==0 or u==1: return IV.get(u)
    a=agm_one(IV.get(u).sqrt())
    b=agm_one(IV.get(1-u).sqrt())
    return (2*atan_i(a/b))/PI

def moment_boxes(m,ns):
    ends=[Q(j,m) for j in range(m+1)]
    fs=[mix_cdf(u) for u in ends]
    assert all((fs[j]+fs[m-j]).hit(1) for j in range(m+1))
    by_mass=[f1-f0 for f0,f1 in zip(fs,fs[1:])]
    assert all(x.l>0 for x in by_mass)
    for n in ns:
        lo=hi=Q(0)
        fun=lambda u: (1-u)*u**n
        peak=Q(n,n+1)
        for u,v,dm in zip(ends,ends[1:],by_mass):
            lo+=dm.l*min(fun(u),fun(v))
            hi+=dm.h*fun(min(v,max(u,peak)))
        yield IV.bounds(lo,hi)

def main():
    nmax=640
    b=via_ratio(nmax)
    assert b==via_riccati(nmax)
    assert b[:7]==[8,16,128,1312,15104,186112,2398208]
    p=[Q(a,16**(n+1)) for n,a in enumerate(b)]
    h=h_series(127)
    assert all(p[n]==h[2*n+1] for n in range(64))
    assert all(p[n+1]<p[n] for n in range(nmax))
    assert all(p[n+1]**2<p[n]*p[n+2] for n in range(nmax-1))
    diff=p[:]
    checks=0
    for _ in range(24):
        checks+=len(diff)
        assert min(diff)>0
        diff=[x-y for x,y in zip(diff,diff[1:])]
    ns=list(range(25))+[32,48,63,127,255,511,640]
    intervals=list(moment_boxes(320,ns))
    for n,i in zip(ns,intervals):
        assert i.hit(p[n])
    h=sha256()
    for bn in b:
        h.update(bn.to_bytes((bn.bit_length()+7)//8,"big")+b"\n")
    print("Positive Riccati and hypergeometric quotient agree through index",nmax)
    print("Exact independent composition coefficients:",64)
    print("Strict log-convexity:",nmax-1,"; decreasing-finite-difference checks:",checks)
    print("Symmetric CDF comparisons:",321,"; CDF interval moment checks:", len(intervals))
    print("First exact odd coefficients:",",".join(map(str,p[:8])))
    print("Coefficient digest:",h.hexdigest())
    print("p_(1281):", format(Decimal(p[nmax].numerator)/Decimal(p[nmax].denominator),".14g"))
    print("PASS")

if __name__=="__main__":
    main()
