#!/usr/bin/env python3
"""Exact finite tests for the two mechanisms in PROOF.md (not a proof of the Fourier estimates)."""
from itertools import product
from bisect import bisect_left
from fractions import Fraction
from math import isqrt
import random

def prime(p):
    return p >= 2 and all(p%d for d in range(2,isqrt(p)+1))

def centered(x,p):
    x %= p
    return x - p if 2*x > p else x

def atom(x,p,bs,cutss):
    vals = [centered(b*x,p) for b in bs]
    iseq = lambda c, i, v: i < len(c) and c[i] == v
    return tuple(2*i+iseq(cs,i,v) for cs,v in zip(cutss,vals)
                 for i in [bisect_left(cs,v)])

def geom_fixture(p,bs,cutss):
    r,B = len(bs),sum(map(len,cutss))
    Q = 24*12**B
    Q2 = 16*r*Q**r
    assert prime(p) and p >= max(64,8*r*Q**r)
    bs1 = [d for d in range(p) if all(abs(centered(b*d,p))*Q < p for b in bs)]
    bs2 = [h for h in range(p) if all(abs(centered(b*h,p))*Q2 < p for b in bs)]
    assert len(bs1)*Q**r >= p and len(bs2)*Q2**r >= p
    survivors = [d for d in bs1 if all(abs(centered(b*d,p))*Q2 > p for b in bs)]
    assert 4*len(survivors)*Q**r >= 3*p
    out = set()
    for d in survivors:
        es = [centered(b*d,p) for b in bs]
        s = None
        for i in range(B+1):
            if not any(min(e,11*e)*12**i <= c <= max(e,11*e)*12**i
                       for e,cs in zip(es,cutss) for c in cs):
                s = i
                break
        assert s is not None
        for h in bs2:
            D = 12**s*d
            x,y,z = (2*D+h)%p, (10*D-h)%p, (4*D)%p
            assert 0 not in (x,y,z) and len({x,y,z}) == 3 and (x+y-3*z)%p==0
            assert atom(x,p,bs,cutss) == atom(y,p,bs,cutss) == atom(z,p,bs,cutss)
            out.add((x,y,z))
    assert len(out)*(B+1) >= len(survivors)*len(bs2)
    print("geometry",p,bs,cutss,"survivors",len(survivors),"perturbations",len(bs2),"triples",len(out))

def fourier_fixture(p,m,bs,cutss,which):
    assert prime(p) and (p-1)%m==0
    # For this exact algebra-identity test only, realize a p-th root in a small auxiliary field.
    q = next(k*p+1 for k in range(2,1000) if prime(k*p+1))
    rho = next(a for t in range(2,q) if (a:=pow(t,(q-1)//p,q))!=1)
    P = [pow(rho,j,q) for j in range(p)]
    assert len(set(P))==p and sum(P)%q==0
    F = [int(atom(t,p,bs,cutss)==which) for t in range(p)]
    ip=pow(p,-1,q)
    i3=pow(3,-1,p)
    H={pow(t,m,p) for t in range(1,p)}
    assert len(H)==(p-1)//m
    R={u for u in range(p) if 3*u%p in H and 3*(1-u)%p in H and u not in {i3,2*i3%p,pow(2,-1,p)}}
    assert len(R)+3 >= sum(3*u%p in H and 3*(1-u)%p in H for u in range(p))
    f=[ip*sum(P[-a*t%p] for t in range(p) if F[t])%q for a in range(p)]
    W = [[sum(f[(s-j)*i3%p]*f[(t-j)*i3%p]*f[j] for j in range(p)) % q
          for t in range(p)] for s in range(p)]
    nbase = sum(F[3*u%p]*F[3*v%p]*F[(u+v)%p] for u,v in product(range(p),repeat=2))
    assert W[0][0] == nbase*ip**2 % q
    aliases = W[0][0] != f[0]**3%q
    ncos=0
    unseen=set(range(1,p))
    while unseen:
        g=min(unseen)
        C={g*h%p for h in H}
        unseen-=C
        T=[sum(P[v*z%p] for z in C)%q for v in range(p)]
        Smatrix = [[sum(T[(s*u + t*(1-u))%p] for u in R)%q for t in range(p)] for s in range(p)]
        assert Smatrix[0][0] == len(R)*len(C)%q
        for s,t in product(range(p),repeat=2):
            if (s,t)!=(0,0):
                assert sum((s*u+t*(1-u))%p==0 for u in R)<=1
        direct=sum(1 for x,y in product(C,repeat=2) if (z:=(x+y)*i3%p) in C
                   and len({x,y,z})==3 and F[x] and F[y] and F[z])
        by_ray=sum(F[3*u*z%p]*F[3*(1-u)*z%p]*F[z] for u in R for z in C)
        assert direct==by_ray
        assert direct%q==sum(W[s][t]*Smatrix[s][t] for s,t in product(range(p),repeat=2))%q
        ncos+=1
    print("Fourier projection",p,m,bs,"atom",which,"all count",nbase,"aliases matter",aliases,"cosets",ncos)
    return int(aliases)

if __name__ == '__main__':
    geom_fixture(1000003,(9,),((Fraction(-41,2),Fraction(23)),))
    geom_fixture(100003,(1,2),((),()))
    geom_fixture(65537,(8,),((Fraction(-11),Fraction(11)),))
    rng=random.Random(21032)
    aliased=0
    for p in (19,29,31,41,43,53,59):
        for m in (1,2,3,4,6):
            if (p-1)%m: continue
            b=rng.randint(1,p-1)
            b1=rng.randint(1,p-1)
            cs=((Fraction(-p,5),Fraction(p,4)),(Fraction(0),))
            bs=(b,b1)
            keys = [atom(t,p,bs,cs) for t in range(p)]
            most = max(set(keys),key=lambda f:(keys.count(f),f))
            aliased+=fourier_fixture(p,m,bs,cs,most)
    assert aliased>=8
