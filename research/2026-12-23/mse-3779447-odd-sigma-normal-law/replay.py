#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, isqrt, prod

def primes_at_most(n):
    tab = bytearray(b"\1")*(n+1)
    tab[:2] = b"\0\0"
    for p in range(2,isqrt(n)+1):
        if tab[p]:
            tab[p*p:n+1:p] = b"\0"*(((n-p*p)//p)+1)
    return tuple(p for p in range(2,n+1) if tab[p])

def sigma_by_pairs(n):
    s=0
    for d in range(1,isqrt(n)+1):
        q,r=divmod(n,d)
        if not r:
            s += d if q==d else d+q
    return s

def geometric(p,n): return sum(p**j for j in range(n))
def vp(p,n):
    v=0
    while n%p==0:
        n//=p
        v+=1
    return v

# Complete small-root profiles. Witnesses chosen only from these bounded bins.
pp=primes_at_most(509)
roots=0
for q in pp:
    rr=[a for a in range(q) if (a*a+a+1)%q==0]
    assert len(rr)==(1 if q==3 else 2 if q%3==1 else 0)
    for a in rr:
        assert a*a+a+1>=q and pow(a,3,q)==1
        assert (a==1)==(q==3)
    roots+=q
print("complete residue tests",roots,"prime moduli",len(pp))

# Finite Laurent/prime-power identities without inferred asymptotics.
local=fermat=orders=0
for p in pp[1:]:
    for e in range(1,23):
        t=p**e
        a=geometric(p,2*e+1)
        e1=geometric(p,e+1)
        r=F(a,t*e1)
        assert 1<r<=1+F(1,p*(p+1))
        assert r==1+F(t-1,t*(p*t-1))
        assert t*(p*t-1)-p*(p+1)*(t-1)==(t-p)*(p*t-p-1)
        assert r<F(p*p,p*p-1)
        local+=1
        for q in [3,5,17,257]:
            assert vp(q,a)==(vp(q,2*e+1) if p%q==1 else 0)
            fermat+=1
        for q in [3,5,7,11,13,17,19,23,29,31,37]:
            if a%q==0 and p%q!=1:
                d=next(k for k in range(1,q) if pow(p%q,k,q)==1)
                assert d>1 and d%2==1 and (2*e+1)%d==0
                orders+=1
for k in range(180):
    h=geometric(3,2*k+1)
    assert h%3==1 and h%7!=0
print("local ratios",local,"Fermat-prime tests",fermat,"nontrivial order witnesses",orders,
      "base-three odd-length tests",180)

# Independent divisor-pair sums versus the prime-power product from an
# explicit bounded table on x. No search for prime factors of large inputs.
N=8191
px=primes_at_most(N)
sig1=[1]*(N+1); sig2=[1]*(N+1); B=[1]*(N+1); core=[1]*(N+1)
for p in px[1:]:
    e=1; z=p
    while z<=N:
        h1=geometric(p,e+1); h2=geometric(p,2*e+1)
        for x in range(z,N+1,2*z):
            if x%(z*p):
                sig1[x]*=h1
                sig2[x]*=h2
                if e==1: core[x]*=p
                else: B[x]*=z
        z*=p
        e+=1
ncheck=bridge=low_support=0
small_p=primes_at_most(isqrt(max(sig2)))
def q2part_by_denominator(n):
    # Bounded relevant prime valuations; one remaining cofactor if any.
    z=n
    ctl=1
    for q in small_p:
        if q*q>z: break
        a=1
        while z%q==0:
            z//=q; a*=q
        if q%3==2: ctl*=a
    if z%3==2: ctl*=z
    return ctl
for x in range(1,N+1,2):
    y=sig2[x]
    assert x==core[x]*B[x] and gcd(core[x],B[x])==1
    assert sig1[x]==sigma_by_pairs(x)
    assert y==sigma_by_pairs(x*x)
    assert F(y,x*sig1[x])<F(65,54)
    if x%3: assert F(y,x*sig1[x])<F(10,9)
    assert (x>1)==(y>x*sig1[x])
    z=sigma_by_pairs(B[x]*B[x])
    assert y%z==0
    cp=q2part_by_denominator(y)
    assert cp==q2part_by_denominator(z)
    assert sigma_by_pairs(y) == sigma_by_pairs(cp)*sigma_by_pairs(y//cp)
    bridge+=1
    assert y%2==1
    assert sigma_by_pairs(y)!=2*x*sig1[x]
    if y>1:
        # Audit the finite excluded-support projection: no value in each family
        # can satisfy the equation. Full arbitrary-prime argument is on paper.
        v=y
        for p in [3,5]:
            while v%p==0: v//=p
        assert v>1
        v=y
        for p in [3,7]:
            while v%p==0: v//=p
        if v==1:
            assert x%3 and F(sigma_by_pairs(y),y)<F(9,5)
            low_support+=1
    ncheck+=1
ys=(9516,380640)
for n in ys:
    assert sigma_by_pairs(sigma_by_pairs(n*n))==2*n*sigma_by_pairs(n) and n%2==0
print("bounded odd sigma fixtures",ncheck,"class-two decomposition",bridge,
      "3/7-only non-solutions",low_support,"historic even controls",ys)

# CRT product: follow independent literal residue enumeration, including
# exclusion of zero residues from the prime-class model.
Q=(7,13,19,31)
crt=vol=0
for k in range(5):
    for S in combinations(Q,k):
        m=prod(S)
        tot=sum(gcd(a,m)==1 for a in range(m))
        kept=sum(gcd(a,m)==1 and all((a*a+a+1)%q for q in S) for a in range(m))
        assert tot==prod(q-1 for q in S)
        assert kept==prod(q-3 for q in S)
        assert F(kept,tot)<=prod((F(q,q+1)**2 for q in S),start=F(1))
        crt+=1; vol+=m
print("CRT subsets",crt,"literal residues",vol)

vpchecks=joint=0
for p,q in combinations((3,5,7,11,13),2):
    m=p*p*q*q
    a=b=c=0
    for j in range(m):
        k=2*j+1
        u=(k%p==0 and k%(p*p)!=0)
        v=(k%q==0 and k%(q*q)!=0)
        a+=u; b+=v; c+=(u and v)
    assert F(a,m)==F(p-1,p*p)
    assert F(b,m)==F(q-1,q*q)
    assert F(c,m)==F(a,m)*F(b,m)
    vpchecks+=m; joint+=1
for p in pp[1:]:
    for k in range(2,20):
        assert (1-F(1,p))*sum((F(1,p)**j for j in range(2,k+1)),F(0))+F(1,p)**(k+1)==F(1,p*p)
print("exact-one pair CRT fixtures",joint,"odd residues",vpchecks,
      "powerful-tail identities",len(pp[1:])*18)
assert sigma_by_pairs(9*9)==121 and F(sigma_by_pairs(121),121)==F(133,121)
assert ((1-F(1,3))*F(1,9))/(1-F(1,9))==F(1,12)
print("example class-two multiplier",F(133,121),"powerful mass ratio",F(1,12))
