#!/usr/bin/env python3
"""Independent exact arithmetic audit; optional floating roots are not proof."""
from fractions import Fraction as F
from math import prod
from collections import Counter

def split_2_loop(n):
    e=0
    while n%2==0:
        n//=2
        e+=1
    return e,n

def first_hit(n):
    xs=[n]; es=[]
    while xs[-1]!=1:
        assert len(xs)<400, n
        d=3*xs[-1]+1
        t=d&-d
        es.append(t.bit_length()-1)
        xs.append(d//t)
    return xs, es

def horner(v,z):
    p=0
    for c in v:
        p=z*p+c
    return p

def audit_quotient(xs,es):
    m=len(es)
    assert m and len(set(xs))==len(xs)
    T=[1]
    for e in es:
        T.append(T[-1]*2**e)
    # This is the OEIS list, deliberately built without writing quotient rows.
    polys=[xs[0]]+T[:m-1]+[T[-2]-T[-1]]
    q=[]; a=0
    for c in polys[:-1]:
        a=c+3*a
        q.append(a)
    assert polys[-1]+3*a==0
    assert q==[t*x for t,x in zip(T[:-1],xs[:-1])]
    assert horner(polys,3)==0
    for z in (-7,-3,0,1,4,11):
        assert horner(polys,z)==(z-3)*horner(q,z)
    # Clear denominators in the sixth-power product.  No floating comparison.
    U=V=1
    for j,x in enumerate(xs[:-2],1):
        U*=(3*x+1); V*=3*x
        assert U**6 <= (2*j+1)*V**6
        assert 3<F(3*x+1,x)<=F(10,3)
        if m>=3: assert F(3*x+1,x)<=F(22,7)
    assert F(U,V)==F(q[-1],q[0]*3**(m-1))
    return m

hist=Counter()
for x in range(3,20002,2):
    xs,es=first_hit(x)
    hist[audit_quotient(xs,es)]+=1
print('stopped traces',sum(hist.values()),'odd steps',sum(m*c for m,c in hist.items()),'max length',max(hist),'; exact synthetic divisions and cross-product bounds agree')

# Check polynomial positivity certificate and ordered-product domination.
cert=0
for y in range(3,576):
    for x in (y,y+1,2*y+17):
        h=1701*x**5+1890*x**4+945*x**3+252*x**2+35*x+2
        assert x*(3*x)**6-(x-2)*(3*x+1)**6 == h
        assert (y-2)*(3*x+1)**6 <= y*(3*x)**6
        cert+=1
print('sixth-power polynomial identities / ordered inequalities',cert)

# Independent search for exponent then reverse by repeatedly stripping 2.
back=[1]
for k in range(1,257):
    y=back[-1]
    powers=[2**e for e in range(4,10) if (pow(2,e,9)*y)%9==4]
    assert len(powers)==1
    t=powers[0]
    assert (t*y-1)%3==0
    x=(t*y-1)//3
    assert x%2==1 and x%3==1 and x>=5*y
    e,v=split_2_loop(3*x+1)
    assert 2**e==t and v==y
    back.append(x)
# Read first-hit paths by the distinct forward valuation routine.
for m in range(1,129):
    xs,es=first_hit(back[m])
    assert xs==back[m::-1]
    audit_quotient(xs,es)
print('geometric inverse witnesses',len(back)-1,'first-hit family polynomial matches',128,'start',[*back[:5]])

c=[F(1)]; d=[F(0)]
for k in range(1,256):
    c.append(c[-1]*F(3*back[k+1],3*back[k+1]+1))
    d.append(c[-2]-c[-1])
    assert d[-1]>0 and d[-1] <= F(1,15*5**k)
for m in (2,3,5,8,16,32,64,128,256):
    assert sum(d[k]*2**k for k in range(1,m)) <= F(2,45)
    assert c[m-1]>=F(59,60)
    # Check the (1-w)Q=A_m-c_{m-1}w^m identity at rational arguments.
    for w in map(F,[-2,-1,0,1,2]):
        Q=sum(c[k]*w**k for k in range(m))
        A=1-sum(d[k]*w**k for k in range(1,m))
        assert (1-w)*Q==A-c[m-1]*w**m
print('clock family coefficient/majorant checks',len(c)-1,'exact identity evals',45)
print('Finite exact checks only; no universal termination or analytic root conclusion inferred from tests.')
