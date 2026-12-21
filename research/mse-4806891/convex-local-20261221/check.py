#!/usr/bin/env python3
"""Exact arithmetic cross-checks for the private midsquare checkpoint."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, isqrt


def isprime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def squares(p):
    return {r*r % p for r in range(p)}


def isstrict_triangle(A, B, C):
    # A,B,C are positive squared lengths. This is 16x area^2 by Heron's identity.
    return min(A, B, C) > 0 and 2*(A*B + B*C + C*A) > A*A + B*B + C*C


def signed_coordinates(A, B, C, D, E):
    # A,B,C,D,E are squares of the five side/diagonal lengths.
    assert A+C == B+D and A+C <= 2*E
    assert 2*E*E - 2*(A+C)*E + (A-B)**2 + (B-C)**2 == 0
    assert isstrict_triangle(A, B, E) and isstrict_triangle(C, D, E)
    x, y = (Q(E+A-B, 2*E), Q(E+B-C, 2*E))
    assert 0 < E and x*x+y*y <= x+y and y not in (0, 1)
    assert tuple(E*((x-i)**2+(y-j)**2) for i,j in [(0,0),(1,0),(1,1),(0,1)]) == (A,B,C,D)
    return x,y


def audit_scope():
    # Entries are (a,b,c,d,e^2), in the order at the original MSE question.
    rows = [(35,101,149,115,16704),(41,181,289,229,49202),
            (221,481,899,791,453042),(299,925,1405,1099,1413122),
            (85,1339,1939,1405,2021184),(845,1513,2525,2191,5269842),
            (1015,1241,2759,2665,4649474),(709,2759,3995,2975,10995282),
            (1681,2381,4889,4589,16250400),(1321,6329,9049,6601,53638400),
            (2509,7081,9901,7361,76921632)]
    failures = []
    for k,(a,b,c,d,E) in enumerate(rows,1):
        assert isqrt(E)**2 < E
        x,y = signed_coordinates(a*a,b*b,c*c,d*d,E)
        if not (0 < x < 1 and 0 < y < 1):
            failures.append(k)
    assert failures == [2,3,7,9]
    assert signed_coordinates(41**2,181**2,289**2,229**2,49202) == (Q(9061,49202),Q(-779,49202))
    A,B,C,D = 101**2,195**2,175**2,2801
    x,y=signed_coordinates(A,B,C,D,148**2)
    assert (148*x,148*y)==(-20,99) and 52**2<D<53**2
    return len(rows), failures


def all_equal_nonzero_classes(p,i):
    sq = squares(p)
    def char(n):
        n %= p
        return 0 if not n else 1 if n in sq else -1
    def vals(t):
        return (t,t+1,t+i,t+1+i)
    def desc(t):
        return {char(v) for v in vals(t)} - {0}
    return {t:desc(t) for t in range(p) if len(desc(t)) == 1}


def direct_points(p,i):
    # Independent formulation: search unnormalized A,h, without characters.
    S = squares(p)
    return {(A*pow(h,-1,p))%p for A,h in product(range(p),range(1,p))
            if all(r%p in S for r in (A,A+h,A+h*i,A+h*(1+i)))}


def hensel_root(a,r,p,n):
    assert r % p and (r*r-a)%p==0
    mod = p
    r %= p
    for _ in range(1,n):
        t = (-(r*r-a)//mod * pow(2*r,-1,p)) % p
        r += t*mod
        mod *= p
        assert (r*r-a)%mod==0
    return r


def finite_lift(p,k,m,digits=7):
    assert p%4==1 and k>=1 and m>=2*k
    i = next(i for i in range(p) if i*i%p==p-1)
    # Choose a nonzero h for the totally square representative (if m>2k,
    # shifts vanish in the post-division residue, so no character test is needed).
    S=squares(p)
    if m==2*k:
        z,cls=next(iter(all_equal_nonzero_classes(p,i).items()))
        h=1 if cls=={1} else next(h for h in range(1,p) if h not in S)
        expected = tuple((h*t)%p for t in (z,z+1,z+i,z+1+i))
    else:
        h=1
        expected=(1,1,1,1)
    L = (-h*pow(2,-1,p)%p)*p**m
    assert L%p**m==0 and L%p**(m+1)!=0
    corners=((0,0),(1,0),(0,1),(1,1))
    j = expected.index(0) if 0 in expected else 0
    eps,eta = corners[j]
    root = (p if not expected[j] else next(t for t in range(1,p) if t*t%p==expected[j]))
    x=1
    y = eta*L+hensel_root(p**(2*k)*root**2-(x-eps*L)**2,i,p,2*k+digits)
    v=[(x-aa*L)**2+(y-bb*L)**2 for aa,bb in corners]
    assert gcd(gcd(x,y),L)==1 and all(t%p**(2*k)==0 for t in v)
    v=[t//p**(2*k) for t in v]
    assert tuple(t%p for t in v)==expected
    out=[]
    for h,t in enumerate(v):
        z=root if h==j else hensel_root(t,next(z for z in range(1,p) if z*z%p==t%p),p,digits)
        assert (z*z-t) % p**digits == 0
        out.append(z)
    assert min((z%p==0 for z in out))==0


def audit_local():
    finite_count=0
    direct_count=0
    for p in range(5,512,4):
        if not isprime(p):
            continue
        sq=squares(p)
        chis=[0]+[(1 if v in sq else -1) for v in range(1,p)]
        for i in range(1,p):
            if i*i%p!=p-1:
                continue
            possible=all_equal_nonzero_classes(p,i)
            assert bool(possible)==(p not in (5,13))
            if p==17:
                assert possible==({6:{-1}} if i==4 else {10:{-1}})
            offsets=(0,1,i,1+i)
            pair_sums=[sum(chis[(z+u)%p]*chis[(z+v)%p] for z in range(p)) for u,v in combinations(offsets,2)]
            assert pair_sums==[-1]*6
            quartic=sum(chis[z%p]*chis[(z+1)%p]*chis[(z+i)%p]*chis[(z+i+1)%p] for z in range(p))
            assert (quartic+1)**2 <= 4*p  # Hasse, checked independently for these finite cases.
            assert 8*len(possible) >= p-6+quartic
            if p <= 61:
                assert direct_points(p,i)==possible.keys()
                direct_count+=1
            finite_count += 1
    tested_lifts=[]
    for p in (5,13,17,29,41,73,137):
        for k in (1,2,3):
            for m in range(2*k+(p in (5,13)),2*k+3):
                finite_lift(p,k,m)
                tested_lifts.append((p,k,m))
    return finite_count,direct_count,len(tested_lifts)


def audit_kite_identities():
    # Rational test values for the algebraic bridge, not witnesses to the hypothesis.
    for s,t in ((Q(a,b),Q(c,d)) for (a,b,c,d) in product(range(1,6),repeat=4)):
        u,v=(s-1/s)/2,(t-1/t)/2
        N=u+v
        U=1/s+1/t
        V=U*(s-t)
        T=U*(U+2*N)
        assert (s+t)**2-4*s*t==(s-t)**2
        assert V*V==T*(T-4)
        X=U+N
        assert T==X*X-N*N
    # Explicit nonzero example merely checks the standard elliptic-to-triangle identity scaling.
    for x in (Q(3,2),Q(5,3),Q(9,5)):
        R=x*x-1
        assert x*x*(x*x-1)*(x*x-2)==R*(R-1)*(R+1)
    return 625


if __name__=='__main__':
    rows,bad=audit_scope()
    print(f'Scope: {rows} original exact squared-diagonal rows, {len(bad)} exterior caps ({bad}); additional e=148 checked.')
    n,e,lifts=audit_local()
    print(f'Local conditions: {n} root/prime pairs checked, {e} independently checked by direct search; {lifts} finite lifts.')
    print(f'Kite algebra: {audit_kite_identities()} rational identity checks.')
