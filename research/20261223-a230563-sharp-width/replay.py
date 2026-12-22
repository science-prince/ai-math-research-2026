#!/usr/bin/env python3
"""Exact replay for balanced three-power width, without floats or external packages."""
from math import comb
from fractions import Fraction as Q
from random import Random
from itertools import combinations_with_replacement, combinations

def e2(x):
    a,b,c=x
    return a*b+a*c+b*c

def e3(x):
    a,b,c=x
    return a*b*c

def diff(A,B,n,t=0):
    return sum((t+b)**n for b in B)-sum((t+a)**n for a in A)

def scaled_diff(A,B,n,t):
    return sum((t.numerator+t.denominator*b)**n for b in B)-sum(
        (t.numerator+t.denominator*a)**n for a in A)

def trim(x):
    while len(x)>1 and not x[-1]:
        x.pop()
    return x

def add(a,b):
    return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
                 for i in range(max(len(a),len(b)))])

def scale(a,c):
    return trim([c*x for x in a])

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return trim(c)

def integral(x):
    return sum(Q(xi,i+1) for i,xi in enumerate(x))

def hpol(A,B,n):
    es=([1],[sum(A),sum(B)-sum(A)],[e2(A),e2(B)-e2(A)],[e3(A),e3(B)-e3(A)])
    out=[[1]]
    for r in range(1,n+1):
        v=[0]
        for j in range(1,min(3,r)+1):
            v=add(v,scale(mul(es[j],out[r-j]),(-1)**(j+1)))
        out.append(v)
    return out

def hconcrete(A,r):
    return sum(A[0]**i*A[1]**j*A[2]**(r-i-j) for i in range(r+1) for j in range(r-i+1))

rng=Random(427576)
coef_audits=shift_audits=0
for _ in range(2100):
    A = sorted(rng.randrange(0,37) for i in range(3))
    S = sum(A)
    u=rng.randrange(S+1); v=rng.randrange(S-u+1)
    B=sorted([u,v,S-u-v])
    t0=rng.randrange(1,44); n=rng.randrange(3,26)
    H=hpol([a+t0 for a in A],[b+t0 for b in B],n-2)
    d = e2(B)-e2(A)
    q = e3(B)-e3(A)
    assert diff(A,B,n,t0)==n*(-d*integral(H[n-2]) + (q+t0*d)*integral(H[n-3]))
    coef_audits+=1
    r=rng.randrange(0,13)
    assert hconcrete([a+t0 for a in A],r)==sum(
        comb(r+2,j+2)*t0**(r-j)*hconcrete(A,j) for j in range(r+1))
    h1=hconcrete([a+t0 for a in A],r+1); h0=hconcrete([a+t0 for a in A],r)
    assert 3*(r+1)*h1 >= (r+3)*(S+3*t0)*h0
    if r and A[0]!=A[-1]:
        assert 3*(r+1)*h1 > (r+3)*(S+3*t0)*h0
    shift_audits+=1
print("Exact coefficient-interpolation integrals:",coef_audits,
      "; independent h-shift/ratio fixtures:",shift_audits)

def profiles(W):
    # Direct four-variable enumeration with the remaining two coordinates
    # set by the endpoints and equal first moments.
    for s in range(2,W):
        for u in range(1,s//2+1):
            v=s-u
            for y in range(v+1, (W+s)//2+1):
                z=W+s-y
                if z>=W:
                    continue
                yield s,(0,y,z),(u,v,W)

def ofloor(a,b):
    return (a-1)//b # largest integer strictly smaller than a/b

gapchecks=first_profiles=profiles_swept=checked_int=0
integer_hits=[]
for W in range(4,81):
    for s,A,B in profiles(W):
        u,v,_=B; _,y,z=A
        d=e2(B)-e2(A)
        if d<=0:
            continue
        e=e3(B)
        assert d<=u*v and 4*d<=W*W
        assert (u-v)**2==s*s-4*u*v
        assert (z-y)**2==(W-s)**2+4*d-4*u*v
        assert 16*W*e <= (W*W+4*d)**2
        gapchecks+=1
        for n in (7,15,31):
            # Upper bound on the minimum absolute value (not on W).
            # T0 = (n-2)e/(2d) - n(W+s)/6 = num/den.
            num=3*(n-2)*e-n*d*(W+s); den=6*d
            universal_scaled=3*(n-2)*W**4-48*d*W*W+16*(n-6)*d*d
            if num>0:
                assert 96*d*W*num <= universal_scaled*den
            best_scaled=3*(n-2)*W**4-48*W*W+16*(n-6)
            assert universal_scaled<=best_scaled*d
            if W%4==0 and W>=16 and n<=W:
                m=W//4
                if d==1:
                    assert s%2==0
                if d==1 and s==W//2:
                    assert A==(0,3*m-1,3*m+1) and B==(m,m,4*m)
                else:
                    Gscaled=3*(n-2)*W*(W-4)+4*n
                    famTscaled=12*(2*(n-2)*m**3-n*m)
                    assert 12*num <= (famTscaled-Gscaled)*den
        if W<=29:
            profiles_swept+=1
            for n in (7,8,9,10,11,12,13,14,15,16,17,18,19,20,25):
                # The upper and lower rational boundaries enclose all roots.
                lo=max(1,-(-((n-2)*e-n*W*d)//(2*d)))
                hi=ofloor(3*(n-2)*e-n*d*(W+s),6*d)
                for T in range(lo,hi+1):
                    checked_int+=1
                    if diff(A,B,n,T)==0:
                        integer_hits.append((n,T,A,B))
    if W<=20:
        # Reconstruct pairs another way, with no interlacer filter.
        # At common first and second moments the generated sets disagree
        # in positive cubic moment unless they coincide.
        lookup={}
        for A in combinations_with_replacement(range(W+1),3):
            key=sum(A),sum(a*a for a in A)
            if key in lookup:
                for B in lookup[key]:
                    assert sum(a**3 for a in A)!=sum(b**3 for b in B)
                    first_profiles+=1
            lookup.setdefault(key,[]).append(A)
assert not integer_hits
print("Positive-d integer offset profiles through width 80:",gapchecks)
print("Equal first/second moment shape pairs via separate enumeration:",first_profiles)
print("Small-width full root intervals (width <=29, 15 exponents):",
      profiles_swept,"profiles,",checked_int,"integer tests,",len(integer_hits),"collisions")

fam_checks=0
for m in range(4,60):
    A=(0,3*m-1,3*m+1); B=(m,m,4*m)
    for n in range(7,4*m+1):
        t=2*(n-2)*m**3-n*m
        assert diff(A,B,n,t-1)>0>diff(A,B,n,t)
        fam_checks+=1
print("Exact family adjacent integer signs n <=4m:",fam_checks)
rot_checks=0
for m in (16,32,63,128,256,1024):
    A=(0,3*m-1,3*m+1); B=(m,m,4*m)
    for n in (7,8,13,25,56,121):
        t=2*(n-2)*m**3-n*m
        guess=Q(t)-Q(n*(n-3),8*(n-2)*m)
        delta=Q(n*n,m**3)
        assert scaled_diff(A,B,n,guess-delta)>0>scaled_diff(A,B,n,guess+delta)
        rot_checks+=1
print("Independent exact rational asymptotic-center brackets:",rot_checks)
print("All checks passed.")
