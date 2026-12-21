#!/usr/bin/env python3
"""Independent arithmetic interpretation and coverage count; no optimized solver."""
from fractions import Fraction
from math import comb
from generate import anchors, slope

def first(r,s):
    return s+(slope(s)*s*(r-1)+999)//1000

def last(r,s):
    return s+(3*s*(r-1)-1)//2

total=covered=rankpairs=gate_checks=0
tail_checks=0
for s in range(40,300):
    data=anchors(s)
    for lo,hi,_ in data:
        for p in (lo,) if hi is None else (lo,hi):
            # Test the endpoint at the actual target threshold, not the rounded-down anchor.
            y=(slope(s)*s*p+999)//1000-1
            left=Fraction(comb(y,s),comb(y-p,s))
            right=Fraction((2*p+1)*s+p,p*(s+1))
            assert left<=right,(s,p)
            tail_checks+=1
        if hi is None:
            p=10**8 + lo
            y=(slope(s)*s*p+999)//1000-1
            assert Fraction(comb(y,s),comb(y-p,s))<=Fraction((2*p+1)*s+p,p*(s+1))
            tail_checks+=1
    for r in range(5,65):
        rankpairs+=1
        lo=r*(s+1)+1
        h=last(r,s)
        z=first(r,s)
        assert lo<=z< h
        assert 1000*(z-1)<1000*s+slope(s)*s*(r-1)<=1000*z
        assert 2*h < 2*s+3*(r-1)*s <=2*(h+1)
        v=z-s-1
        for p in (2,r-1):
            y=v-(r-1-p)*(s+1)
            assert p*(s+1)*comb(y,p)<=((2*p+1)*s+p)*comb(y-s,p)
            gate_checks+=1
        covered+=h-z+1
        total+=h-lo+1

assert [(first(r,s),last(r,s)) for r,s in ((5,40),(5,299),(10,299))]==[(278,279),(2033,2092),(4199,4335)]
assert comb(223,5)-comb(183,5)<comb(204,5)<comb(224,5)-comb(184,5)
assert 4*41*comb(183,4)==7414914780>6079413340==364*comb(143,4)
print(f"{rankpairs:,} (r,k) pairs for 5≤r≤64; {covered:,} covered / {total:,} H2 parameter triples ({covered/total:.2%}), counted by integer interval lengths")
print(f"{gate_checks:,} direct binomial coefficient gate checks; {tail_checks:,} exact rational interval endpoint/large-tail checks")
print("Verified sample crossing: (r,k,n)=(5,41,224); numerical bucket gate is false, not an EMC counterexample.")
