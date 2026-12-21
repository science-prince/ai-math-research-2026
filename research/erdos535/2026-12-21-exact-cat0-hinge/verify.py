#!/usr/bin/env python3
"""All comparisons use exact integers/Fraction. No CAT(0) embedding asserted by code."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations
from math import gcd

# The tuple convention is (p,q,r,s,a,b), in cycle 0,1,2,3.
EDGES = ((0,1),(1,2),(2,3),(0,3),(0,2),(1,3))
MATCH = ((0,2),(1,3),(4,5))
TRI = ((0,1,4),(1,2,5),(2,3,4),(3,0,5))
RELABEL = [tuple(EDGES.index(tuple(sorted((r[i],r[j])))) for i,j in EDGES)
           for r in permutations(range(4))]
ORD = list(permutations(range(3)))
def reorders(e):
    return {tuple(e[i] for i in r) for r in RELABEL}

def earlier(e):
    if any(2*max(e[i],e[j],e[k]) >= e[i]+e[j]+e[k] for i,j,k in TRI):
        return False
    q = [e[i]**2+e[j]**2 for i,j in MATCH]
    r = [e[i]*e[j] for i,j in MATCH]
    return all(q[i]<q[j]+2*r[k] and r[i]<r[j]+r[k] for i,j,k in ORD)

def midpoint(e):
    p,q,r,s,a,b=e
    U=2*(p*p+q*q)-a*a; V=2*(s*s+r*r)-a*a
    assert U>0 and V>0
    return max(0,4*b*b-U-V)**2<=4*U*V

def sign(x):
    return (x>0)-(x<0)

def radical_sum_sign(v,h,u,k):
    # Sign of v sqrt(h) + u sqrt(k), h,k > 0.
    assert h>0 and k>0
    if v==0: return sign(u)
    if u==0 or sign(v)==sign(u): return sign(v)
    return sign(v)*sign(v*v*h-u*u*k)

def violates_diagonal_envelope(e):
    p,q,r,s,a,b=e
    u=a*a+p*p-q*q; v=a*a+s*s-r*r
    H=4*a*a*p*p-u*u; K=4*a*a*s*s-v*v
    assert H>0 and K>0
    # The straight crossing is internal exactly when both signs are positive.
    # Otherwise the sharp bound is an endpoint path length, already tested.
    if (radical_sum_sign(u,K,v,H)<=0 or
        radical_sum_sign(2*a*a-u,K,2*a*a-v,H)<=0): return False
    diff=(2*a*b)**2-(u-v)**2-H-K
    return diff>0 and diff*diff>4*H*K

def weighted(e,t,l):
    p,q,r,s,a,b=e
    return (t*(1-t)*a*a+l*(1-l)*b*b,
            (1-t)*((1-l)*p*p+l*s*s)+t*((1-l)*q*q+l*r*r))

def scan(maximum):
    # Vertex permutations act as all permutations of the three opposite
    # matchings; the kernel (Klein four) flips exactly the even subsets of
    # their orientations. Two orientations therefore cover every orbit.
    opts=list(combinations_with_replacement(range(1,maximum+1),2))
    old, mids, bad_old, bad_mids=map(lambda _:set(),range(4))
    for (p,r),(q,s),(a,b) in combinations_with_replacement(opts,3):
        for flip in range(2 if p!=r and q!=s and a!=b else 1):
            e=(p,q,r,s,(b if flip else a),(a if flip else b))
            if gcd(*e)!=1 or not earlier(e): continue
            rr=reorders(e); can=min(rr)
            if can in old: continue
            old.add(can)
            fm=all(midpoint(x) for x in rr)
            bad=any(violates_diagonal_envelope(x) for x in rr)
            if fm: mids.add(can)
            if bad: bad_old.add(can)
            if bad and fm: bad_mids.add(can)
    counts=[Counter(map(max,A)) for A in (old,mids,bad_old,bad_mids)]
    return {m:tuple(c[m] for c in counts) for m in range(1,maximum+1)},bad_mids

if __name__=="__main__":
    e=(2,4,7,8,5,9)
    rr=reorders(e)
    assert earlier(e) and all(midpoint(x) for x in rr) and violates_diagonal_envelope(e)
    A,B=weighted(e,Q(1,3),Q(1,5))
    assert (A,B,A-B)==(Q(4166,225),Q(91,5),Q(71,225))
    print("fixture",e, "all bases pass midpoint; weighted:",A,">",B,"by",A-B)

    hist, cases=scan(12)
    assert min(map(max,cases))==9
    assert {u for u in cases if max(u)==9}=={min(rr),min(reorders((3,4,7,7,5,9)))}
    assert [hist[m][3] for m in range(1,13)]==[0]*8+[2,6,13,19]
    print("primitive isomorphism classes by maximum:")
    print("columns: earlier tests; additionally all midpoints; earlier excluded by hinge; additionally midpoint exclusions")
    print(hist)
    print("minimum cases among midpoint survivors:",sorted(u for u in cases if max(u)==9))

    a,p,q=7,15,20
    u=Q(a*a+p*p-q*q,2*a)
    H=p*p-u*u
    assert (u,H)==(-9,144) and (2*12,2*p,p+q-a)==(24,30,28)
    for b in range(29,31):
        assert a+b>p+q and b>24 and b<=30
    print("kite: u=-9, h=12; Hilbert b<=24, CAT(0) b<=30, non-tree iff b>28")
