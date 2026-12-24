#!/usr/bin/env python3
"""Independent exact finite fixtures. They do not verify the analytic inputs."""
from fractions import Fraction as F
from math import isqrt, prod
from random import Random

def integer_power_floor(z, a, b):
    """Exact floor of (z/4)^(a/b), plus equality flag."""
    target, den = z**a, 4**a
    lo, hi = 0, 1
    while hi**b*den <= target:
        hi *= 2
    while hi-lo > 1:
        m = (lo+hi)//2
        if m**b*den <= target:
            lo = m
        else:
            hi = m
    assert lo**b*den <= target < (lo+1)**b*den
    return lo, lo**b*den == target

def prime(n):
    return n >= 2 and all(n%d for d in range(2, isqrt(n)+1))

parent_cases, candidate_tests, prime_children, crosses = 0, 0, 0, 0
for a,b in ((6,5),(1221,1000),(7,5),(3,2),(2,1)):
    for p in tuple(range(29,151)) + (503,1009,2017):
        u,ueq=integer_power_floor(4*p+1,a,b)
        v,veq=integer_power_floor(4*p+3,a,b)
        lo,hi=u+2+(not ueq), v-2
        found = []
        for q in range(u-2,v+4):
            # An independent cross-multiplication of both real inequalities.
            witness = ((q-2)**b*4**a >= (4*p+1)**a and
                       (q+2)**b*4**a <= (4*p+3)**a)
            assert witness == (lo <= q <= hi)
            # Strict containment holds for every retained child; no zero-width case.
            strict = (4*q+1)**b * 4**a > (4*p+1)**a * 4**b and (
                      (4*q+3)**b * 4**a < (4*p+3)**a * 4**b)
            if witness:
                assert strict
                if prime(q): found.append(q)
            elif not strict:
                crosses += 1
            candidate_tests += 1
        assert found == [q for q in range(lo,hi+1) if prime(q)]
        parent_cases += 1
        prime_children += len(found)
print("power-window parents",parent_cases,"integer candidate comparisons",candidate_tests,
      "retained prime children",prime_children,"crossing examples",crosses)

rng = Random(60699)
starts_total = counted_pairs = prime_like_points = 0
for _ in range(2048):
    u, L = rng.randrange(0,1000), rng.randrange(12,90)
    hs = {x:rng.randrange(1,L//4+1) for x in range(u+L//4,u+L//2+1)}
    pts = [q for q in range(u,u+L+1) if rng.randrange(3)==0]
    assert all(u<=x<x+h<=u+L for x,h in hs.items())
    per_start = {x:sum(x<q<=x+h for q in pts) for x,h in hs.items()}
    per_point = [sum(x<q<=x+h for x,h in hs.items()) for q in pts]
    M=max(hs.values())
    assert max(per_point,default=0)<=M
    S=sum(per_start.values())
    assert S==sum(per_point) and S<=M*len(pts)
    good=[v for v in per_start.values() if v>=2]
    assert 2*len(good)<=S
    starts_total += len(hs)
    counted_pairs += S
    prime_like_points += len(pts)
print("integer Fubini fixtures 2048 starts",starts_total,"point incidences",counted_pairs,
      "point atoms",prime_like_points)

def w(I): return I[1]-I[0]
def overlap(I,J): return max(F(0),min(I[1],J[1])-max(I[0],J[0]))
def partition(I,rng):
    edges = sorted(set([0,16]+rng.sample(range(1,16),rng.randrange(2,6))))
    slots = sorted(rng.sample(range(len(edges)-1),rng.randrange(1,len(edges))))
    return [(I[0]+w(I)*F(edges[j],16),I[0]+w(I)*F(edges[j+1],16)) for j in slots]

node_total=killed_nodes=path_products=budget_checks=local_checks=0
for seed in range(768):
    rng=Random(6069900+seed)
    roots=[(F(0),F(1,5)),(F(2,5),F(7,10)),(F(4,5),F(1))]
    layers=[{I:w(I) for I in roots}]
    tree=[]
    m0=sum(layers[0].values())
    killed_total=F(0)
    budget_total=F(0)
    for n in range(5):
        next_layer={}
        transitions={}
        dnow=16**n
        old=layers[-1]
        loss=bad_width=F(0)
        for I,m in old.items():
            assert m<=dnow*w(I)
            node_total+=1
            if rng.randrange(7)==0:
                transitions[I]=[]
                loss+=m
                bad_width+=w(I)
                killed_nodes+=1
                continue
            children=partition(I,rng)
            transitions[I]=children
            sw=sum(map(w,children))
            assert sw>=w(I)/16
            assert all(I[0]<=a<b<=I[1] for a,b in children)
            assert all(x[1]<=y[0] for x,y in zip(children,children[1:]))
            for J in children:
                assert J not in next_layer
                next_layer[J]=m*w(J)/sw
                assert next_layer[J]<=16*dnow*w(J)
            assert sum(next_layer[J] for J in children)==m
        killed_total+=loss
        budget_total+=dnow*bad_width
        assert loss<=dnow*bad_width
        assert sum(next_layer.values())==m0-killed_total
        assert sum(next_layer.values())>=m0-budget_total
        budget_checks+=1
        layers.append(next_layer)
        tree.append(transitions)
    # Recompute each leaf mass backward from interval widths, not forward masses.
    ref={}
    predecessor=[{J:I for I,ch in tr.items() for J in ch} for tr in tree]
    for I in layers[-1]:
        J=I
        factors=[]
        for n in reversed(range(len(tree))):
            P=predecessor[n][J]
            factors.append(w(J)/sum(map(w,tree[n][P])))
            J=P
        ref[I]=w(J)*prod(factors)
        path_products+=1
    assert ref==layers[-1]
    # Compare final mass on exact rational test intervals to the mass of
    # contributing ancestors and to the interval enlargement bound.
    for _ in range(4):
        l,r=sorted(rng.sample(range(0,128),2))
        U=(F(l,127),F(r,127))
        mU=sum((m*overlap(I,U)/w(I) for I,m in ref.items()),F(0))
        involved={I for I in ref if overlap(I,U)>0}
        for n in reversed(range(5)):
            involved={predecessor[n][I] for I in involved}
            assert all(overlap(I,U)>0 for I in involved)
            assert mU<=sum((layers[n][I] for I in involved),F(0))
            delta=max(map(w,layers[n]),default=F(0))
            uniform=16**n
            assert mU<=uniform*(w(U)+2*delta)
            local_checks+=1
print("killed-flow families 768 parent nodes",node_total,"killed nodes",killed_nodes,
      "independent path products",path_products,"budget checks",budget_checks,"local interval checks",local_checks)

count=0
for c in (F(1221,1000),F(6,5),F(15,13),F(7,5),F(2),F(9,4)):
    for K in (F(2),F(19,3),F(32),F(51,7),F(11)):
        D=F(1)
        for n in range(1,55):
            D*=K*c**n
            assert 2*sum(range(1,n+1))==n*(n+1)
            assert D==K**n*c**(n*(n+1)//2)
            count+=1
assert F(6,5)*(1-F(1,6)) == F(15,13)*(1-F(2,15)) == 1
assert F(2,15)<F(1,6)<F(17,100)<1-F(1000,1221)
print("exact density-cap product checks",count,
      "OEIS parent exponent 221/1221 and both analytic threshold fractions confirmed")
