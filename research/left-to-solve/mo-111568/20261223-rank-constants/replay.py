#!/usr/bin/env python3
"""Exact checks of rank blocks, ordering, phase averaging, and marginal balance."""
from fractions import Fraction as F
from itertools import product, permutations, combinations
from math import comb, gcd
from collections import Counter, defaultdict
from functools import lru_cache
from random import Random

def energy(w):
    return sum(w[i] * w[(i+1) % len(w)] for i in range(len(w)))

def ring_runs(n):
    h=Counter({0:1,n:1})
    for k in range(1,n):
        for c in range(1,min(k,n-k)+1):
            m=n*comb(k-1,c-1)*comb(n-k-1,c-1)
            assert m % c == 0
            h[k-c]+=m//c
    return [h[j] for j in range(n+1)]

def ring_paths(n):
    h=Counter()
    for start in [0,1]:
        a={(start,0):1}
        for _ in range(n-1):
            b=defaultdict(int)
            for (last,e),num in a.items():
                for spin in [0,1]:
                    b[spin,e+last*spin]+=num
            a=b
        for (last,e),num in a.items():
            h[e+last*start]+=num
    return [h[j] for j in range(n+1)]

def block_scan(a,b):
    """Intersections via two moving endpoints, omitting zero-width shells."""
    a=[(i,k) for i,k in enumerate(a) if k]
    b=[(i,k) for i,k in enumerate(b) if k]
    i=j=0
    x,y=a[0][1],b[0][1]
    c=Counter()
    while i<len(a) and j<len(b):
        h=min(x,y)
        c[a[i][0],b[j][0]]+=h
        x-=h
        y-=h
        if x==0:
            i+=1
            if i<len(a): x=a[i][1]
        if y==0:
            j+=1
            if j<len(b): y=b[j][1]
    assert i==len(a) and j==len(b)
    return c

def block_literal(a,b):
    return Counter(zip([i for i,k in enumerate(a) for _ in range(k)],
                       [i for i,k in enumerate(b) for _ in range(k)]))

shell_checks=0
word_checks=0
for n in range(1,15):
    a,b=ring_runs(n),[comb(n,k) for k in range(n+1)]
    words=list(product((0,1),repeat=n))
    word_checks+=len(words)
    e=Counter(map(energy,words))
    w=Counter(map(sum,words))
    assert a==ring_paths(n)==[e[j] for j in range(n+1)]
    assert b==[w[j] for j in range(n+1)]
    c=block_scan(a,b)
    assert c==block_literal(a,b)
    shell_checks+=len(c)

def ticks(counts,t):
    t=F(t)
    a,b=t.numerator,t.denominator
    return [a**e*b**(len(counts)-1-e)
            for e,k in enumerate(counts) for _ in range(k)]

rank_permutations=0
for n in [1,2,3]:
    a=ring_runs(n)
    b=[comb(n,k) for k in range(n+1)]
    for ta,tb in [(F(1,2),F(1,3)),(F(3,5),F(2,3)),(F(1,4),F(1,2))]:
        p,q=ticks(a,ta),ticks(b,tb)
        dp,dq=sum(p),sum(q)
        ee=[i for i,num in enumerate(a) for _ in range(num)]
        kk=[i for i,num in enumerate(b) for _ in range(num)]
        overlap=sum(min(x*dq,y*dp) for x,y in zip(p,q))
        fwd=sum(x*k for x,k in zip(p,kk))
        rev=sum(y*e for y,e in zip(q,ee))
        for jj in permutations(range(len(q))):
            assert sum(min(p[i]*dq,q[j]*dp) for i,j in enumerate(jj))<=overlap
            assert sum(p[i]*kk[j] for i,j in enumerate(jj))>=fwd
            assert sum(q[j]*ee[i] for i,j in enumerate(jj))>=rev
            rank_permutations+=1

def saw(x):
    return F(-((-x.numerator)//x.denominator))-x

phase=0
for d in range(1,25):
    for p in range(1,2*d+1):
        if gcd(p,d)!=1: continue
        for j in range(-37,38):
            x=F(j,37) if j%2 else F(j,d)
            lhs=sum((saw(x+F(p*i,d)) for i in range(d)),F(0))/d
            assert lhs==F(1,2)+(saw(d*x)-F(1,2))/d
            phase+=1

rng=Random(111568)
balance=0
subset_trials=0
for N in range(2,12):
    for K in range(N+1):
        for _ in range(5):
            a=[rng.randrange(0,41) for _ in range(N)]
            p=F(K,N)
            pair=F(K*(K-1),N*(N-1))
            assert pair-p*p==-F(K*(N-K),N*N*(N-1))
            vals=[sum(a[i] for i in J) for J in combinations(range(N),K)]
            m=F(sum(vals),len(vals))
            var=sum(((x-m)**2 for x in vals),F(0))/len(vals)
            assert m==p*sum(a)
            assert var==p*(1-p)*sum(x*x for x in a)+2*(pair-p*p)*sum(
                a[i]*a[j] for i,j in combinations(range(N),2))
            assert var<=F(sum(x*x for x in a),4)
            balance+=1
            subset_trials+=len(vals)

print("ring words",word_checks,"shell intersections",shell_checks)
print("exhaustive three-criterion permutations",rank_permutations)
print("exact rational phase averages",phase)
print("balanced variance fixtures",balance,"literal subsets",subset_trials)
