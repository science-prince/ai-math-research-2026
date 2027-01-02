#!/usr/bin/env python3
"""Independent A5 and direct-power root-count audit; pure exact Python."""
from collections import Counter
from itertools import permutations
from math import gcd,lcm
import json

def order(p):
    seen=set()
    value=1
    for i in range(len(p)):
        if i in seen:continue
        k=0
        while i not in seen:
            seen.add(i);i=p[i];k+=1
        value=lcm(value,k)
    return value
def even(p):
    return sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))%2==0
def divisors(n):
    return [a for a in range(1,n+1) if n%a==0]
def check():
    S=list(permutations(range(5)))
    A=[a for a in S if even(a)]
    hist=Counter(map(order,A))
    assert len(S)==120 and len(A)==60 and hist=={1:1,2:15,3:20,5:24}
    c={n:sum(v for k,v in hist.items() if n%k==0) for n in divisors(60)}
    matches=[n for n,r in c.items() if n==r]
    assert matches==[1,60]
    combined=Counter()
    for p in A:
        for q in A:combined[lcm(order(p),order(q))]+=1
    tab={}
    for n in divisors(3600):
        tab[n]=sum(v for k,v in combined.items() if n%k==0)
        assert tab[n]==c[gcd(60,n)]**2
    print(json.dumps(dict(histogram=hist,rootCounts=c,equalities=matches,
        squareDivisors=len(tab),squareEqualities=[n for n,r in tab.items() if n==r]),sort_keys=True))
if __name__=="__main__":check()
