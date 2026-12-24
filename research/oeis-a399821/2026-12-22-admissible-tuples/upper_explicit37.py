#!/usr/bin/env python3
"""Complete truncated n=12 wheel upper bound; stdlib only."""
from math import gcd, prod
D = 12  # parity-compressed gap bound
BASE = [3,5,7,11,13,17]
MORE = [19,23,29,31,37]
M = prod(BASE)
WHEEL = [a for a in range(M) if gcd(a,M) == 1]
N = len(WHEEL)
CUTS = [i for i in range(N)
        if WHEEL[(i+1)%N]+(M if i+1==N else 0)-WHEEL[i]>D]
assert CUTS
DOUBLE = WHEEL+[a+M for a in WHEEL]
ROOTS = [DOUBLE[a+1:b+1] for a,b in zip(CUTS,CUTS[1:]+[CUTS[0]+N])]
ROOTS.sort(key=len, reverse=True)
assert M==255255 and [len(a) for a in ROOTS]==[78398,13762]
# A separate admissible witness of size 2,558 justifies a size floor.
best = 2558
nodes = [0]*(len(MORE)+1)

def rec(a, k):
    global best
    nodes[k] += 1
    if len(a) <= best:
        return
    if k == len(MORE):
        best = len(a)
        return
    p = MORE[k]
    freq = [0]*p
    for x in a:
        freq[x % p] += 1
    if 0 in freq:
        rec(a,k+1)
        return
    # Reverse order independently changes search and dynamic pruning.
    for r in range(p-1,-1,-1):
        if len(a)-freq[r] <= best:
            continue
        keep = [x for x in a if (x-r) % p]
        start = 0
        for i in range(1,len(keep)):
            if keep[i]-keep[i-1]>D:
                if i-start>best:
                    rec(keep[start:i],k+1)
                start = i
        if len(keep)-start>best:
            rec(keep[start:],k+1)

for a in ROOTS:
    rec(a,0)
assert best == 8488
print("truncated n=12, wheel residue count",N,"cuts",len(CUTS),"roots",[len(a) for a in ROOTS])
print("every truncation prime through 37, maximum",best,"nodes",nodes)
