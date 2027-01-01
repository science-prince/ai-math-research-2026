#!/usr/bin/env python3
"""Independent exact C41 exclusion: anchoring by minimizing rotated bit masks."""
from itertools import combinations
from collections import defaultdict
from math import comb

P=41
FULL=(1<<P)-1
def canon(a):
    bits=sum(1<<i for i in a)
    return min(((bits>>s)|(bits<<(P-s)))&FULL for s in a)
def anchored(k):
    for w in combinations(range(1,P),k-1):
        a=(0,)+w; bits=sum(1<<x for x in a)
        if all(bits<=(((bits>>s)|(bits<<(P-s)))&FULL) for s in w):yield a
assert P==41
bucket=defaultdict(list)
count5=0
for a in anchored(5):
    count5+=1
    dist={min(y-x,P+x-y) for x,y in combinations(a,2)}
    if len(dist)==10:bucket[frozenset(dist)].append(a)
catalog=set(); N=0;good=sum(map(len,bucket.values()))
full=set(range(1,21))
rep=None
for key, A in bucket.items():
    if 1 not in key:continue
    for a in A:
        for b in bucket.get(frozenset(full-key),[]):
            N+=1
            sig=min(tuple(sorted((canon(tuple(j*x%P for x in a)),canon(tuple(j*x%P for x in b)))))
                    for j in range(1,P))
            catalog.add(sig)
            rep=a,b
assert (count5,good,N,len(catalog))==(18278,4048,8,1)
assert rep is not None
print('independent pair classes',count5,good,N,len(catalog),'representative',rep,flush=True)
def tri(A):
    a,b,c=A
    return min(((1<<((x-s)%P))|(1<<((y-s)%P))|1) for s,x,y in ((a,b,c),(b,c,a),(c,a,b)))
excluded={tri(a) for b in rep for a in combinations(b,3)}
assert len(excluded)==20
keys={tri(a) for a in anchored(3)}
assert len(keys)==260
mapping={x:i for i,x in enumerate(sorted(keys-excluded))}
assert len(mapping)==240
R=[]; all6=0
for b in anchored(6):
    all6+=1; z=0
    for a in combinations(b,3):
        j=mapping.get(tri(a),-1)
        if j<0 or z>>j&1:break
        z|=1<<j
    else:R.append(z)
assert all6==109668 and len(R)==8406
assert len(set(R))<=len(R)
print('independent 6-orbits/rows/columns',all6,len(R),len(mapping),'row incidence duplicates',len(R)-len(set(R)),flush=True)
def bits(v):
    while v:
        a=v&-v;yield a.bit_length()-1;v^=a
# Same incidence rows suffice if two block orbits cover identical columns.
R=sorted(set(R)); T=[0]*240
for i,z in enumerate(R):
    for j in bits(z):T[j]|=1<<i
E=[]
for z in R:
    e=0
    for j in bits(z):e|=T[j]
    E.append(e)
calls=0;depth=[0]*13
def dfs(left,alive,d=0):
    global calls
    calls+=1;depth[d]+=1
    if not left:return True
    opt=None; few=len(R)+1
    for j in bits(left):
        g=alive&T[j];s=g.bit_count()
        if not s:return False
        if s<few:opt=g;few=s
    for i in bits(opt):
        if dfs(left^R[i],alive&~E[i],d+1):return True
    return False
assert not dfs((1<<240)-1,(1<<len(R))-1)
print('independent bit-integer search complete UNSAT',calls,depth)

