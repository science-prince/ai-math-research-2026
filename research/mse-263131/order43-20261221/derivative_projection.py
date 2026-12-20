from itertools import combinations
from collections import Counter, deque
from math import comb
import time
t0=time.monotonic()
a=[(1,2,4),(3,9,7),(5,6,8),(10,11,13),(12,18,16),(14,15,17),(19,38,34),(20,39,36),(21,37,35),(22,42,32),(23,40,31),(24,41,33),(28,30,29)]
b=[(1,10),(2,11),(3,12),(4,16),(5,17),(6,18),(7,13),(8,14),(9,15),(19,23),(20,24),(21,22),(25,35),(26,36),(27,34),(28,33),(29,31),(30,32),(38,39),(41,42)]
base=[(1,2,3,10,11,12),(1,2,4,20,36,39),(1,2,13,17,31,34),(1,10,19,22,25,30),(1,11,20,21,29,34),(19,20,21,22,23,24),(19,22,31,36,38,42)]
V=range(42)
def parse(p):
    t=[1<<k for k in V]
    for cycle in p:
        for x,y in zip(cycle,cycle[1:]+cycle[:1]): t[x-1]=1<<(y-1)
    return tuple(t)
gens=[parse(a),parse(b)]
def bits(n):
    while n:
        e=n&-n
        n^=e
        yield e.bit_length()-1
def mask(xs):
    return sum(1<<i for i in xs)
def perm(M,p):
    return sum(p[i] for i in bits(M))
def orbit(M):
    seen={M}; us=[M]
    for Q in us:
        for p in gens:
            N=perm(Q,p)
            if N not in seen:
                seen.add(N); us.append(N)
    return seen
F=set().union(*(orbit(mask(x-1 for x in s)) for s in base))
assert len(F)==574
owner={}
for s in F:
    for q in combinations(bits(s),3):
        assert q not in owner
        owner[q]=s ^ mask(q)
assert len(owner)==comb(42,3)
forbidden={mask(q) for s in F for q in combinations(bits(s),4)}
R={mask(q) for q in combinations(V,4)} - forbidden
assert len(R)==103320
print('base verified', time.monotonic()-t0,flush=True)
def search(q,available):
    if len(q)==7:
        yield mask(q)
        return
    pairs=tuple(combinations(q,2))
    while available.bit_count()>=7-len(q):
        e=available&-available
        available^=e
        x=e.bit_length()-1
        avail=available
        for i,j in pairs:
            avail &= ~owner[i,j,x]
        yield from search(q+(x,),avail)
cols=set(search((),(1<<42)-1))
assert len(cols)==288504
print('options verified',time.monotonic()-t0,flush=True)
def get_orbits(pool):
    pool=pool.copy()
    out=[]
    while pool:
        m=pool.pop()
        s=orbit(m)
        assert len(s-pool)==1
        pool.difference_update(s)
        out.append((min(s),s))
    return sorted(out)
rowO=get_orbits(R)
colO=get_orbits(cols)
print('orbits',len(rowO),len(colO),time.monotonic()-t0,flush=True)
rmap={m:i for i,(_,orb) in enumerate(rowO) for m in orb}
wrow=[len(o) for _,o in rowO]
wcol=[len(o) for _,o in colO]
coeff=[Counter(rmap[mask(q)] for q in combinations(bits(rep),4)) for rep,_ in colO]
print('orbit length distributions',sorted(Counter(wrow).items()),sorted(Counter(wcol).items()),flush=True)
rowcounts=[0]*len(rowO)
for item,w in zip(coeff,wcol):
    for i,n in item.items():
        rowcounts[i] += n*w
assert all(rc%w==0 for rc,w in zip(rowcounts,wrow))
rowcounts=[rc//w for rc,w in zip(rowcounts,wrow)]
print('exact row-degree range',min(rowcounts),max(rowcounts),'classes <= 20:',[(i,n) for i,n in enumerate(rowcounts) if n<=20],flush=True)
for i,n in enumerate(rowcounts):
    if n==min(rowcounts): print('min representative',tuple(j+1 for j in bits(rowO[i][0])), 'size',wrow[i], 'degree',n,flush=True)

import numpy as np
from scipy.optimize import milp,linprog,Bounds,LinearConstraint
from scipy.sparse import csc_matrix
rows,cols,data=[],[],[]
for j,c in enumerate(coeff):
    for i,n in c.items():
        rows.append(i);cols.append(j);data.append(n)
A=csc_matrix((data,(rows,cols)), shape=(len(wrow),len(wcol)))
ub=[min(w,min(wrow[i]//n for i,n in c.items())) for w,c in zip(wcol,coeff)]
print('single upper capacity range and sum',min(ub),max(ub),sum(ub),flush=True)
# Scaled form: y_j equals the actual number of selected blocks in orbit j, not an all-or-nothing orbit bit.
T=linprog(np.arange(len(wcol))%97, A_eq=A,b_eq=wrow,bounds=list(zip([0]*len(ub),ub)),method='highs')
print('LP',T.status,T.message,'fractionals',len([x for x in T.x if abs(x-round(x))>1e-7]) if T.success else None,flush=True)
U=milp(np.zeros(len(wcol)), integrality=np.ones(len(wcol)),bounds=Bounds(0,ub),constraints=LinearConstraint(A,wrow,wrow), options={'time_limit':45})
print('aggregate integer',U.status,U.message,flush=True)
if U.x is not None:
    x=np.rint(U.x).astype('int64')
    print('check feasible exactly', list(A@x)==wrow, min(x),max(x),int(x.sum()),int((x>0).sum()),flush=True)
