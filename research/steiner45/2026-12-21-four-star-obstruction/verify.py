"""Exact finite audit of the order-27 four-star bound; uses no prior packings."""
from itertools import combinations, product
from math import comb
from collections import Counter

g = list(product(range(3), repeat=3))
X = [tuple(3*((u+b)%3)+(v+c+a*u)%3
           for u,v in product(range(3), repeat=2)) for a,b,c in g]
Y = [tuple(3*((u+a)%3)+(v+c-(a+u)*b)%3
           for u,v in product(range(3), repeat=2)) for a,b,c in g]
neg = tuple(3*u+(-v)%3 for u,v in product(range(3), repeat=2))
assert len(set(X)) == len(set(Y)) == 27
assert all(set(p) == set(range(9)) for p in X+Y)
assert {tuple(neg[p[neg[i]]] for i in range(9)) for p in Y} == set(X)
assert all(tuple(p[q[i]] for i in range(9)) in X for p,q in product(X,repeat=2))

def mset(s):
    return sum(1<<i for i in s)

def subsets(k):
    return [mset(s) for s in combinations(range(9),k)]

def orbit(m,P):
    return sorted({mset(p[i] for i in range(9) if m>>i&1) for p in P})

def table(P):
    K = [sorted({orbit(m,P)[0] for m in subsets(k)}) for k in (4,5)]
    for k, reps in zip((4,5),K):
        assert len(subsets(k)) == 126 and len(reps)==6
        assert Counter(len(orbit(r,P)) for r in reps) == {9:2,27:4}
        assert set(m for r in reps for m in orbit(r,P)) == set(subsets(k))
    u4=[u for u in K[0] if len(orbit(u,P))==27]
    a5=[a for a in K[1] if len(orbit(a,P))==27]
    T=[]
    for u in u4:
        avoid=[a for a in a5 if not any(a&w==w for w in orbit(u,P))]
        assert len(avoid)==1
        b,=avoid
        O=orbit(b,P)
        mn=min((r&s).bit_count() for r,s in combinations(O,2))
        assert len(O)==27 and mn>=2
        T.append((u,b,mn))
    return T

tX,tY=table(X),table(Y)
assert tX==[(27,79,2),(75,94,2),(77,91,2),(78,93,2)]
print('X action four / five / minimum intersection:', tX)
print('Y action independent enumeration:',tY)

# Exact universal local occupation constraints and their maximizing vector.
local=[(a,b) for a in range(5) for b in range(4)
       if not ((a>=4) or (a>=2 and b>=1) or (a>=1 and b>=2) or b>=3)]
assert max(2*a+3*b for a,b in local)==6
assert [(a,b) for a,b in local if 2*a+3*b==6]==[(0,2),(3,0)]
T=[(a,b,c) for a,b,c in product(range(15),range(10),range(10))
   if 2*a+3*b<=28 and 2*a+3*c<=28
   and 6*a+10*b+30*c<=168 and 6*a+30*b+10*c<=168]
assert max(map(sum,T))==15 and [z for z in T if sum(z)==15]==[(11,2,2)]
assert max(sum(z) for z in T if z!=(11,2,2))==14
print('unique numerical sum-15 occupation:',(11,2,2),'excluded by the trace table')

# A directly enumerated exterior 3-cycle model verifies the exact local profile
# characterization independently of the self-compatibility overlap identity.
lo=sum(1<<(3*i) for i in range(12))
md=lo<<1
hi=lo<<2
def h(A):
    return ((A & (lo|md))<<1) | ((A & hi)>>2)
hist=Counter()
for pts in combinations(range(36),5):
    A=mset(pts)
    overlap=(A&h(A)).bit_count()
    counts=Counter(Counter(t//3 for t in pts).values())
    ok=(counts[3]==0 and counts[2]<=1)
    assert ok==(overlap<=1)
    if ok:
        hist[counts[2]]+=1
assert hist=={0:comb(12,5)*3**5,1:12*comb(11,3)*3**4}
assert all(n%3==0 for n in hist.values())
print('before filtering residual edges, admissible exterior 5-sets by double-cycle count:',sorted(hist.items()))

assert comb(45-5,6-5)//comb(9-5,6-5)==10
edges=comb(36,2)-5*9*comb(4,2)
assert edges==360 and edges//comb(5,2)==36
assert comb(9,4)*36//27==168
assert comb(9,5)*9*2//27==84
extra=336-14
lower=413+27*(84+extra)
assert (extra,lower)==(322,11375)
directions=[(i,j) for i,j in product(range(4),repeat=2) if i!=0 and j!=1 and i!=j]
assert directions==[(1,0),(1,2),(1,3),(2,0),(2,3),(3,0),(3,2)]
for i,j in directions:
    print(f'central skeleton ({i},{j}): local degree=20, H-edge orbits=120, new free orbit lower bound={extra}, relevant blocks lower bound={lower}')
