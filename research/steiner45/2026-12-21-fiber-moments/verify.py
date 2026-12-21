from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, factorial, prod

@lru_cache(None)
def parts(weight, cap=5):
    if not weight: return ((),)
    return tuple((x,)+tail for x in range(min(weight,cap),0,-1) for tail in parts(weight-x,x))

@lru_cache(None)
def count(profile, pattern):
    # Number of partial subsets with positive row occupancies equal to pattern.
    # The two indices can be selected independently: an unordered row subset
    # and a distinct permutation of the prescribed positive multiplicities.
    return sum(prod(comb(profile[j],t) for j,t in zip(idx,order))
               for idx in combinations(range(len(profile)),len(pattern))
               for order in set(permutations(pattern)))

P = tuple(p for p in parts(9) if sum(comb(j,2) for j in p)<=10)
H = tuple(h for k in range(7) for h in parts(k))
PZERO = (1,)*9
PSHORT = (2,2,2,1,1,1)
PMAIN = (3,2,1,1,1,1)
PNEAR = (2,1,1,1,1,1,1,1)

# The ordinary quotient triple types use one repeated row mod 3 and
# three different columns mod 5. Therefore profile (2,2,2,1,1,1).
for tri in [(0,1,4),(0,1,12),(0,2,8),(0,2,9)]:
    assert sorted(Counter(i%3 for i in tri).values()) == [1,2]
    assert len(set(i%5 for i in tri))==3

lam = lambda t: F(comb(45-t,6-t),comb(9-t,6-t))
def rhs(h,k):
    # k is number of ordinary short blocks.
    return (lam(sum(h))*count((5,)*9,h)-5*count(PZERO,h)-k*count(PSHORT,h))/45
weights = {
    (2,1,1): F(-2,147), (5,):F(712,49), (2,2,1):F(16,147),
    (4,2):F(89,35), (4,1,1):F(-122,245), (3,3):F(-261,98),
    (3,2,1):F(1,196), (3,1,1,1):F(3,98), (2,2,2):F(-6,7),
}
R = {p:7*(int(p==PMAIN)-sum(x*count(p,h) for h,x in weights.items())) for p in P}
NZ = {(4,3,2):87,(4,3,1,1):20,(4,1,1,1,1,1):32,(3,3,3):162,
      (3,3,2,1):38,(3,2,2,2):27,(2,2,2,2,1):8,PNEAR:2}
assert {p:v for p,v in R.items() if v} == NZ and len(P)==18
assert sum(c*rhs(h,30) for h,c in weights.items())==F(96,7)
assert sum(c*rhs(h,120) for h,c in weights.items())==F(96,7)
assert tuple(rhs(h,30) for h in weights)==(114762,2,27990,80,700,80,5600,14000,1866)
assert tuple(rhs(h,120) for h in weights)==(114648,2,27960,80,700,80,5600,14000,1864)
print("Moment-dual identity:", NZ, "constant", 96)

def rank(rows):
    rows = [list(map(F,r)) for r in rows]; b=0
    for j in range(len(rows[0])):
        p=next((i for i in range(b,len(rows)) if rows[i][j]),None)
        if p is None: continue
        rows[b],rows[p]=rows[p],rows[b]
        rows[b]=[v/rows[b][j] for v in rows[b]]
        for i in range(b+1,len(rows)):
            rows[i]=[v-rows[i][j]*w for v,w in zip(rows[i],rows[b])]
        b+=1
    return b
# Equality of the rounded bound: the integer RHS must be 2, so the sole
# positive reduced-cost contribution is exactly one PNEAR.
assert min(NZ[p] for p in NZ if p != PNEAR)>2 and NZ[PNEAR]==2
unknown = tuple(p for p in P if p not in NZ and p!=PMAIN)
assert rank([[count(p,h) for p in unknown] for h in H])==len(unknown)==9
for k,make in [(30,(2,8,64,80,393,273,639,640,40)),
               (120,(2,8,64,80,393,273,637,640,40))]:
    n = dict(zip(unknown,make));n[PNEAR]=1;n[PMAIN]=14
    assert all(sum(count(p,h)*n.get(p,0) for p in P)==rhs(h,k) for h in H)
    assert sum(n.values()) == (2154 if k==30 else 2152)
    assert sum(v for p,v in n.items() if p[0]==4)==72
    print("Sharp aggregate relaxation only:", k, sorted(n.items(),reverse=True))

# S(2,5,41) derived at a fixed 4-set; 10 point-containing blocks,
# 72 other blocks of length 5, and groups of size 4.
assert (lam(4),lam(5))==(82,10)
assert (82-10)*comb(5,2)==comb(40,2)-10*comb(4,2)==720
assert (82-10)*comb(5,3)==720 and comb(40,3)%5==0
print("GDD arithmetic:", 82-10, 10, 4, 720, comb(40,3)//5)

# Independent finite enumeration of the allowed outside triples. Outside
# coordinates are 8 rows × 5 cyclic columns. WLOG phase 0 in every row:
# relabeling columns separately in each row commutes with Q.
orbits = {3:set(),21:set(),111:set()}
for T in combinations(range(40),3):
    shift=lambda x,q: 5*(x//5)+(x%5+q)%5
    grp={(x//20, x%5) for x in T}
    if len(grp)!=3: continue
    shape = int("".join(map(str, sorted(Counter(x//5 for x in T).values(), reverse=True))))
    allT={tuple(sorted(shift(x,q) for x in T)) for q in range(5)}
    assert len(allT)==5
    orbits[shape].add(min(allT))
assert {k:len(v) for k,v in orbits.items()} == {3:16,21:464,111:1056}
print("Eligible outside triple Q-orbits:", {k:len(v) for k,v in orbits.items()})
