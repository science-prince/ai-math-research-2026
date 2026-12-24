"""Independent rank-two four-short-orbit replay; no production row or phase generator."""
from itertools import product, permutations, combinations_with_replacement
from functools import lru_cache
from pathlib import Path
A=tuple(product(range(3),repeat=2))
def minus(a,b):return ((a[0]-b[0])%3,(a[1]-b[1])%3)
SHAPES=((0,0,3,5,6,9,10,12),(0,1,2,4,7,9,10,12))
HEADS=((1,0),(0,1),(1,1),(1,2))
def m(a):return sum(n*(n-1)//2 for n in a)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def independent_profiles(T):
 cap=tuple(6-t.bit_count() for t in T)
 R=[]
 for a in product(range(4),repeat=8):
  if not (sum(a)==9 and m(a) in (3,4)):continue
  if any(sum(x for x,g in zip(a,T) if g>>i&1)!=3 for i in range(4)):continue
  R.append(a)
 out=set()
 for X in combinations_with_replacement(R,4):
  if any(sum(col)!=c for col,c in zip(zip(*X),cap)):continue
  if any(not (7<=dot(x,y)<=9 and (dot(x,y)==9 or m(x)==m(y)==4))
     for i,x in enumerate(X) for y in X[:i]):continue
  out.add(tuple(reversed(X)))
 return len(R),out
@lru_cache(maxsize=None)
def assignments(row):
 # Anchor 0 in the first nonempty block (a different normalization).
 r=list(row)
 anchor=next(i for i,x in enumerate(r) if x)
 r[anchor]-=1
 used=[[] for _ in range(8)];used[anchor].append(A[0])
 def dfs(i,delta):
  if i==9:
   yield tuple(tuple(b) for b in used);return
  for j in range(8):
   if not r[j]:continue
   ds={min(minus(A[i],x),minus(x,A[i])) for x in used[j]}
   if len(ds)!=len(used[j]) or ds&delta:continue
   used[j].append(A[i]);r[j]-=1
   yield from dfs(i+1,delta|ds)
   used[j].pop();r[j]+=1
 return tuple(dfs(1,set()))
def locally_valid(x,labels,T):
 for s,(a,b) in enumerate(HEADS):
  phases=[(a*u+b*v-labels[s][g])%3 for g in range(8) if T[g]>>s&1 for u,v in x[g]]
  if len(set(phases))!=3:return False
 return True
@lru_cache(maxsize=None)
def compatible(a,b):
 d=[minus(x,y) for xj,yj in zip(a,b) for x in xj for y in yj]
 return len(d)==len(set(d))
def rec(D):
 if not D:return True
 first,*rest=sorted(D,key=len)
 for x in first:
  E=[[y for y in v if compatible(x,y)] for v in rest]
  if all(E) and rec(E):return True
 return False
for j,T in enumerate(SHAPES,1):
 count,M=independent_profiles(T)
 ref=set()
 for line in Path(f"rank2-four-{j}.tsv").read_text().splitlines():
  r=tuple(map(int,line.split()))
  ref.add(tuple(r[k:k+8] for k in range(0,32,8)))
 assert M==ref
 # Normalize the last occurrence of each short orbit to 0, not the first.
 places=[tuple(g for g in range(8) if T[g]>>s&1) for s in range(4)]
 runs=0
 for orders in product(((1,2,0),(2,1,0)),repeat=4):
  B=[dict(zip(q,r)) for q,r in zip(places,orders)]
  for mat in M:
   cover=[[a for a in assignments(row) if locally_valid(a,B,T)] for row in mat]
   assert not rec(cover)
   runs+=1
 print(f"rank2-four {j}: {count} rows, {len(M)} full profiles; {runs} labeled profiles, no assignment",flush=True)
