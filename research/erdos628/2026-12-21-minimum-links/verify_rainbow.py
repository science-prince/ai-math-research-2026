from itertools import combinations, product
from collections import Counter

def shapes(n,lo=1):
 if n==0: yield (); return
 for k in range(lo,n+1):
  if k!=2:
   for tail in shapes(n-k,k): yield (k,)+tail

def missing(s):
 rows=[]
 for k in s:
  p=len(rows)
  rows += [set((p+i,p+(i+1)%k)) for i in range(k)]
 return rows

def rainbow(D,x):
 n=len(D); r=n-2; N=[i for i in range(n) if i not in D[x]]
 dup=combinations(N,2) if len(N)==r+1 else (None,)
 for p in dup:
  col={i:h for h,i in enumerate(v for v in N if p is None or v!=p[1])}
  if p is not None: col[p[1]]=col[p[0]]
  C=[0]*n
  for i,h in col.items(): C[i]=1<<h
  for S in product(range(r),repeat=len(D[x])):
   for i,h in zip(sorted(D[x]),S): C[i]=1<<h
   if all(set(range(r))!={C[i].bit_length()-1 for i in range(n) if i not in M} for j,M in enumerate(D) if j!=x):return True
 return False

seen=Counter()
for r in range(5,12):
 n=r+2; largest=[-10000]*3
 for s in shapes(n):
  D=missing(s)
  loops=[k for k in s if k>1]; good=len(loops)>=2 or any(k>=5 for k in loops)
  Dt=[{j for j,M in enumerate(D) if i in M} for i in range(n)]
  for side in (D,Dt):
   assert all([rainbow(side,x) for x in range(n)])==good
   seen['single-vertex rainbow decisions']+=n
  if not good: continue
  for j,i in product(range(n),repeat=2):
   if i in D[j]:continue
   UL,RU=D[j],Dt[i]; XI=set(range(n))-UL-{i}; XJ=set(range(n))-RU-{j}
   si,sj=2-len(UL),2-len(RU); sig=si+sj
   M=sum(h in D[k] for h in XI for k in XJ)
   P=sum(h not in D[k] for h in XI for k in RU)+sum(h not in D[k] for h in UL for k in XJ)
   assert P-2*M==(2-sig)*r+4-sig-2*si*sj-2*sum(loops)
   largest[sig]=max(largest[sig],P-2*M)
   seen['score identities']+=1
  seen['admissible missing shapes']+=1
 assert largest==[2*r-6,r-7,-10]
assert seen=={'single-vertex rainbow decisions':3540,'score identities':15073,'admissible missing shapes':139}
# Boundary example r=5, restricted abstract local conditions.
S={1,4,7,10,13}
def adj(i,j): return (i-j)%14 in S
col=dict(enumerate([0,1,0,1,2,0,2,3,0,3,4,0,4],1))
assert all(not (adj(i,j) and adj(j,k) and adj(k,i)) for i,j,k in combinations(range(14),3))
assert all(adj(i,j) for i,j in zip((0,1,2,3,7),(1,2,3,7,0)))
assert all(col[i]!=col[j] for i,j in combinations(col,2) if adj(i,j))
assert {col[i] for i in col if adj(0,i)}==set(range(5))
print(dict(seen),'and r=5 Andrásfai boundary checked')
