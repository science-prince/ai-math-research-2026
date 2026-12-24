from functools import lru_cache
SHAPES=((0,0,3,5,6,9,10,12),(0,1,2,4,7,9,10,12))
def bounded(k,n):
 if k==0:
  if n==0: yield ()
  return
 for a in range(max(n-3*(k-1),0),min(n,3)+1):
  for r in bounded(k-1,n-a):yield (a,)+r
def intra(r):return sum(a*(a-1)//2 for a in r)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
for j,T in enumerate(SHAPES,1):
 R=tuple(sorted(r for r in bounded(8,9) if intra(r) in (3,4) and
   all(sum(x for x,t in zip(r,T) if t>>s&1)==3 for s in range(4))))
 C=tuple(6-t.bit_count() for t in T)
 for t in R:
  assert all(x<=c for x,c in zip(t,C))
 S={a:set(b for b in R if b<=a and 7<=dot(a,b)<=9 and
          (dot(a,b)==9 or intra(a)==intra(b)==4)) for a in R}
 def dfs(A,rest,D):
  if len(A)==3:
   if rest in D:yield A+(rest,)
   return
  for b in sorted(D):
   n=tuple(t-x for t,x in zip(rest,b))
   if not all(0<=u<=3*(3-len(A)) for u in n):continue
   yield from dfs(A+(b,),n,D&S[b])
 count=0
 with open(f"rank2-four-{j}.tsv","w") as out:
  for a in R:
   if j==1 and a[0]<a[1]:continue # swap indistinguishable empty groups, normalize a largest row
   for A in dfs((a,),tuple(c-x for c,x in zip(C,a)),S[a]):
    print(*sum(A,()),file=out);count+=1
 print(j,len(R),count,flush=True)
