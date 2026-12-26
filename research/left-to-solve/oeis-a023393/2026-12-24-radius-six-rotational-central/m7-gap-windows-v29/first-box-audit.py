from itertools import permutations,product
from functools import lru_cache
import math,json
C=10**6; P=3141592654; D=10**15; R=5013; O=7; n=7
L=(1300,1754,3180,3180,3180,3187,3768,R)
H=(1301,1755,3181,3181,3181,3188,3769,R)
@lru_cache(None)
def tick(a,b):
 a,b=min(a,b),max(a,b)
 if b-a>=2000:return 0
 approx=math.floor(math.acos((a*a+b*b-4000000)/(2*a*b))*C/math.pi)-1
 for k in range(min(999999,approx),0,-1):
  z=(P*k)**2;c=a*b
  if 360*D**6*((b-a)**2-4000000)+360*D**4*z*c-30*D**2*z**2*c+z**3*c<=0:return k
 return 0
def w(i,j):
 i,j=min(i,j),max(i,j)
 return min(tick(L[i],H[j]),tick(min(H[i],H[j]),H[j]))
A=[[w(i,j) for j in range(n+1)] for i in range(n+1)]
d=A[O][O];cap=C-(n-1)*d
def cost(l):
 f=[0]*len(l)
 for j in range(1,len(l)):
  f[j]=max(f[i]+A[l[i]][l[j]] for i in range(j))
 return f[-1]
@lru_cache(None)
def states(S):
 return [(p,h) for p in permutations(S) if (h:=cost((O,)+p+(O,)))<=cap]
def set_partitions(S):
 if not S:
  yield ()
  return
 for p in set_partitions(S[1:]):
  yield ((S[0],),)+p
  for j in range(len(p)):
   yield p[:j]+((S[0],)+p[j],)+p[j+1:]
minTotal=15000000;viable=0;pts=0;by_indiv=0;by_sum=0;least=None
for s in set_partitions(tuple(range(n))):
 if len(s)>n:continue
 s=s+((),)*(n-len(s))
 for o in product(*(states(p) for p in s)):
  total=sum(z for _,z in o);minTotal=min(minTotal,total)
  if total>C:continue
  slack=C-total;viable+=1
  E=[[cost((O,)+a+(O,)+b+(O,))-ax-bx for b,bx in o] for a,ax in o]
  assert all(e>=0 for row in E for e in row)
  for p in permutations(range(1,n)):
   path=(0,)+p+(0,)
   vals=[E[i][j] for i,j in zip(path,path[1:])]
   extra=max(2*(max(vals)-slack),sum(vals)-2*slack)
   assert extra>0
   least=extra if least is None else min(least,extra)
   by_indiv+=max(vals)>slack
   by_sum+=sum(vals)>2*slack
   pts+=1
assert minTotal==999958 and viable==5
print(json.dumps(dict(table_pairs=tick.cache_info().currsize,min_sum=minTotal,slack=C-minTotal,viable_gap_assignments=viable,cycles=pts,by_individual=by_indiv,by_sum=by_sum,minimum_double_violation=least)))