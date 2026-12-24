from itertools import permutations
from collections import Counter
P=[(2,2,2,0,0),(3,1,1,1,0),(3,2,1,0,0)]
profiles=sorted({x for p in P for x in permutations(p)},reverse=True)
def m(a):return sum(x*(x-1)//2 for x in a)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def rec(A,T):
 if len(A)==5:
  assert T==(6,6,6,6,6)
  Y=tuple(sorted(zip(*A)))
  print(A,tuple(m(x) for x in A),flush=True)
  yield A;return
 for b in profiles:
  if b>A[-1]:continue
  U=tuple(x+y for x,y in zip(T,b))
  if max(U)>6 or min(U)+3*(4-len(A))<6:continue
  v=[dot(a,b) for a in A]
  if any(z>6 or z<6 and (m(a)==3 or m(b)==3) for a,z in zip(A,v)):continue
  yield from rec(A+(b,),U)
for a in P:
 D=list(rec((a,),a));print('first',a,'total',len(D))
