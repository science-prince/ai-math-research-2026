from random import Random
from itertools import permutations
from collections import Counter
r=Random(20261224)
tests=Counter()
def check(n,D,f):
 A=[[f[i]+f[j]+sum(D[x][y] for x in range(i) for y in range(j)) for j in range(n)] for i in range(n)]
 rev=sum(A[i][n-1-i] for i in range(n))
 b=sum(D[s][n-2-s] for s in range(n) if 2*s+2<n)
 c=A[0][n-1]+(A[n//2-1][n//2] if n%2==0 else 0)+sum(A[s][n-2-s]+A[s+1][n-1-s] for s in range(n) if 2*s+2<n)
 def recur(i,j):
  if j-i==1:return 2*A[i][j]
  if j-i==2:return A[i][j]+A[i][j-1]+A[i+1][j]
  return recur(i+1,j-1)+A[i][j]+A[i][j-1]+A[i+1][j]-A[i+1][j-1]
 assert c==rev+b==recur(0,n-1)
 best=None
 for p in permutations(range(1,n)):
  cyc=(0,)+p+(0,)
  w=sum(A[a][j] for a,j in zip(cyc,cyc[1:]))
  assert w>=c
  if best is None or w<best:best=w
  tests["tours"]+=1
 assert best==c
 tests["matrices"]+=1
 tests["nontrivial_gain"]+=b>0
for n in range(2,10):
 for _ in range(12 if n<8 else 7):
  M=[[0]*(n-1) for _ in range(n-1)]
  for i in range(n-1):
   for j in range(i,n-1):M[i][j]=M[j][i]=r.randrange(8)
  check(n,M,[r.randrange(-10,10) for i in range(n)])
print(dict(tests))