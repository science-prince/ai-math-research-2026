from fractions import Fraction
from math import lcm,prod,isqrt
import json
def prime(n):return n>1 and all(n%d for d in range(2,isqrt(n)+1))
def rank(p):
 a,b=0,1
 for n in range(1,p*p+1):
  a,b=b,(a+b)%p
  if a==0:return n
 raise ValueError(p)
pr={p:rank(p) for p in range(2,32) if prime(p)}
M=lcm(*pr.values())
x=[prod((Fraction(p-1,p) for p,r in pr.items() if n%r==0),start=Fraction(1)) for n in range(M)]
checks=0
for h in range(1,6):
 for n in range(M):
  z=(-n-h)%M
  assert (x[n],x[(n+h)%M])==(x[(z+h)%M],x[z])
  assert (x[(n+h)%M]/x[n])*(x[(z+h)%M]/x[z])==1
  checks+=1
one=[x[(n+1)%M]/x[n] for n in range(M)]
below,above,tie=sum(v<1 for v in one),sum(v>1 for v in one),sum(v==1 for v in one)
assert below==above
print(json.dumps({'cutoff':31,'period':M,'exactReflectionPairs':checks,'adjacentNormalizedRatioBelowOne':below,'aboveOne':above,'one':tie,'scope':'finite truncated exact reflection, not the atomless limit or an official proof'},sort_keys=True))
