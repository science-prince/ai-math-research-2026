from fractions import Fraction as F
from itertools import product
from math import isqrt, lcm, prod
import json
MAXP=31
primes=[p for p in range(2,MAXP+1) if all(p%d for d in range(2,isqrt(p)+1))]
def rmod(p):
 a,b=0,1
 for n in range(1,p*p+1):
  a,b=b,(a+b)%p
  if a==0: return n
 raise AssertionError(p)
def fib(n):
 a,b=0,1
 for _ in range(n):a,b=b,a+b
 return a
rank={p:rmod(p) for p in primes}
assert all(fib(r)%p==0 and 2**r>=p and all(fib(k)%p for k in range(1,r)) for p,r in rank.items())
M=lcm(*rank.values())
R=[prod((F(p-1,p) for p,r in rank.items() if n%r==0),start=F(1)) for n in range(M)]
def crt(ps,rs):
 z=prod(ps)
 return sum(a*(z//p)*pow(z//p,-1,p) for p,a in zip(ps,rs))%z
def checks(shifts,coefs,active,targets):
 N=M//prod(active)
 assert all(M%(q*q) for q in active)
 assert all(rank[p]==q for p,q in ((5,5),(13,7)))
 checked=0; fibers=0; im=0
 pairs=list(product((0,1),repeat=len(active)))
 for j in range(N):
  vals={}
  for bs in pairs:
   r=crt((N,*active),(j,*(t[b] for t,b in zip(targets,bs))))
   vals[bs]=prod((R[(r+k)%M]**c for k,c in zip(shifts,coefs)),start=F(1))
  for bs in pairs:
   for i,v in enumerate(bs):
    if v:continue
    ys=bs[:i]+(1,)+bs[i+1:]
    assert (vals[ys]<vals[bs]) == (coefs[0]>0)
    assert vals[ys]!=vals[bs];checked+=1
  n=max(list(vals.values()).count(v) for v in vals.values())
  assert n<=2;im=max(im,n);fibers+=1
 return [list(shifts),list(coefs),checked,fibers,im]
adj=checks((0,1),(-1,1),(5,7),((1,0),(1,0)))
triple=checks((0,1,4),(1,2,-3),(5,7),((2,0),(1,0)))
limit=10000
tot=list(range(limit+1))
for p in range(2,limit+1):
 if tot[p]==p:
  for j in range(p,limit+1,p):tot[j]-=tot[j]//p
assert all(2*tot[j]**2>=j for j in range(1,limit+1))
assert all(fib(2*n+1)==fib(n)**2+fib(n+1)**2>=2*fib(n)**2 for n in range(1,129))
print(json.dumps({'finiteTotientSquareRootChecks':limit,'finiteFibDoublingChecks':128,'primeCutoff':MAXP,'ranks':rank,'finiteJointPeriod':M,'exactEdgeChecks':adj[2]+triple[2],'tests':[adj,triple],
 'scope':'Finite exact CRT/monotonicity/antichain sanity only; does not prove limit theorem or any Lean statement.'},sort_keys=True))
