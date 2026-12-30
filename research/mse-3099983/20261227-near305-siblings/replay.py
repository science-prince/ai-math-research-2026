import sys
INPUT=open(sys.argv[1],encoding='utf-8').read()
import math,itertools as it,json
from sympy import primerange
Z=json.loads(INPUT)
A=Z['A'];B=sorted(Z['B']+[327520049175225])
assert len(A)==len(set(A))==5 and len(B)==len(set(B))==6
W=[[math.isqrt(a+b) if (math.isqrt(a+b)**2==a+b) else None for b in B] for a in A]
miss=[(i,j,A[i]+B[j]) for i,j in it.product(range(5),range(6)) if W[i][j] is None]
assert len(miss)==2 and all(i==4 for i,j,n in miss)
M=[]
for i,j,n in miss:
 p=next(int(p) for p in primerange(2,80) if n%p not in {x*x%p for x in range(p)})
 M.append([i,j,n,p,n%p,math.isqrt(n)])
known=[[360,19240,41535,79560,161928],[360,19240,41535,51480,161928]]
OA=tuple(r*r-360**2 for r in [360,24696,39060,81480,131460])
def sig(A,B):
 a=tuple(x-A[0] for x in A);b=tuple(x-B[0] for x in B);s=A[0]+B[0];d=math.gcd(*a,*b,s)
 x=tuple(v//d for v in a);y=tuple(v//d for v in b)
 return min(x,y),max(x,y),s//d
orig=[sig(OA,tuple(x*x for x in b)) for b in known]
sig1,sig2=(sig(A,[y for h,y in enumerate(B) if h!=j]) for i,j,n in miss)
assert sig1!=sig2 and sig1 not in orig and sig2 not in orig
print('DATA',json.dumps({'A':A,'B':B,'matrix':W,'missing':M,'primitive_gcd_all':math.gcd(*(x for r in W for x in r if x is not None)),'primitive_sibling_gcds':[math.gcd(*(r[k] for r in W for k in range(6) if k!=j and r[k] is not None)) for i,j,n in miss]}))
