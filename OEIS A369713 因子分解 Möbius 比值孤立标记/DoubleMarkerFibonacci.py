from functools import lru_cache
from math import isqrt, factorial, prod
from collections import Counter
@lru_cache(None)
def facs(n,lo=2):
 if n==1: return ((),)
 out=[(n,)] if n>=lo else []
 for d in range(lo,isqrt(n)+1):
  if n%d==0:
   out += [(d,)+x for x in facs(n//d,d)]
 return tuple(out)
@lru_cache(None)
def coarse(x):
 out={x}
 for i in range(len(x)):
  if i>0 and x[i]==x[i-1]:continue
  for j in range(i+1,len(x)):
   if j>i+1 and x[j]==x[j-1]:continue
   y=tuple(sorted(x[:i]+x[i+1:j]+x[j+1:]+(x[i]*x[j],)))
   out.update(coarse(y))
 return frozenset(out)
@lru_cache(None)
def mob(x):
 if len(x)<=1:return 1
 return -sum(mob(y) for y in coarse(x) if y!=x)
def subprod(x):
 p={1}
 for z in x:p|={u*z for u in p}
 return p
def uniqueprime(w,s):
 # Equivalent to some prime of w not dividing prod(s).
 from math import gcd
 v=w; t=prod(s)
 while True:
  g=gcd(v,t)
  if g==1:return v>1
  v//=g
def hcount(n):
 return sum(factorial(len(x))//prod(factorial(m) for m in Counter(x).values()) for x in facs(n))
def check(n):
 allx=facs(n);amt=oldamt=newamt=0;count=oldcount=newcount=0
 for x in allx:
  m=mob(x);amt+=abs(m)
  marks=[]
  old=any(uniqueprime(w,x[:i]+x[i+1:]) for i,w in enumerate(x))
  if old:oldamt+=abs(m);oldcount+=1
  for i,w in enumerate(x):
   s=x[:i]+x[i+1:];R=subprod(s)
   if all(w*r not in R for r in R):
    expected=(-1)**len(s)*factorial(len(s))//prod(factorial(z) for z in Counter(s).values())
    # Negative denominator division exact by multinomial.
    assert m==expected,(n,x,w,m,expected)
    marks.append(w)
  if marks:
   count+=1;newamt+=abs(m)
   if not old:newcount+=1
  assert not old or bool(marks)
 assert newamt<=hcount(n)
 return [len(allx),amt,count,newamt,oldcount,oldamt,newcount,hcount(n)]

# Aggregate signed sums, exact distinct-coarsening recurrence.
def md(d,a):
 return sum(mob(tuple(sorted((3,3*2**d)+l))) for l in facs(2**a))
for a in range(10):
 vals=[md(d,a) for d in range(13)]
 exp=[-1 if a==0 else (1 if d==0 else 2) if a==1 else (0 if d==0 else -1) if a==2 else 0 for d in range(13)]
 assert vals==exp
 print("aggregate",a,vals,flush=True)
F=[0,1]
for i in range(2,40):F.append(F[-1]+F[-2])
for a in range(21):
 m=mob((2,)*a+(3,3))
 j=a//2; e=F[j+3]-1 if a%2 else -(2*F[j+1]-1)
 assert m==e
 print("bottom",a,m,flush=True)
for s in range(13):
 for d in range(1,11):
  x=tuple(sorted((3,3*2**d)+(2,)*s));m=mob(x);r=s-d-3
  e=(-1)**(s+1)*(s+1+(sum((r-2*j+1)*F[j+1] for j in range(r//2+1)) if r>=0 else 0))
  assert m==e,(s,d,m,e)
print("130 generalized singleton values pass; d=1..10,s=0..12")