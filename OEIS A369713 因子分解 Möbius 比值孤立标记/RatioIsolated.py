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
total=[0]*8
for n in range(2,1001):
 r=check(n)
 for i,v in enumerate(r):total[i]+=v
print('n=2..1000 total partitions, total |mu|, isolated partitions, isolated |mu|, old isolated partitions, old isolated |mu|, new-only count, H sum:',total)
for n in [2**9,2**12,2**16,2**18,2**5*3**4,2**6*3**5,2**4*3**3*5**2,2**5*3**4*5**2]:
 print('n',n,'stats',check(n))
x=(4,8,16)
print('example',prod(x),x,'mu',mob(x),'coarsenings',len(coarse(x)))