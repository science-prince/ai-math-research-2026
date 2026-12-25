from collections import Counter
from functools import lru_cache
from hashlib import sha256
from math import gcd,isqrt,prod
from pathlib import Path
import json,os,resource,time

os.nice(19);os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(100*1024**2,100*1024**2))
resource.setrlimit(resource.RLIMIT_CPU,(5,5))
d=Path(__file__).resolve().parent
orig=(d/'rank-minimal-dyadic-1001-complete-replay.v2.table.json').read_bytes()
assert sha256(orig).hexdigest()=='619e799220cf6d1736444c5ff5405f37d7df9502ff11f7c93202c822e5244bf8'
oldtrim=(d/'rank-residual-upper-trim.table.json').read_bytes()
assert sha256(oldtrim).hexdigest()=='9637326dd1a1a65f638c4c71cf796eee3069718990a9ae2da82d9d5cbbdfba18'
original=json.loads(orig);old_u={row[0]:row[4] for row in json.loads(oldtrim)}
R=Counter();digest=sha256()
@lru_cache(maxsize=512)
def fib(i):
 if i==0:return 0,1
 a,b=fib(i//2);x=a*(2*b-a);y=a*a+b*b
 return (y,x+y) if i%2 else (x,y)
@lru_cache(maxsize=2048)
def lg(b):return ((b+1)**100).bit_length()-1
def margin(n,m,B,L,U):
 d=4 if m%2 else 2; c=100*(7*m//10)//lg(B)
 a0,d0=(1618033,1000000) if m==n+1 else (1000000,1618034)
 A=a0*prod(p-1 for p in L)*prod(U)
 D=d0*prod(p-1 for p in U)*prod(L)
 return B*A**d-(B+d*c)*D**d

def roots(m,L):
 z=fib(m)[0]
 if z==0:raise AssertionError(m)
 for p in L:
  assert z%p==0
  while z%p==0:z//=p
 ls=sorted({u for i in range(1,isqrt(m)+1) if m%i==0 for u in (i,m//i)})
 cs=[r for r in ls if gcd(z,fib(r)[0])>1]
 return [r for r in cs if all(r%p for p in cs if p<r)]

def slots(m,B,rank):
 nn=0
 for r in rank:
  s=(4 if m%2 else (2 if r%2 else 1))*r
  for a in [1,2*r-1 if m%2 else s-1]:
   def ff(X):return 1+(X-a)//s if a<=X else 0
   nn+=ff(B)-ff(1001)
 return nn

select={5732,5765,5935,5984,6110,6159,29204}
samples=[];out=[];t=time.monotonic()
for n,B,m,L,U,Q in original:
 assert B%4==1 and B>=1001 and m in (n,n+1)
 assert L==sorted(set(L)) and U==sorted(set(U))
 assert all(2<=p<=B for p in L+U)
 assert margin(n,m,B,L,old_u[n])>0
 end=(B-1)//4
 ev=sorted({250,end+1}|{(p+2)//4 for p in L+U if 250<(p+2)//4<=end})
 good=None
 for lo,hi in zip(ev,ev[1:]):
  al=4*lo+1; ll=[p for p in L if p<=al];uu=[p for p in U if p<=al]
  assert ll==[p for p in L if p<=4*(hi-1)+1] and uu==[p for p in U if p<=4*(hi-1)+1]
  if margin(n,m,4*(hi-1)+1,ll,uu)<=0:continue
  u=hi-1;l=lo
  while l<u:
   k=(l+u)//2
   if margin(n,m,4*k+1,ll,uu)>0:u=k
   else:l=k+1
  b=4*l+1;assert margin(n,m,b,ll,uu)>0
  if l>lo:assert margin(n,m,b-4,ll,uu)<=0
  good=b,ll,uu;break
 assert good
 b,ll,uu=good
 # Minimal upper subset prefix is sufficient; lower support must remain complete.
 z=0
 while margin(n,m,b,ll,uu[:z])<=0:z+=1
 uu=uu[:z]
 r=roots(m,ll)
 work0,work1=slots(m,B,Q),slots(m,b,r)
 R.update(rows=1,lowered=int(b<B),old_slots=work0,new_slots=work1,lower_primes0=len(L),lower_primes1=len(ll))
 observed=margin(n,m,b,ll,uu);assert observed>0
 digest.update(f'{n}:{b}:{m}:{observed}:{work0}:{work1}\n'.encode())
 if n in select:samples.append([n,B,b,work0,work1])
 out.append([n,b,m,ll,uu,r])
assert R['rows']==454 and R['old_slots']==911385
q=d/'h2-adaptive-minimum-cutoff-exact.table.json'
data=json.dumps(out,separators=(',',':')).encode()
with q.open('xb') as f:f.write(data)
print(json.dumps(dict(counts=R,selected=samples,table_sha256=sha256(data).hexdigest(),exact_margin_digest=digest.hexdigest(),elapsed=round(time.monotonic()-t,3),scope='fixed orientation and known complete old prime front; exact arithmetic minimum cutoff under this rule, work proxy only'),sort_keys=True))
