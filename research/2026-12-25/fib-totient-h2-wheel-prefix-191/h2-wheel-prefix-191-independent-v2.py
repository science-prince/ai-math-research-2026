from functools import lru_cache
from math import gcd,isqrt,lcm,prod
from pathlib import Path
import hashlib,json,os,resource,sys,time

os.nice(19)
os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(100*1024**2,100*1024**2))
resource.setrlimit(resource.RLIMIT_CPU,(5,5))
B=1001
D=Path(__file__).resolve().parent
inp=(D/'rank-minimal-dyadic-1001-complete-replay.v2.table.json').read_bytes()
assert hashlib.sha256(inp).hexdigest()=='619e799220cf6d1736444c5ff5405f37d7df9502ff11f7c93202c822e5244bf8'
expect=(D/'h2-wheel-prefix-191.traces.json').read_bytes()
T=json.loads(inp)
assert len(T)==454 and len(set(r[0] for r in T))==len(T)
smooth={1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,19,20,21,22,24,26,27,28,30,36,42,44,88}
wheelsets=[(),(2,3,5),(2,3,5,7),(2,3,5,7,11),(2,3,5,7,11,13)]
endpts=[B*(2**j) for j in range(1,16)]
log=((B+1)**100).bit_length()-1
assert log==996
pp=[p for p in range(2,B+1) if all(p%d for d in range(2,isqrt(p)+1))]
assert len(pp)==168
@lru_cache(None)
def fib(n):
 if n==0: return 0,1
 a,b=fib(n//2)
 r,s=a*(2*b-a),a*a+b*b
 return (s,r+s) if n%2 else (r,s)
@lru_cache(None)
def front(n):
 f=fib(n)[0]; L=[p for p in pp if f%p==0]
 return prod(p-1 for p in L),prod(L)

def cap(k): return 100*(7*k//10)//log
def divisors(m):
 return sorted({q for i in range(1,isqrt(m)+1) if m%i==0 for q in (i,m//i)}-smooth)

def terms(ps):
 z=[(1,1)]
 for p in ps: z += [(a*p,-c) for a,c in z]
 return z

def crtcount(a,s,div):
 obj=[]
 for d,sgn in div:
  g=gcd(s,d)
  if a%g: continue
  u=d//g
  j=0 if u==1 else (-a//g)*pow(s//g,-1,u)%u
  obj.append((sgn,a+s*j,s*u,(B-(a+s*j))//(s*u)))
 return obj

@lru_cache(None)
def prefixes(r,d,wid):
 s=lcm(r,d)
 # Solve the two sign anchors independently via congruence in the primal spacing.
 a=next((-1+j*r)%s or s for j in range(d) if (-1+j*r)%d==1)
 W=wheelsets[wid]; div=terms(W)
 cp=crtcount(1,s,div)+crtcount(a,s,div)
 return [sum(z*((x-a0)//s0-below) for z,a0,s0,below in cp) for x in endpts]

def try_dir(m,A,D,wid):
 if A<=D:return
 d=4 if m%2 else 2; C=cap(m)
 divs=divisors(m); mds=[r for r in divs if all(r%a for a in divs if a<r)]
 allpref=[(cap(r),prefixes(r,d,wid)) for r in divs]
 minpref=[prefixes(r,d,wid) for r in mds]
 w=0
 for j,q in enumerate(endpts):
  b=min(C,sum(min(c,p[j]) for c,p in allpref),sum(p[j] for p in minpref))
  w=2*w+b
  margin=A*(q-C-w)-D*q
  if margin>0: return [m,j+1,q,C+w,str(margin)]

cases=[]
for n,*_ in T:
 a,da=front(n); b,db=front(n+1)
 cases.append((n,a,da,b,db))
out=[]
t=time.monotonic()
for wid,W in enumerate(wheelsets):
 left=[]; passed=[]
 for n,a,da,b,db in cases:
  p=try_dir(n+1,1618033*b*da,10**6*a*db,wid) or try_dir(n,10**6*a*db,1618034*b*da,wid)
  if p:passed.append([n,*p])
  else:left.append((n,a,da,b,db))
 cases=left
 out.append([prod(W),passed,len(cases)])
assert out==json.loads(expect)
assert [len(x[1]) for x in out]==[0,140,17,22,12]
summary=dict(total=454,covered=sum(len(x[1]) for x in out),remaining=len(cases),still=[a[0] for a in cases],
 counts=[[w,len(p),left] for w,p,left in out],replay='inclusion-exclusion over the wheel via modular congruence',
 input_sha256=hashlib.sha256(inp).hexdigest(),traces_sha256=hashlib.sha256(expect).hexdigest())
print(json.dumps(summary,sort_keys=True,separators=(',',':')),flush=True)
