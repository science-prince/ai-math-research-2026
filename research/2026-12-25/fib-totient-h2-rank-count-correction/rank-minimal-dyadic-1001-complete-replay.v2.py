
import os,resource,time,hashlib,json,heapq
from math import gcd,isqrt,lcm,prod
from collections import Counter,defaultdict
os.nice(19)
os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(180*1024**2,180*1024**2))
resource.setrlimit(resource.RLIMIT_CPU,(70,70))
B=int(__import__('sys').argv[1]);lo,hi=4501,31504
def fib(n):
 if n==0:return 0,1
 a,b=fib(n//2);v=a*(2*b-a);w=a*a+b*b
 return (w,v+w) if n%2 else (v,w)
P=[p for p in range(2,B+1) if all(p%d for d in range(2,isqrt(p)+1))]
rs=[]
for p in P:
 a,b=0,1;k=0
 while True:
  a,b=b,(a+b)%p;k+=1
  if not a:break
 rs.append(k)
front=[[] for _ in range(hi+2-lo)]
for p,r in zip(P,rs):
 for n in range(((lo+r-1)//r)*r,hi+2,r):front[n-lo].append(p)
prodfront=[(prod(p-1 for p in L),prod(L)) for L in front]
# Validated prime-smooth F_r for a fixed range: fully strip only primes listed by exact rank.
smooth=[]
a,b=0,1
for r in range(1,1025):
 a,b=b,a+b;c=a
 for p,k in zip(P,rs):
  if r%k==0:
   assert c%p==0
   while c%p==0:c//=p
 if c==1:smooth.append(r)
S=set(smooth)
# Additional candidate sieve. No primality assumption for any selected surrogate.
Q=10**12; wheel=3*5*7*11*13*17*19*23*29
def dset(n):
 A=set()
 for d in range(1,isqrt(n)+1):
  if n%d==0:
   A.update((d,n//d))
 return A-S
def admissible(n,c,signed):
 h=[];d=4 if n%2 else 2
 for r in dset(n):
  step=lcm(r,d)
  for sign in (1,-1):
   v=next((sign+j*r for j in range(d) if (sign+j*r)%d==1),None)
   if v is None:continue
   h.append((v+((B+1-v+step-1)//step)*step,step,sign))
 heapq.heapify(h)
 shown=None;u=0;set0=[]
 while h and len(set0)<c:
  v,step,sign=heapq.heappop(h)
  heapq.heappush(h,(v+step,step,sign))
  if v==shown or gcd(wheel,v)>1:continue
  if signed and ((v%5 in (1,4)) != (sign==1)):continue
  shown=v;u+=Q//v+1;set0.append(v)
 return u,set0
def tail_bounds(m,c):
 d=4 if m%2 else 2
 return B,d,c  
L=((B+1)**100).bit_length()-1
assert 2**L <= (B+1)**100 < 2**(L+1)
print(json.dumps(dict(corrected_per_divisor_log2_100=L)),flush=True)
def rat_old(A,D,d,c):
 return B*A**d > (B+d*c)*D**d
def rat_linear(A,D,cap):
 return A*(Q-cap)>D*Q

from functools import lru_cache
def boundaries(num,den,top):
 bs=[B]
 while bs[-1]<top:bs.append((bs[-1]*num+den-1)//den)
 return bs
Bb=[boundaries(2,1,2**25),boundaries(3,2,2**25),boundaries(5,4,2**25)]
Wb=[[Q//(b+1)+1 for b in bs] for bs in Bb]
# Interval counts may double-count two signs. Each individual count is an upper bound.
@lru_cache(maxsize=32768)
def apCounts(r,d,which,w):
 bs=Bb[which]; step=lcm(r,d)
 A=[0]*(len(bs)-1)
 for sgn in (1,-1):
  a=next((sgn+k*r for k in range(d) if (sgn+k*r)%d==1),None)
  if a is None:continue
  stepw=lcm(step,w)
  for j in range(stepw//step):
   v=a+step*j
   if gcd(v,w)!=1:continue
   u=(B-v)//stepw
   for i,b in enumerate(bs[1:]):A[i]+=(b-v)//stepw-u
 return A
def bins(n,c,which,w,capr):
 d=4 if n%2 else 2
 A=[0]*(len(Bb[which])-1)
 for r in dset(n):
  Cp=100*(7*r//10)//L if capr else c
  if Cp==0:continue
  for i,v in enumerate(apCounts(r,d,which,w)):A[i]+=min(Cp,v)
 ww=Wb[which]
 return c*ww[-1]+sum(min(c,a)*(ww[i]-ww[i+1]) for i,a in enumerate(A))

def mins(D):
 out=[]
 for r in sorted(D):
  if all(r%u for u in out):out.append(r)
 return set(out)
def countpair(n,cap,kind,w):
 d=4 if n%2 else 2
 allr=dset(n);mini=mins(allr);A=[0]*(len(Bb[kind])-1);M=list(A)
 for r in allr:
  Cp=100*(7*r//10)//L
  for i,x in enumerate(apCounts(r,d,kind,w)):
   A[i]+=min(Cp,x)
   if r in mini:M[i]+=x
 return [min(cap,a,m) for a,m in zip(A,M)]
def dyadic(n,cap,w):
 U=countpair(n,cap,0,w);N=len(U)
 return B*(2**N),cap+sum(2**(N-1-i)*a for i,a in enumerate(U))
def general(n,cap,kind,w):
 U=countpair(n,cap,kind,w);ww=Wb[kind]
 return Q,cap*ww[-1]+sum(a*(ww[i]-ww[i+1]) for i,a in enumerate(U))
methods=[('simple-dyadic',0,1)]
cnt=Counter(); res=[]; z=Counter();hh=hashlib.sha256(); tm=time.monotonic(); baseCount=0
for n in range(lo,hi+1):
 x,dx=prodfront[n-lo];y,dy=prodfront[n+1-lo]
 dirs=((1618033*y*dx,10**6*x*dy,n+1),(10**6*x*dy,1618034*y*dx,n))
 if any(rat_old(A,D,4 if m%2 else 2,100*(7*m//10)//L) for A,D,m in dirs):
  baseCount+=1;continue
 for j,(_,k,w) in enumerate(methods):
  for A,D,m in dirs:
   if A<=D:continue
   cap=100*(7*m//10)//L
   Q0,t=(dyadic(m,cap,w) if k==0 else general(m,cap,k,w))
   if A*(Q0-t)>D*Q0:cnt[j]+=1;z[j,m-n]+=1;hh.update(f'{n}:{j}:{m-n}\n'.encode());break
  else:continue
  break
 else:res.append(n);hh.update(f'{n}:none\n'.encode())
upper=2000001;sv=bytearray(b'\1')*(upper+1);sv[:2]=b'\0\0'
for p in range(2,isqrt(upper)+1):
 if sv[p]:sv[p*p::p]=bytes((upper-p*p)//p+1)
def tree(A):
 if len(A)<=32:return prod(A),A,None
 k=len(A)//2;L=tree(A[:k]);R=tree(A[k:]);return L[0]*R[0],L,R
def decomp(t,q,out):
 if q==1:return
 if t[2] is None:
  out.extend(p for p in t[1] if q%p==0);return
 g=gcd(q,t[1][0]);decomp(t[1],g,out);decomp(t[2],q//g,out)
BB=[4001,12001,24001,50001,99989,150001,300001,500001,750001,1000001,1500001,2000001]
from bisect import bisect_right
PP=[p for p in range(B+1,upper+1) if sv[p]]
T=[];prev=0
for b in BB:
 v=bisect_right(PP,b);T.append((b,tree(PP[prev:v]),((b+1)**100).bit_length()-1));prev=v
hist=Counter(); data=[]; still=[]
for n in res:
 F,G=fib(n)
 U=list(front[n-lo]);V=list(front[n+1-lo])
 for b,tr,l in T:
  u=[];v=[];q=gcd(F,tr[0]);r=gcd(G,tr[0]);decomp(tr,q,u);decomp(tr,r,v)
  assert prod(u)==q and prod(v)==r
  U.extend(u);V.extend(v)
  x,dx=prod(p-1 for p in U),prod(U);y,dy=prod(p-1 for p in V),prod(V)
  dirs=((1618033*y*dx,10**6*x*dy,n+1,V,U),(10**6*x*dy,1618034*y*dx,n,U,V))
  found=False
  for A,D,m,low,up in dirs:
   d=4 if m%2 else 2;c=100*(7*m//10)//l
   if b*A**d>(b+d*c)*D**d:
    hist[b]+=1;data.append((n,b,m,list(low),list(up)));found=True;break
  if found:break
 else:still.append(n)


def allD(m):
 d=set()
 for i in range(1,isqrt(m)+1):
  if m%i==0:d.update((i,m//i))
 return d
Fcached=lru_cache(maxsize=4096)(fib)
def ap_slots(m,b,rr):
 d=4 if m%2 else 2
 ans=0
 for r in rr:
  step=lcm(r,d)
  for s in (1,-1):
   a=next((s+j*r for j in range(d) if (s+j*r)%d==1),None)
   if a is None:continue
   ans+=(b-a)//step-(B-a)//step
 return ans
summary=Counter();checks=[];peak=(0,0,0,0)
for n,b,m,L0,U0 in data:
 FM=fib(m)[0];K=FM
 for p in L0:
  while K%p==0:K//=p
 assert gcd(K,prod(L0))==1
 ds=[r for r in allD(m) if gcd(K,Fcached(r)[0])>1]
 ma=mins(ds)
 live=ap_slots(m,b,ma);before=ap_slots(m,b,mins(dset(m)))
 if live>peak[0]:peak=(live,n,b,len(ma))
 summary['before']+=before;summary['after']+=live
 summary['regular_wheel']+=48*((b-B)//210+2)
 summary['trimmed_divisors']+=len(allD(m))-len(ds)
 summary['minimal_classes']+=len(ma)
 checks.append((n,b,m,L0,U0,sorted(ma)))
print(json.dumps(dict(cutoff=B,base=baseCount,dyadic=sum(cnt.values()),residual=len(res),rest_by_cutoff=sorted(hist.items()),
 all=baseCount+sum(cnt.values())+sum(hist.values()),no_gap=not still,slots=summary,heaviest=peak,
 digest=hashlib.sha256(json.dumps(checks,separators=(',',':')).encode()).hexdigest(),elapsed=round(time.monotonic()-tm,3)),sort_keys=True))
