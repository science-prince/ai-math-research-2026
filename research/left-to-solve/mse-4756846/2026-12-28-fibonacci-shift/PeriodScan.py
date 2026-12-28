"""Exact specialized Fibonacci-quotient scan; a PRP hit is not a prime proof.
Args: n_first n_last trial_limit cpu_budget_seconds p [p...]
No writes or network. Exit 0 even at a budget boundary; consult final exact range.
"""
import sys,ctypes as C,ctypes.util,hashlib,time
from math import gcd,isqrt,prod
import numpy as np
from math import log10
n0,n1,B,budget,*P=map(int,sys.argv[1:])
assert 2<=n0<=n1 and B>=3000 and all(p in (53,73,107,113) for p in P)
t0=time.monotonic()
gmp=C.CDLL(ctypes.util.find_library('gmp'))
class Z(C.Structure):
 _fields_=[('alloc',C.c_int),('size',C.c_int),('limb',C.POINTER(C.c_ulong))]
ptr=C.POINTER(Z)
def bind(name,a,r=None):
 f=getattr(gmp,'__gmpz_'+name);f.argtypes=a;f.restype=r;return f
init=bind('init',[ptr]);clear=bind('clear',[ptr])
parse=bind('set_str',[ptr,C.c_char_p,C.c_int],C.c_int)
set_ui=bind('set_ui',[ptr,C.c_ulong]);sub_ui=bind('sub_ui',[ptr,ptr,C.c_ulong])
gcdz=bind('gcd',[ptr,ptr,ptr]);powm=bind('powm',[ptr,ptr,ptr,ptr])
cmp_ui=bind('cmp_ui',[ptr,C.c_ulong],C.c_int)
cmp=bind('cmp',[ptr,ptr],C.c_int)
fdiv_ui=bind('fdiv_ui',[ptr,C.c_ulong],C.c_ulong)
get_str=bind('get_str',[C.c_char_p,C.c_int,ptr],C.c_char_p);zsize=bind('sizeinbase',[ptr,C.c_int],C.c_size_t)
prp=bind('probab_prime_p',[ptr,C.c_int],C.c_int)
def z():
 v=Z();init(v);return v
def zload(v,n):
 assert parse(v,format(n,'x').encode(),16)==0
def itoz(v):
 b=C.create_string_buffer(zsize(v,16)+2)
 get_str(b,16,v);return int(b.value,16)
def product(L):
 if len(L)<40:return prod(L)
 k=len(L)//2;return product(L[:k])*product(L[k:])
def small_period(p,d):
 a,b=0,1;j=0;out=[]
 while True:
  vanishes=((a+b)%d==0) if d==p else ((a+b)%d!=0 and (pow(a,p,d)+pow(b,p,d))%d==0)
  if vanishes:out.append(j)
  j+=1
  a,b=b,(a+b)%d
  if a==0:
   assert b;return j,out
  assert j<=d+1
def poly(a,b,p):
 # Horner: f(X,Y)=sum (-1)^i X^(p-1-i)Y^i for odd p.
 h=1;t=1
 for _ in range(1,p):
  t*= -b; h=a*h+t
 return h
F=[0,1]
for i in range(n1+max(P)+2): F.append(sum(F[-2:]))
def exact_crt(p,n):
 x,L=0,1;m=(p-1)//2
 for k in range(1,p):
  M=F[n+k]
  v=poly(F[k],-F[k-1],p)
  if ((n+k)*m)%2:v=-v
  d=gcd(L,M);B1=M//d
  assert (v-x)%d==0
  x+=L*((v-x)//d*pow(L//d,-1,B1)%B1)
  L*=B1
 assert L>pow(F[n+1],p-1)
 return x
def ordinary(p,n):
 a,b=F[n:n+2];N,r=divmod(pow(a,p)+pow(b,p),a+b)
 assert not r and N>2
 return N
N,E,A,R,G=[z() for _ in range(5)]
set_ui(A,2)
sieve=np.ones((B+1)//2,dtype=np.bool_)
sieve[0]=False
for ell in range(3,isqrt(B)+1,2):
 if sieve[ell//2]:sieve[ell*ell//2::ell]=False
mark={}; prime_lists={}; giant={}
for p in P:
 arr=[0]*(n1+1)
 selected=[p]+[(int(j)+1)*2*p+1 for j in np.flatnonzero(sieve[p::p])]
 small=[r for r in selected if r<=3000]
 high=[r for r in selected if r>3000]
 for r in small:
  t,phases=small_period(p,r)
  for j in phases:
   for n in range(n0+(j-n0)%t,n1+1,t):
    if arr[n]==0:arr[n]=r
 mark[p]=arr;prime_lists[p]=high
 giant[p]=z();zload(giant[p],product(high))
 for n in [n0,(n0+n1)//2,n1]:
  assert exact_crt(p,n)==ordinary(p,n)
 print('SETUP',p,'period-primes',len(small),'period-hits',sum(bool(x) for x in arr),
       'extra-primes',len(high),'digits at ends',int(log10(2)*ordinary(p,n0).bit_length()),int(log10(2)*ordinary(p,n1).bit_length()),flush=True)
del sieve
counts={p:[0,0,0,0] for p in P}
elapsed={p:0.0 for p in P}
logs={p:hashlib.sha256() for p in P}
hits={};last=n0-1
for n in range(n0,n1+1):
 for p in P:
  if p in hits:continue
  q=ordinary(p,n)
  ell=mark[p][n]
  if ell:
   assert 1<ell<q and q%ell==0
   counts[p][0]+=1; logs[p].update(('%d D %d\n'%(n,ell)).encode())
   continue
  zload(N,q);gcdz(G,giant[p],N)
  if cmp_ui(G,1)>0:
   ell=itoz(G) if cmp(G,N)!=0 else next(r for r in prime_lists[p] if q%r==0)
   assert 1<ell<q and q%ell==0
   counts[p][1]+=1;logs[p].update(('%d D %d\n'%(n,ell)).encode())
   continue
  sub_ui(E,N,1);put=time.monotonic()
  powm(R,A,E,N);elapsed[p]+=time.monotonic()-put
  if cmp_ui(R,1)!=0:
   counts[p][2]+=1;logs[p].update(('%d F %d\n'%(n,fdiv_ui(R,1000000007))).encode())
  else:
   k=prp(N,24);counts[p][3]+=1
   assert exact_crt(p,n)==q
   print('BASE2_PASS',p,n,q.bit_length(),k,hashlib.sha256(format(q,'x').encode()).hexdigest(),flush=True)
   if k>0:hits[p]=n
 last=n
 if n%20==0:print('THROUGH',n,counts, {p:round(elapsed[p],3) for p in P},'wall',round(time.monotonic()-t0,3),'prp',hits,flush=True)
 if time.monotonic()-t0>budget or len(hits)==len(P):break
print('FINAL','range',n0,last,'trial_limit',B,'counts',counts,'hits',hits,'digest',
 {p:h.hexdigest() for p,h in logs.items()},'seconds',round(time.monotonic()-t0,3), flush=True)
for v in N,E,A,R,G,*giant.values():clear(v)
