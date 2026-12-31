
import sys,time,hashlib,json
from collections import Counter
W,BASE,CHUNK,LOW=map(int,sys.argv[1:])
assert LOW<W and 0<=CHUNK<=BASE<W
T=3*(1<<CHUNK);TM=(1<<T)-1
start=time.monotonic()
def mask(n):return (1<<n)-1
def repeat(x,p,L):
 while p<L:x|=x<<p;p*=2
 return x&mask(L)
def inv(D,L,m=None):
 if m is None:m=mask(L)
 x=(D^D<<1)&m
 d=3
 while d<L:
  x^=(x<<d)&m;d*=2
 return x
def carrynext(C,l):
 M=1<<l;P=3*M;L=2*P
 C=repeat(C,P,L);E=repeat(mask(M)<<M,2*M,L)
 B=inv(C^E,L);X=B<<2;Y=(B<<1)^E
 return ((X&C)|((X|C)&~Y))&mask(L)
def word_chunk_bit(l,n,T):
 # index bit l restricted to n..n+T-1
 M=1<<l;n&=2*M-1
 d=min(T,M-(n&(M-1)))
 z=mask(d) if n>=M else 0
 b=n<M
 while d<T:
  k=min(T-d,M)
  if b:z|=mask(k)<<d
  d+=k;b=not b
 return z
sample_count=0
# sample actual boundary register pair at every relevant odd multiplier residue
queries=[set() for _ in range(W)]
for k in range(LOW,W):
 rmax=min(W-k,6)
 for u in range(1,1<<rmax,2):
  sample_count+=1
  for l in range(k,k+rmax):
   P=3<<l
   for j in (0,1):queries[l].add(((3*u<<k)+j)%P)
for l in range(LOW,W):
 P=3<<l
 queries[l].update((P,P+1))
bits=[{} for _ in range(W)]
C=0
for l in range(BASE):
 if queries[l]:
  P=3<<l;M=1<<l;L=P+2
  E=repeat(mask(M)<<M,2*M,L)
  B=inv(repeat(C,P,L)^E,L)
  bits[l].update((z,(B>>z)&1) for z in queries[l])
 C=carrynext(C,l)
P0=3<<BASE
raw=C.to_bytes((P0+7)//8,'little')
c0=[]
if T>=8:
 assert T%8==0
 c0=[int.from_bytes(raw[d:d+T//8],'little') for d in range(0,len(raw),T//8)]
else:
 c0=[(C>>d)&TM for d in range(0,P0,T)]
assert len(c0)*T==P0
del C,raw
Q=[sorted(q) for q in queries];at=[0]*W
last=[[0,0] for _ in range(W)]
stop=max(max(q) for q in Q if q)
t0=time.monotonic()
for n in range(0,stop+1,T):
 C=c0[(n//T)%len(c0)]
 for l in range(BASE,W):
  M=1<<l
  E=word_chunk_bit(l,n,T)
  q,p=last[l]
  B=inv(C^E^(p^q)^(p<<1),T,TM)
  z=at[l]; ls=Q[l]
  while z<len(ls) and ls[z]<n+T:
   assert n<=ls[z]
   bits[l][ls[z]]=(B>>(ls[z]-n))&1
   z+=1
  at[l]=z
  last[l]=[(B>>(T-2))&1,(B>>(T-1))&1]
  if l+1<W:
   X=(B<<2)|q|(p<<1); Y=((B<<1)|p)^E
   C=((X&C)|((X|C)&~Y))&TM
 if n%(64*T)==0:
  print('stream',n,'of',stop,round(time.monotonic()-t0,3),flush=True)
for l in range(LOW,W):
 assert len(bits[l])==len(queries[l]), (l,len(bits[l]),len(queries[l]))
def shift(l,p):
 P=3<<l
 A=bits[l][P];B=bits[l][P+1]^(l==0)
 return (A,B,A^B^1)[p]
def dig(l,n):
 turns,r=divmod(n,3<<l)
 return bits[l][r]^((turns&1)*shift(l,n%3))
def quot(k,u,j,r):
 n=(3*u<<k)+j
 return sum(dig(k+h,n)<<h for h in range(r))
a={0:0,1:1,-1:0,-2:0}
for i in range(2,37):a[i]=(a[i-1]^i)-a[i-2]
for j in range(-3,-14,-1):a[j]=(a[j+1]^(j+2))-a[j+2]
offsets=(-13,-12,-2,0,36)
def tests(X,Y,N,r):
 m=mask(r)
 X,Y=X&m,Y&m
 x,y=X,Y
 for i in range(2,37):
  q=a[i-1]//128
  x,y=y,((((y+q)^(N)) - q)-x)&m
 vx=y;x,y=X,Y
 neg={}
 for j in range(-1,-14,-1):
  i=j+2;q=a[i-1]//128;t=i//128
  z=(((x+q)^(N+t))-(q^t)-y)&m
  x,y=z,x;neg[j]=z
 for rr in range(1,r+1):
  zz=mask(rr)
  assert ((neg[-2]&zz)==0)==((Y&zz)==0)
  assert ((neg[-13]&zz)==0)==(((X^Y^N)&zz)==0)
 return (neg[-13],neg[-12],neg[-2],X,vx)
records=[]
for k in range(LOW,W):
 rmax=min(W-k,6)
 for u in range(1,1<<rmax,2):
  X,Y=quot(k,u,0,rmax),quot(k,u,1,rmax)
  v=tests(X,Y,3*u,rmax)
  assert v[3]==X
  records.append([k,u,rmax,X,Y,list(v)])
 for r in range(1,rmax+1):
  rr=[x for x in records if x[0]==k and x[1]<1<<r]
  masks=[sum((not (v&mask(r)))<<i for i,v in enumerate(x[-1])) for x in rr]
  print('GATE',k,r,'s',tuple(shift(k,p) for p in range(3)),'uMask',[[x[1],m] for x,m in zip(rr,masks)],'offsetSurv',[sum((m>>i)&1 for m in masks) for i in range(5)],'any',sum(bool(m) for m in masks))
if W<=14:
 byn={}
 for k,u,r,X,Y,v in records:
  n=3*u<<k
  for q in (n,n+1,*[n+x for x in offsets]):
   assert q>=0
   byn[q]=None
 x=y=0;md=mask(W)
 for n in range(max(byn)+1):
  x,y=y,((y^n)-x)&md
  if n in byn:byn[n]=y
 for k,u,r,X,Y,v in records:
  n=3*u<<k
  assert (X,Y)==((byn[n]>>k)&mask(r),(byn[n+1]>>k)&mask(r)), (k,u,X,Y)
  assert v==[(byn[n+j]>>k)&mask(r) for j in offsets], (k,u,v)
 print('DIRECT_ALL_BOUNDARIES',len(records),'checks',len(byn))
print('RECORDS',json.dumps(records,separators=(',',':')),flush=True)
print('SUMMARY',W,BASE,CHUNK,LOW,'samples',sample_count,'last_time',stop,'seconds',time.monotonic()-start,'sha',hashlib.sha256(json.dumps(records,separators=(',',':')).encode()).hexdigest(),flush=True)
