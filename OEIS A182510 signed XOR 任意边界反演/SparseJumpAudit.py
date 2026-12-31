
import random,time,hashlib,json
rand=random.Random(3613214); start=time.monotonic()
A={-2:0,-1:0,0:0,1:1}
for n in range(2,39): A[n]=(A[n-1]^n)-A[n-2]
for n in range(-3,-14,-1): A[n]=(A[n+1]^(n+2))-A[n+2]
assert max(abs(v) for v in A.values())<128
assert (A[4],A[21],A[23],A[24],A[36],A[38])==(-8,-9,0,56,0,-109)
def F(i,z,n):
 q=A[i-1]//128;t=i//128
 return ((z+q)^(n+t))-(q^t)
def dense(j,X,Y,N):
 W={j:X,j+1:Y}
 for i in range(j+2,39):W[i]=F(i,W[i-1],N)-W[i-2]
 for k in range(j-1,-14,-1):W[k]=F(k+2,W[k+1],N)-W[k+2]
 return W
def d(z,N):
 return (((z^N)-1)^N)+1-z
def d2(z,N):
 w=z^N
 if not w:return -2*N
 r=(w&-w).bit_length()-1
 return -2*(N%(1<<r))+(1<<(r+1))*((N>>r)&1)
def img(N):
 return {-2*N,*[-2*(N%(1<<r))+(1<<(r+1))*((N>>r)&1) for r in range(N.bit_length())]}
def check(W,N):
 s=img(N)
 assert len(s)==1+(N^(N>>1)).bit_count(), (N,s)
 for end,left,right in [(-2,4,2),(-13,38,36),(36,21,23)]:
  assert d(W[right],N)==d2(W[right],N)
  assert (W[end]==0)==(W[left]==d(W[right],N)), (end,N,W)
  if W[end]==0:
   assert W[left] in s and W[left]%4==2 and abs(W[left])<=2*N
   if end==36:assert W[24]==0 and abs(W[0])<=16*N
   if end==-13:assert all(W[j]==0 for j in range(-1,36,3))
dig=hashlib.sha256()
for _ in range(12000):
 N=rand.randrange(1,1<<20)|1
 x=rand.randrange(-(1<<24),1<<24);y=rand.randrange(-(1<<24),1<<24)
 W=dense(0,x,y,N);check(W,N)
 dig.update(json.dumps([N,x,y,[W[j] for j in [-13,-2,2,4,21,23,24,36,38]]],
                       separators=(',',':')).encode()+b'\n')
for j in [-13,-2,36]:
 for i in range(3500):
  N=rand.randrange(1,1<<33)|1
  W=dense(j,0,rand.randrange(-(1<<40),1<<40),N)
  check(W,N);assert W[j]==0
small=0
for N in range(1,1024,2):
 L=1<<N.bit_length()
 vals=set(d(z,N) for z in range(L))
 assert vals==img(N) and len(vals)==1+(N^(N>>1)).bit_count()
 assert all(v%4==2 and abs(v)<=2*N for v in vals)
 small+=L
print('SPARSE_JUMP_AUDIT arbitrary=12000 forced=10500 image_probes=%d sha=%s seconds=%.3f'
      %(small,dig.hexdigest(),time.monotonic()-start))
