
import random,itertools,time
rand=random.Random(182510);when=time.monotonic()
def target(xy,m,c,r):
 x,y=xy
 return (y,((y^m)-x-c)&((1<<r)-1))
def triple(xy,m,label,r):
 for j in range(3):xy=target(xy,m,(label>>j)&1,r)
 return xy
def subsets(pattern):
 yield from (tuple(pattern[i] for i in range(len(pattern)) if flags>>i&1) for flags in range(1<<len(pattern)))
def expansion(pattern,xy,m,r,i):
 out=0
 for path in subsets(pattern):
  zz=xy
  for a in path:zz=triple(zz,m,a,r)
  out^=(zz[i&1]>>(i//2))&1
 return out
def signatures(labels,d):
 sig={()}
 for e in labels:
  sig.symmetric_difference_update({a+(e,) for a in sig if len(a)<d})
 return sig
number=0
for r in [1,2,3]:
 for repetition in range(22):
  size=rand.randrange(7,27) if r<3 else rand.randrange(0,11)
  words=tuple(rand.randrange(8) for i in range(size))
  xy=tuple(rand.randrange(1<<r) for i in range(2));m=rand.randrange(-900,900)
  literal=xy
  for label in words:literal=triple(literal,m,label,r)
  for i in range(2*r):
   cap=3**(i//2)
   v=0
   for a in signatures(words,cap):v^=expansion(a,xy,m,r,i)
   assert v==((literal[i&1]>>(i//2))&1),(r,words,xy,m,i)
   number+=1
for i in range(50):
 bit=rand.randrange(6);r=bit//2+1
 d=3**(bit//2)
 pattern=tuple(rand.randrange(8) for _ in range(d+1))
 xy=tuple(rand.randrange(1<<r) for _ in range(2))
 assert not expansion(pattern,xy,rand.randrange(-1024,1024),r,bit)
# Moment check, via the linear response of an impulse and signed literal independently.
def step(xy,m):
 x,y=xy
 return y,((-1 if m%2 else 1)*y-x)%4
def power(xy,m,e):
 for _ in range(e%(3 if m%2 else 6)):xy=step(xy,m)
 return xy
def mod4block(c,m,xy):
 M=len(c);cnt=[sum(c[j::6])%4 for j in range(6)]
 X,Y=power(xy,m,M)
 for j in range(min(M,6)):
  z,t=power((0,1),m,M-1-j)
  coeff=(m*len(c[j::6])-cnt[j])%4
  X,Y=(X+coeff*z)%4,(Y+coeff*t)%4
 return X,Y
for t in range(4096):
 c=[rand.randrange(2) for _ in range(rand.randrange(0,90))]
 m=rand.randrange(-9999,9999);seed=tuple(rand.randrange(4) for _ in range(2));xx=seed
 for val in c:xx=target(xx,m,val,2)
 assert xx==mod4block(c,m,seed)
# Test exact integer cancellation of shifted majorities in all four types.
tests=0
def maj(x,c,y):return int(x+c+1-y>=2)
for x,y,c,aa,dd in itertools.product(range(2),repeat=5):
 z=x^y^c
 ans=maj(x,c,y)+maj(x^aa,c,y^dd)
 expect={(0,0):2*maj(x,c,y),(1,0):c+1-y,(0,1):x+c,(1,1):z+c}[(aa,dd)]
 assert ans==expect
 tests+=1
# Blocks along the actual signed trajectory; the same third repeats each 3M.
actual=0
for k in range(7,12):
 M=1<<k;nmax=9*M+1
 a=[0,0]
 for n in range(nmax+1):a.append((a[-1]^n)-a[-2])
 C=[]
 for n in range(3*M):
  v=((a[n+1]%M)^(n%M))-(a[n]%M)
  C.append(int(v<0))
 for u in [1,3]:
  xy=(0,0)
  for m in range(3*u):xy=mod4block(C[(m%3)*M:(m%3+1)*M],m,xy)
  xy=target(xy,3*u,0,2);xy=target(xy,3*u,0,2)
  n=3*u*M
  assert xy==((a[n+2]//M)%4,(a[n+3]//M)%4)
  actual+=1
print('BLOCK_TRANSFER_AUDIT',number,'coordinate checks; 50 truncations; 4096 arbitrary moments; 10 actual boundary pairs; shift table',tests,'seconds',time.monotonic()-when)
