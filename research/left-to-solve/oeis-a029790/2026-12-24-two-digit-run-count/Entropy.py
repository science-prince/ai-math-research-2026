from time import monotonic
from hashlib import sha256
PAIRS=[(0,7),(0,8),(1,2),(1,7),(1,8),(2,5),(2,6),(2,7),(3,8),(4,7),(5,7),(5,8),(6,8),(7,8)]
def words(ds,h):
 w=[0]
 for _ in range(h):w=[10*x+y for x in w for y in ds]
 return w
def suff(D,d):
 S=[0];p=1
 for _ in range(d):
  S=[v for u in S for x in D for v in [u+p*x] if (v*v//p)%10 not in D and (v*v*v//p)%10 not in D]
  p*=10
 return S
def trial(D,h,allr):
 P=10**h
 A=words(D,h)
 B=words([i for i in range(10) if i not in D],h)
 def masks(s):
  M=[0]*P
  for i,d in enumerate(A):
   t=s*d%P;k=1<<i
   for b in B:M[b-t]|=k
  return sorted(((m.bit_count(),m) for m in set(M)),reverse=True)
 def cap(ls,rs):
  b=0
  for l,x in ls:
   if l<=b: break
   for r,y in rs:
    if r<=b: break
    b=max(b,(x&y).bit_count())
    if b==l: break
  return b
 cs=[]
 for r in sorted({v%P for v in allr}):
  l,j=masks(2*r),masks(3*r*r)
  cs.append((r,l[0][0],j[0][0],cap(l,j)))
 return cs
t=monotonic()
for D in PAIRS:
 suf=suff(D,18)
 for h in ([6] if D in ((2,7),(4,7),(5,8)) else [5]):
  cs=trial(D,h,suf)
  m=max(x[-1] for x in cs)
  print(D,h,len(cs),m,round(m**(1/h),7),sha256(str(cs).encode()).hexdigest(),flush=True)
print('seconds',monotonic()-t)
