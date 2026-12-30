from math import isqrt
from hashlib import sha256
from json import dumps
D=tuple(range(8,97,8))
N=1600
S=[True]*(N+1)
S[0]=S[1]=False
for p in range(2,isqrt(N)+1):
 if S[p]: S[p*p:N+1:p]=[False]*((N-p*p)//p+1)
primes=[i for i,z in enumerate(S) if z]
def main():
 out={}
 for d in D:
  ex={a:None for a in range(0,d,2)}
  for l in primes:
   if (l-1)%d: continue
   powers=tuple(r for r in range(1,l) if pow(r,d,l)==1 and all(pow(r,j,l)!=1 for j in range(1,d)))
   assert powers
   image={(p*p*p-p)%l for p in range(l)}
   for a in ex:
    if ex[a] is None:
     for r in powers:
      if (pow(r,a,l)-r)%l not in image:
       ex[a]=(l,r)
       break
   if all(ex.values()): break
  assert all(ex.values()), (d,ex)
  out[d]=[(a,*ex[a]) for a in ex]
 assert all(len(out[d])==d//2 for d in D)
 manifest=dumps(out,separators=(',',':'))
 print('counts',[(d,len(out[d]),max(l for _,l,_ in out[d])) for d in D])
 print('max prime',max(l for rs in out.values() for _,l,_ in rs),'rows',sum(map(len,out.values())))
 print('digest',sha256(manifest.encode()).hexdigest())
 print(manifest)
if __name__=='__main__':
 main()
