from itertools import product
from random import Random
from hashlib import sha256
D=[(0,7),(0,8),(1,2),(1,7),(1,8),(2,5),(2,6),(2,7),(3,8),(4,7),(5,7),(5,8),(6,8),(7,8)]
expected={47,188,552,558,577,707,772,2522,8338,17177,66888,575757,1717177,8888588}
out=set(); cnt=0
for pair in D:
 for k in range(2,13):
  for w in product(pair,repeat=k):
   if not w[0] or set(w)!=set(pair):continue
   n=0
   for d in w:n=10*n+d
   A=set(map(str,pair))
   if not (A & set(str(n*n)) or A & set(str(n*n*n))):out.add(n)
   cnt+=1
assert out==expected
h=sha256()
R=Random(0xA029790)
for j in range(16384):
 k=R.randrange(1,53)
 b=R.randrange(1,k+1)
 p=10**k; m=10**b
 r,s=R.randrange(1,10**R.randrange(1,48)),R.randrange(p)
 n=r*p+s
 sq=(s*s//p+2*r*s)%m
 cb=(s*s*s//p+3*r*s*s)%m
 assert (sq,cb)==(n**2//p%m,n**3//p%m)
 h.update(f'{k}/{b}:{sq}/{cb};'.encode())
print('Exhaustive inputs',cnt,'set',sorted(out))
print('Middle congruence fixtures',16384,'digest',h.hexdigest())
