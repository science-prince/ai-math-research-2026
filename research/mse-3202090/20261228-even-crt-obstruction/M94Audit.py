"""Recheck existing order-52 polynomial, then fresh full exclusion of m=94.
Upper range certificate plus exact bounded enumeration, no primality filter
apart from the universal q=1 mod24 necessary for distinct odd prime bases.
"""
import json
from pathlib import Path
from hashlib import sha256
from math import isqrt
import numpy as np

p=Path(__file__).with_name("vector52.json")
raw=p.read_bytes(); assert sha256(raw).hexdigest() == 'd671f6afc01b3d9558adf19fcdbfd5bf1fc28954fdc6ccd02056f5c26d5c0e17'
v=json.loads(raw)
s,m,T=52,94,5277
b=43
assert len(v)==62
B,A=v[:b+1],v[b+1:]
W=[0]*s
for i in reversed(range(b+1)):
    W=[-2*x-3*y-z for x,y,z in zip([0]+W,[0,0]+W,[0,0,0]+W)][:s]
    W[0]+=B[i]
    if i<len(A): W[1]+=A[i]
assert W==[0]*s
terms=sorted((3*i+j,abs(c)) for j,seg in ((0,B),(m,A)) for i,c in enumerate(seg) if c)
D,C=terms[-1]
assert D==145 and 4*sum(c*T**d for d,c in terms[:-1])<C*T**D
assert 4*C<=T**(3*s-D)
print('high-range exact inequalities PASS','q >=',T**3,'lead weight',D,flush=True)

def prime(n):return n>1 and all(n%p for p in range(2,isqrt(n)+1))

def root(n):
    lo,hi=0,1<<((n.bit_length()+2)//3)
    while lo+1<hi:
        z=(lo+hi)//2
        if z**3<=n:lo=z
        else:hi=z
    assert lo**3<=n<(lo+1)**3
    return lo

tests=[]
for l in range(5,501,2):
    if not prime(l): continue
    good={(a**3-a)%l for a in range(l)}
    allowed=np.array([(pow(a,m,l)-a)%l in good for a in range(l)],dtype=bool)
    tests.append((np.sum(allowed)/l,l,allowed))
tests.sort(key=lambda x:x[:2])
wheelPrimes=(5,7,11,13,17,19)
from math import prod
W=24*prod(wheelPrimes)
R=np.arange(1,W,24,dtype=np.int64)
for _,l,allowed in tests:
    if l in wheelPrimes:R=R[allowed[R%l]]
used=len(R)
N=0;surv=[];theoretical=sum(1+(T**3-1-int(r))//W for r in R)
for k in range(0,(T**3+W-1)//W,8):
    Q=(W*np.arange(k,k+8,dtype=np.int64)[:,None]+R).reshape(-1)
    Q=Q[(Q>=25)&(Q<T**3)]
    N+=len(Q)
    for _,l,allowed in tests:
        if l in wheelPrimes:continue
        Q=Q[allowed[Q%l]]
        if not len(Q):break
    for z in Q:
        q=int(z);n=q**m;p=root(n)+1
        assert p**3-p!=n-q
        surv.append(q)
assert N==theoretical-1
print('full exact wheel finite prefix:',len(range(25,T**3,24)),
      'initial candidates;',N,'survive wheel',wheelPrimes,'verified exact cubes:',len(surv),
      'hash:',sha256(','.join(map(str,surv)).encode()).hexdigest(),flush=True)
