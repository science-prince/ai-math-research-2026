"""Independent finite-field audit of the j=1 exclusions."""
from hashlib import sha256
from json import dumps
from math import isqrt

PRIMES=[l for l in range(2,198) if all(l%d for d in range(2,isqrt(l)+1))]
BEGIN,END=229326,232413

def make_ring(l,q):
    def mul(a,b):
        v=[0]*5
        for i,x in enumerate(a):
            for j,y in enumerate(b):v[i+j]+=x*y
        for j in (4,3):
            v[j-2]+=v[j]
            v[j-3]-=q*v[j]
        return tuple(x%l for x in v[:3])
    def cross(a,b):
        return tuple((a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3])%l for i in range(3))
    E=[(1,0,0),(0,1,0),(0,0,1)]
    def adj_and_norm(a):
        z=[mul(a,e) for e in E]
        r=list(zip(*z))
        adj=cross(r[1],r[2])
        norm=sum(x*y for x,y in zip(r[0],adj))%l
        return adj,norm
    def inv(a):
        v,n=adj_and_norm(a)
        u=pow(n,-1,l)
        return tuple(x*u%l for x in v)
    def power(a,m):
        v=(1,0,0)
        while m:
            if m&1:v=mul(v,a)
            a=mul(a,a);m>>=1
        return v
    return mul,adj_and_norm,inv,power

def prepare(l):
    g=[[] for _ in range(l)]
    for p in range(1,l):g[(p**3-p)%l].append(p)
    rows=[]
    for q in range(1,l):
        if l in (2,3) and q!=1:continue
        mul,adj,inv,power=make_ring(l,q)
        data=[inv((-s%l,1,0)) for s in (1,-1)]
        rows.append((q,g,mul,adj,power,data,pow(q,-1,l)))
    return rows

ALL={l:prepare(l) for l in PRIMES}

def allowed(m,s,l,j):
    shift=0 if s==1 else 2*m-3
    for q,g,mul,adj,power,data,invq in ALL[l]:
        candidates=g[(pow(q,m,l)-q)%l]
        if not candidates:continue
        power_a=power(data[int(s<0)],m)
        for p in candidates:
            e=mul((p,-1%l,0),power_a)
            ei,unit_norm=adj(e)
            assert unit_norm==1
            eta=ei if s==1 else e
            # Compute through delta and its adjugate, not the trace identity.
            z=mul(((eta[0]-s)%l,eta[1],eta[2]),(invq,0,-invq%l))
            adjz,nmz=adj(z)
            n=(-nmz)%l
            theta=mul(eta,tuple(-x%l for x in adjz))
            if (n-2*theta[1]-shift-q*j)%l==0:return True
    return False

for m in (2,4):
  for q in range(1,5):
    for p in range(1,5):
      if (p**3-p-pow(q,m,5)+q)%5:continue
      for r in range(5):
        if (r**3-r+q)%5:continue
        s=-1
        assert (p-r-s*pow(r-s,m,5))%5
print("negative sign: norm quotient 5q has no degree-one residue at 5")

rows=[]
for m in range(BEGIN,END+1):
    if m%6 not in (2,4):continue
    xx=[m]
    for s in (1,-1):
        b=next((l for l in PRIMES if not allowed(m,s,l,1)),0)
        assert b
        xx.append(b)
    rows.append(xx)
count=[sum(r[0]%6==s for r in rows) for s in (2,4)]
digest=sha256(dumps(rows,separators=(',',':')).encode()).hexdigest()
print('eligible exponents, sign pair witnesses, class counts',len(rows),2*len(rows),count)
print('row SHA-256',digest)
assert count==[515,514] and digest=='35192a2bc6e2d4168f0270828a01ebea48aa1e5d6e48f50594cf744c15631042'
