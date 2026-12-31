"""Exact GF(2) audits for the A(n) trace and decimation identities."""
from random import Random
from hashlib import sha256
import json,sys

N=int(sys.argv[1]) if len(sys.argv)>1 else 320

# Literal original four-step recurrence, no trace or reflected recurrence in generation.
A=[0,0,1,2]
for i in range(2*N+3):
    A.append((A[i]<<4)^(A[i+1]<<2)^(A[i+2]<<1))
# Newton power sums C_i=sum r^i for r^3+(1+z)r^2+r+1, polynomial bitsets.
cs=[1,3,5]
for i in range(N):
    cs.append(cs[i]^cs[i+1]^cs[i+2]^(cs[i+2]<<1))
columns=[]
for d in range(N+1):
    b=cs[d]^cs[d+1]
    assert b&1==0
    pred=b<<(d-1) if d else b>>1
    direct=sum(((A[n+2]>>d)&1)<<n for n in range(2*N+1))
    assert pred==direct
    projected=sum(1<<(d+k) for k in range(d+1) if ((d-k)&(3*k+2))==0)
    assert direct==projected and direct.bit_length()-1==2*d
    columns.append(hex(direct))
def T(c,a):
    val=0
    for d in range(a.bit_length()):
        if ((a>>d)&1)==0:continue
        for k in range(d+1):
            if (d-k)&(3*k+c)==0:val^=1<<(d+k)
    return val
def section(a,i):
    return sum(((a>>j)&1)<<(j//2) for j in range(i,a.bit_length(),2))
rng=Random(330240)
for _ in range(40):
    a=rng.randrange(1<<134);e,o=section(a,0),section(a,1)
    t=[T(c,a) for c in range(3)]
    for c in range(3):
        assert section(t[c],0)==(T(c//2,e)^(T((c+3)//2,o)<<1))
        assert section(t[c],1)==(T(c//2,o) if c%2==0 else T((c+3)//2,e>>1)<<1)
    assert t[1]==(t[2]^(T(2,a>>1)<<1))
    assert t[0]==(t[2]^(T(2,a>>2)<<2))
    assert (T(0,a<<1)^(t[0]<<1))==t[2]<<2
print(json.dumps({"columns":len(columns),"max_degree":2*N,
    "sha256":sha256(("\n".join(columns)+"\n").encode()).hexdigest(),
    "exact_decimation_vectors":40},sort_keys=True))
