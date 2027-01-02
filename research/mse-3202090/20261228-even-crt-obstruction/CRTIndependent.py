"""Independent finite replay of the published CRT upper-bound arithmetic.

Build the power rows from primitive-root enumeration, not by the per-base
squared-power recurrence. A separate exact-integer product check at L=55440
uses the unrounded common denominator.
"""
from hashlib import sha256
from math import isqrt, prod
from time import monotonic
import numpy as np

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def table(p):
    for g in range(2,p):
        cyc=np.array([pow(g,k,p) for k in range(p-1)], dtype=np.int64)
        if len(set(map(int,cyc)))==p-1: break
    else: raise AssertionError('no generator')
    f={(pow(x,3,p)-x)%p for x in range(p)}
    image=np.array([j in f for j in range(p)],dtype=bool)
    nums=np.zeros(p-1,dtype=np.int64)
    k=np.arange(p-1,dtype=np.int64)
    for e in range(0,p-1,2):
        nums[e]=np.sum(image[(cyc[(e*k)%(p-1)]-cyc)%p])
    return nums

L=21621600
Q=2**62
start=monotonic()
ps=[p for p in range(5,5001,2) if not L%(p-1) and prime(p)]
A=[table(p) for p in ps]
h=sha256()
for p,a in zip(ps,A):
    h.update((str(p)+':'+','.join(map(str,a[::2]))+'\n').encode())
assert h.hexdigest()=='ced1fe179e5b95fd14dd2df1e4fa26dd50153b127fbbaf8c17acb32d6b572ada'
print('independent rows',len(ps),h.hexdigest(),flush=True)
# Process both residue classes together, as independent blocks of period
# residues. Integer flooring identity ceil(Cv/d) = v - floor((d-C)v/d).
U=[0,0]
for lo in range(0,L,2**20):
    E=np.arange(lo+(lo%2),min(lo+2**20,L),2,dtype=np.int64)
    E=E[E%3!=0]
    v=np.full(E.shape,Q,dtype=np.int64)
    for p,a in zip(ps,A):
        d=p-1
        b=d-a[E%d]
        v=v-(v//d*b+v%d*b//d)
    U[0]+=sum(map(int,v[E%6==2]))
    U[1]+=sum(map(int,v[E%6==4]))
assert U==[441869340,5885799932]
print('independent exact fixed-point totals',U,'relative denominator',8*Q,flush=True)

L0=55440
sub=[(p,a) for p,a in zip(ps,A) if not L0%(p-1)]
raw=[sum(prod(int(a[e%(p-1)]) for p,a in sub) for e in range(k,L0,6)) for k in (2,4)]
den=prod(p-1 for p,a in sub)
assert sum(raw)*1000 < 4*den
print('exact unrounded numerator bits',sum(raw).bit_length(),'denominator bits',den.bit_length(),
      'digest',sha256((str(raw)+'/'+str(den)).encode()).hexdigest(),flush=True)
print('seconds',monotonic()-start)
