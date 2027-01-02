"""Exact recurrence/CRT union bound for even cubic coincidences (integer only)."""
from hashlib import sha256
from math import isqrt, prod
import numpy as np
import sys

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def witnesses(p):
    a=np.arange(1,p,dtype=np.int64)
    im=np.zeros(p,dtype=bool)
    im[(a*a*a-a)%p]=True
    assert im[0]
    v=np.ones(p-1,dtype=np.int64)
    q2=(a*a)%p
    u=np.zeros(p-1,dtype=np.int64)
    for e in range(0,p-1,2):
        u[e]=np.count_nonzero(im[(v-a)%p])
        v=(v*q2)%p
    assert np.all(v==1)
    return u

def ceil_scale(v,C,d):
    # exact ceiling of v*C/d; no signed int64 overflow even with v≤2**62.
    return (v//d)*C+(v%d*C+d-1)//d

def run(L,limit=5000):
    M=1<<62
    assert L%6==0 and 25<=limit<=100000
    primes=[p for p in range(5,limit+1,2) if L%(p-1)==0 and prime(p)]
    if not primes: raise ValueError('no primes')
    print('L',L,'limit',limit,'auxiliary primes',len(primes),flush=True)
    # This is streaming SHA of each exact count table; independent of native endianness.
    digest=sha256()
    tabs=[]
    for p in primes:
        C=witnesses(p)
        assert np.all(C>=0) and np.all(C<=p-1)
        tabs.append(C)
        digest.update((str(p)+':'+','.join(map(str,C[::2]))+'\n').encode())
    Q=24*prod(primes)
    print('CRT modulus digits',len(str(Q)),'count tables SHA',digest.hexdigest(),flush=True)
    sums=[]
    for e0 in (2,4):
        E=np.arange(e0,L,6,dtype=np.int64)
        assert len(E)==L//6
        a=np.full(E.shape,M,dtype=np.int64)
        for p,C in zip(primes,tabs):
            a=ceil_scale(a,C[E%(p-1)],p-1)
        S=sum(map(int,a))
        print('m mod6',e0,'scaled numerator',S,'scale',M,'fraction approx',S/M,flush=True)
        sums.append(S)
    S=sum(sums)
    # Prime bases must also lie in just 1 of the 8 reduced residue classes mod 24.
    print('union numerator',S,'scale',M,'relative prime bound numerator',S,'denominator',8*M,flush=True)
    print('relative prime bound approx',S/(8*M),flush=True)
    return S,M,primes

if __name__=='__main__':
    L=int(sys.argv[1]) if len(sys.argv)>1 else 21621600
    lim=int(sys.argv[2]) if len(sys.argv)>2 else 5000
    S,M,primes=run(L,lim)
    if L==21621600 and lim==5000:
        assert len(primes)==93 and S==6327669272
        assert S*10**12<172*8*M
