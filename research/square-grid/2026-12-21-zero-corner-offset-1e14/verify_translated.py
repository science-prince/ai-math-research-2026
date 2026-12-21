"""Bounded audit of translated positive square boundaries at a zero corner.

Python 3, standard library only. Default 10**14; optional mode inverse/wedge.
An encoded record is (t << bitlength(N)) | u, with 0 < u < sqrt(u^2+t).
"""
from collections import Counter
from hashlib import sha256
from itertools import groupby
from math import gcd,isqrt,prod
from sys import argv

def primes(k):
    return tuple(p for p in range(3,k+1,2) if all(p%d for d in range(2,isqrt(p)+1)))

bad=tuple(p for p in primes(127) if pow(2,(p-1)//2,p)==p-1)
EXCLUDED=2*prod(bad)

def wedge(N):
    """Positive primitive-compatible diagonals (t,u), including scalings."""
    L=N.bit_length()
    C=Counter()
    buf=[]
    # Always exact, conservative bounds: see mathematical proof.
    for n in range(1,isqrt(N//2)+1):
        c=n+isqrt(2*n*n); w=N//(2*n**3)+1
        lo=max(n+1,c-w)
        hi=min(max(4*n,2*(isqrt(isqrt(N))+1)),c+w)
        for m in range(lo+((lo+n+1)%2),hi+1,2):
            if gcd(m,n)!=1:
                continue
            C['wedge']+=1
            u,v=sorted((m*m-n*n,2*m*n))
            t=(v-u)*(v+u)
            if not 0<t<=N:
                continue
            C['raw']+=1
            if gcd(t,EXCLUDED)!=1:
                continue
            C['admissible']+=1
            for k in range(1,isqrt(N//t)+1,2):
                if gcd(k,EXCLUDED)==1:
                    buf.append((t*k*k<<L)|u*k)
    return buf,L,C

def ceilroot(x):
    q=isqrt(x)
    return q+(q*q<x)

def inverse(N):
    L=N.bit_length()
    C=Counter()
    buf=[]
    for n in range(1,isqrt(N//2)+1):
        n2=n*n
        u=isqrt(8*n2*n2+N)
        ell=ceilroot(max(0,8*n2*n2-N))
        a=3*n2
        intervals=[(a-u,a+u)] if ell==0 else [(a-u,a-ell),(a+ell,a+u)]
        for low,high in intervals:
            if high<=n2:
                continue
            lo=max(n+1,ceilroot(max(0,low)))
            hi=isqrt(high)
            for m in range(lo+((lo+n+1)%2),hi+1,2):
                if gcd(m,n)!=1:
                    continue
                C['raw']+=1
                x,y=sorted((m*m-n2,2*m*n))
                t=(y-x)*(y+x)
                assert 0<t<=N
                if gcd(t,EXCLUDED)!=1:
                    continue
                C['admissible']+=1
                for k in range(1,isqrt(N//t)+1,2):
                    if gcd(k,EXCLUDED)==1:
                        buf.append((t*k*k<<L)|x*k)
    return buf,L,C


def audit(N, generate):
    buf,L,C=generate(N); buf.sort()
    counts=Counter(); pairtests=0; hits=[]
    hi=(1<<L)-1; digest=sha256(); block=bytearray()
    for t, group in groupby(buf,key=lambda v:v>>L):
        u=tuple(v&hi for v in group)
        assert len(set(u))==len(u)
        counts[len(u)]+=1
        for x in u:
            block.extend(t.to_bytes(8,'little'))
            block.extend(x.to_bytes(8,'little'))
        if len(block)>65536:
            digest.update(block); block.clear()
        W=[j*j for j in u]
        for j,w in enumerate(W):
            for z in W[j+1:]:
                pairtests+=1
                c=w+z+t
                s=isqrt(c)
                if s*s==c:
                    hits.append((t,isqrt(w),isqrt(z),s))
    digest.update(block)
    return C,counts,pairtests,hits,digest.hexdigest()

def by_differences(N):
    """Independent small-range scan from literal positive leg difference/sum."""
    L=N.bit_length()
    out=[]
    for a in range(1,isqrt(N)+1,2):
        for b in range(a+2,N//a+1,2):
            t=a*b
            if gcd(t,EXCLUDED)!=1:
                continue
            u,v=(b-a)//2,(b+a)//2
            w=isqrt(u*u+v*v)
            if u*u+v*v==w*w:
                out.append((t<<L)|u)
    return sorted(out),L

def fixtures():
    cuts=(1,6,7,8,160,161,162,342,343,344,24520,24521,24522,10**6)
    for N in cuts:
        lit,L=by_differences(N)
        for G in (inverse,wedge):
            got,ll,_=G(N)
            assert ll==L and sorted(got)==lit
    def nums(N,t):
        b,L=by_differences(N)
        return [j%2**L for j in b if j>>L==t]
    assert nums(6,7)==[] and nums(7,7)==[3]
    assert 3*7 in nums(343,343)
    assert nums(161,161)==[8]
    assert nums(24521,24521)==[52,1748]
    print('fixture cutoffs:',len(cuts),'literal triples through 10**6:',len(by_differences(10**6)[0]),flush=True)

if __name__=='__main__':
    N=int(argv[1]) if len(argv)>1 else 10**14
    assert 0<N<2**64
    which=argv[2] if len(argv)>2 else 'inverse'
    G={'inverse':inverse,'wedge':wedge}[which]
    fixtures()
    C,counts,pairs,hits,digest=audit(N,G)
    print('N=',N,'mode=',which,'restricted primes=',bad,flush=True)
    print('generation:',dict(C),flush=True)
    print('t multiplicity:',dict(sorted(counts.items())),'total records:',sum(i*n for i,n in counts.items()),'cross tests:',pairs,flush=True)
    print('hits:',len(hits),'first hits:',hits[:10],flush=True)
    print('the (t,u) little-endian uint64 transcript SHA256:',digest,flush=True)
