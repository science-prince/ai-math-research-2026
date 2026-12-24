#!/usr/bin/env python3
"""Reproducible exact finite-gap verification; mathematical reduction in RESEARCH.md."""
import argparse
from bisect import bisect_right
from math import gcd,isqrt,comb
from hashlib import sha256
from time import monotonic

def hc_direct(c):
    h=0
    for a in range(1,isqrt((4*c)//3)+1):
        for b in range(-a,a+1):
            d,r=divmod(b*b+4*c,4*a)
            if r or d<a or (b<0 and (a==-b or a==d)):
                continue
            if gcd(gcd(a,abs(b)),d)==1:
                h+=1
    return h

def hc_sweep(bound):
    count=[0]*(bound+1)
    for a in range(1,isqrt(4*bound//3)+1):
        for b in range(1+a//2):
            for z in range(a,(bound+b*b)//a+1):
                c=a*z-b*b
                if c%2==0 and gcd(gcd(a,2*b),z)==1:
                    count[c]+=1 if b==0 or 2*b==a or a==z else 2
    return count

def primes_to(x):
    p=bytearray(b'\x01')*(x+1)
    p[:2]=b'\x00\x00'
    for i in range(2,isqrt(x)+1):
        if p[i]:
            p[i*i::i]=b'\x00'*((x-i*i)//i+1)
    return p

def max_base(c,n):
    # p^n > q^(n+1); ratio (1+c/q)^n/q strictly decreases.
    # q >= 73 and 4q >= cn would give (1+c/q)^n <= e^4 < 73.
    if pow(73+c,n)<=pow(73,n+1):
        return 72
    lo,hi=73,(c*n+3)//4
    assert hi>lo and pow(hi+c,n)<=pow(hi,n+1)
    while hi-lo>1:
        mid=(lo+hi)//2
        if pow(mid+c,n)>pow(mid,n+1):
            lo=mid
        else:
            hi=mid
    return lo

def extract_power(n,q):
    e=0
    while n%q==0:
        n//=q
        e+=1
    return e if n==1 else None

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--bound',type=int,default=250000)
    ap.add_argument('--direct-to',type=int,default=1000)
    ap.add_argument('--vector',action='store_true')
    a=ap.parse_args()
    B=a.bound
    assert B>=10 and 10 <= a.direct_to <= B
    clock=monotonic()
    # Quadratic-base branch with m>2. Recurrence and independent closed polynomial.
    basehits=[]
    nsmall=0
    for m in range(3,31,2):
        for q in range(3,m-1,2):
            if (m-2)%q or any(q%d==0 for d in range(2,isqrt(q)+1)):
                continue
            seq=[0,1]
            for _ in range(2,m+1):
                seq.append(seq[-1]-q*seq[-2])
            assert seq[m]==sum((-q)**k*comb(m-1-k,k) for k in range((m-1)//2+1))
            nsmall+=1
            if seq[m]==1:
                x=q*seq[m-1]
                for p in (x,1-x):
                    assert p*(p-1)+q==q**m
                    if p>q:basehits.append((p,q,m))
    assert basehits==[(16,3,5),(280,5,7)]
    print("quadratic cases",nsmall,basehits,flush=True)

    h=hc_sweep(B)
    for c in range(2,a.direct_to+1,2):
        assert hc_direct(c)==h[c]
    known={2:1,4:1,6:2,8:2,10:2,12:2,16:2,18:2,20:4,22:2,24:4,26:6,28:2,88:4}
    assert all(h[c]==v for c,v in known.items())
    samples=[(c,h[c]) for c in range(2,B+1,2)
             if c>a.direct_to and (c%14582==0 or c%17117==0)]
    for c,H in samples:
        assert hc_direct(c)==H
    print("whole form count",sum(h),"max h",max(h),"independent form checks",a.direct_to//2+len(samples),flush=True)
    print("form hash",sha256(','.join(map(str,h)).encode()).hexdigest(),flush=True)
    cases=[]
    n_hits=n_twopower=0
    for c in range(2,B+1,2):
        H=h[c]
        assert H>=1
        odd=H//(H&-H)
        if odd==1:
            n_twopower+=1
            continue
        if c%3==2: continue  # q=1 mod 3 implies p=0 mod 3 otherwise.
        for n in range(3,odd+1,2):
            if odd%n==0:
                n_hits+=1
                cap=max_base(c,n)
                if cap>=73:
                    cases.append((c,n,cap))
    maxp=max(c+cap for c,n,cap in cases)
    primal=primes_to(maxp)
    qs=[q for q in range(73,maxp+1,24) if primal[q]]
    print("twopower h gaps",n_twopower,"(gap,n) classes",n_hits,"nonempty",len(cases),
          "max q",max(row[2] for row in cases),"max p",maxp,"candidate q list",len(qs),flush=True)
    cand=prime_pairs=par=filter1=filter2=0
    second=[]
    last_pass=[]
    if a.vector:
        import numpy as np
        qv=np.asarray(qs,dtype=np.int64)
        prime=np.frombuffer(primal,dtype=np.uint8)
        qv2=2*((qv-1)&(1-qv))
    for c,n,cap in cases:
        qcount=bisect_right(qs,cap)
        cand+=qcount
        nv=(n-1)&-(n-1)
        if a.vector:
            pv=qv[:qcount]+c
            mask=prime[pv]!=0
            prime_pairs+=int(np.count_nonzero(mask))
            mask &= qv2[:qcount] == nv*((pv-1)&(1-pv))*((pv+1)&(-pv-1))
            pq_pairs=zip(pv[mask].tolist(),qv[:qcount][mask].tolist())
        else:
            survivors=[]
            for j in range(qcount):
                q=qs[j]
                p=q+c
                if not primal[p]:
                    continue
                prime_pairs+=1
                if 2*((q-1)&-(q-1)) != nv*((p-1)&-(p-1))*((p+1)&-(p+1)):
                    continue
                survivors.append((p,q))
            pq_pairs=survivors
        for p,q in pq_pairs:
            par+=1
            if pow(p,n,q)!=p%q:
                continue
            filter1+=1
            if (pow(p,n,q*q)-c)%(q*q):
                continue
            filter2+=1
            m=extract_power(p**n-c,q)
            last_pass.append((c,p,q,n,m))
            if m is not None and m>n and m%2==0:
                second.append((p,q,n,m))
    print("mod q^2 candidate hash",sha256(repr(last_pass).encode()).hexdigest(),flush=True)
    print("first/last mod q^2 candidates",last_pass[:3],last_pass[-3:],flush=True)
    print("candidate (c,n,q) scans",cand,"prime pair rows",prime_pairs,"v2 pass",par,
          "mod q survivors",filter1,"mod q^2 survivors",filter2,"even-m solutions",second,flush=True)
    assert not second
    assert 13**3-13==3**7-3
    print("Verified using parity/class-order reductions: unique (13,3,3,7) for gap >=",2,
          "and <=",B,"in",round(monotonic()-clock,3),"s",flush=True)

if __name__=='__main__': main()

