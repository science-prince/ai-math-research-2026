#!/usr/bin/env python3
"""Exact audits for the fixed Monsky MathOverflow 330240 example."""
import itertools
import json
import sys
import time
from collections import defaultdict
from fractions import Fraction

BASE = (1, 1, 1, 0, 0, 0)  # (U,V,S,U[-1],V[-1],S[-1]) at d=0
UPPER_WORD = "110110100000"

def reduced_rows(n):
    """B_n=A(n+2), represented as a binary polynomial."""
    b = [1, 2, 2]
    for i in range(3, n + 1):
        b.append((b[i-1] << 1) ^ (b[i-2] << 1)
                 ^ (b[i-2] << 2) ^ (b[i-3] << 3))
    return b[:n+1]

def supports(d, j, s=2):
    return 0 <= j <= d and ((3*j+s) & (d-j)) == 0

def count_state(x, b):
    U,V,S,u,v,s = x
    even = (U,U+s,V)
    return (U+V,S,V+S,*even) if b else (*even,u+v,s,v+s)

def dual_step(w, b):
    U,V,S,u,v,s = w
    return ((U+u+v,U+S+s,V+S,0,0,v) if b
            else (U+V,S,0,u,u+s,V+v+s))

def count(d):
    x = BASE
    for b in bin(d)[2:]:
        x = count_state(x, int(b))
    return x[2]

def strip(d):
    e,m=0,1
    while d % 4 == 2:
        d //= 4
        e += 2*m
        m *= 4
    return d,e,m

def first(d):
    c,e,m=strip(d)
    if c % 4 == 0:
        return e
    v=((c+1)&-(c+1))
    return e+m*(v//3)

def cap(w):
    return min(sum(w)//2,sum(w)-max(w))

def frontier(F):
    W = sorted({dual_step(w,b) for w in F for b in (0,1)},
               key=lambda w:(sum(w),w))
    buckets=defaultdict(list); out=[]
    for w in W:
        mask=sum(1<<i for i,v in enumerate(w) if v)
        k=mask
        while True:
            if any(a<=w[0] and b<=w[1] and c<=w[2] and d<=w[3]
                   and e<=w[4] and f<=w[5] for a,b,c,d,e,f in buckets.get(k,())):
                break
            if k==0:
                buckets[mask].append(w); out.append(w); break
            k=(k-1)&mask
    return out

def min_caps(M):
    F=[tuple(int(i in p) for i in range(6))
       for p in itertools.combinations(range(6),2)]
    result={}
    processed=0
    for m in range(1,M+1):
        processed+=2*len(F)
        F=frontier(F)
        if m in {4,16,64,128,256,384,M}:
            result[m] = [len(F),min(map(cap,F))]
            print("pairs",m,*result[m],flush=True)
    print("generated_successor_vectors",processed,flush=True)
    return result

def dot(x,y):return sum(a*b for a,b in zip(x,y))

def audit():
    # The upper-degree and lower-degree support bounds also follow directly
    # from the displayed exact generating series in Support.md.
    N=1024
    B = reduced_rows(2*N)
    column_entries=0
    for d in range(N+1):
        actual=[]
        for j in range(d+1):
            expect = supports(d,j)
            assert expect == bool((B[d+j]>>d)&1)
            if expect:actual.append(j)
            column_entries+=1
        assert len(actual)==count(d)
        assert actual[0]==first(d)
        c,e,m=strip(d)
        assert actual==[e+m*k for k in range(c+1) if supports(c,k)]
    for d in range(2**16):
        assert first(d)==next(j for j in range(d+1) if supports(d,j))
    # For >=15 bits, at least three four-bit blocks follow the entry pair:
    # by the checked m=4 growth factor 2, count >=2*2^3=16.
    low=defaultdict(list)
    for c in range(1<<14):
        if c%4 != 2 and (k:=count(c))<=12:
            low[k].append(c)
    assert low[1]==[0] and low[2]==[1] and low[3]==[3,4] and low[4]==[5,8,12]
    print("column_entries",column_entries,"first_occurrence_checks",2**16,
          "low_count_core_classes",json.dumps(low,sort_keys=True),flush=True)
    Q=[]
    for i in range(6):
        v=tuple(int(i==j) for j in range(6))
        for b in UPPER_WORD:v=dual_step(v,int(b))
        assert all(v[j]==0 for j in (1,2,3))
        Q.append(tuple(v[j] for j in (0,4,5)))
    assert [Q[i] for i in (0,4,5)]==[(17,32,52),(20,37,60),(4,8,13)]
    q=(406,471,100)
    assert [(67*q[k]-dot(Q[i],q)) for k,i in enumerate((0,4,5))]==[28,10,8]
    assert dot(Q[1],q)+dot(Q[2],q)==42206
    words=0
    for r in range(1,101):
        c=int("1"+UPPER_WORD[::-1]*r+"1",2)
        assert c.bit_length()==12*r+2 and c%4!=2
        assert count(c) <= 423*67**(r-1)
        words+=1
    print("periodic_upper_checks",words,"matrix",Q,flush=True)

def onset_distribution():
    # For these finite moduli the thresholds below the last digits have
    # already stabilized. The paper proof is exact Haar counting.
    M=2**16
    for b in range(8):
        matches=sum(first(d)>=4**b for d in range(M))
        assert matches*4**(b+1)==M*(b+2)
        print("haar_tail_threshold",4**b,matches,M,flush=True)

    for m in range(1,9):
        M=4**m
        offsets=[first(d) for d in range(M)]
        em=2*(M-1)//3
        mn=max(offsets)
        assert mn==em and [d for d,v in enumerate(offsets) if v==mn]==[em]
        E = sum((Fraction(l,3)+Fraction(7,18)
                 - (Fraction(l,2)+Fraction(7,18))/4**l for l in range(m)),Fraction(0))
        top = em + sum((M+4**k-2)//3 for k in range(m))
        assert Fraction(sum(offsets),M)==E+Fraction(top,M)
        print("mean_window",M,sum(offsets),em,flush=True)

if __name__=="__main__":
    t=time.monotonic()
    audit()
    onset_distribution()
    M=int(sys.argv[1]) if len(sys.argv)>1 else 384
    out=min_caps(M)
    assert out[4]==[10,2] if M>=4 else True
    if M>=256:
        assert out[256]==[3881,373836007375965540158560222995525781266]
        assert out[256][1]>2**128
    if M>=384:
        assert out[384][1]**5>2**964
    print("all_certified",round(time.monotonic()-t,2),flush=True)
