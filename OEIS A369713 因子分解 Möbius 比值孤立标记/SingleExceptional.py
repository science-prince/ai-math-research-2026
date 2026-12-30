#!/usr/bin/env python3
"""Distinct numerical pair-merge recursion; no theorem used for mu."""
from functools import lru_cache
from math import prod,isqrt
import hashlib
def cases():
    out={(a,w,r) for a in range(2,11) for w in range(2,21) for r in range(9)}
    out|={(a,a**e,r) for a in (2,3,4,6) for e in range(2,13) for r in range(13)}
    return sorted(out)
def check(a,w,r):
    @lru_cache(None)
    def covers(x):
        return frozenset(tuple(sorted(x[:i]+x[i+1:j]+x[j+1:]+(x[i]*x[j],))) for i in range(len(x)) for j in range(i+1,len(x)))
    @lru_cache(None)
    def upper(x):
        ans={x}
        for y in covers(x):ans.update(upper(y))
        return frozenset(ans)
    @lru_cache(None)
    def mu(x):
        return 1 if len(x)==1 else -sum(mu(y) for y in upper(x) if y!=x)
    W=tuple(sorted((w,)+(a,)*r))
    v=mu(W); card=len(upper(W)); collision=0
    if w==a:assert v==(1 if r==0 else -1 if r==1 else 0)
    else:
        assert v==(-1)**r
        if r>=2:
            A=tuple(sorted((w*a,)+(a,)*(r-1)))
            B=tuple(sorted((w,a*a)+(a,)*(r-2)))
            assert A!=B and covers(W)=={A,B}
            assert upper(A)&upper(B)==upper(A)-{A}
            assert upper(W)-{W}==upper(A)|upper(B)
        if r>=2 and w in [a**e for e in range(2,r+1)]:collision=1
    if collision:
        for x in set(W):
            rest=list(W);rest.remove(x);P={1}
            for v0 in rest:P|={v0*u for u in P}
            assert any(x*u in P for u in P)
    return f"{a},{w},{r},{v},{card},{collision}"
rows=[check(*t) for t in cases()]
digest=hashlib.sha256(("\n".join(rows)+"\n").encode()).hexdigest()
print(f"cases={len(rows)} collision={sum(r.endswith(',1') for r in rows)} digest={digest}",flush=True)
# Independent finite count of new class by repeated numerical factor and w
N=100000
brute={}
for a in range(2,isqrt(isqrt(N))+1):
    for r in range(2,N.bit_length()):
        for ell in range(2,r+1):
            n=a**(r+ell)
            if n>N:break
            brute.setdefault(n,set()).add(tuple(sorted((a**ell,)+(a,)*r)))
pred={}
for n in range(2,N+1):
    count=0
    for s in range(4,n.bit_length()):
        lo,hi=2,isqrt(isqrt(n))+1
        while lo<=hi:
            a=(lo+hi)//2;q=a**s
            if q==n:count+=s//2-1;break
            if q<n:lo=a+1
            else:hi=a-1
    if count:pred[n]=count
assert {n:len(x) for n,x in brute.items()}==pred
print(f"n<={N} distinct_n={len(pred)} new_families={sum(pred.values())} max_at_n={max(pred.items(),key=lambda x:x[1])}",flush=True)
