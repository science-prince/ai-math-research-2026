#!/usr/bin/env python3
"""Exact finite gap cells, state-count engine, and rational CDF certificates."""
from collections import Counter
from fractions import Fraction as Q
import hashlib,json
def T(x): return (3*x+(x%4==1))//2
def advance(p,d):
    return [(T(r)%2,T(r+d)-T(r)) for r in (p,p+2)]
def layer(w):
    z=Counter()
    for (p,d),m in w.items():
        for s in advance(p,d): z[s]+=m
    return z
def step_extrema(w,compare):
    nxt=[None,None]
    for (p,d) in enumerate(w):
        if d is not None:
            for (q,a) in advance(p,d):
                nxt[q]=a if nxt[q] is None else compare(nxt[q],a)
    return nxt
def direct(n):
    d=list(range((1<<(n+1))+1))
    for _ in range(n): d=list(map(T,d))
    return Counter((a%2,b-a) for a,b in zip(d,d[1:]))
def cap(n,w,t,upper):
    r=t*Q(3,2)**n+Q(6 if upper else -6,5)
    return int(r),sum(m for (_,d),m in w.items() if d<=r)
def print_sample(n,w):
    lo=cap(n,w,Q(1,2),False)
    hi=cap(n,w,Q(13,20),True)
    assert 2*hi[1]<=3*lo[1]
    print('cdf',n,lo,hi,'normalizer',1<<(n+1),'states',len(w))
if __name__=='__main__':
    w=Counter({(0,1):1,(1,1):1});cases=0; digest=hashlib.sha256()
    for n in range(16):
        h=direct(n)
        assert h==w
        cases+=2**(n+1)
        digest.update((json.dumps([n,sorted(w.items())],separators=(',',':'))+'\n').encode())
        if n in (12,15): print_sample(n,w)
        w=layer(w)
    print('independent scalar chord trials',cases,'histogram SHA256',digest.hexdigest())
    assert Q(3,2)**5<2**3 and Q(3,2)**3<Q(13,10)**5
    lo=hi=[2,None]
    for n in range(1,101):
        lo=step_extrema(lo,min);hi=step_extrema(hi,max)
    # After the initial split, use gap=2 and an even lower endpoint.
    beta=Q(2,3)**101
    a=min(d for d in lo if d is not None); b=max(d for d in hi if d is not None)
    iv=[beta*(a-Q(6,5)),beta*(a+Q(6,5)),beta*(b-Q(6,5)),beta*(b+Q(6,5))]
    print('exact base min/max endpoints',*[str(x) for x in iv]);print('decimal',*[float(x) for x in iv])
