#!/usr/bin/env python3
"""Generate exact finite recurrence certificate via pair merges in exponent domain."""
from functools import lru_cache
from collections import Counter
import hashlib,json,sys
def parts(n,m=1):
    if n==0:yield ()
    else:
        for i in range(m,n+1):
            for t in parts(n-i,i):yield (i,)+t
@lru_cache(None)
def cov(x):
    return frozenset(tuple(sorted(x[:i]+x[i+1:j]+x[j+1:]+(x[i]+x[j],))) for i in range(len(x)) for j in range(i+1,len(x)))
@lru_cache(None)
def up(x):
    ans={x}
    for y in cov(x):ans.update(up(y))
    return frozenset(ans)
@lru_cache(None)
def mu(x):return 1 if len(x)==1 else -sum(mu(y) for y in up(x) if y!=x)
def cert(W):
    P=sorted(up(W),key=lambda x:(len(x),x));idx={x:i for i,x in enumerate(P)}
    rows=[]
    for x in P:
        C=sorted(idx[y] for y in cov(x));U=sorted(idx[y] for y in up(x)-{x});m=mu(x)
        assert all(j<idx[x] for j in C+U)
        assert m==(1 if len(x)==1 else -sum(mu(P[j]) for j in U))
        rows.append([list(x),m,C,U])
    assert P[-1]==W
    # canonical JSON without whitespace
    d=json.dumps(rows,separators=(',',':'))
    h=Counter()
    for x in P:h[len(x)]+=mu(x)
    return rows,d,hashlib.sha256(d.encode()).hexdigest(),[h[i] for i in range(1,len(W)+1)]
Ws=[(1,)*6+(2,)*2+(3,)*4,(1,)*7+(2,)*8,(1,)*6+(3,)*6]
D={}
for W in Ws:
    n=sum(W);rows,d,sha,h=cert(W);P=set(tuple(x[0]) for x in rows)
    if n==23:assert P=={x for x in parts(n) if sum(i//2 for i in x)>=8}
    if n==24:assert P=={x for x in parts(n) if sum(i//3 for i in x)>=6}
    print(f"n={n} rows={len(rows)} value={rows[-1][1]} card={len(W)} signed={(-1)**(len(W)+1)*rows[-1][1]} rank_sums={h} data_sha256={sha}",flush=True)
    D[str(n)]=rows
    mu.cache_clear();up.cache_clear();cov.cache_clear()
if '--data' in sys.argv: print(json.dumps(D,separators=(',',':')))
