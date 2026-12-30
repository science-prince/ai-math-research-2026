# Numeric and separately pointed pair-merge posets; exact one-ambiguous-coatom correction.
from functools import lru_cache
from collections import Counter
from math import factorial,prod
import hashlib,json
@lru_cache(None)
def upper(W):
    r={W}
    for i,a in enumerate(W):
        for j in range(i+1,len(W)):
            y=tuple(sorted(W[:i]+W[i+1:j]+W[j+1:]+(a+W[j],)))
            r.update(upper(y))
    return frozenset(r)
@lru_cache(None)
def mu(W):
    return 1 if len(W)==1 else -sum(mu(Y) for Y in upper(W) if Y!=W)
@lru_cache(None)
def pointed(X):
    w,S=X;r={X}
    for i,a in enumerate(S):
        r.update(pointed((w+a,S[:i]+S[i+1:])))
        for j in range(i+1,len(S)):
            T=tuple(sorted(S[:i]+S[i+1:j]+S[j+1:]+(a+S[j],)))
            r.update(pointed((w,T)))
    return frozenset(r)
@lru_cache(None)
def pmu(X):
    return 1 if not X[1] else -sum(pmu(Y) for Y in pointed(X) if X!=Y)
def sums(S):
    r={0}
    for a in S:r|={a+x for x in r}
    return r
def part(n,m=1):
    if n==0:yield ()
    for a in range(m,n+1):
        for b in part(n-a,a):yield (a,)+b
def forget(X):
    w,S=X;return tuple(sorted((w,)+S))
from itertools import product
from collections import defaultdict
def maxleft(S,w):
    # Exhaust all numerical submultisets A, then exact min-cardinality subset sum in S\A for B.
    groups=sorted(Counter(S).items())
    best=-1;wit=None
    for cs in product(*(range(m+1) for _,m in groups)):
        A=tuple(a for (a,m),c in zip(groups,cs) for _ in range(c))
        rem=tuple(a for (a,m),c in zip(groups,cs) for _ in range(m-c))
        target=w+sum(A)
        dp={0:()}
        for x in rem:
            oth={k+x:v+(x,) for k,v in dp.items() if k+x<=target}
            for k,v in oth.items():
                if k not in dp or len(v)<len(dp[k]):dp[k]=v
        if target not in dp:continue
        B=dp[target];d=len(rem)-len(B)
        if d>best:
            L=list(rem)
            for x in B:L.remove(x)
            best=d;wit=((w,)+A,B,tuple(L))
    return max(0,best),wit
dig=hashlib.sha256();dist=Counter();dist17=Counter();count=0;mark=0;count17=0;mark17=0
for N in range(1,21):
    for W in part(N):
        count+=1;count17+=N<=17
        for w in sorted(set(W)):
            i=W.index(w);S=W[:i]+W[i+1:];X=(w,S);P=pointed(X);F=defaultdict(set)
            for z in P:F[forget(z)].add(z[0])
            rank=max((len(y) for y,s in F.items() if len(s)>1),default=0)
            d,wt=maxleft(S,w)
            assert rank==(d+1 if d else 0),(W,w,d,rank)
            if d:
                A,B,L=wt;assert len(L)==d and sum(A)==sum(B)
                Y=tuple(sorted((sum(A),sum(B)+L[0])+L[1:]))
                assert len(Y)==rank and F[Y]>={sum(A),sum(B)+L[0]}
            mark+=1;dist[d]+=1
            if N<=17:mark17+=1;dist17[d]+=1
            dig.update((json.dumps([N,W,w,d,rank],separators=(',',':'))+'\n').encode())
    # States of different total exponent cannot share upper posets; bound cache memory.
    pointed.cache_clear()
print('FULL',count,mark,'distribution',sorted(dist.items()),'digest',dig.hexdigest())
print('N_LE_17',count17,mark17,'distribution',sorted(dist17.items()))
