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
from itertools import combinations
from collections import defaultdict
def check_general(W,w):
    S=list(W);S.remove(w);B=(w,tuple(S));P=pointed(B);F=defaultdict(list)
    for X in P:F[forget(X)].append(X)
    assert set(F)==set(upper(W))
    acc={X:0 for X in P};stats=[];maxgen=0
    for Y,fs in sorted(F.items()):
        fs=sorted(fs)
        if len(fs)<2:continue
        for r in range(2,len(fs)+1):
            for I in combinations(fs,r):
                D={X for X in P if all(z in pointed(X) for z in I)}
                assert B in D
                f={}
                maximal=[]
                for X in sorted(D,key=lambda Z:len(Z[1])):
                    ups=[f[Z] for Z in f if Z in pointed(X)]
                    if not ups:
                        maximal.append(X)
                    f[X]=-1-sum(ups)
                    acc[X]-=mu(Y)*(-1)**r*f[X]
                assert maximal
                M=max(len(Z[1])+1 for Z in maximal)
                assert M<=len(Y)**r
                maxgen=max(maxgen,M)
                stats.append([Y,[z[0] for z in I],len(D),M,f[B]])
    for X in P:
        assert acc[X]==mu(forget(X))-pmu(X),(W,w,X,acc[X],mu(forget(X)),pmu(X))
    delta=[[X[0],X[1],acc[X]] for X in sorted(P)]
    return [W,w,len(P),len(F),stats,delta]
# The last cases encode multivariate nonnegative exponents a+32b with no carry:
# [p, q, p*q, p^2, q^2], [p,p,q,q,p*q], [p,p,p^2,q,q^2,p*q], [p,q,p^2,q^2,p*q,p^2*q].
cases=[W for N in range(1,13) for W in part(N)]+[tuple(sorted(v)) for v in ((1,32,33,2,64),(1,1,32,32,33),(1,1,2,32,64,33),(1,32,2,64,33,34))]
digest=hashlib.sha256();ct=[0,0,0,0,0,0]
for W in cases:
    ct[0]+=1
    for w in sorted(set(W)):
        z=check_general(W,w)
        ct[1]+=1;ct[2]+=z[2];ct[3]+=len(z[4]);ct[4]+=sum(1 for X in z[5] if X[-1]);ct[5]=max(ct[5],max((s[3] for s in z[4]),default=0))
        digest.update((json.dumps(z,separators=(',',':'))+'\n').encode())
print('DEFECT',ct,'digest',digest.hexdigest())
