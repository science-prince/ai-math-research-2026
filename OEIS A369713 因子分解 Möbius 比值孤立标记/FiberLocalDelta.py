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

from itertools import product,combinations
def candidates(W,w):
    S=list(W);S.remove(w);M=Counter(S);A=sorted(M);m=tuple(M[a] for a in A)
    D={}
    for c in product(*(range(h+1) for h in m)):
        z=sum(a*b for a,b in zip(A,c));assert z not in D;D[z]=c
    rel=[]
    for c in product(*(range(-h,h+1) for h in m)):
        if sum(a*b for a,b in zip(A,c))!=w:continue
        neg=[i for i,(h,v) in enumerate(zip(m,c)) if h==1 and v<0]
        pos=[i for i,(h,v) in enumerate(zip(m,c)) if h==1 and v>0]
        assert neg or len(pos)>=2
        rel.append(c)
    return tuple(S),A,m,D,rel
def check(name,W,w):
    W=tuple(sorted(W));S,A,m,D,rel=candidates(W,w);bot=(w,S);P=pointed(bot);U=upper(W);F={}
    for X in P:F.setdefault(forget(X),[]).append(X)
    assert set(F)==U
    # each fiber has independently chosen pair; closure checked on all its common ideals
    types=set();amb=0;maxF=0;ideals=0;sumD=0;maxD=0;checks=0
    def closure(X,chi):
        z,T=X;B=[(z,1)]+[(t,0) for t in T]
        inds=[[i for i,(v,f) in enumerate(B) if g(v,f)] for g in chi];assert all(len(l)==1 for l in inds)
        i,j=[a[0] for a in inds]
        if i==j:return X
        a,fa=B[i];b,fb=B[j];C=[p for h,p in enumerate(B) if h not in (i,j)]+[(a+b,fa+fb)]
        return next(v for v,f in C if f),tuple(sorted(v for v,f in C if not f))
    def tracked(i):return lambda v,f:D[v-f*w][i]==1
    for Y,L in F.items():
        if len(L)<2:continue
        amb+=1;maxF=max(maxF,len(L))
        delta=tuple(sum(D[v][i] for v in Y)-m[i] for i in range(len(A)));assert delta in rel
        for v,T in L:assert tuple(x-y for x,y in zip(D[v],D[v-w]))==delta
        neg=[i for i,(h,v) in enumerate(zip(m,delta)) if h==1 and v<0]
        pos=[i for i,(h,v) in enumerate(zip(m,delta)) if h==1 and v>0]
        if neg:pair=(-1,neg[0]);chi=(lambda v,f:bool(f),tracked(neg[0]))
        else:pair=tuple(pos[:2]);chi=tuple(tracked(i) for i in pair);assert len(pair)==2
        types.add(pair)
        assert all(closure(X,chi)==X for X in L)
        for h in range(2,len(L)+1):
            for I in combinations(L,h):
                C=[X for X in P if all(Z in pointed(X) for Z in I)]
                CS=set(C);cl={X:closure(X,chi) for X in C};assert cl[bot]!=bot
                for X in C:
                    assert cl[X] in CS and cl[X] in pointed(X) and cl[cl[X]]==cl[X]
                    for Z in pointed(X):
                        if Z in CS:assert cl[Z] in pointed(cl[X]);checks+=1
                md={}
                for X in sorted(C,key=lambda z:len(z[1])):md[X]=-1-sum(v for Z,v in md.items() if Z in pointed(X))
                assert md[bot]==0
                ideals+=1;maxD=max(maxD,len(C));sumD+=len(C)
    v=(-1)**len(S)*factorial(len(S))//prod(factorial(h) for h in m);assert pmu(bot)==mu(W)==v
    out=[name,W,w,len(U),len(P),len(rel),amb,maxF,ideals,maxD,sumD,checks,sorted(types),v]
    print(json.dumps(out,separators=(',',':')),flush=True)
    upper.cache_clear();pointed.cache_clear();mu.cache_clear();pmu.cache_clear()
    return out
cases=[('rootCoreRepeat2',[1,2,4,8,11,16]+[43]*2,11),('rootCoreRepeat3',[1,2,4,8,11,16]+[43]*3,11),('binary7repeat3',[1,2,4,7,8]+[30]*3,7),('binary3repeat4',[1,2,3,4]+[12]*4,3),('mixedTypes',[1,32,33,1024,1024,32768,32768],33)]
records=[check(*z) for z in cases]
print('TOTAL',len(records),'DIGEST',hashlib.sha256(''.join(json.dumps(z,separators=(',',':'))+'\n' for z in records).encode()).hexdigest(),flush=True)
