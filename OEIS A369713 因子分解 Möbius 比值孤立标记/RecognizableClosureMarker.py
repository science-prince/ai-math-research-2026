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
def successors(X):
    w,S=X;r=set()
    for i,a in enumerate(S):
        r.add((w+a,S[:i]+S[i+1:]))
        for j in range(i+1,len(S)):
            r.add((w,tuple(sorted(S[:i]+S[i+1:j]+S[j+1:]+(a+S[j],)))))
    return r
def degree(W,w):
    S=list(W);S.remove(w)
    d={0:0}
    for a in S:
        e=d.copy()
        for b,h in d.items():
            for c in (b+a,b-a):
                e[c]=min(e.get(c,10**9),h+1)
        d=e
    return -1 if w not in d else len(S)-d[w]
def check(name,W,w,chi,expected_d=None):
    W=tuple(sorted(W));S=list(W);S.remove(w);S=tuple(S);bot=(w,S)
    P=pointed(bot);U=upper(W);F={}
    for X in P:F.setdefault(forget(X),[]).append(X)
    assert set(F)==U
    cl={}
    for X in P:
        z,T=X;B=[(z,1)]+[(t,0) for t in T]
        inds=[[i for i,(v,flag) in enumerate(B) if f(v,flag)] for f in chi]
        assert all(len(l)==1 for l in inds),(name,X,inds)
        i,j=[a[0] for a in inds]
        if i==j:cl[X]=X;continue
        a,fa=B[i];b,fb=B[j];C=[p for h,p in enumerate(B) if h not in (i,j)]+[(a+b,fa+fb)]
        zz=next(v for v,f in C if f);TT=tuple(sorted(v for v,f in C if not f));cl[X]=(zz,TT)
    assert cl[bot]!=bot
    covers=0
    for X in P:
        assert cl[X] in pointed(X) and cl[cl[X]]==cl[X]
        for Z in successors(X):
            assert cl[Z] in pointed(cl[X]);covers+=1
    amb=[A for A in F.values() if len(A)>1];ideals=0;maxD=0;sumD=0
    for A in amb:
        assert all(cl[Y]==Y for Y in A)
        for h in range(2,len(A)+1):
            for I in combinations(A,h):
                D=[X for X in P if all(Z in pointed(X) for Z in I)]
                DS=set(D);assert bot in DS and all(cl[X] in DS for X in D)
                md={}
                for X in sorted(D,key=lambda z:len(z[1])):
                    md[X]=-1-sum(v for Y,v in md.items() if Y in pointed(X))
                assert md[bot]==0
                ideals+=1;maxD=max(maxD,len(D));sumD+=len(D)
    expect=(-1)**len(S)*factorial(len(S))//prod(factorial(h) for h in Counter(S).values())
    assert pmu(bot)==mu(W)==expect
    deg=[degree(W,v) for v in sorted(set(W))]
    if expected_d is not None:assert min(deg)>=expected_d and degree(W,w)==expected_d
    out=[name,W,w,len(U),len(P),len(amb),max(map(len,F.values())),ideals,maxD,sumD,covers,expect,deg]
    print(json.dumps(out,separators=(',',':')),flush=True)
    upper.cache_clear();pointed.cache_clear();mu.cache_clear();pmu.cache_clear()
    return out
def radix(ms):
    t=2;B=max(ms)+2;bs=[t*B**i for i in range(len(ms))];w=sum(bs)-2*bs[1]
    W=[w]+[b for b,m in zip(bs,ms) for _ in range(m)]
    def track(i):return lambda v,f: ((v-f*w)//t//B**i)%B==1
    if ms[1]==1:chi=(lambda v,f:bool(f),track(1))
    else:
        i,j=[h for h,m in enumerate(ms) if h!=1 and m==1][:2];chi=(track(i),track(j))
    return check('radix'+','.join(map(str,ms)),W,w,chi,sum(ms)-len(ms))
def prime(name,w,a,b,R):
    B=32
    def track(i):return lambda v,f:((v-f*w)//B**i)%B>0
    return check(name,[w,a,b]+R,w,(track(0),track(1)))
records=[]
for ms in [(3,1,3),(5,1,1),(1,5,1),(2,1,4),(2,3,1,1),(2,1,2,2),(2,2,1,1)]:
    records.append(radix(ms))
p,q,r,s=1,32,1024,32768
for name,R in [('repeat4',[r]*4),('repeat6',[r]*6),('powercollision',[r,2*r,3*r]),('repeatedcollision',[r,r,2*r,3*r]),('mixedcollision',[r,s,r+s,2*r+s]),('mixedcollision5',[r,s,r+s,2*r,2*s])]:
    records.append(prime(name,p+q,p,q,R))
records.append(prime('compositeAB1',p+q+r+s,p+r,q+s,[r,s,r+s,2*r]))
records.append(prime('compositeAB2',p+q+s,p+r,q+s,[r,r,2*r,3*r]))
print('TOTAL',len(records),'DIGEST',hashlib.sha256(''.join(json.dumps(t,separators=(',',':'))+'\n' for t in records).encode()).hexdigest(),flush=True)
