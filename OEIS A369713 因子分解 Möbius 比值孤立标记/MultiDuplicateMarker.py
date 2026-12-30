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
def dleft(S,w):
 d={w:0}
 for a in S:
  e={}
  for k,v in d.items():
   for q,t in [(k+a,v),(k-a,v),(k,v+1)]:
    e[q]=max(e.get(q,-1),t)
  d=e
 return max(0,d.get(0,-1))
@lru_cache(None)
def refines(X,Y):
    m,S=X;n,T=Y
    if m>n or len(S)<len(T):return False
    caps=tuple(sorted((n-m,)+T,reverse=True));xs=tuple(sorted(S,reverse=True))
    @lru_cache(None)
    def go(i,C):
        if i==len(xs):return not any(C)
        a=xs[i]
        for j,b in enumerate(C):
            if j and b==C[j-1]:continue
            if b>=a:
                D=tuple(sorted(C[:j]+(b-a,)+C[j+1:],reverse=True))
                if go(i+1,D):return True
        return False
    return go(0,caps)
cases=[(4,(0,1)),(4,(1,2)),(5,(0,1,2)),(6,(0,1,2,3)),(7,(0,1,3))]
digest=hashlib.sha256()
for k0,J in cases:
    t=2;bs=[t*4**i for i in range(k0-1)];z=sum(bs)-2*bs[1];q=sum(b for i,b in enumerate(bs) if i!=1)
    W=tuple(sorted(bs+[z]+[bs[i] for i in J]));S=list(W);S.remove(z);B=(z,tuple(S))
    ds=[]
    for w in sorted(set(W)):
        u=list(W);u.remove(w);ds.append([w,dleft(tuple(u),w)])
    assert all(d>=len(J) for _,d in ds) and dict(ds)[z]==len(J)
    P=pointed(B);U=upper(W);F={}
    for X in P:F.setdefault(forget(X),[]).append(X)
    assert set(F)==U
    stats=[];assert all(len(xs)<=2 for xs in F.values())
    for Y,fs in sorted(F.items()):
        if len(fs)==1:continue
        fs=sorted(fs);x,y=fs[0][0],fs[1][0];T=list(Y);T.remove(x);T.remove(y)
        for a in (x-q,y-q):
            assert a>=0
            if a:T.append(a)
        Dmax=(q,tuple(sorted([q]+T)))
        assert Dmax in P and all(refines(Dmax,Z) for Z in fs)
        D=[X for X in P if all(refines(X,Z) for Z in fs)]
        assert Dmax in D and all(refines(X,Dmax) for X in D)
        stats.append([Y,[x,y],Dmax,len(D)])
    v=mu(W);pred=(-1)**(len(W)-1)*factorial(len(W)-1)//2**len(J);assert v==pred
    row=[k0,list(J),W,ds,len(U),len(P),len(stats),v,stats]
    digest.update((json.dumps(row,separators=(',',':'))+'\n').encode())
    print('CASE',k0,J,'W',W,'d',ds,'num/marked',len(U),len(P),'ambiguous',len(stats),'mu',v,flush=True)
    upper.cache_clear();pointed.cache_clear();mu.cache_clear();pmu.cache_clear();refines.cache_clear()
print('DIGEST',digest.hexdigest())
