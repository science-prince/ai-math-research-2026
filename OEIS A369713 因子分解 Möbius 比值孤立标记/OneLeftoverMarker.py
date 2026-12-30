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
def single_leftover(W,w):
    i=W.index(w);S=W[:i]+W[i+1:]
    for i in range(len(S)):
        for j in range(i+1,len(S)):
            R=sums(S[:i]+S[i+1:j]+S[j+1:])
            if R&{w+x for x in R}:return False
    return True
def check(W,w):
    N=sum(W);i=W.index(w);S=W[:i]+W[i+1:];R=sums(S);C=sorted(R&{w+x for x in R})
    bot=(w,S);P=pointed(bot);U=upper(W)
    F={}
    for X in P:F.setdefault(forget(X),set()).add(X)
    assert set(F)==U
    good=single_leftover(W,w)
    no_higher=all(len(xs)==1 for y,xs in F.items() if len(y)>=3)
    assert good==no_higher,(W,w,C,good,no_higher)
    if not good:return None
    amb=[(q,N-q) for q in C if 2*q<N]
    assert sorted(y for y,xs in F.items() if len(xs)>1)==amb
    for y,xs in F.items():
        lifted=set()
        for X in xs:lifted|={forget(Z) for Z in pointed(X)}
        assert lifted==set(upper(y))
    correction=0;Dstats=[]
    for q,r in amb:
        c1,c2=(q,(r,)),(r,(q,));assert F[(q,r)]=={c1,c2}
        D={x for x in P if c1 in pointed(x) and c2 in pointed(x)}
        d=(q,tuple(sorted((q,r-q))))
        assert d in D and all(d in pointed(x) for x in D)
        md={}
        for x in sorted(D,key=lambda z:len(z[1])):
            md[x]=-1-sum(v for y,v in md.items() if y in pointed(x))
        assert md[bot]==(-1 if len(W)==3 else 0)
        correction+=md[bot];Dstats.append([q,r,len(D),md[bot]])
    v=pmu(bot);den=prod(factorial(h) for h in Counter(S).values());assert v==(-1)**len(S)*factorial(len(S))//den
    assert mu(W)==v+correction
    return [N,W,w,C,len(U),len(P),Dstats,v,mu(W),correction]
count=[0,0,0,0,0,0,0,0];examples=[];multiple=[];digest=hashlib.sha256()
for N in range(2,21):
    for W in part(N):
        count[0]+=1
        qual=[];has_unique=False;has_size2=False
        for w in sorted(set(W)):
            a=list(W);a.remove(w);R=sums(tuple(a));C=R&{w+x for x in R}
            if len(C)<=1:has_unique=True
            if len(C)==2:has_size2=True
            cert=check(W,w)
            if cert:
                qual.append(cert);count[1]+=1
                if len(C)>2:count[6]+=1
                digest.update((json.dumps(cert,separators=(',',':'))+'\n').encode())
        if qual:
            count[2]+=1
            if not has_unique and len(W)-max(Counter(W).values())>=3:
                count[3]+=1
                if N-2*max(W)>=4:
                    count[4]+=1;examples.append(qual[0])
                    if not has_size2:count[5]+=1;multiple.append(qual[0])
            if not has_unique and not has_size2:count[7]+=1
print('COUNTS',count,'DIGEST',digest.hexdigest())
print('OUTSIDE_PRIOR',examples[:20])
print('OUTSIDE_PRIOR_AND_TWO_COLLISION_VALUES',multiple[:20])
for k0 in range(4,9):
    t=2;bs=[t*4**i for i in range(k0-1)];z=sum(bs)-2*bs[1];W=tuple(sorted(bs+[z,bs[0]]))
    cert=check(W,z);assert cert and mu(W)==(-1)**k0*factorial(k0)//2
    print('DUPLICATED_PRIMITIVE',json.dumps(cert,separators=(',',':')))
