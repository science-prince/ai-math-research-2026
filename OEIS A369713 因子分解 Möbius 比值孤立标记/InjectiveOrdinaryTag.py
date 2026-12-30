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
def check(name,S,w):
    S=tuple(sorted(S));W=tuple(sorted(S+(w,)));bot=(w,S);P=pointed(bot);U=upper(W);F={}
    R={}
    for mask in range(1<<len(S)):
        z=sum(v for i,v in enumerate(S) if mask>>i&1)
        assert z not in R;R[z]=mask
    tag=1<<len(S);B=tuple(1<<i for i in range(len(S)+1))
    def partition(X):
        v,T=X;return tuple(sorted([R[v-w]|tag]+[R[a] for a in T]))
    def state(A):
        def val(q):return sum(v for i,v in enumerate(S) if q>>i&1)
        z=next(q for q in A if q&tag)
        return (w+val(z),tuple(sorted(val(q) for q in A if not q&tag)))
    part={X:partition(X) for X in P};assert len(set(part.values()))==len(P)
    def bell(k):
        r=[1]
        for n in range(k):r.append(sum(comb(n,j)*r[j] for j in range(n+1)))
        return r[k]
    assert len(P)==bell(len(W))
    for X,A in part.items():
        assert state(A)==X
        for i,a in enumerate(A):
            for j in range(i+1,len(A)):
                C=tuple(sorted(A[:i]+A[i+1:j]+A[j+1:]+(a|A[j],)))
                assert state(C) in pointed(X)
        F.setdefault(forget(X),[]).append(X)
    assert set(F)==U and all(len(L)<=2 for L in F.values())
    amb=0;trivial=[];maxD=0;pairset={(i,j) for i in range(len(W)) for j in range(i+1,len(W))}
    for Y,L in F.items():
        if len(L)<2:continue
        amb+=1;A,C=map(part.get,L)
        meet=tuple(sorted(a&c for a in A for c in C if a&c))
        x=state(meet);D=[Z for Z in P if all(T in pointed(Z) for T in L)]
        assert x in D and all(x in pointed(Z) for Z in D)
        maxD=max(maxD,len(D))
        md={}
        for Z in sorted(D,key=lambda z:len(z[1])):
            md[Z]=-1-sum(v for T,v in md.items() if T in pointed(Z))
        assert md[bot]==(-1 if meet==B else 0)
        if meet==B:trivial.append(Y)
        pairset={p for p in pairset if any(h>>p[0]&1 and h>>p[1]&1 for h in meet)}
    pred=set()
    if w in S:
        A=list(S);A.remove(w)
        for i,a in enumerate(A):
            pred.add(tuple(sorted(A[:i]+A[i+1:]+[w,w+a])))
            for j in range(i+1,len(A)):
                pred.add(tuple(sorted(A[:i]+A[i+1:j]+A[j+1:]+[w+a,w+A[j]])))
    assert set(trivial)==pred and len(trivial)==len(pred)
    v=(-1)**len(S)*factorial(len(S))
    expected=v if w not in S or len(W)==2 else v//2
    assert pmu(bot)==v and mu(W)==expected and mu(W)==v+sum(mu(Y) for Y in trivial)
    out=[name,W,w,len(U),len(P),amb,len(trivial),maxD,expected,sorted(pairset)]
    print(json.dumps(out,separators=(',',':')),flush=True)
    upper.cache_clear();pointed.cache_clear();mu.cache_clear();pmu.cache_clear()
    return out
from math import comb
cases=[]
for m,z in [(3,3),(4,7),(5,7),(6,7),(6,19),(7,15),(3,1),(3,2),(4,4),(5,8),(6,16)]:
    cases.append(('binary'+str(m)+':'+str(z),[2**i for i in range(m)],z))
cases.extend([('rootBeyondAllClosure',[1,2,4,8,16],11),('nonSuper1',[2,3,4],5),('nonSuper2',[2,3,4],2),('nonSuper3',[2,3,4,8],6),('single',[1],1),('distinctTwo',[1],3),('mixedPrime',[1,32,1024,32768],33),('mixedRepeated',[1,32,1024,32768],32)])
records=[check(name,S,w) for name,S,w in cases]
print('TOTAL',len(records),'DIGEST',hashlib.sha256(''.join(json.dumps(z,separators=(',',':'))+'\n' for z in records).encode()).hexdigest(),flush=True)

def labeled(W):
    A={()}
    for i in range(len(W)):
        b=1<<i;C=set()
        for P in A:
            C.add(tuple(sorted(P+(b,))))
            for j,a in enumerate(P):C.add(tuple(sorted(P[:j]+P[j+1:]+(a|b,))))
        A=C
    return A
def all_marker(W):
    A=labeled(W);val=lambda q:sum(v for i,v in enumerate(W) if q>>i&1);F={}
    for P in A:F.setdefault(tuple(sorted(map(val,P))),[]).append(P)
    pairs={(i,j) for i in range(len(W)) for j in range(i+1,len(W))}
    out=[]
    for i,w in enumerate(W):
        p=pairs.copy();amb=0
        for Y,L in F.items():
            marks={val(next(q for q in P if q>>i&1)) for P in L}
            if len(marks)<2:continue
            amb+=1
            for P in L:p={ij for ij in p if any(q>>ij[0]&1 and q>>ij[1]&1 for q in P)}
        S=W[:i]+W[i+1:];d={0:0}
        for a in S:
            e=d.copy()
            for b,h in d.items():
                for c in [b+a,b-a]:e[c]=min(e.get(c,10**9),h+1)
            d=e
        out.append([w,amb,-1 if w not in d else len(S)-d[w],sorted(p)])
    print('ALL_MARKER',json.dumps([W,len(A),len(F),out],separators=(',',':')),flush=True)
    assert all(not p for w,a,d,p in out) and all(d==2 for w,a,d,p in out)
all_marker((1,2,4,8,11,16))
