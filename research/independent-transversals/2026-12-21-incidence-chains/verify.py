from itertools import product, combinations
from fractions import Fraction as Q
from functools import lru_cache

def comp(whole, cols):
    if cols == 1:
        if whole > 0:
            yield (whole,)
    else:
        for k in range(1,whole-cols+2):
            for rest in comp(whole-k,cols-1):
                yield (k,)+rest

def shores(d, rs):
    for ss in product(*(range(r+1) for r in rs)):
        if sum(ss)==d:
            yield ss

def mm(A,B):
    return tuple(tuple(sum(A[i][t]*B[t][j] for t in range(2)) for j in range(2)) for i in range(2))

def matrix(d,r,k):
    R,U=Q(r,d), Q(2*d-r,d)
    beta=min(R,U)*abs(1-R)
    M=((U,Q(1)),(beta,R))
    M2=mm(M,M)
    assert all(M2[i][j]>=M[i][j] for i,j in product(range(2),repeat=2))
    T=((Q(1),Q(0)),(Q(0),Q(1)))
    for _ in range(k):
        T=mm(T,M)
    return T

def transfer(d, rs, ks, A):
    h=len(rs)
    Ts=[matrix(d,r,k) for r,k in zip(rs,ks)]
    Z=Q(0)
    for e in product((0,1),repeat=h):
        if any(e):
            f=g=Q(1)
            for i in range(h):
                if e[i]:
                    f*=Q(A[i],d); g*=Q(rs[i]-A[i],d)
            f+=g
        else:
            f=1
        for j in range(h):
            a=f
            for i in range(h):
                a*=Ts[i][int(i==j)][e[i]]
            Z+=a
    N=1+sum(ks)
    Z*=d**N
    assert Z.denominator==1
    return Z.numerator

def matching(d, rs, ks):
    ans=0
    for i in range(len(rs)):
        A=rs[i]**(ks[i]+1)
        for j in range(len(rs)):
            if j!=i:
                A*=(2*d-rs[j])**ks[j]
        ans+=A
    return ans

def literal(d,rs,ks,aR, variant=0):
    n=1+sum(ks)
    P=[[] for _ in range(n)]
    idx=1
    for j,(r,k) in enumerate(zip(rs,ks)):
        q=0
        for t in range(k):
            p, c=idx,idx
            # Two cells from previous and subsequent parts, exactly d vertices on each shore.
            if not variant:
                a=min(d,r)
            else:
                a=max(0,r-d) + ((j+t+1) % (min(d,r)-max(0,r-d)+1))
            P[q]+=[(c,0)]*a+[(c,1)]*(r-a)
            P[p]+=[(c,0)]*(d-a)+[(c,1)]*(d-r+a)
            idx+=1; q=p
        P[q]+=[(0,0)]*aR[j]+[(0,1)]*(r-aR[j])
    assert len(P)==n and all(len(L)==2*d for L in P)
    for c in range(n):
        for h in range(2):
            assert sum(L.count((c,h)) for L in P)==d
    # Vertex-level labels are distinct even when they give the same pair (component,shore).
    # Count directly against the actual graph invariant: edges exactly between opposite shores of same component.
    @lru_cache(None)
    def go(i,left,right):
        if i==n: return 1
        s=0
        for c,h in P[i]:
            t=1<<c
            if h==0 and not (right&t): s+=go(i+1,left|t,right)
            if h==1 and not (left&t): s+=go(i+1,left,right|t)
        return s
    @lru_cache(None)
    def rook(i,seen):
        if i==n: return 1
        out=0
        for c,h in P[i]:
            if not seen&(1<<c):out+=rook(i+1,seen|(1<<c))
        return out
    return go(0,0,0),rook(0,0)

def bundle_trials():
    profiles=0
    for h in range(3,9):
        for d in range((h+1)//2,11):
            for rs in comp(2*d,h):
                # Permuting full paths is immaterial. Below, each distinct direct choice is inspected.
                if sorted(rs)!=list(rs):
                    continue
                for direct in [-1]+[j for j,r in enumerate(rs) if not j or rs[j-1]!=r]:
                    ks=tuple(0 if direct==j else 1 for j in range(h))
                    N=matching(d,rs,ks)
                    n=1+sum(ks)
                    if h==3 and direct>=0:
                        x=rs[direct]
                        assert 2*N >= 4*d**3+x*x*(d+x)
                    else:
                        assert 27*N >= 64*d**n
                    assert N>2*d**n
                    profiles+=1
    return profiles

def literal_trials():
    profiles=0
    for h in [3,4]:
        for d in range((h+1)//2,5):
            for rs in comp(2*d,h):
                if list(rs)!=sorted(rs):continue
                K=[(1,)*h,(0,)+(1,)*(h-1)]
                for i in range(h):
                    K.append(tuple(2 if i==j else 1 for j in range(h)))
                    if i:K.append((0,)+tuple(2 if i==j else 1 for j in range(1,h)))
                for A in shores(d,rs):
                    for ks in K:
                        got,distinct=literal(d,rs,ks,A)
                        rd,_=literal(d,rs,ks,A,variant=1)
                        n=1+sum(ks)
                        sh=tuple(min(k,1) for k in ks); n0=1+sum(sh)
                        assert distinct==matching(d,rs,ks)
                        assert rd>=got==transfer(d,rs,ks,A)
                        assert got>=transfer(d,rs,sh,A)*d**(n-n0)
                        assert got>2*d**n
                        profiles+=1
    return profiles

def report():
    print("exact positive integer shortened bundle profiles",bundle_trials())
    print("literal Kdd layouts, transfers, shore roundings, shortening and independent rook recounts",literal_trials())
    R=(4,3,2,1);K=(2,1,0,1);A=(0,3,1,1);d=5
    N,D=literal(d,R,K,A)
    print("d=5 h=4 unequal bundle", N,D,"target",2*5**5,"short normalized",Q(transfer(d,R,tuple(min(k,1) for k in K),A),d**sum((1,)+tuple(min(k,1) for k in K))))
    assert N==transfer(d,R,K,A)
    assert D==matching(d,R,K)
if __name__=="__main__":
    report()
