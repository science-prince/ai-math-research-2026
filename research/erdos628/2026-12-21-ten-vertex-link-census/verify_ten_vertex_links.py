
# Exact local census, not a search for global counterexamples.
from collections import Counter
from functools import lru_cache
from itertools import combinations
n=10
U=(1<<n)-1
pc=int.bit_count
BIT=tuple(1<<i for i in range(n))

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b

def clique(g,S):
    return all((S ^ BIT[i]) & ~g[i] == 0 for i in bits(S))

def bip(g, s):
    seen=[0,0]
    while s:
        v=s&-s; s-=v; seen[0]|=v
        stack=[(v.bit_length()-1,0)]
        while stack:
            u,k=stack.pop()
            if g[u]&seen[k]:
                return False
            T=g[u]&s
            for v in bits(T):
                stack.append((v,1-k))
            s^=T; seen[1-k]|=T
    return True

def complement(g):
    return tuple(U ^ (g[i]|BIT[i]) for i in range(n))

def fourset(H):
    for i in range(n):
        for j in bits(H[i] & ~((BIT[i]<<1)-1)):
            S=H[i]&H[j]&~((BIT[j]<<1)-1)
            if any(H[k]&S for k in bits(S)):
                return True
    return False

def class_masks(F):
    allm=[False]*(U+1)
    allm[0]=True
    for s in range(1,U+1):
        t=s&(s-1)
        allm[s]=allm[t] and not(t & ~F[(s^t).bit_length()-1])
    return allm

def cover(cl, s, k, must=U):
    @lru_cache(None)
    def dfs(S,K):
        if K==0:
            return S==0
        if pc(S&must)<K:
            return False
        if K==1:
            return cl[S]
        b=S&-S
        t=S^b
        q=t
        while True:
            B=q|b
            if B&must and cl[B] and dfs(S^B,K-1):
                return True
            if not q:
                break
            q=(q-1)&t
        return False
    return dfs(s,k)

def filters(F,H):
    closed=[F[i]|BIT[i] for i in range(n)]
    return (all((closed[i]&closed[j])!=closed[i]
                for i in range(n) for j in bits(F[i]))
            and not fourset(H) and all(bip(H, H[x]) for x in range(n)))

def tripartitions(cl):
    for A in range(1,U+1,2):
        if not cl[A]:
            continue
        T=U^A; b=T&-T; Q=T
        while Q:
            if Q&b and Q!=T and cl[Q] and cl[T^Q]:
                yield tuple(sorted((pc(A),pc(Q),pc(T^Q))))
            Q=(Q-1)&T

def invariants(F):
    return [(pc(F[i]),sum(pc(F[i]&F[j]) for j in bits(F[i]))) for i in range(n)]

def isomorphic(A,B):
    ac,bc=invariants(A),invariants(B)
    if sorted(ac)!=sorted(bc):
        return False
    opt=[[j for j in range(n) if ac[i]==bc[j]] for i in range(n)]
    order=sorted(range(n),key=lambda i:(len(opt[i]),-pc(A[i])))
    def rec(p,used,out):
        if p==n:
            return True
        i=order[p]
        for j in opt[i]:
            if not (used>>j)&1 and all((A[i]>>u)&1==(B[j]>>v)&1 for u,v in out):
                if rec(p+1,used|BIT[j],out+[(i,j)]):
                    return True
        return False
    return rec(0,0,[])

def completions(delta,a,b):
    X=list(range(1,1+delta))
    A=list(range(1+delta,1+delta+a))
    B=list(range(1+delta+a,n))
    assert len(B)==b
    F=[0]*n
    for v,w in [(0,x) for x in X]+list(combinations(A,2))+list(combinations(B,2)):
        F[v]|=BIT[w];F[w]|=BIT[v]
    # Ordered rows: a configuration is fixed exactly once by the choices of
    # edges between the current vertex and its later vertices.
    order=sorted(range(1,n), key=lambda i:(-pc(F[i]),i))
    later=[sum(BIT[j] for j in order[p+1:])&~F[i] for p,i in enumerate(order)]
    later_deg=[tuple(bits(q)) for q in later]
    unknown=[sum((BIT[j] for j in range(1,n) if j!=i and not F[i]&BIT[j])) for i in range(n)]
    D=[pc(q) for q in F]
    def visit(p,left):
        if p==len(order):
            yield tuple(F)
            return
        i=order[p]; left^=BIT[i]
        req=[];opt=[]
        for j in later_deg[p]:
            if D[j]+pc(unknown[j]&left)<delta:
                if D[j]>=4: return
                req.append(j)
            elif D[j]<4:
                opt.append(j)
        lo=max(0,delta-D[i]-len(req))
        hi=min(len(opt),4-D[i]-len(req))
        for k in range(lo,hi+1):
            for take in combinations(opt,k):
                vs=tuple(req)+take
                for v in vs:
                    F[i]|=BIT[v]; F[v]|=BIT[i]; D[v]+=1
                yield from visit(p+1,left)
                for v in vs:
                    F[i]^=BIT[v]; F[v]^=BIT[i]; D[v]-=1
    yield from visit(0,U^1)

def main():
    types=[tuple(F) for F in [[6,57,513,306,170,90,928,848,712,452],[14,57,561,259,166,86,928,848,712,452],[14,49,553,277,170,86,928,848,712,452],[14,49,553,261,162,86,928,848,712,452],[14,49,521,261,162,82,928,848,712,452],[14,561,297,149,42,86,928,840,708,450],[14,561,281,149,46,82,928,840,708,450],[14,561,281,133,38,82,928,840,708,450],[14,897,193,113,616,344,60,774,674,402],[14,389,195,113,616,344,60,774,674,400],[30,57,561,291,135,78,928,848,712,452],[30,561,297,165,99,30,912,840,708,450]]]
    ch3=Counter(); ch4=Counter(); seen=[0]*len(types)
    for i,F in enumerate(types):
        H=complement(F); cs=class_masks(F)
        assert max(map(pc,F))<=4 and filters(F,H) and any(tripartitions(cs))
        assert all(cover(cs,U^BIT[x],5,H[x]) for x in range(n))
        assert not any(isomorphic(F,A) for A in types[:i])
        mdeg=max(map(pc,H))
        tris=sum(clique(H, sum(BIT[i] for i in I)) for I in combinations(range(n),3))
        print('type',i+1,'max degree',mdeg,'triangles',tris,'3-color partitions',sorted(tripartitions(cs)),flush=True)
    for d in range(1,5):
        for a in range(max(1,9-d-4),(9-d)//2+1):
            b=9-d-a
            key=(d,a,b)
            for F in completions(*key):
                H=complement(F)
                if not filters(F,H):
                    continue
                cl=class_masks(F)
                assert cover(cl,U,4), (key,F)
                # The degree, local bipartiteness and incomparability already
                # exclude 2-colorability; check it explicitly here.
                assert not cover(cl,U,2)
                if not all(cover(cl,U^BIT[x],5,H[x]) for x in range(n)):
                    continue
                if not cover(cl,U,3):
                    ch4[key]+=1
                    continue
                ch3[key]+=1
                matches=[i for i,A in enumerate(types) if isomorphic(F,A)]
                assert len(matches)==1,(F,matches)
                seen[matches[0]]+=1
            print('normalized branch',key,'feasible',ch3[key],ch4[key],flush=True)
    assert sum(ch3.values())==6348 and sum(ch4.values())==12672
    assert seen==[48,360,144,720,288,288,360,720,108,432,2592,288],seen
    print('chi=3 representative multiplicities',seen)

if __name__=='__main__':
    main()

def triangle_free_fixture():
    V=range(14)
    step={1,4,7,10,13}
    adj=lambda i,j:(j-i)%14 in step
    N=[frozenset(j for j in V if adj(i,j)) for i in V]
    assert all(len(S)==5 for S in N) and len(set(N))==14
    assert all(not (N[i]&N[j]) for i in V for j in N[i])
    seed=[[1,3,6,9,12],[2,4],[5,7],[8,10],[11,13]]
    for x in V:
        cols=[[(u+x)%14 for u in T] for T in seed]
        assert sorted(sum(cols,[]))==[i for i in V if i!=x]
        assert all(any(i in N[x] for i in T) and
                   all(not adj(u,v) for u,v in combinations(T,2)) for T in cols)
    print('triangle-free 14-vertex fixture and all 14 rainbow deletions: OK')

if __name__=='__main__':
    triangle_free_fixture()
