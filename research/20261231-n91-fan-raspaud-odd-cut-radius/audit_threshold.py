#!/usr/bin/env python3
"""Exact graph audit of the sharp h-blocker family. No external libraries."""
from functools import lru_cache
from itertools import combinations
from time import perf_counter

def con(h):
    assert h>=3 and h%2
    n=12+2*h
    pair=lambda x,y:(min(x,y),max(x,y))
    W=list(range(12))
    B=list(range(12,12+h))
    D=list(range(12+h,n))
    cyc=[W,B,D]
    C={pair(v,z[(i+1)%len(z)]) for z in cyc for i,v in enumerate(z)}
    if h==3:
        F={(2,5),(8,11),pair(B[2],D[2])}
    else:
        F={pair(2,B[2]),pair(5,B[3]),pair(8,D[2]),pair(11,D[3])}
        F|={pair(B[i],D[i]) for i in range(4,h)}
    P=F|{(1,3),(7,9),(0,B[0]),(4,B[1]),(6,D[0]),(10,D[1])}
    Q=F|{(0,1),(3,4),(6,7),(9,10),pair(B[0],B[1]),pair(D[0],D[1])}
    return n,cyc,C,P,Q,F,{0,4,6,10}

def comps(n,E,delv=()):
    V=set(range(n))-set(delv)
    adj={v:set() for v in V}
    for v,w in E:
        if v in V and w in V:
            adj[v].add(w)
            adj[w].add(v)
    res=[]
    while V:
        v=V.pop()
        cc={v}
        todo=[v]
        while todo:
            uu=adj[todo.pop()]&V
            V-=uu
            cc|=uu
            todo+=list(uu)
        res.append(frozenset(cc))
    return res

def is_pm(n,P):
    return sorted(v for e in P for v in e)==list(range(n))

def masks(n,Es):
    out=[0]*n
    for v,w in Es:
        out[v]|=1<<w
        out[w]|=1<<v
    return out

def witness_pm(n,Es):
    adj=masks(n,Es)
    @lru_cache(None)
    def go(r):
        if not r:
            return ()
        u=min((i for i in range(n) if r>>i&1),
              key=lambda i:(adj[i]&r).bit_count())
        a=adj[u]&r
        while a:
            b=a&-a
            a-=b
            z=go(r^(1<<u)^b)
            if z is not None:
                return ((u,b.bit_length()-1),)+z
        return None
    out=go((1<<n)-1)
    return None if out is None else {tuple(sorted(x)) for x in out}

def all_pm(n,Es):
    adj=masks(n,Es)
    def go(r,out):
        if not r:
            yield frozenset(out)
            return
        u=min((i for i in range(n) if r>>i&1),
              key=lambda i:(adj[i]&r).bit_count())
        a=adj[u]&r
        while a:
            b=a&-a
            a-=b
            v=b.bit_length()-1
            yield from go(r^(1<<u)^b,out+(tuple(sorted((u,v))),))
    return list(go((1<<n)-1,()))

def cut(E,U):
    return {e for e in E if (e[0] in U)!=(e[1] in U)}

def test(h):
    n,z,C,P,Q,F,S=con(h)
    E=C|P
    assert not P&C and len(E)==3*n//2
    assert all(sum(v in e for e in E)==3 for v in range(n))
    assert is_pm(n,P) and is_pm(n,Q) and P&Q==F
    assert len(comps(n,E))==1
    assert all(len(comps(n,E-{e}))==1 for e in E)
    assert len(comps(n,E-F))==1
    assert sorted(map(len,comps(n,E-F,S)))==[1,1,3,3,h,h]
    assert witness_pm(n,E-F) is None
    odd_pure_cuts=[]
    for b in range(8):
        U=set(v for j,zz in enumerate(z) if b>>j&1 for v in zz)
        if len(U)%2:
            d=cut(E,U)
            assert d<=P
            odd_pure_cuts.append(len(d))
    assert odd_pure_cuts==[h]*4
    assert n==2*h+12
    w=lambda e:1 if e in P else (h-1)//2
    for X in comps(n,E-F,S):
        assert sum(map(w,cut(E,X)))==h
    assert all(witness_pm(n,E-(F-{e})) is not None for e in F)
    print(f"h={h} n={n} edges={len(E)} F={len(F)} pure odd cuts={odd_pure_cuts} "
          f"odd sizes={[1,1,3,3,h,h]} every one-edge restoration works")
    if h in (3,5,7,9,11):
        PP=all_pm(n,E)
        bl=sum(not any(not ((P&q)&r) for r in PP) for q in PP)
        W=min(len(P&q) for q in PP)
        minS=[q for q in PP if len(P&q)==W]
        assert W<h and all(witness_pm(n,E-(P&q)) is not None for q in minS)
        q=min(minS,key=lambda x:sorted(x))
        r=witness_pm(n,E-(P&q))
        assert r and is_pm(n,r) and not P&q&r
        print(f"  {len(PP)} perfect matchings; fixed P has {bl} unextendable second matchings; "
              f"minimum overlap={W}; honest FR triple independently verified")
        if h==5:
            print("  P =",sorted(P))
            print("  bad Q =",sorted(Q))
            print("  good Q =",sorted(q))
            print("  good R =",sorted(r))
            proper=0
            for k in range(h):
                for f in combinations(sorted(P),k):
                    assert witness_pm(n,E-set(f)) is not None
                    proper+=1
            B=[set(f) for f in combinations(sorted(P),h) if witness_pm(n,E-set(f)) is None]
            assert len(B)>0 and F in B
            print(f"  exhaustive fixed-P deletion test: {proper} subsets below 5 all succeed;"
                  f" {len(B)} blockers among {len(list(combinations(P,h)))} five-subsets")
    return E,P

if __name__=="__main__":
    start=perf_counter()
    for h in (3,5,7,9,11,15,21,31):
        test(h)
    print(f"PASS; time={perf_counter()-start:.3f}s")
