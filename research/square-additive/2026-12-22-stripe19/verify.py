#!/usr/bin/env python3
"""Overenumerate exact equality/order branches for fixed AP4-free small sum tables."""
from collections import Counter
from itertools import combinations
from math import gcd, lcm

def sumv(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def plus(a,k,d): return tuple(x+k*y for x,y in zip(a,d))
def primitive(w):
    g=gcd(*w)
    if not g: return w
    if next(x for x in w if x)<0: g=-g
    return tuple(x//g for x in w)

def add(e, w):
    for p,r in e:
        if w[p]:
            w=primitive(tuple(r[p]*x-w[p]*y for x,y in zip(w,r)))
    if not any(w): return e
    w=primitive(w)
    p=next(i for i,x in enumerate(w) if x)
    return tuple(sorted([(j, primitive(tuple(w[p]*x-r[p]*y for x,y in zip(r,w))) if r[p] else r)
                         for j,r in e] + [(p,w)]))

def run(m,n,lim):
    cells=[(i,j) for i in range(m) for j in range(n)]
    dim=m+n-2
    F=[tuple([int(k<i) for k in range(m-1)]+[int(k<j) for k in range(n-1)])
       for i,j in cells]
    pred=[(1<<(k-n) if i else 0)|(1<<(k-1) if j else 0) for k,(i,j) in enumerate(cells)]
    edges=[(k,k+n) for k,(i,j) in enumerate(cells) if i+1<m]+[(k,k+1) for k,(i,j) in enumerate(cells) if j+1<n]
    u=(1<<(m*n))-1
    counts=Counter(); terminal=set(); visited=set()
    def projections(e):
        piv={p for p,_ in e}
        free=[i for i in range(dim) if i not in piv]
        L=lcm(*(r[p] for p,r in e))
        return [tuple(L*f[q]-sum(f[p]*(L//r[p])*r[q] for p,r in e) for q in free)
                for f in F]
    def recur(seen,e,depth):
        key=(seen,e,depth)
        if key in visited: return
        visited.add(key)
        P=projections(e)
        if any(not any(t>0 for t in sub(P[j],P[i])) for i,j in edges): return
        passed={P[k] for k in range(m*n) if seen>>k&1}
        if len(passed)!=depth or any(P[k] in passed for k in range(m*n) if not((seen>>k)&1)): return
        # Any AP of four previously assigned distinct classes would persist,
        # unless a later equality merged two assigned classes (already forbidden).
        for a,b in combinations(passed,2):
            d=sub(b,a)
            if plus(a,2,d) in passed and plus(a,3,d) in passed: return
            if plus(b,-2,d) in passed and plus(b,-3,d) in passed: return
        if seen==u:
            counts[depth]+=1; terminal.add(e)
            A=[P[i*n] for i in range(m)]
            B=[P[j] for j in range(n)]
            if (m,n)==(3,4) and depth==8:
                assert sumv(B[0],B[3])==sumv(B[1],B[2])
                assert any(set(sumv(a,s) for a in A)<=set(B)
                           for s in (sub(b,A[0]) for b in B))
            if (m,n)==(4,4) and depth in (9,10):
                assert A==B
                rect=sumv(A[0],A[3])==sumv(A[1],A[2])
                assert rect==(depth==9)
                gaps={sub(A[j],A[i]) for i,j in combinations(range(4),2)}
                assert len(gaps)==(4 if rect else 6)
            return
        remaining=[k for k in range(m*n) if not(seen>>k&1)]
        if depth+max(m+n-1-sum(cells[k]) for k in remaining)>lim: return
        cand=[k for k in remaining if pred[k]&seen==pred[k]]
        forced={k for k in cand if depth+m+n-1-sum(cells[k])==lim}
        for num in range(1,len(cand)+1):
            for group in combinations(cand,num):
                if not forced.issubset(group): continue
                f=e
                for k in group[1:]:
                    f=add(f,sub(F[group[0]],F[k]))
                if any(all(x>=0 for x in r) for _,r in f): continue
                recur(seen|sum(1<<k for k in group),f,depth+1)
    recur(0,(),0)
    assert len(terminal)==sum(counts.values())
    return dict(sorted(counts.items())),len(visited)

def direct():
    # Unambiguous finite controls; the shape implications above use no value cutoff.
    A=(0,1,10); B=(0,1,10,11)
    C=(0,1,4,13)
    for U,V,k in [(A,B,8),(B,B,9),(C,C,10)]:
        S={x+y for x in U for y in V}
        assert len(S)==k
        assert not any(a+2*d in S and a+3*d in S
                       for a,b in combinations(sorted(S),2) for d in (b-a,))
    for m,n,lim,expected in [(2,2,3,{3:1}),(2,3,5,{5:3}),
                              (2,4,6,{6:2}),(3,3,6,{6:1}),
                              (3,4,8,{8:4}),(4,4,10,{9:1,10:1}),
                              (3,5,9,{})]:
        counts,nodes=run(m,n,lim)
        print(f"{m}x{n} rank limit {lim}: equality spaces {counts}, {nodes} states")
        assert counts.keys()==expected.keys()
        assert all(counts[r]==v for r,v in expected.items() if v is not None)

if __name__=="__main__":
    direct()
