#!/usr/bin/env python3
"""Checks exact examples hitting the first x-tight obstruction."""
from itertools import combinations

def edge(a,b): return tuple(sorted((a,b)))
def cycle(z): return {edge(v,z[i-1]) for i,v in enumerate(z)}
def consecutive(z): return {edge(z[i],z[i+1]) for i in range(0,len(z),2)}
def audit(h):
    B=list(range(h+2))
    D=list(range(h+2,2*h+2))
    W=list(range(2*h+2,4*h+2))
    cycles=[B,D,W]
    C=set().union(*map(cycle,cycles))
    a,b=W[:h+1],W[h+1:]
    F={edge(B[-1],D[-1])}|{edge(v,u) for v,u in zip(B[:-1],a)}
    P=F|{edge(v,u) for v,u in zip(D[:-1],b)}
    Q=F|consecutive(b)|consecutive(D[:-1])
    G=C|P
    allverts=sorted(B+D+W)
    assert len(G)*2==3*len(allverts)
    assert all(sum(v in e for e in G)==3 for v in allverts)
    assert P&Q==F and not C&P
    assert sorted(v for e in P for v in e)==allverts
    assert sorted(v for e in Q for v in e)==allverts
    cut=lambda U:{e for e in G if (e[0] in U)!=(e[1] in U)}
    mincuts=set()
    all_tight=set()
    def add(I):
        if len(I)%2==0:return
        T=cut(set(I))
        if T<=P:mincuts.add(frozenset(T))
        if len(T&P)+(h-1)//2*len(T&C)==h:all_tight.add(frozenset(T))
    for mask in range(8):
        add([v for k,Z in enumerate(cycles) if mask>>k&1 for v in Z])
    for k,Z in enumerate(cycles):
        for mask in range(8):
            if mask>>k&1:continue
            U=[v for j,Y in enumerate(cycles) if mask>>j&1 for v in Y]
            for a0 in range(len(Z)):
                for ell in range(1,len(Z)):
                    add(U+[Z[(a0+i)%len(Z)] for i in range(ell)])
    assert set(map(len,mincuts))=={h,h+2}
    assert all(len(t&Q)==1 for t in all_tight)
    assert len(all_tight)==len(allverts)+2
    assert cut(set(B))==F
    # Independent direct 3-cut completeness: remove each triple of graph edges.
    # All 3-edge cuts have an odd shore in a cubic graph. No 1- or 2-edge
    # cuts arise here, so a disconnecting triple is itself an exact cut.
    if h<=7:
        def reach(no):
            seen={0}
            todo=[0]
            A=[[] for _ in allverts]
            for x,y in G-no:A[x].append(y);A[y].append(x)
            while todo:
                for v in A[todo.pop()]:
                    if v not in seen:seen.add(v);todo.append(v)
            return seen
        assert all(len(reach(set(s)))==len(allverts) for k in (1,2) for s in combinations(G,k))
        found=set()
        for s in combinations(G,3):
            U=reach(set(s))
            if len(U)<len(allverts):
                assert cut(U)==set(s)
                found.add(frozenset(s))
        assert len(found)==len(allverts)+1
        assert found|{frozenset(cut(set(D)))}==all_tight
    print("h=%d n=%d all-P odd sizes=%s, x-tight cut count=%d, bad overlap=%d (whole B cut)"%
          (h,len(allverts),sorted(map(len,mincuts)),len(all_tight),len(F)))
for h in (5,7,9,11,15):audit(h)
print("PASS")
