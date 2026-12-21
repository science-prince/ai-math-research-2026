#!/usr/bin/env python3
"""Exact ten-vertex necessary-constraint search and arbitrary-s sharp fixtures."""
from collections import Counter
from itertools import combinations, product

def edge(x, y):
    return (x, y) if x<y else (y,x)

def enumerate_degrees(blocks, edges):
    d=[0]*sum(map(len,blocks))
    for x,y in edges: d[x]+=1; d[y]+=1
    return d

def ten_vertex():
    # At degree <=3, the already proved complete joins between distinct
    # P3 blocks exclude p=3,5. For p=1 there are two four-cell blocks.
    assert all(2*(p-1)>3 for p in (3,5))
    blocks=[(0,1), (2,3,4,5), (6,7,8,9)]
    U,A,B=blocks
    dia=((2,4),(3,5),(6,8),(7,9))
    ranges=[frozenset(z) for k in range(4) for z in combinations(range(2,10),k)]
    counts=Counter()
    def complete(E, dd, clauses):
        clause=next((c for c in clauses if not c & E),None)
        if clause is None:return E
        for xy in sorted(clause):
            i,j=xy
            if dd[i]<3 and dd[j]<3:
                dd[i]+=1; dd[j]+=1; E.add(xy)
                sol=complete(E,dd,clauses)
                if sol is not None:return sol
                dd[i]-=1; dd[j]-=1; E.remove(xy)
        return None
    for n0,n1 in product(ranges,repeat=2):
        E0={edge(0,y) for y in n0}|{edge(1,y) for y in n1}
        E0|={edge(a,b) for x,a,b in product(U,A,B)
            if edge(x,a) not in E0 and edge(x,b) not in E0}
        for m in range(16):
            counts["all"]=counts["all"]+1
            E=E0|{z for i,z in enumerate(dia) if m>>i&1}
            d=enumerate_degrees(blocks,E)
            if max(d)>3:
                counts["forced overdegree"]+=1
                continue
            clauses=[]
            fail=False
            for i,(j,k) in enumerate(dia):
                if m>>i&1:continue
                u,v=(B,A) if i<2 else (A,B)
                for x in U:
                    if edge(j,x) not in E and edge(k,x) not in E:fail=True
                clauses.extend(frozenset((edge(j,x),edge(k,x))) for x in u)
            if fail:
                counts["boundary diagonal failure"]+=1
                continue
            counts["completion attempts"]+=1
            c=complete(E,d,clauses)
            if c is not None:counts["solutions"]+=1
    assert counts["all"]==138384 and counts["solutions"]==0
    print("10-vertex configurations (Delta<=3 necessary skeleton):",dict(counts))

def setpart(xs):
    if not xs:yield []
    else:
        x,*ys=xs
        for p in setpart(ys):
            yield [(x,)]+p
            for j,grp in enumerate(p):
                yield p[:j]+[grp+(x,)]+p[j+1:]

def min_local_cost(xs, lab, edges):
    # Test every local boundary partition and old-versus-fresh iteration.
    # One old color can be retained by at most one class on each shore.
    best=2*len(xs)
    for p in setpart(list(xs)):
        if any(edge(x,y) in edges for c in p for x,y in combinations(c,2)):continue
        z=0
        for i in (0,1):
            keep=set()
            for grp in p:
                labs={lab[x][i] for x in grp}
                if len(labs)==1:keep |= labs
            z+=len(p)-len(keep)
        best=min(best,z)
    return best

def sharp(s, cycle5=False):
    spec=([[2,2,2,2,2]] if cycle5 else
          [[4]*(s//2), [2]+[4]*(s//2)] if s%2==0 else
          [[4]*((s+1)//2), [2]+[4]*((s-1)//2)])
    blocks=[]; layers=[]; diags=[]; labels={}; cur=0
    for ary in spec:
        layer=[]
        for n in ary:
            b=tuple(range(cur,cur+n));cur+=n
            blocks.append(b);layer.append(b)
            # P3 incidence: two edges sharing left end.
            # C4 incidence: (0,0), (0,1), (1,1), (1,0).
            pat=[(0,0),(0,1),(1,1),(1,0)][:n]
            for x,(i,j) in zip(b,pat):
                labels[x]=(2*len(blocks)+i,2*len(blocks)+j)
            if n==4: diags.extend((edge(b[0],b[2]),edge(b[1],b[3])))
        layers.append(layer)
    E=set(diags)
    if cycle5:
        for i in range(5):
            E|={edge(x,y) for x,y in product(blocks[i],blocks[(i+1)%5])}
    else:
        for layer in layers:
            E|={edge(x,y) for u,v in combinations(layer,2) for x,y in product(u,v)}
    assert cur==4*s+2
    assert max(enumerate_degrees(blocks,E))==2*s-(s%2)
    assert all(labels[x][i]!=labels[y][i] for x,y in E for i in (0,1))
    # Check all cross incidences are constant on a block pair, then
    # a representative triple is literally equivalent to every such triple.
    for A,B in combinations(blocks,2):
        b0=edge(A[0],B[0]) in E
        assert all((edge(x,y) in E)==b0 for x,y in product(A,B))
    assert all(any(edge(x[0],y[0]) in E for x,y in combinations(T,2))
               for T in combinations(blocks,3))
    assert all(e in E for e in diags)
    for b in blocks:
        f=len(b)//2
        assert min_local_cost(b,labels,E)==f
        if len(b)==4:
            for bad in combinations(b,2):
                if edge(*bad) in E:continue
                assert min_local_cost([x for x in b if x not in bad],labels,E)==1
            for bad in b:
                assert min_local_cost([x for x in b if x!=bad],labels,E)==1
    return sum(len(b)//2 for b in blocks)

if __name__=="__main__":
    ten_vertex()
    assert all(sharp(s)==2*s+1 for s in range(2,65))
    assert sharp(2,cycle5=True)==5
    print("Sharp fixtures: 63 two-component unions (s=2..64), one triangle-free C5 blowup, exact local palette costs.")
