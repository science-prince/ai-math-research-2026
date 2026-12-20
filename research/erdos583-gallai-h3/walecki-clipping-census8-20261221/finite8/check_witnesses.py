#!/usr/bin/env python3
"""Independent n=8 catalogue and witness verification, no graph library needed."""
from collections import Counter
from itertools import permutations, product
from math import comb, factorial
from pathlib import Path

N=8
PAIRS=[(u,v) for v in range(N) for u in range(v)]
FULL=(1<<len(PAIRS))-1
EDGE={uv:1<<i for i,uv in enumerate(PAIRS)}
EDGE.update({(v,u):b for (u,v),b in list(EDGE.items())})

def rows(input_path):
    for line in Path(input_path).read_text().splitlines():
        s, orbit, leaf, pn, *codes=line.split()
        mask=int(s,16)
        paths=[]
        for C in codes:
            d=int(C,16); p=[]
            while d>1:
                p.append(d&7); d>>=3
            assert d==1
            paths.append(list(reversed(p)))
        yield mask,int(orbit),int(leaf),int(pn),paths

def canon(neighbors, mask):
    # Any automorphism preserves the equitable colors. Refine from scratch; then
    # exhaust *all* labellings respecting the invariant partition and color order.
    color=[0]*N
    while True:
        signatures=[(color[u],tuple(sorted(color[v] for v in neighbors[u]))) for u in range(N)]
        table={s:i for i,s in enumerate(sorted(set(signatures)))}
        new=[table[s] for s in signatures]
        if color==new:
            break
        color=new
    cells=[[u for u in range(N) if color[u]==c] for c in range(max(color)+1)]
    perm_rows=[list(permutations(cell)) for cell in cells]
    canon_mask=FULL+1
    multiplicity=0
    for parts in product(*perm_rows):
        p=sum(parts,())
        g=0
        for i,(u,v) in enumerate(PAIRS):
            if mask&EDGE[p[u],p[v]]:
                g|=1<<i
        if g<canon_mask:
            canon_mask=g; multiplicity=1
        elif g==canon_mask:
            multiplicity+=1
    assert multiplicity and factorial(N)%multiplicity==0
    return canon_mask,factorial(N)//multiplicity

def literal_leaf(mask,neighbors):
    if max(map(len,neighbors))<3:
        return False
    # Three missing incidences, or >8 missing edges, are impossible on a cycle.
    if any(len(q)<N-3 for q in neighbors) or N*(N-1)//2-mask.bit_count()>N:
        return True
    complement=FULL^mask
    # Check the actual quantified cyclic orders (rotation to fix 0).
    for q in permutations(range(1,N)):
        p=(0,)+q
        cycmask=0
        for a,b in zip(p,p[1:]+(0,)):
            cycmask|=EDGE[a,b]
        if complement&cycmask==complement:
            return False
    return True

def connected_labelled(n):
    cs=[0]*(n+1)
    for i in range(1,n+1):
        cs[i]=(1<<comb(i,2))-sum(comb(i-1,j-1)*cs[j]*(1<<comb(i-j,2)) for j in range(1,i))
    return cs[n]

def main(input_path="witnesses.tsv"):
    seen=set(); number=lc=cl=ll=all_lab=0; hist=Counter(); leafhist=Counter()
    for mask,orbit,leaf,pn,paths in rows(input_path):
        assert 0<=mask<=FULL
        neighbors=[{v for v in range(N) if v!=u and mask&EDGE[u,v]} for u in range(N)]
        reach={0}
        while (nextr:=reach.union(*(neighbors[u] for u in reach))) != reach: reach=nextr
        canonical, o=canon(neighbors,mask)
        assert canonical not in seen and o==orbit,(hex(mask),orbit,o)
        seen.add(canonical)
        all_lab+=o
        if len(reach)!=N:
            assert pn==0 and leaf==0 and not paths
            continue
        assert literal_leaf(mask,neighbors)==bool(leaf)
        assert 1<=pn==len(paths)<=4
        edges=0
        for p in paths:
            assert len(p)>=2 and len(set(p))==len(p) and all(0<=a<N for a in p)
            for a,b in zip(p,p[1:]):
                e=EDGE[a,b]
                assert not edges&e and mask&e
                edges|=e
        assert edges==mask
        cl+=o; number+=1; hist[pn]+=1
        if leaf:
            lc+=1; ll+=o; leafhist[pn]+=1
    assert all_lab==1<<len(PAIRS), (all_lab,1<<len(PAIRS))
    assert cl==connected_labelled(N), (cl,connected_labelled(N))
    print(f"Certified all orbit representatives are non-isomorphic and exhaust the labelled domain: {len(seen)} classes, {all_lab} labelled")
    print(f"Certified catalogue coverage by independently checked disjoint orbit sizes: {number} connected classes, {cl} labelled")
    print(f"Literal H3 target subset: {lc} classes, {ll} labelled")
    print("Witness path counts (upper bound check only):",dict(sorted(hist.items())))
    print("H3 witness path counts (upper bound check only):",dict(sorted(leafhist.items())))

if __name__=="__main__":
    import sys
    main(*sys.argv[1:])
