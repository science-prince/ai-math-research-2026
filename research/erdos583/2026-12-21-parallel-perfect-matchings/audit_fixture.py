"""Read fixed textual fixtures only; does not import the construction/replay."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import re

def vertex(x):
    return tuple(map(int,x.split(":")))

def audit(name,q,s,wanted_edges,wanted_copies,wanted_max):
    header,*rest=Path(name).read_text(encoding="ascii").splitlines()
    assert header==f"fibres {q}, vertices per fibre {s}; induced fibre graphs are cliques"
    divider=rest.index("partition paths:")
    assert divider==wanted_copies
    graph={frozenset(((i,j),(i,k))) for i in range(q) for j,k in combinations(range(s),2)}
    vertex_set={(i,j) for i in range(q) for j in range(s)}
    copies=set(); mult=Counter()
    for line in rest[:divider]:
        u,v,layer,remainder=re.fullmatch(r"interface (\d+)-(\d+) layer (\d+): (.*)",line).groups()
        u,v,layer=map(int,(u,v,layer))
        assert 0<=u<v<q and (u,v,layer) not in copies
        copies.add((u,v,layer)); mult[u,v]+=1
        A=set(); B=set()
        for fields in remainder.split(" "):
            a,b=map(vertex,fields.split("-"))
            assert a[0]==u and b[0]==v and a in vertex_set and b in vertex_set
            assert a not in A and b not in B and frozenset((a,b)) not in graph
            A.add(a); B.add(b); graph.add(frozenset((a,b)))
        assert len(A)==len(B)==s
    assert max(mult.values())==wanted_max and len(graph)==wanted_edges
    seen_paths=set()
    for line in rest[divider+1:]:
        row=list(map(vertex,line.split(" ")))
        assert len(row)>=2 and len(row)==len(set(row)) and set(row)<=vertex_set
        for a,b in zip(row,row[1:]):
            e=frozenset((a,b))
            assert e in graph and e not in seen_paths
            seen_paths.add(e)
    assert graph==seen_paths and len(rest[divider+1:])==q*s//2
    deg=Counter(a for e in graph for a in e)
    assert set(deg)==vertex_set and set(deg.values())=={s+2*q-4}
    assert deg.most_common(1)[0][1]<=q*s-4
    component={(0,0)}
    while True:
        spread=component.union(*(x for x in graph if x & component))
        if spread==component:
            break
        component=spread
    assert component==vertex_set
    print(f"{name}: partition verified, {q*s} vertices, {len(graph)} edges, {q*s//2} paths, max parallel {max(mult.values())}")

if __name__=="__main__":
    audit("fixture-complete.txt",4,4,64,10,2)
    audit("fixture-cycle.txt",6,6,252,27,5)
