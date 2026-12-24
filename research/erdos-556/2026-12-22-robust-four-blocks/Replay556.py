"""Independent exact replay for the Erdos 556 four-block robustness stage.

Every replay colors all edges of its graph using integer labels; all reported
witnesses are then verified from the actual coloring, not from the template.
The finite template sweep and seeded recolorings are reproducibility checks,
not an exhaustive search over perturbed graphs or over arbitrary K33 colorings.
"""
from collections import Counter
from itertools import combinations, permutations, product
from random import Random
from typing import NamedTuple

class Witness(NamedTuple):
    kind: str
    color: int
    cycle: list

pairs = tuple(combinations(range(4), 2))
GREEN, APEX = 2, -1

def edge(a, b):
    assert a != b
    return (min(a,b), max(a,b))

def find_template_trail(T, label):
    # Independent case detector: directed distance in the four-node graph.
    for A,B,C in combinations(range(4), 3):
        if T[A,B] == T[A,C] == T[B,C]:
            return "triangle", T[A,B], (A,B,C)
    for a,z in combinations(range(4), 2):
        if label[a] == label[z] == T[a,z]:
            return "direct", label[a], (a,z)
    for a,z in combinations(range(4), 2):
        col = label[a]
        if label[z] != col:
            continue
        for b,c in permutations(set(range(4)) - {a,z}):
            if T[edge(a,b)] == T[edge(b,c)] == T[edge(c,z)] == col:
                return "indirect", col, (a,b,c,z)
    raise AssertionError((T,label))

def coloring(k, T, label, green_mode, rng):
    m, d = 2*k, k//2
    allv = range(4*m)
    defects = {}
    for a,b in pairs:
        u,v = list(range(m)), list(range(m))
        rng.shuffle(u)
        rng.shuffle(v)
        for h in rng.sample(range(m), d):
            for j in range(m):
                p,q = m*a+u[j], m*b+v[(j+h)%m]
                defects[p,q] = rng.choice((1-T[a,b], GREEN))
    apex = {v: (GREEN if (green_mode and v//m == 0) or
                  (v%m != 0 and rng.randrange(3)==0) else label[v//m]) for v in allv}
    def C(u,v):
        if APEX in (u,v):
            return apex[max(u,v)]
        if u//m == v//m:
            return GREEN
        return defects.get(edge(u,v), T[edge(u//m,v//m)])
    return C

def make_witness(k, T, label, green_mode, C):
    m = 2*k
    block = lambda b: range(b*m, (b+1)*m)
    for a in range(4):
        if all(C(APEX,x)==GREEN for x in block(a)):
            return Witness("green",GREEN,[APEX]+list(block(a)))
    tag,col,route = find_template_trail(T,label)
    if tag == "triangle":
        a,b,c = route
        regions = [b,a]*(k-1)+[b,c]
        s = t = next(iter(block(a)))
    elif tag == "direct":
        a,z = route
        regions = [z,a]*(k-1)
        s,t = [next(x for x in block(g) if C(APEX,x)==col) for g in (a,z)]
    else:
        a,b,c,z = route
        regions = [b,a]*(k-2)+[b,c]
        s,t = [next(x for x in block(g) if C(APEX,x)==col) for g in (a,z)]
    used = {s,t}
    path = [s]
    for r,g in enumerate(regions):
        prev = path[-1]
        last = r+1 == len(regions)
        v = next(x for x in block(g) if x not in used and C(prev,x)==col and
                 (not last or C(x,t)==col))
        used.add(v)
        path.append(v)
    return Witness(tag,col, path if tag == "triangle" else [APEX]+path+[t])

def run():
    rng = Random(55620261222)
    out,checked_edges,checked_pair_rows = Counter(),0,0
    for Tcolors in product(range(2),repeat=6):
        T=dict(zip(pairs,Tcolors))
        for k in (2,4,5,8):
            for label in product(range(2),repeat=4):
                for green_mode in (False,True):
                    if green_mode and label != (0,0,0,0):
                        continue
                    C=coloring(k,T,label,green_mode,rng)
                    m=2*k
                    for a,b in pairs:
                        for u,v in ((a,b),(b,a)):
                            for x in range(u*m,(u+1)*m):
                                assert sum(C(x,y)!=T[a,b]
                                    for y in range(v*m,(v+1)*m)) <= k//2
                                checked_pair_rows += 1
                    W=make_witness(k,T,label,green_mode,C)
                    assert len(W.cycle)==len(set(W.cycle))==2*k+1
                    for x,y in zip(W.cycle,W.cycle[1:]+W.cycle[:1]):
                        assert C(x,y)==W.color, (T,label,k,W,x,y)
                        checked_edges+=1
                    out[W.kind] += 1
    assert sum(out.values())==64*4*17
    print("seed=55620261222; k=2,4,5,8; all 64 templates and all 16 labels each")
    print("constructed and checked",sum(out.values()),"distinct-vertex monochromatic cycles")
    print("branches =", dict(sorted(out.items())))
    print("checked cycle edges =",checked_edges,"; checked inter-block degree rows =",checked_pair_rows)

def verify_tiny():
    T = dict(zip(pairs,(1,0,1,1,0,0)))
    def C(x,y):
        if max(x,y)==8:
            return int(4 <= min(x,y))
        u,v=x//2,y//2
        return GREEN if u==v else T[edge(u,v)]
    assert all(C(2*g,2*g+1)==GREEN for g in range(4))
    assert all(C(2*a+i,2*b+j)==T[a,b] for a,b in pairs
               for i,j in product(range(2),repeat=2))
    triples=tuple(combinations(range(9),3))
    assert all(not C(a,b)==C(b,c)==C(c,a) for a,b,c in triples)
    print("k=1 counterexample: four green pairs, zero defects,",
          len(triples),"triples checked, no monochromatic C3")

if __name__=="__main__":
    run()
    verify_tiny()
