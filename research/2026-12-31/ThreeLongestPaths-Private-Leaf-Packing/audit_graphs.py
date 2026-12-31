"""Finite audit of the private-corridor / leaf-capacity reduction, Python stdlib."""
from collections import Counter
from itertools import combinations, pairwise

def e(a,b): return (min(a,b),max(a,b))
def ed(path): return [e(a,b) for a,b in pairwise(path)]
def counts(paths): return Counter(z for p in paths for z in ed(p))

def valid(path,E):
    return len(path)==len(set(path)) and all(z in E for z in ed(path))

def graph_paths(E):
    G={}
    for a,b in E:
        G.setdefault(a,[]).append(b)
        G.setdefault(b,[]).append(a)
    return G

def leaf_paths(G,a,b):
    stack=[(a,(a,),1<<a)]
    while stack:
        v,p,mask=stack.pop()
        if v==b:
            yield p
        else:
            stack.extend((w,p+(w,),mask|(1<<w)) for w in G[v] if not ((mask>>w)&1))

def gadget(P,upper,tail=1,separate=True):
    new=upper+1
    tr={}
    deck={}
    EE=set()
    for i,p in enumerate(P):
        for a,b in pairwise(p):
            j=e(a,b)
            if not separate and j in deck:
                tr[i,j]=deck[j]
                continue
            tr[i,j]=new; deck[j]=new
            EE.update((e(a,new),e(new,b)))
            new+=1
    ports=[]
    for i,p in enumerate(P):
        pp=[]
        for a in (p[0],p[-1]):
            walk=tuple(range(new,new+tail))
            new+=tail
            EE.update(ed((a,)+walk))
            pp.append(walk)
        ports.append(tuple(pp))
    def add(p,left,right,select):
        core=[p[0]]
        for a,b in pairwise(p):
            core.extend((tr[select(e(a,b)),e(a,b)],b))
        return left[::-1]+tuple(core)+right
    Q=[add(p,*pp,lambda _,i=i:i) for i,(p,pp) in enumerate(zip(P,ports))]
    assert set(counts(Q))==EE and set(graph_paths(EE))==set(range(new))
    return EE,ports,tr,Q,add

B=tuple(range(18))
P=[]
for i,a in enumerate((0,6,12)):
    P.append((18+2*i,)+tuple((a+t)%18 for t in range(12))+(19+2*i,))
E=set(counts(P))
assert len(E)==24 and len(set.union(*(set(p) for p in P)))==24
assert all(len(set(p)&set(q))==6 for p,q in combinations(P,2))
assert not set.intersection(*(set(p) for p in P))
assert sum(c==2 for c in counts(P).values())==15
G0=graph_paths(E)
assert all(len(G0[v])==1 for p in P for v in (p[0],p[-1]))
F,ports,tr,Q,add=gadget(P,23)
G=graph_paths(F)
assert len(F)==84 and len(G)==69
leaves=tuple(p[0] for p in Q)+tuple(p[-1] for p in Q)
assert len(set(leaves))==6 and all(len(G[x])==1 for x in leaves)
assert {len(v) for v in G.values()}=={1,2,4}
assert all(len(set(p)&set(q))==6 for p,q in combinations(Q,2))
assert not set.intersection(*(set(p) for p in Q))
assert max(counts(Q).values())==1
leaf_map={tip[0]:a for p,pp in zip(P,ports) for a,tip in zip((p[0],p[-1]),pp)}
occ={u:[] for u in E}
for i,p in enumerate(P):
    for u in ed(p): occ[u].append(i)

# Independent counts per terminal pair from labelled cycle arcs:
# end-attachment vertices are the adjacent old pendant leaves of the cycle.
def read_arc(a,b,step):
    arc=[a]
    while arc[-1]!=b: arc.append((arc[-1]+step)%18)
    return tuple(arc)
arc_sources={18:0,19:11,20:6,21:17,22:12,23:5}
sum_rows=0
for a,b in combinations(sorted(leaves),2):
    x,y=leaf_map[a],leaf_map[b]
    u,v=arc_sources[x],arc_sources[y]
    expected={}
    for step in (1,-1):
        pp=(x,)+read_arc(u,v,step)+(y,)
        expected[pp]=2**sum(len(occ[z])==2 for z in ed(pp))
    actual=Counter()
    for row in leaf_paths(G,a,b):
        pp=tuple(z for z in row if z<=23)
        assert pp[0]==x and pp[-1]==y and valid(pp,E)
        assert len(row)-1==2+2*(len(pp)-1)
        actual[pp]+=1
    assert actual==Counter(expected),(a,b,actual,expected)
    sum_rows+=sum(actual.values())
print("all 15 leaf pairs: exact expanded-path enumeration versus independent arc multiplicities",sum_rows)

# Omit each of the three connecting edges, choose private tracks to
# use both copies of every shared edge, and check strict dominance.
root_to_leaf={a:ports[i][side] for i,p in enumerate(P) for side,a in enumerate((p[0],p[-1]))}
near={value:key for key,value in arc_sources.items()}
rows=[]; projected=[]
for i,(u,v) in enumerate(((5,6),(11,12),(17,0))):
    pp=(near[u],)+read_arc(u,v,-1)+(near[v],)
    projected.append(pp)
    rr=add(pp,root_to_leaf[pp[0]],root_to_leaf[pp[-1]],lambda z,i=i:occ[z][i%len(occ[z])])
    assert valid(rr,F)
    rows.append(rr)
assert len(set(leaves))==6 and all(counts(rows)[e(leaf,G[leaf][0])]==1 for leaf in leaves)
assert min(counts(rows)[z] for z in F)>=1
assert counts(rows).total()-counts(Q).total()==36
assert all(counts(projected)[z]>=counts(P)[z] for z in E)
assert counts(projected).total()-counts(P).total()==18
print("shared→disjoint→projected strict certificate: 3 rows, surplus 36→18, ranks 1→16")

# A two-tail row may have empty core when two endpoint occurrences coincide.
original=[(0,1,2),(0,1,3),(2,3)]
ff,port,track,qq,append=gadget(original,3)
x,y=port[0][0][0],port[1][0][0]
assert valid((x,0,y),ff) and tuple(z for z in (x,0,y) if z<=3)==(0,)
print("distinct private tips at a repeated endpoint project to a legal singleton")

# Dropping the tips gives false apparent domination.
cycle=[(0,1,2),(1,2,0),(2,0,1)]
ff,port,track,qq,append=gadget(cycle,2)
tips={p[0] for p in qq}|{p[-1] for p in qq}
bare=[p[1:-1] for p in qq]
core=set(counts(bare))
newrows=[(track[1,e(0,2)],)+bare[0]]+bare[1:]
assert all(valid(p,core) for p in newrows)
assert counts(newrows).total()==counts(bare).total()+1
assert all(counts(newrows)[z]>=counts(bare)[z] for z in core)
max_original=max(len(p)-1 for x,y in combinations(range(3),2)
                 for p in leaf_paths(graph_paths(set(counts(cycle))),x,y))
assert max_original==2
print("without anchor saturation: strict core surplus 1, original cannot dominate (each row <=2 edges)")

# Original weighted triangle: all integer edge weights 2. A naked
# subdivision is C6 whose longest length is 5, not the weighted 4.
tri=[(0,1,2)]
partial=gadget(tri,2,7)
tt,ttports,tttrack,ttq,_=partial
# add the unused closing weighted edge as a separate length-2 corridor
missing=max(max(z) for z in tt)+1
tt.update((e(0,missing),e(2,missing)))
baretri={z for z in tt if all(v in {0,1,2,tttrack[0,e(0,1)],tttrack[0,e(1,2)],missing} for v in z)}
def largest(E):
    G=graph_paths(E)
    return max(len(p)-1 for a,b in combinations(G,2) for p in leaf_paths(G,a,b))
assert largest(baretri)==5 and largest(tt)==len(ttq[0])-1==18
print("long tails repair naked subdivision: weighted 4, unpadded 5, renewed maximum 18")

# Small explicit dual example with nonuniform exact w.
star_edges={(0,i) for i in range(1,5)}
star=[(1,0,2),(2,0,3),(1,0,3)]
w={z:1+(4 not in z) for z in star_edges}
a={z:w[z]-1 for z in star_edges}
assert all(sum(w[z] for z in ed(row))==4 for row in star)
gs=graph_paths(star_edges)
assert max(sum(w[z] for z in ed(row)) for x,y in combinations(gs,2) for row in leaf_paths(gs,x,y))==4
from fractions import Fraction
assert 4-sum(a[z]*Fraction(counts(star)[z],3) for z in star_edges)==2
print("all exact graph audit assertions passed")
