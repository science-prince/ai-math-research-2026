#!/usr/bin/env python3
"""All clique incidence patterns; independent of sampled hypergraphs."""
from itertools import combinations, product
from collections import Counter
import json

def rgs(n):
    if not n:
        yield ()
    else:
        for a in rgs(n-1):
            for z in range(2+max(a,default=-1)):
                yield a+(z,)

T=list(rgs(5))
assert len(T)==52
shapes=Counter()
survivors=0
for cols in product(T,repeat=3):
    rows=list(zip(*cols))
    if len(set(rows))!=5: continue
    if any(all(a!=b for a,b in zip(u,v)) for u,v in combinations(rows,2)): continue
    count=[Counter(col) for col in cols]
    if any(max(C.values())>4 for C in count): continue
    # A label in any one part is encoded by (part, local class).
    four={(p,l) for p,C in enumerate(count) for l,s in C.items() if s==4}
    triple_merit=Counter(count[p][l] for u in rows for p,l in enumerate(u))
    if any(sum((p,l) in four for p,l in enumerate(u))>1 for u in rows):
        continue
    survivors+=1
    assert len(four)==1
    centers=four|{(p,l) for p,C in enumerate(count) for l,s in C.items() if s==3}
    assert len(centers)==3 and len({p for p,l in centers})==3
    h=[set((p,l) for p,l in enumerate(u))&centers for u in rows]
    assert all(len(S)==2 for S in h)
    cp=Counter(tuple(sorted(S)) for S in h)
    assert sorted(cp.values())==[1,2,2]
    assert all(four<=set(S) for S,t in cp.items() if t==2)
    shapes[tuple(sorted(triple_merit.items()))]+=1
assert survivors>0 and len(shapes)==1

degree_trials=0
nmax={}
for Z in range(4):
  bound=0
  for h4,h3,n,ell,Q in product(range(4),range(10),range(30),range(9),range(8)):
    if h4>Z or h3+h4+Z>9 or n>3*h3+4*h4: continue
    if 3*n+2*ell+4*Q>5+6*h3+16*h4: continue
    if h4==Z and h3==9-2*Z and n%2==0 and ell<3: continue
    degree_trials+=1
    bound=max(bound,n)
  nmax[Z]=bound
assert nmax=={0:19,1:21,2:21,3:21}
print(json.dumps(dict(partition_triples=len(T)**3,surviving_clique_patterns=survivors,
    accepted_relaxed_degree_tuples=degree_trials,bounds=nmax),sort_keys=True))
