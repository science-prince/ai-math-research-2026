#!/usr/bin/env python3
"""Independent exhaustive check of the four door patterns in the Z=2 branch."""
from itertools import combinations, permutations
from collections import Counter
import json

def partial(S,T):
    for k in range(min(len(S),len(T))+1):
        for X in combinations(S,k):
            for Y in permutations(T,k):
                yield list(zip(X,Y))

def maximal(S,T):
    k=min(len(S),len(T))
    for X in combinations(S,k):
        for Y in permutations(T,k):
            yield list(zip(X,Y))

def canon_edge(a,b):
    return (a,b) if a<b else (b,a)

def check_colors(E,n):
    """Fix B's clique to 0,1,2,3, then try permutations on A and fill free labels."""
    graph=[[] for _ in range(n)]
    for a,b in E:
        graph[a].append(b)
        graph[b].append(a)
    colour=[-1]*n
    colour[4:8]=range(4)
    cross=[[(v-4) for v in graph[a] if 4<=v<8] for a in range(4)]
    def backtrack(S):
        if not S:
            return True
        space=[]
        for a in S:
            taboo={colour[b] for b in graph[a]}
            good=[c for c in range(4) if c not in taboo]
            if not good:
                return False
            space.append((len(good),a,good))
        _,a,L=min(space)
        for c in L:
            colour[a]=c
            if backtrack([u for u in S if u!=a]):
                return True
        colour[a]=-1
        return False
    for order in permutations(range(4)):
        if any(order[a] in cross[a] for a in range(4)):
            continue
        colour[:4]=order
        colour[8:]=[-1]*(n-8)
        if backtrack(list(range(8,n))):
            assert len(colour)==n and all(0<=v<4 for v in colour)
            assert all(colour[a]!=colour[b] for a,b in E)
            return colour
    return None

def row(ABits,BBits):
    next_free=8
    ia,ib=0,4
    AC=[None,None]
    BC=[None,None]
    S=[[],[]]
    for j in range(2):
        if ABits>>j&1:
            AC[j]=ia;ia+=1;S[j].append(AC[j])
        if BBits>>j&1:
            BC[j]=ib;ib+=1;S[j].append(BC[j])
        missing=3-len(S[j])
        S[j].extend(range(next_free,next_free+missing))
        next_free+=missing
    C,D=S
    A=list(range(4))
    B=list(range(4,8))
    Aopen=list(range(ia,4))
    Bopen=list(range(ib,8))
    free=list(range(8,next_free))
    def comp(role):
        X=[v for v in C if v!=role[0]]
        Y=[v for v in D if v!=role[1]]
        forced=[tuple(role)] if None not in role else []
        return [*map(lambda e:e+forced, partial(X,Y))]
    base={e for G in (A,B,C,D) for a,b in combinations(G,2) for e in [canon_edge(a,b)]}
    stats=Counter()
    for HA in comp(AC):
        destB=[v for v in free if all(v not in e for e in HA)]
        for HB in comp(BC):
            destA=[v for v in free if all(v not in e for e in HB)]
            mostB=[*maximal(Bopen,destB)]
            for AA in maximal(Aopen,destA):
                for BB in mostB:
                    for TB in maximal(Aopen,Bopen):
                        E=base|{canon_edge(*e) for e in HA+HB+AA+BB+TB}
                        c=check_colors(E,next_free)
                        if c is None:
                            raise AssertionError((ABits,BBits,HA,HB,AA,BB,TB))
                        stats["coloured"]+=1
    return {"pattern":[ABits,BBits],"vertices":next_free,**stats}

R=[row(a,b) for a,b in ((1,1),(1,2),(3,1),(3,3))]
assert [a["coloured"] for a in R]==[36504,32856,4992,242]
print(json.dumps({"rows":R,"all":sum(a["coloured"] for a in R)}))
