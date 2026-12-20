"""Exact minimum nonbipartite Erdős 628 link classification. Python 3.10+.
All nine branches fix a rooted 5-cycle before choosing any other edges.
No external packages, network, probabilistic isomorphism, or SAT solver.
"""
from collections import defaultdict
from itertools import combinations, permutations, product
from math import comb

N = 14
E = tuple(combinations(range(N), 2))
D5 = [tuple((k + e*i) % 5 for i in range(5)) for k in range(5) for e in (1,-1)]

def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit

def add(g,i,j):
    g[i] |= 1<<j
    g[j] |= 1<<i

def comps(n,k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in comps(n-i,k-1):
                yield (i,) + tail

def profiles():
    for z in range(2):
        for s in range(4-2*z):
            for c in comps(9-z-s,5):
                for a in comps(s,5):
                    if any(c[i-1]+c[(i+1)%5]+a[i]<3 for i in range(5)):
                        continue
                    if not z and any(c[i] and not (a[(i+2)%5] or a[(i-2)%5]) for i in range(5)):
                        continue
                    if tuple(zip(c,a)) != min(tuple((c[i],a[i]) for i in p) for p in D5):
                        continue
                    yield c,a,z

def qualifies(g):
    return (all(row.bit_count()>=5 for row in g)
            and not any((g[i]>>j)&1 and g[i]&g[j] for i,j in E)
            and not any(i!=j and g[i]&~g[j]==0 for i in range(N) for j in range(N)))

def enumerate_profile(c,s,z):
    adj = [0]*N; possible = [0]*N
    contacts = [()] * 5
    clone = {}
    for i in range(5):
        add(adj,i,(i+1)%5)
        pair=((i-1)%5,(i+1)%5)
        for _ in range(c[i]):
            clone[len(contacts)] = i
            contacts.append(pair)
    for i in range(5):
        contacts.extend([(i,)] * s[i])
    contacts.extend([()] * z)
    assert len(contacts) == N
    for i in range(5,N):
        for j in contacts[i]:
            add(adj,i,j)
    for i,j in E:
        if i>=5 and not set(contacts[i]).intersection(contacts[j]):
            add(possible,i,j)
    breakmask = {i:sum(1<<j for j in bits(possible[i]) if
                       not contacts[j] or (len(contacts[j])==1 and contacts[j][0]!=t))
                 for i,t in clone.items()}

    def visit(g,p):
        best = None
        for x in range(N):
            cap = g[x] | p[x]
            if cap.bit_count()<5 or (x in breakmask and not cap&breakmask[x]):
                return
            if any(x!=y and not cap&~g[y] for y in range(N)):
                return
            if p[x]:
                d = p[x].bit_count()
                need = max(0,5-g[x].bit_count())
                key=(sum(comb(d,k) for k in range(need,d+1)),-d,x,need)
                best = min(best,key) if best is not None else key
        if best is None:
            assert qualifies(g)
            yield tuple(g)
            return
        _,_,x,need = best
        old = list(bits(p[x]))
        for k in range(need,len(old)+1):
            for row in combinations(old,k):
                a = g.copy(); o = p.copy()
                o[x] = 0
                for j in old:
                    o[j] &= ~(1<<x)
                for j in row:
                    add(a,x,j)
                if any((a[i]>>j)&1 and a[i]&a[j] for i,j in E):
                    continue
                for i,j in E:
                    if a[i]&a[j]:
                        o[i] &= ~(1<<j)
                        o[j] &= ~(1<<i)
                yield from visit(a,o)
    yield from visit(adj,possible)

def pentagons(g):
    for a in range(N):
        for b in bits(g[a]):
            for c in bits(g[b]&~(1<<a)):
                for d in bits(g[c]&~((1<<a)|(1<<b))):
                    for e in bits(g[d]&g[a]&~((1<<b)|(1<<c))):
                        yield a,b,c,d,e

def contact_classes(g,cycle):
    out=defaultdict(list)
    for v in range(N):
        if v not in cycle:
            out[tuple(i for i,u in enumerate(cycle) if (g[v]>>u)&1)].append(v)
    return out

def isomorphism_to_a5(g):
    D=contact_classes(g,range(5))
    for cyc in A5_CYCLES:
        T=contact_classes(A5,cyc)
        if {k:len(v) for k,v in D.items()} != {k:len(v) for k,v in T.items()}:
            continue
        for rows in product(*(permutations(T[k]) for k in D)):
            m = list(cyc)+[None]*9
            for xs,ys in zip(D.values(),rows):
                for x,y in zip(xs,ys):
                    m[x]=y
            if all(((g[i]>>j)&1)==((A5[m[i]]>>m[j])&1) for i,j in E):
                return tuple(m)
    return None

A5 = [0]*N
for i,j in E:
    if (j-i)%N in (1,4,7,10,13):
        add(A5,i,j)
A5 = tuple(A5)
A5_CYCLES = tuple(pentagons(A5))
assert qualifies(A5) and A5_CYCLES
palette = [-1,0,1,0,1,2,0,2,3,0,3,4,0,4]
assert all(i==0 or not ((A5[i]>>j)&1) or palette[i]!=palette[j] for i,j in E)
assert {palette[i] for i in bits(A5[0])}==set(range(5))  # translations give all deletions
observed=[]
for c,s,z in profiles():
    graphs=list(enumerate_profile(c,s,z))
    assert len(set(graphs))==len(graphs)
    assert all(isomorphism_to_a5(g) is not None for g in graphs)
    observed.append(len(graphs))
    print(c,s,z,len(graphs))
assert observed==[0,0,216,24,8,4,2,0,0]
print("Total accepted rooted graphs =",sum(observed),"; all exactly A5.")
