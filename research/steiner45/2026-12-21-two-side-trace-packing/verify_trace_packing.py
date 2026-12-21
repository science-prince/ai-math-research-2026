"""Exact two-side trace packing for the order-27 Steiner S(6,9,45) branch.

This does not construct either a nine-block packing or a Steiner design.
Only the eighteen points of the two small orbits are used.
"""
from collections import Counter
from itertools import combinations, product
from math import comb

F = list(product(range(3), repeat=3))

def mul(g,h):
    a,b,c=g; d,e,f=h
    return ((a+d)%3,(b+e)%3,(c+f+a*e)%3)

def perm(g):
    a,b,c=g
    x=[3*((u+b)%3)+(v+c+a*u)%3 for u,v in product(range(3),repeat=2)]
    y=[9+3*((u+a)%3)+(v+c-(a+u)*b)%3 for u,v in product(range(3),repeat=2)]
    return tuple(x+y)

P=[perm(g) for g in F]
assert len(set(P))==27
assert all(set(p)==set(range(18)) for p in P)
assert all(tuple(P[i][x] for x in P[j])==P[F.index(mul(g,h))]
           for i,g in enumerate(F) for j,h in enumerate(F))

def mask(items):
    return sum(1<<i for i in items)

def points(T):
    return tuple(i for i in range(18) if T>>i&1)

def dev(p,T):
    return mask(p[i] for i in points(T))

types=((4,4),(4,5),(5,4))
orbit_counts=Counter()
rows=[]; footprints=[]
for k,l in types:
    seen=set()
    for xs,ys in product(combinations(range(9),k),combinations(range(9,18),l)):
        T=mask(xs+ys)
        if T in seen:
            continue
        O=tuple(sorted({dev(p,T) for p in P}))
        seen.update(O)
        orbit_counts[(k,l,len(O))]+=1
        assert len(O)==27
        a=O[0]
        local_ok=all((a&b).bit_count()<6 for b in O[1:])
        # Independent literal check: no six-subset repeated across any translates.
        sixes={mask(q) for t in O for q in combinations(points(t),6)}
        assert local_ok==(len(sixes)==27*comb(k+l,6))
        if local_ok:
            rows.append((k,l,O))
            footprints.append(sixes)
    assert len(seen)==comb(9,k)*comb(9,l)
assert orbit_counts==Counter({(k,l,27):588 for k,l in types})
assert Counter((k,l) for k,l,_ in rows)==Counter({(4,4):327,(4,5):15,(5,4):15})
print('orbit sizes and trace-allowed types',sorted(orbit_counts.items()),
      sorted(Counter((k,l) for k,l,_ in rows).items()))

V=len(rows)
adj=[0]*V
for i,(_,_,A) in enumerate(rows):
    for j,(_,_,B) in enumerate(rows[:i]):
        allowed=all((A[0]&b).bit_count()<6 for b in B)
        assert allowed==footprints[i].isdisjoint(footprints[j])
        if allowed:
            adj[i]|=1<<j
            adj[j]|=1<<i

def profile(R):
    return tuple(sum(rows[j][:2]==t for j in R) for t in types)

tiers=[Counter() for _ in range(8)]
def walk(P,R):
    z=len(R)
    tiers[z][profile(R)]+=1
    if z==7:
        return
    # The selected vertex is removed before recursing, so each increasing
    # clique is produced once and no other restriction is imposed.
    while P:
        b=P&-P
        i=b.bit_length()-1
        P^=b
        walk(P&adj[i],R+(i,))
walk((1<<V)-1,())
hist=[sum(D.values()) for D in tiers]
assert hist==[1,357,14754,94818,77874,5508,36,0]
assert tiers[2]=={(1,0,1):96,(1,1,0):96,(2,0,0):14562}
assert tiers[3]=={(2,0,1):30,(2,1,0):30,(3,0,0):94758}
assert all(tiers[i]=={(i,0,0):hist[i]} for i in range(4,7))
print('all clique sizes 0..7:', hist, 'mixed profile:', sorted(tiers[3].items()))

def color_order(P):
    r=[]; d=[]; c=0
    while P:
        c+=1
        Q=P
        while Q:
            b=Q&-Q
            i=b.bit_length()-1
            r.append(i); d.append(c)
            P^=b
            Q&=~(adj[i]|b)
    return r,d

def audit(P,t,depth=0):
    if depth==t:
        return 1
    r,d=color_order(P)
    ans=0
    for i,c in zip(r[::-1],d[::-1]):
        # The remaining prefix has a proper coloring with c colors.
        if depth+c<t:
            break
        ans+=audit(P&adj[i],t,depth+1)
        P^=1<<i
    return ans

assert [audit((1<<V)-1,k) for k in (6,7)]==[36,0]
W=[13839,14130,38700,39649,39987,40078]
trace=[dev(p,T) for T in W for p in P]
assert all((T&511).bit_count()==(T>>9).bit_count()==4 for T in W)
assert len(set(trace))==162
assert all((x&y).bit_count()<6 for x,y in combinations(trace,2))
assert 413+27*(84+336-6)==11591
assert 413+27*(84+336-3)==11672
print('second full 6/7 search agrees; literal six-orbit trace witness:', W)
print('required fresh orbits / affected blocks:', (330,11591), 'if mixed trace:', (333,11672))
