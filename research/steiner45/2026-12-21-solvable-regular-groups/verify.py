#!/usr/bin/env python3
"""Exact finite checks for the Steiner S(6,9,45) automorphism restriction."""
from collections import Counter, deque
from itertools import permutations, product

N=5
P=[p for p in permutations(range(N))
   if sum(p[i]>p[j] for i in range(N) for j in range(i+1,N))%2==0]
idx={p:i for i,p in enumerate(P)}
assert len(P)==60
mul=[[idx[tuple(p[q[i]] for i in range(N))] for q in P] for p in P]
I=idx[tuple(range(N))]
def order(i):
    n=1
    x=i
    while x!=I:
        n+=1
        x=mul[x][i]
    return n

def generated(gens):
    seen={I}
    Q=[I]
    for v in Q:
        for h in gens:
            x=mul[v][h]
            if x not in seen:
                Q.append(x)
                seen.add(x)
    return frozenset(seen)

group={frozenset([I])}
Q=list(group)
for H in Q:
    for g in range(60):
        if g in H: continue
        K=generated((*H,g))
        if K not in group:
            Q.append(K)
            group.add(K)
assert Counter(map(len,group))=={1:1,2:15,3:10,4:5,5:6,6:10,10:6,12:5,60:1}
ordsets={j:tuple(i for i in range(60) if order(i)==j) for j in (2,3,5)}
def fixed_orbit(H):
    left=[]
    covered=set()
    for a in range(60):
        if a not in covered:
            C={mul[a][h] for h in H}
            assert not (C & covered)
            covered |= C
            left.append((a,C))
    assert len(covered)==60
    f=tuple({sum(mul[g][a] in C for a,C in left) for g in ordsets[j]} for j in (2,3,5))
    assert all(len(z)==1 for z in f)
    return (len(left),*(next(iter(z)) for z in f))
profiles=sorted({fixed_orbit(H) for H in group if 60//len(H)<=45 and (60//len(H))%5==0})
assert profiles==[(5,1,2,0),(10,2,1,0),(15,3,0,0),(20,0,2,0),(30,2,0,0)]
possible=[]
for a in product(*(range(45//p[0]+1) for p in profiles)):
    if sum(a[i]*p[0] for i,p in enumerate(profiles))!=45: continue
    f2,f3=(sum(a[i]*p[j] for i,p in enumerate(profiles)) for j in (1,2))
    if f2 in (1,3): possible.append((a,f2,f3))
assert possible==[((1,0,0,2,0),1,6)]
print('All A5 subgroups:',sorted(Counter(map(len,group)).items()))
print('Orbit profiles (degree,f2,f3,f5):',profiles)
print('Only candidate after the involution filter:',possible[0])

# Independent direct embedding A5 into PSL(2,11) by paired closure.
def norm(q):return min(q,tuple(-x%11 for x in q))
def mm(q,r):
    a,b,c,d=q
    e,f,g,h=r
    return norm(((a*e+b*g)%11,(a*f+b*h)%11,(c*e+d*g)%11,(c*f+d*h)%11))
J=norm((1,0,0,1))
def mp(q,n):
    a=J
    for _ in range(n): a=mm(a,q)
    return a
SL=sorted({norm(t) for t in product(range(11),repeat=4) if (t[0]*t[3]-t[1]*t[2])%11==1})
assert len(SL)==660
a,b=next((a,b) for a in ordsets[2] for b in ordsets[3] if order(mul[a][b])==5)
X,Y=next((x,y) for x in SL if x!=J and mp(x,2)==J for y in SL
         if y!=J and mp(y,3)==J and mm(x,y)!=J and mp(mm(x,y),5)==J)
paired={I:J}
queue=[I]
for g in queue:
    for h,m in ((a,X),(b,Y)):
        t=mul[g][h]
        image=mm(paired[g],m)
        if t in paired:assert paired[t]==image
        else:paired[t]=image;queue.append(t)
assert len(paired)==len(set(paired.values()))==60
assert all(paired[mul[g][h]]==mm(paired[g],paired[h]) for g in range(60) for h in range(60))
print('PSL2(11) explicit A5 embedding, generator matrices:',X,Y)

small_simple_orders=[60,168,360,504,660,1092,2448,2520,3420,4080,5616,6048,6072,7800,7920,9828]
assert [r for r in small_simple_orders if 11880%r==0]==[60,360,660]
assert [s for s in range(2,45) if 45%s==0 and s%11==1]==[]
assert [s for s in range(1,28) if 27%s==0 and s%5==1]==[1]
assert [s for s in range(1,9) if 8%s==0 and s%5==1]==[1]
assert sorted({198//(2**i) for i in (0,1) if (198//(2**i))%2})==[99]
print('Small simple order filter, block-size test, Sylow counts, odd central kernel bound: checked.')
