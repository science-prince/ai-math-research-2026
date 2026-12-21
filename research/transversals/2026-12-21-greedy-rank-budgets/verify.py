from itertools import combinations_with_replacement, product
from math import factorial, prod
from fractions import Fraction
from collections import Counter

D=10
p=Fraction(768,625)
q=Fraction(factorial(20),2*10**18)
assert q==Fraction(14849255421,12207031250)
assert p**16<32<=p**17 and q**63<2**18<=q**64

def rank_product(w):
    t=len(w)
    buckets=Counter()
    for mask in range(1<<t):
        x=sum(v for j,v in enumerate(w) if mask>>j&1)
        k=mask.bit_count()
        buckets[20-x]+=factorial(k)*factorial(t-k)
    assert sum(buckets.values())==factorial(t+1)
    return prod(a**e for a,e in buckets.items())

profiles=0
for t in (4,5,6):
    target=rank_product((0,)*(t-4)+(4,)*4)
    assert target==122880**(factorial(t+1)//5)
    for w in combinations_with_replacement(range(5),t):
        if sum(w)>16: continue
        r=rank_product(w)
        assert (r==target if w==(0,)*(t-4)+(4,)*4 else r>target)
        profiles+=1

def fixture(m,count=False):
    adj=[[set() for _ in range(20)] for _ in range(2*m)]
    for i in range(m):
        for h in range(4):
            j=m+(i+h)%m
            for x in range(20):
                shifts=(0,1,4,8) if x%4==h else (0,1)
                for r in shifts:
                    y=(x+r)%20
                    assert (j,y) not in adj[i][x]
                    adj[i][x].add((j,y))
                    adj[j][y].add((i,x))
    assert all(len(row)==D for part in adj for row in part)
    for part in adj:
        profiles=[Counter(i for i,y in row) for row in part]
        nbrs=set.union(*(set(f) for f in profiles))
        assert len(nbrs)==4
        assert all(max(f[i] for f in profiles)==4 and
                   sum(f[i] for f in profiles)==50 for i in nbrs)
    seen={(0,0)}; queue=[(0,0)]
    for i,x in queue:
        more=adj[i][x]-seen
        seen.update(more); queue.extend(more)
    assert len(seen)==40*m
    if count:
        rows=[]
        for part in adj[:m]:
            masks=[]
            for row in part:
                masks.append(tuple(sum(1<<y for k,y in row if k==j)
                                   for j in range(m,2*m)))
            rows.append(masks)
        n=0
        for chosen in product(*rows):
            bans=[0]*m
            for v in chosen:
                for j,b in enumerate(v): bans[j]|=b
            n+=prod(20-b.bit_count() for b in bans)
        assert n**5 * 625**(2*m) >= 10**(10*m) * 768**(2*m)
        return n

small=fixture(4,True)
for m in range(9,21): fixture(m)
print('exact rank profiles:',profiles)
print('thresholds:',17,64)
print('connected d=10 fixtures:',13,'; small exact count:',small)
