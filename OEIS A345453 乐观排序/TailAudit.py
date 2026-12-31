"""Literal and standardized replays for the scoped A345453 tail claims."""
from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import comb
import json

def literal_step(p):
    active=tuple(i for i,a in enumerate(p) if a!=i)
    if not active:return p
    t=active.index(p[active[0]])
    out=list(p)
    for j,i in enumerate(active):out[i]=p[active[(j-t)%len(active)]]
    return tuple(out)

def literal_depth(p):
    for k in range(len(p)+1):
        if p==tuple(range(len(p))):return k
        p=literal_step(p)
    raise AssertionError("must terminate")

def active_perm(p):
    active=tuple(i for i,a in enumerate(p) if i!=a)
    rank={a:i for i,a in enumerate(active)}
    return tuple(rank[p[a]] for a in active)

@lru_cache(None)
def compressed_depth(p):
    q=active_perm(p)
    if not q:return 0
    t=q[0]
    return 1+compressed_depth(q[-t:]+q[:-t])

def deranged(p):return all(i!=a for i,a in enumerate(p))
def embed(s,t):
    e=lambda a:a+(a>=t)
    return tuple(map(e,s[:t]))+(t,)+tuple(map(e,s[t:]))

def predecessor(s,t):
    q=embed(s,t)
    return q[t:]+q[:t]

def bans_by_arrow(p):
    m=len(p);counts=[0]*(m+1)
    for j,a in enumerate(p):
        s=(j-a)%m
        exp=([s] if s<a else [s,s+1] if s==a else [s+1]) if a else []
        got=[t for t in range(1,m+1)
             if (j+(j>=t)-a-(a>=t)-t)%(m+1)==0]
        assert exp==got,(p,j,a,exp,got)
        for t in got: counts[t]+=1
    return counts

direct_max={};direct_counts={};arrows=0
for n in range(1,9):
    M=set(); row=[0]*(n+1)
    for p in permutations(range(n)):
        d=literal_depth(p)
        assert d==compressed_depth(p)
        row[d]+=1
        if n>=3:assert d<n-1
        if n>=4 and d==n-2:
            assert deranged(p);M.add(p)
        if n>=2 and deranged(p):
            C=bans_by_arrow(p);arrows+=n
            doubles=sum(j==(2*a)%n for j,a in enumerate(p))
            valid=[t for t in range(1,n+1) if deranged(predecessor(p,t))]
            assert valid==[t for t in range(1,n+1) if C[t]==0]
            assert len(valid)==1-doubles+sum(max(0,x-1) for x in C[1:])
            for t in valid:
                q=predecessor(p,t)
                assert q[0]==t and literal_step(q)==embed(p,t)
    direct_max[n]=M;direct_counts[n]=row
    if n>=5:assert n*row[n-2]<=(n-1)*row[n-3]

S=direct_max[4];slow=[]
for n in range(4,14):
    if n<=8:assert S==direct_max[n]
    assert all(deranged(p) and literal_depth(p)==n-2 for p in S)
    h=Counter(p[0] for p in S)
    for p in S:
        J=lambda a:(-a)%n
        q=tuple(J(p[J(i)]) for i in range(n))
        assert q in S and (q!=p or n==4)
    assert all(h[t]==h[n-t] for t in h)
    slow.append([n,len(S)])
    S1=[q for p in S for t in range(1,n+1) if deranged(q:=predecessor(p,t))]
    assert len(S1)==len(set(S1))
    S=set(S1)

base=[p for p in permutations(range(4)) if deranged(p)]
schedule=[]
for t in range(1,5):
    row=[]
    for u in range(1,6):
        a=[p for p in base if deranged(q:=predecessor(p,t)) and deranged(predecessor(q,u))]
        row.append([sum(literal_depth(p)==1 for p in a),sum(literal_depth(p)==2 for p in a)])
    schedule.append(row)
assert sum(f+s for row in schedule for f,s in row)==16
assert all(f<=1 and s<=1 for row in schedule for f,s in row)
q=(1,4,6,5,3,2,0);J=lambda i:(-i)%7
Jq=tuple(J(q[J(i)]) for i in range(7))
assert (literal_depth(q),literal_depth(Jq))==(4,3)
assert all(bans_by_arrow((2,3,1,4,0))[1:])  # not every odd derangement has a predecessor.
print(json.dumps({"direct_permutations_n_max":8,"deranged_arrow_checks":arrows,
    "slow_counts_inverse_n4_to13":slow,"two_insertion_profiles":schedule,
    "general_reflection_failure_n7":[list(q),list(Jq),4,3]},separators=(",",":")))
