#!/usr/bin/env python3
"""Independent verifier for a transitive nine-vertex core and any three attachments."""
import json
import sys
from itertools import combinations
from pathlib import Path

ST=Path(__file__).with_name("transitive_core_certificates.json")
data=json.load(sys.stdin) if "--stdin" in sys.argv else json.loads(ST.read_text())
assert data["code"]==0 and data["certificate_count"]==158
ALL512=(1<<512)-1
ALL2048=(1<<2048)-1
U=[ALL512^((1<<a)-1) for a in range(512)]
E11=list(combinations(range(11),2))
PAIR_BITS=[1<<a for a in range(512)]
BITS=[sum(1<<c for c in range(2048) if c>>u&1) for u in range(11)]
FORB=[[(BITS[a]&~BITS[b]) for b in range(11)] for a in range(11)]
stats=dict(rectangles=0, profile_checks=0, nx0=0, nx1=0, literal_packs=0,covered=0)

def beats(a,b,x,y,d):
    if a>b:
        return not beats(b,a,x,y,d)
    if b<9:
        return False # descending old transitive order
    if b==9:
        return not (x>>a&1)
    return d if a==9 else not (y>>a&1)

def pack_audit(T,x,y,d):
    L=[tuple(sorted(A)) for A in T]
    assert len(L)==15
    assert all(len(A)==3 and len(set(A))==3 and 0<=min(A)<max(A)<11 for A in L)
    U=set()
    for A in L:
        assert sorted(sum(beats(a,b,x,y,d) for b in A if b!=a) for a in A)==[0,1,2]
        e=set(combinations(A,2));assert e.isdisjoint(U);U.update(e)
    stats["literal_packs"]+=1
    return set(E11)-U

def profile(a,free,p):
    return ((a>>p&1) if p is not None else 0, tuple(a>>u&1 for u in free))

def from_profile(bits,free):
    return sum(t<<i for t,i in zip(bits[1],free))

def attack_groups(singles,free,pivot):
    G={}
    for a in range(512):
        if all(not (a>>u&1 and not(a>>v&1)) for u,v in singles):
            k=profile(a,free,pivot)
            G.setdefault(k,[]).append(a)
    assert len(G)==(8 if pivot is not None else 2)
    assert all(len(x)==(27 if pivot is not None else 81) for x in G.values())
    return G

for entry in data["items"]:
    x,y=entry["a"], entry["b"]
    T=entry["pack"]
    leave=pack_audit(T,x,y,False)
    assert leave==pack_audit(T,x,y,True)
    assert len(leave)==10
    assert sorted(sum(a in e for e in leave) for a in range(11))==[0]+[2]*10
    pivot=[next(v for v in A if v<9) for A in T if 9 in A and 10 in A]
    assert len(pivot)<=1
    p=pivot[0] if pivot else None
    stats["nx1" if pivot else "nx0"]+=1
    say=[sorted(a for a in range(9) if (a,v) in leave) for v in (9,10)]
    groups=[]
    for i,v in enumerate((9,10)):
        singles=[]
        for A in T:
            if v not in A or (19-v) in A:
                continue
            a,b=sorted(z for z in A if z<9)
            singles.append((b,a)) # old arcs descend
        assert len(singles)==(3 if pivot else 4)
        groups.append(attack_groups(singles,say[i],p))
    E=sorted(leave)
    M=[A for A in combinations(range(10),3) if len({u for i in A for u in E[i]})==6]
    def robust(a,b,d):
        F=[FORB[u][v] if beats(u,v,a,b,d) else FORB[v][u] for u,v in E]
        bad=ALL2048
        for i,j,k in M:
            bad&=F[i]|F[j]|F[k]
            if not bad:
                return True
        return False
    before=bool(U[x]&PAIR_BITS[y])
    assert before
    for pa,X in groups[0].items():
        for pb,Y in groups[1].items():
            if pa[0]!=pb[0]:
                continue
            a,b=from_profile(pa,say[0]),from_profile(pb,say[1])
            stats["profile_checks"]+=1
            if not robust(a,b,False) or not robust(a,b,True):
                continue
            stats["rectangles"]+=1
            Xbits=sum(PAIR_BITS[t] for t in X)
            Ybits=sum(PAIR_BITS[t] for t in Y)
            for z in X:
                U[z]&=~Ybits
            for z in Y:
                U[z]&=~Xbits
    assert not(U[x]&PAIR_BITS[y])
assert len(data["items"])==158
assert all(z==0 for z in U)
stats["covered"]=512*513//2
print(json.dumps(stats,sort_keys=True))
