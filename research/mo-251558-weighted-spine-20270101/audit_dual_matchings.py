#!/usr/bin/env python3
"""Exact private-pair packing, dual-basis omissions, and skip matroid intersection."""
from random import Random
from itertools import combinations
from collections import deque
from json import dumps

def saturate(v,E,allow=None):
    if allow is None:allow=range(len(E))
    adj=[[] for _ in range(v)]
    for j in allow:
        a,b=E[j];adj[a].append(j);adj[b].append(j)
    own={}
    def try_site(x,seen):
        for j in adj[x]:
            if j in seen:continue
            seen.add(j)
            if j not in own or try_site(own[j],seen):
                own[j]=x;return True
        return False
    for x in range(v):
        if not try_site(x,set()):return None
    return own

def literal_instance(v,E,Q):
    e=len(E);rows=[{a,b,v+j} for j,(a,b) in enumerate(E)]
    rows +=[{x,v+e+2*j,v+e+2*j+1} for j,x in enumerate(Q)]
    return rows,v+e+2*len(Q)
def all_masks(rows):
    masks={0}
    for r in rows:
        choices=[(1<<x)|(1<<y) for x,y in combinations(r,2)]
        masks=masks|{m|x for m in masks for x in choices if not m&x}
    return masks
def cond(v,E,n,s):
    e=len(E)
    if e<v:return s.bit_count()<=1
    if e==v:return s==0
    return all(not(s>>i&1) for i in range(v)) and all(not(s>>i&1) for i in range(v+e,n)) and saturate(v,E,[j for j in range(e) if not(s>>(v+j)&1)]) is not None
def dgen(r,v,e):
    E=[(i,r.randrange(i)) for i in range(1,v)]
    if v>1:
        while len(E)<e:
            a,b=r.sample(range(v),2);E.append((a,b))
    deg=[sum(i in x for x in E) for i in range(v)]
    Q=[i for i,a in enumerate(deg) for _ in range(max(0,2-a))]
    if r.randrange(2):Q.append(r.randrange(v))
    return E,Q

R=Random(27010101); tree=uni=high=opt=0
for j in range(480):
    v=R.randrange(1,5);e=0 if v==1 else R.randrange(v-1,v+4);E,Q=dgen(R,v,e)
    rows,n=literal_instance(v,E,Q)
    masks=all_masks(rows);c=max(m.bit_count() for m in masks)
    assert c==n-abs(v-len(E))
    D={((1<<n)-1)^x for x in masks if x.bit_count()==c}
    if e<=v:
        model={0} if e==v else {1<<i for i in range(n)}
    else:
        model={sum(1<<(v+j) for j in C) for C in combinations(range(e),e-v) if saturate(v,E,set(range(e))-set(C)) is not None}
    assert model==D
    tree+=e<v;uni+=e==v;high+=e>v;opt+=len(D)
print(dumps({"exactPairedSiteOptima":480,"tree":tree,"unicyclic":uni,"overfull":high,"minimumOmissionMasks":opt}))

def forest(n,edges):
    p=list(range(n))
    def r(a):
        while p[a]!=a:a=p[a]
        return a
    for a,b in edges:
        a,b=r(a),r(b)
        if a==b:return False
        p[a]=b
    return True
def matroid_intersection(U,I1,I2):
    S=set()
    while True:
        OS=U-S
        prev={x:None for x in OS if I1(S|{x})}
        q=deque(prev)
        finish=None
        while q:
            u=q.popleft()
            if u not in S and I2(S|{u}):
                finish=u;break
            if u in S:
                nei=[x for x in OS if I1((S-{u})|{x})]
            else:
                nei=[x for x in S if I2((S-{x})|{u})]
            for x in nei:
                if x not in prev:
                    prev[x]=u;q.append(x)
        if finish is None:return S
        while finish is not None:
            S^={finish};finish=prev[finish]
        assert I1(S) and I2(S)

saturated=0; total=0; excess_cases=0
for j in range(352):
    comp=[]
    for h in range(R.randrange(2,6)):
        v=R.randrange(1,5);e=0 if v==1 else R.randrange(v-1,v+4)
        E,Q=dgen(R,v,e);rows,n=literal_instance(v,E,Q)
        comp.append((v,E,n))
    word=[(i,x) for i,(v,E,n) in enumerate(comp) for x in range(n)]
    R.shuffle(word)
    candidate=R.choice([1,2]); ids=list(range(candidate,len(word)-1,2));R.shuffle(ids)
    U=set(ids[:10])
    def I1(S):
        rr=[0 for _ in comp]
        for i in S:
            a,b=word[i];rr[a]|=1<<b
        return all(cond(v,E,n,m) for (v,E,n),m in zip(comp,rr))
    def I2(S):
        return forest(len(comp),((word[i-1][0],word[i+1][0]) for i in S))
    C=matroid_intersection(U,I1,I2)
    opt=max(len(T) for t in range(len(U)+1) for L in combinations(U,t) if I1(T:=set(L)) and I2(T))
    assert opt==len(C)
    tgt=sum(abs(v-len(E)) for v,E,n in comp)
    saturated+=opt==tgt; total+=opt;excess_cases+=any(len(E)>v for v,E,n in comp)
print(dumps({"minimumSkipIntersection":352,"optTotal":total,"fullTarget":saturated,"withOverfull":excess_cases}))

# A fixed multiplicity-three literal graph (all omitted positions explicit).
F={"rows":[[1,7,11],[1,9,11],[1,8,11],[0,3,5],[5,10,12],[4,6,12],[0,2,4]],"pairs":[[1,[1,9]],[2,[8,11]],[3,[0,3]],[4,[5,10]],[5,[6,12]],[6,[2,4]]],"omit":7,"closedCount":5,"shift":17823}
rows=list(map(set,F["rows"]))
O=F["omit"];R=[i for i in range(13) if i!=O];M=[(h,*ab) for h,ab in F["pairs"]]
assert all(all(x+1 not in h for x in h) for h in rows)
assert all(sum(x in h for h in rows)>=2 for x in (0,12))
assert {len([h for h in rows if x in h]) for x in [1,11]}=={3}
assert sorted(x for _,*ab in M for x in ab)==R
assert all({x,y}<=rows[h] for h,x,y in M)
assert O in rows[0] and rows[0]-{O}=={1,11} and set([0,12]).isdisjoint(set().union(*rows[:3]))
# Build every compressed path using edge identities; check a lifted literal witness.
A={u:[] for u in R}
for a,b in zip(R,R[1:]):
    A[a].append((b,list(range(a+1,b+1))))
    A[b].append((a,list(range(b-1,a-1,-1))))
for h,a,b in M:
    A[a].append((b,[13+h,b]));A[b].append((a,[13+h,a]))
V=[]
def search(at,seen,walk):
    if at==12:
        if len(seen)==len(R):
            assert len(set(walk))==len(walk)
            V.append(walk)
        return
    for nxt,seg in A[at]:
        if nxt not in seen:search(nxt,seen|{nxt},walk+seg)
search(0,{0},[0])
assert len(V)%2==0 and len(V)>0 and all(len(w)>=13 for w in V)
assert any(len(w)>13 for w in V)
print(dumps({"multiplicityThreeFixture":F,"gains":sorted(len(w)-13 for w in V),"witness":max(V,key=len)}))
