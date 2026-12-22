#!/usr/bin/env python3
"""Verify explicit genus-8 rotation and nonorientable triangulation witnesses."""
from itertools import combinations
from collections import Counter,defaultdict,deque
V=tuple(map(set,combinations(range(6),3)))
adj=tuple({v for v in range(20) if len(V[u]&V[v])==2} for u in range(20))
rot8=[[5,6,3,1,2,11,12,10,4],[8,7,4,10,13,2,0,3,14],[9,3,15,11,0,1,13,7,5],[1,0,6,12,15,2,9,8,14],[0,10,1,7,16,17,8,6,5],[2,7,9,4,6,0,11,16,18],[0,5,4,8,9,18,17,12,3],[1,8,19,9,5,2,13,16,4],[14,3,9,6,4,17,19,7,1],[5,7,19,15,18,6,8,3,2],[17,16,11,13,1,4,0,12,14],[18,12,0,2,15,13,10,16,5],[0,11,18,15,3,6,17,14,10],[1,10,11,15,14,19,16,7,2],[1,3,8,10,12,17,19,13,15],[14,13,11,2,3,12,18,9,19],[5,11,10,17,4,7,13,19,18],[14,12,6,18,19,8,4,16,10],[5,16,19,17,6,9,15,12,11],[15,9,7,8,17,18,16,13,14]]
rotN=[[1,2,3,6,4,5,11,12,10],[0,2,7,13,14,3,8,4,10],[0,1,7,5,11,13,15,9,3],[0,2,9,8,1,14,15,12,6],[0,5,16,7,8,1,10,17,6],[0,4,16,18,6,9,7,2,11],[0,3,12,18,5,9,8,17,4],[1,2,5,9,19,8,4,16,13],[1,3,9,6,17,14,19,7,4],[2,3,8,6,5,7,19,18,15],[0,1,4,17,16,11,13,14,12],[0,5,2,13,10,16,18,15,12],[0,10,14,17,18,6,3,15,11],[1,7,16,19,15,2,11,10,14],[1,3,15,19,8,17,12,10,13],[2,9,18,11,12,3,14,19,13],[4,5,18,11,10,17,19,13,7],[4,6,8,14,12,18,19,16,10],[5,6,12,17,19,9,15,11,16],[7,8,14,15,13,16,17,18,9]]
for R in (rot8,rotN):
    assert len(R)==20 and all(len(r)==9 and set(r)==adj[u] for u,r in enumerate(R))

darts={(u,v) for u in range(20) for v in adj[u]}
assert len(darts)==180
seen=set(); faces=[]
for d0 in sorted(darts):
    if d0 in seen:continue
    d=d0; walk=[]
    while d not in seen:
        assert d in darts
        u,v=d; seen.add(d); walk.append(u)
        d=v,rot8[v][(rot8[v].index(u)+1)%9]
    assert d==d0
    faces.append(walk)
assert seen==darts and Counter(map(len,faces))=={3:54,9:2}
print('oriented face lengths',dict(sorted(Counter(map(len,faces)).items())))
print('nonagon boundary walks:',*[w for w in faces if len(w)==9])
F=sorted({tuple(sorted((u,v,r[(i+1)%9]))) for u,r in enumerate(rotN) for i,v in enumerate(r)})
assert len(F)==60
# Recover every link independently from the induced face set.
links=[defaultdict(list) for _ in range(20)]
edgeFaces=defaultdict(list)
for i,(a,b,c) in enumerate(F):
    for u,v in ((a,b),(b,c),(c,a)):
        e=tuple(sorted((u,v)))
        assert e in darts
        edgeFaces[e].append((i,(u,v)==e))
    for a0,b0,c0 in ((a,b,c),(b,c,a),(c,a,b)):
        links[a0][b0].append(c0);links[a0][c0].append(b0)
assert len(edgeFaces)==90
for u,L in enumerate(links):
    assert set(L)==adj[u] and all(len(w)==2 for w in L.values())
    for i,v in enumerate(rotN[u]):
        assert set(L[v])=={rotN[u][i-1],rotN[u][(i+1)%9]}
dual=[[] for _ in F]
for e,C in edgeFaces.items():
    assert len(C)==2
    (i,s),(j,t)=C
    dual[i].append((j,e,s==t));dual[j].append((i,e,s==t))
signed={0:False}; paths={0:[0]}; q=deque([0]); obstruction=None
forbid={}
while q:
    i=q.popleft()
    for j,e,flip in dual[i]:
        forbid[i,j]=(e,flip)
        s=signed[i]^flip
        if j not in signed:
            signed[j]=s;paths[j]=paths[i]+[j];q.append(j)
        elif signed[j]!=s and obstruction is None:
            pre=0
            while pre+1<min(len(paths[i]),len(paths[j])) and paths[i][pre+1]==paths[j][pre+1]:pre+=1
            obstruction=paths[i][pre:]+list(reversed(paths[j][pre:]))
assert len(signed)==60 and obstruction is not None
t=tuple((forbid[i,j]) for i,j in zip(obstruction,obstruction[1:]))
assert sum(int(f) for e,f in t)%2==1
print('triangulation: V,E,F=',len(V),len(edgeFaces),len(F))
print('odd signed dual cycle:',[F[i] for i in obstruction], 'edge/flip=',t)
