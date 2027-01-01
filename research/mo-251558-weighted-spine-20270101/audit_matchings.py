#!/usr/bin/env python3
"""Independent reduced Hamilton DFS and weighted perfect-matching enumeration."""
from itertools import combinations
import json
import random

FIXTURES=[{"name":"official13","n":13,"rows":[[0,2,8],[0,7,9],[1,4,6],[1,5,11],[3,8,12],[7,10,12]],"omit":[4],"pair":[[0,2],[7,9],[1,6],[5,11],[3,8],[10,12]],"maxExpected":-1,"zeroExpected":1},{"name":"adjacent_gaps10","n":10,"rows":[[2,8,4],[0,5,3],[1,7,9],[6,9,0]],"omit":[3,4],"pair":[[2,8],[0,5],[1,7],[6,9]],"maxExpected":-1,"zeroExpected":1},{"name":"disconnected_tie10","n":10,"rows":[[1,8,4],[3,6,0],[0,5,2],[4,9,7],[0,2,7,9]],"omit":[2,7],"pair":[[1,8],[3,6],[0,5],[4,9]],"maxExpected":0,"zeroExpected":1}]

def test(spine, pair, max_expected=None):
    # Edge identities are kept, including when a hub chord is parallel to a spine interval.
    idx={p:i for i,p in enumerate(spine)}
    n=len(spine)
    edges=[(i,i+1,spine[i+1]-spine[i]-2) for i in range(n-1)]
    edges.extend((idx[a],idx[b],0) for a,b in pair)
    M=set(range(n-1,len(edges)))
    adj=[[] for _ in range(n)]
    for e,(i,j,w) in enumerate(edges):
        adj[i].append((j,e,w));adj[j].append((i,e,w))
    assert len(M)==n//2
    assert sorted(i for e in M for i in edges[e][:2])==list(range(n))
    allbits=(1<<n)-1
    pms=[]
    def pmen(v,mask,used,weight):
        if not mask:
            pms.append((weight,used));return
        for j,e,w in adj[v]:
            b=1<<j
            if mask&b:
                left=mask^b^(1<<v)
                pmen((left&-left).bit_length()-1,left,used|(1<<e),weight+w)
    pmen(0,allbits,0,0)
    mcode=sum(1<<e for e in M)
    assert (0,mcode) in pms
    mx=max((w for w,used in pms if used!=mcode),default=None)
    if max_expected is not None:
        # The desired inequality is strict except for the intentional disconnected tie.
        assert mx is not None and mx <= max_expected
    path=[(0,None)]
    ham=[]
    def dfs(v,seen,used):
        if v==n-1:
            if seen==allbits:
                comp=((1<<len(edges))-1)^used
                gain=-sum(edges[e][2] for e in range(n-1) if comp>>e&1)
                assert ( -gain, comp ) in pms
                ham.append((gain,path.copy()))
            return
        for j,e,_ in adj[v]:
            if not seen>>j&1:
                path.append((j,e));dfs(j,seen|(1<<j),used|(1<<e));path.pop()
    dfs(0,1,0)
    assert len(ham)%2==0 and sum(g==0 for g,_ in ham)>=1
    if mx is None or mx<0 or (mx<=0 and sum(g==0 for g,_ in ham)%2):
        assert max(g for g,_ in ham)>0
    return edges,ham,mx,pms

def original_fixture(f):
    n=f["n"]
    rows=list(map(set,f["rows"]))
    L=[i for i in range(n) if i not in f["omit"]]
    pairs=f["pair"]
    assert {0,n-1}<=set(L)
    assert set().union(*rows)==set(range(n)) and min(map(len,rows))>=3
    assert all(sum(x in s for s in rows)>=2 for x in (0,n-1))
    assert all(all(x+1 not in s for x in s) for s in rows)
    assert all(set(q)<=rows[h] for h,q in enumerate(pairs))
    es,hs,mx,ps=test(L,pairs,f["maxExpected"])
    assert sum(g==0 for g,_ in hs)==f["zeroExpected"]
    new=[]
    for gain,p in hs:
        if gain<=0:continue
        q=[L[p[0][0]]]
        for v,e in p[1:]:
            x,y=q[-1],L[v]
            if e<len(L)-1:
                dy=1 if x<y else -1;q.extend(range(x+dy,y+dy,dy))
            else:
                h=e-(len(L)-1);assert {x,y}<=rows[h];q.extend([n+h,y])
        assert len(set(q))==len(q) and len(q)==n+gain and q[0]==0 and q[-1]==n-1
        new.append(q)
    actual_graph=[set() for _ in range(n+len(rows))]
    for i in range(n-1):
        actual_graph[i].add(i+1);actual_graph[i+1].add(i)
    for h,row in enumerate(rows):
        for x in row:
            actual_graph[x].add(n+h);actual_graph[n+h].add(x)
    assert min(map(len,actual_graph))==3
    assert new and all(all(v in actual_graph[u] for u,v in zip(p,p[1:])) for p in new)
    print(json.dumps(dict(fixture=f["name"],perfect_matchings=len(ps),ham=len(hs),
      gains=sorted(g for g,_ in hs),max_other_pm=mx,one=max(new,key=len))))
    if f["name"]=="official13":
        closed=[]
        for mask in range(1,1<<n):
            if mask&(mask<<1):continue
            S={j for j in range(n) if mask>>j&1}
            B={j for j in range(min(S)+1,max(S)) if j not in S and (j-1 in S or j+1 in S)}
            if B and all(any(j in row and S&row for row in rows) for j in B):
                closed.append((S,B))
        assert not closed
        # All six hubs have private sites; this is the only cover. It fails |union| >= 3r-2.
        assert all(any(sum(x in r for r in rows)==1 for x in row) for row in rows)
        assert n<3*len(rows)-2
        assert rows[2]|rows[3]=={1,4,5,6,11} and not ((rows[2]|rows[3]) & set().union(*(rows[h] for h in (0,1,4,5))))
        print("official13: zero closed sets, six unique cover labels, 13<16, isolated odd five-point component")

for f in FIXTURES:original_fixture(f)
rng=random.Random(270101)
strict=weak=ties=0
for j in range(1536):
    n=rng.choice([4,6,8,10,12,14])
    L=[0]
    for _ in range(n-1):L.append(L[-1]+1+rng.choices([0,1,2,3],[60,17,15,8])[0])
    Z=L.copy();rng.shuffle(Z)
    M=list(zip(Z[::2],Z[1::2]))
    _,hs,mx,ps=test(L,M)
    strict+=mx is None or mx<0
    weak+=mx==0 and sum(g==0 for g,_ in hs)%2==1
    ties+=mx==0
print(f"1536 random compressed tests, strict={strict}, additional_odd_tie={weak}, ties={ties}")
