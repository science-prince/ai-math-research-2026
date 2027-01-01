#!/usr/bin/env python3
"""Auxiliary path/cycle owners and forest skip certificates."""
from itertools import product
from random import Random
from collections import defaultdict
from json import dumps

def build(specs):
    rows=[]
    comps=[]
    for kind,k in specs:
        assert k>=1+(kind=="C")
        off=len(rows);rows.extend([] for _ in range(k))
        E=[("e",off,j) for j in range(k-(kind=="P"))]
        for j,e in enumerate(E):
            rows[off+j].append(e)
            rows[off+(j+1)%k].append(e)
        P=[]
        for j in range(k):
            p=[("p",off+j,i) for i in range(3-len(rows[off+j]))]
            rows[off+j].extend(p);P.extend(p)
        assert all(len(a)==3 and len(set(a))==3 for a in rows[off:])
        comps.append((kind,off,k,E,P))
    return rows,comps
def assigns(comp,skip=None,phase=0):
    kind,off,k,E,P=comp
    assert (kind=="P")==(skip is not None)
    owner={p:p[1] for p in P if p!=skip}
    if kind=="C":
        owner.update({e:off+((j+phase)%k) for j,e in enumerate(E)})
    else:
        root=(skip[1]-off) if skip[0]=="p" else skip[2]
        for j,e in enumerate(E):
            if e!=skip:owner[e]=off+(j+1 if j<root else j)
    return owner
def exhaustive(comp,rows,skip):
    _,off,k,E,P=comp
    sites=list(set(P+E)-({skip} if skip is not None else set()))
    cc=defaultdict(int);n=0
    available=[[h for h in range(off,off+k) if t in rows[h]] for t in sites]
    def dfs(i):
        nonlocal n
        if len(sites)==i:
            n+=1;return
        for h in available[i]:
            if cc[h]==2:continue
            cc[h]+=1;dfs(i+1);cc[h]-=1
    dfs(0)
    return n
cases=0
for kind,k in product(("P","C"),range(1,16)):
    if kind=="C" and k<2:continue
    rows,(comp,)=build([(kind,k)])
    for skip in comp[3]+comp[4] if kind=="P" else [None]:
        for phase in range(2 if kind=="C" else 1):
            d=assigns(comp,skip,phase)
            assert len(d)==2*k and all(sum(x==h for x in d.values())==2 for h in range(k))
            assert all(x in rows[h] for x,h in d.items())
            cases+=1
        if k<=10:assert exhaustive(comp,rows,skip)==(2 if kind=="C" else 1)
print(f"constructive owner counts={cases}, independently exhaustive k<=10")

def cert(word,rows,comps,skipMap,phases=None):
    owner={}
    compof={t:j for j,c in enumerate(comps) for t in c[3]+c[4]}
    for j,c in enumerate(comps):owner.update(assigns(c,skipMap.get(j),0 if phases is None else phases.get(j,0)))
    pos={t:i for i,t in enumerate(word)}
    assert len(pos)==len(word) and len(owner)==2*len(rows)
    assert owner.keys()==pos.keys()-set(skipMap.values())
    assert all(t in rows[h] for t,h in owner.items())
    M=[tuple(sorted(pos[t] for t,g in owner.items() if g==h)) for h in range(len(rows))]
    assert all(len(t)==2 for t in M)
    omit=sorted(pos[t] for t in skipMap.values())
    assert all(0<p<len(word)-1 for p in omit)
    assert all(b-a>=2 for a,b in zip(omit,omit[1:]))
    return M,omit,compof,owner
def prove_one(word,rows,comps):
    C=comps[0]
    aset=set(C[3]+C[4])
    i=next(i for i in range(1,len(word)-1) if word[i] in aset and (word[i-1] not in aset or word[i+1] not in aset))
    skip={0:word[i]}
    for phase in (0,1):
        M,om,cm,owner=cert(word,rows,comps,skip,{h:phase for h in range(1,len(comps))})
        if owner[word[i-1]]!=owner[word[i+1]]:
            assert (i-1,i+1) not in M;return cm[word[i-1]]==cm[word[i+1]]
    raise AssertionError("one-component theorem failed")

R=Random(251558)
parallel=0
for rep in range(768):
    specs=[("P",R.randrange(1,9))]+[("C",R.randrange(2,10)) for _ in range(R.randrange(1,5))]
    rows,comps=build(specs)
    # s,t are distinct shared sites, so their degrees in the full graph are ≥3.
    first,last=R.sample([e for c in comps for e in c[3]],2)
    word=list(set().union(*map(set,rows))-{first,last});word.sort()
    R.shuffle(word);word=[first]+word+[last]
    parallel+=prove_one(word,rows,comps)
print(f"one-odd arbitrary interleavings=768; same-even-neighbor cases={parallel}")

def forest(n,edges):
    par=list(range(n))
    def find(i):
        while par[i]!=i:i=par[i]
        return i
    for a,b in edges:
        a,b=find(a),find(b)
        if a==b:return False
        par[a]=b
    return True

maxn=0; root_audits=0
for rep in range(384):
    odd=R.randrange(2,14)
    specs=[("C",R.randrange(2,6))]+[("P",R.randrange(1,8)) for _ in range(odd)]+[("C",R.randrange(2,6))]
    rows,comps=build(specs)
    blocks=[]
    skips={}
    for i,c in enumerate(comps):
        b=c[3]+c[4]
        if i==0:
            start=b.pop(0);R.shuffle(b);b=[start]+b
        elif i==len(comps)-1:
            end=b.pop(0);R.shuffle(b);b=b+[end]
        else:
            R.shuffle(b);skips[i]=b[-1]
        blocks.append(b)
    word=sum(blocks,[])
    _,om,cm,own=cert(word,rows,comps,skips)
    assert forest(len(comps),[(cm[word[x-1]],cm[word[x+1]]) for x in om])
    maxn=max(maxn,len(word))
    # Also make first odd component a singleton rooted between two same-even sites.
    rootblock=1
    anchor=blocks[rootblock].pop(1)
    skipped_parent=blocks[0].pop(1)
    blocks[0]=[blocks[0][0],anchor,skipped_parent]+blocks[0][1:]
    skips[rootblock]=anchor
    word=sum(blocks,[])
    for p in (0,1):
        _,om,cm,own=cert(word,rows,comps,skips,{0:p})
        x=word.index(anchor)
        if own[word[x-1]]!=own[word[x+1]]:break
    else:raise AssertionError("singleton root pair stays together")
    assert cm[word[x-1]]==cm[word[x+1]]==0
    assert forest(len(comps),[(cm[word[y-1]],cm[word[y+1]]) for y in om if y!=x])
    root_audits+=1
print(f"multi-odd forest certificates=384; singleton-root certificates={root_audits}; max spine size={maxn}")

# Direct block repetition using the exact official example contact rows and actual pairs.
official=[[0,2,8],[0,7,9],[1,4,6],[1,5,11],[3,8,12],[7,10,12]]
pairs=[(0,2),(7,9),(1,6),(5,11),(3,8),(10,12)]
for copies in range(1,65):
    n=13*copies
    r=[{x+13*j for x in a} for j in range(copies) for a in official]
    M=[(a+13*j,b+13*j) for j in range(copies) for a,b in pairs]
    O={4+13*j for j in range(copies)}
    assert sorted(x for ab in M for x in ab)==[x for x in range(n) if x not in O]
    assert all(set(ab)<=h and all(x+1 not in h for x in h) for ab,h in zip(M,r))
    assert all(any(sum(x in z for z in r)==1 for x in h) for h in r)
    assert forest(2*copies,[(2*j,2*j+1) for j in range(copies)])
print("copies=1..64; up to 832 spine sites, 64 nonendpoint odd components, no immediate one-hub insertion")
