#!/usr/bin/env python3
"""Exact finite stress test of the fibre/core lemma; not a proof of Tarsi."""
from collections import deque
from fractions import Fraction
from itertools import combinations
from random import Random

def edge(a,b):
    assert a!=b
    return (min(a,b),max(a,b))
def core(n,edges,need):
    adj=[set() for _ in range(n)]
    for a,b in edges:
        adj[a].add(b); adj[b].add(a)
    alive=set(range(n))
    todo=deque(i for i in alive if len(adj[i])<need)
    while todo:
        v=todo.popleft()
        if v not in alive: continue
        alive.remove(v)
        for w in adj[v]:
            adj[w].remove(v)
            if len(adj[w])==need-1: todo.append(w)
    return alive
def saturated(k):
    n=max(2*k+2,5)
    d={(i,j) for i,j in combinations(range(n),2) if j-i<=k}
    comp={(i,j) for i,j in combinations(range(n),2)}-d
    f=set(); seen={0}
    while len(seen)<n:
        a,b=next(p for p in sorted(comp) if (p[0] in seen)!=(p[1] in seen))
        f.add((a,b)); seen.update((a,b))
    e=min(comp-f)
    assert (len(f),len(d))==(n-1,k*n-k*(k+1)//2)
    assert not core(n,f,2) and not core(n,d,k+1)
    return n,(f,d),e
def quotient(edges,projection):
    return {edge(projection[a],projection[b]) for a,b in edges}
def terminal_path(spine, active):
    """A connected spine (here a path) pruned to the active interval."""
    hits=[i for i,v in enumerate(spine) if v in active]
    assert hits
    return list(zip(spine[hits[0]:hits[-1]],spine[hits[0]+1:hits[-1]+1]))
def support(k,ls,e,n):
    c=core(n,ls|{e},k+1)
    assert set(e)<=c and not core(n,ls,k+1)
    return c
def audit_gadget(k,rng,trials):
    n,parts,e=saturated(k)
    good=red=blue=steiner=multi=overlap=extra=0
    for _ in range(trials):
        fibre=[[i] for i in range(n)]; proj=list(range(n))
        for v in sorted({e[0],*rng.sample(range(n),rng.randint(2,min(4,n)))}):
            for _ in range(rng.randint(2,4)):
                fibre[v].append(len(proj)); proj.append(v)
            rng.shuffle(fibre[v])
        q=len(proj)
        chosen=rng.randrange(2); cap=(1,k)
        base=(parts[0]|({e} if chosen==0 else set()),parts[1]|({e} if chosen==1 else set()))
        split=[set(),set()]
        for j in range(2):
            for a,b in sorted(base[j]):
                pairs=[edge(i,l) for i in fibre[a] for l in fibre[b]]
                one=rng.choice(pairs); split[j].add(one)
                if len(pairs)>1 and rng.random()<0.21:
                    split[j].add(rng.choice([p for p in pairs if p!=one]))
        assert not (split[0]&split[1])
        if any(core(q,split[j],cap[j]+1) for j in range(2)): continue
        w=core(n,quotient(split[chosen],proj),cap[chosen]+1)
        assert set(e)<=w and quotient(split[chosen],proj)==base[chosen]
        allowed=[set(fibre[v]) for v in w]
        up=set().union(*allowed); deg={v:0 for v in up}
        for a,b in split[chosen]:
            if a in up and b in up: deg[a]+=1; deg[b]+=1
        active={x for x in up if deg[x]}
        verify=set(active); all_edges=set(split[chosen]); fresh=q
        for v in range(n):
            t=fibre[v]; A=set(t)&active
            if v in w: assert A
            active_spine=set(edge(a,b) for a,b in terminal_path(t,A)) if A else set()
            if len(A)>=2: 
                multi+=1
                if any(not (x in A) for p in active_spine for x in p): steiner+=1
            else:
                assert all(deg[x]>=cap[chosen]+1 for x in A)
            backbone={edge(a,b) for a,b in zip(t,t[1:])}
            if len(t)>2 and rng.random()<0.5:
                backbone.add(edge(t[0],t[-1])); extra+=1
            for f in sorted(backbone):
                a,b=f; mapping={e[0]:a,e[1]:b}
                if rng.randrange(2): mapping[e[0]],mapping[e[1]]=b,a
                for i in range(n):
                    if i not in mapping:
                        mapping[i]=fresh; fresh+=1
                all_edges.update(edge(mapping[x],mapping[y]) for x,y in parts[chosen])
                if f in active_spine:
                    verify.update(mapping[i] for i in support(cap[chosen],parts[chosen],e,n))
        deg2={v:0 for v in verify}
        for a,b in all_edges:
            if a in verify and b in verify: deg2[a]+=1; deg2[b]+=1
        assert deg2 and min(deg2.values())>=cap[chosen]+1
        assert verify<=core(fresh,all_edges,cap[chosen]+1)
        good+=1; red+=chosen==0; blue+=chosen==1
        overlap+=sum(map(len,split))>sum(map(len,base))
    assert good>0 and red>0 and blue>0 and steiner>0 and overlap>0
    return good,red,blue,steiner,multi,overlap,extra

def split_one_duplicate(k,rng,trials):
    n,parts,_=saturated(k)
    which={p:j for j in range(2) for p in parts[j]}
    used=[0,0]
    for _ in range(trials):
        v=rng.randrange(n); N=[w for w in range(n) if w!=v and edge(v,w) in which]; w=rng.choice(N)
        layers=[{p for p in l if v not in p} for l in parts]
        for u in N:
            if u!=w: layers[which[edge(u,v)]].add(edge(u,rng.choice([v,n])))
        if which[edge(w,v)]==0:
            layers[0].update({edge(v,w),edge(n,w)})
            used[0]+=1
        else:
            comp={v}
            while True:
                new=comp|{b if a in comp else a for a,b in layers[0] if a in comp or b in comp}
                if new==comp: break
                comp=new
            assert n not in comp
            c=n if w in comp else v; d=v if c==n else n
            layers[0].add(edge(c,w)); layers[1].add(edge(d,w)); used[1]+=1
        assert not (layers[0]&layers[1])
        assert not core(n+1,layers[0],2) and not core(n+1,layers[1],k+1)
    assert min(used)>0
    return used

def examples_and_arithmetic():
    # K_4,7 explicit decomposed, K_4,8 cannot: every bipartite 2-degenerate
    # n>=4 graph has at most 2*n-4 edges, so 12 vertices can carry at most 31.
    f=[(3,),(3,),(2,),(2,),(0,1),(1,2),(2,3)]
    C={(a,4+b) for a in range(4) for b in range(7)}
    F={(a,4+b) for b,L in enumerate(f) for a in L}
    assert len(F)==10 and len(C-F)==18
    assert not core(11,F,2) and not core(11,C-F,3)
    assert 4*8>11+(2*12-4)
    # Subdivision of the extra edge is decomposable: one leaf edge in each layer.
    n,(F,D),(a,b)=saturated(2)
    assert n==6 and not core(n+1,F|{edge(a,n)},2) and not core(n+1,D|{edge(b,n)},3)
    answers=[]
    for ds,c in [((1,2),6),((1,3),8),((2,2),8),((1,1,2),8)]:
        S=sum(ds); Q=sum(k*(k+1)//2 for k in ds)
        assert c*(c-1)//2>S*c-Q
        y=max(2*c-6,c*c-5*c+2)
        test=[n for n in range(c,200) if Fraction((c+1)*(c-2)*n-y,2*(c-1)) <= S*n-Q]
        answers.append(test[0])
    assert answers==[16,36,29,22]
    return answers

if __name__=='__main__':
    rnd=Random(20270101)
    for j in range(1,7):
        print('k=%d fibre (accepted, layer1, layerk, Steiner fibres, multiactive fibres, overlap cases, extra links) = %r' %(j,audit_gadget(j,rnd,180)))
    print('single duplicate in same-forest / originally other layer:',[split_one_duplicate(j,rnd,120) for j in range(1,7)])
    print('K4,7 certificate, subdivision, order bounds:',examples_and_arithmetic())
    print('all exact checks passed')

