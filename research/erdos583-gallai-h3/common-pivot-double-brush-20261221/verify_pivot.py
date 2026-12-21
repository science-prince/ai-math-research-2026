#!/usr/bin/env python3
"""Independent integer and graph-level audit; no external packages."""
from collections import Counter
from itertools import combinations, pairwise, permutations
from math import comb
from random import Random

def edge(x,y):
    assert x != y
    return tuple(sorted((x,y)))

def seq_edges(p):
    return [edge(a,b) for a,b in pairwise(p)]

def complete(n):
    return set(combinations(range(n),2))

def rows(n):
    # Different expression than Lean's branch form: modular signs.
    return [tuple((i + (k//2 if k%2==0 else -(k+1)//2))%n for k in range(n))
            for i in range(1,n//2+1)]

def all_orbits(mapping):
    rem=set(mapping)
    out=[]
    while rem:
        start=min(rem)
        orbit={start}
        x=mapping[start]
        while x!=start:
            assert x not in orbit
            orbit.add(x)
            x=mapping[x]
        assert orbit <= rem
        rem-=orbit
        out.append(orbit)
    return out

def switch(paths,pivot,selected=None):
    old={}
    for p in paths:
        j=p.index(pivot)
        if j:
            assert p[0] not in old
            old[p[0]]=p[j-1]
        if j<len(p)-1:
            assert p[-1] not in old
            old[p[-1]]=p[j+1]
    assert set(old)==set(old.values())
    if selected is None:
        selected=set(old)
    assert {old[x] for x in selected}==selected
    out=[]
    for p in paths:
        j=p.index(pivot)
        left=p[:j]
        right=p[j+1:]
        if left and left[0] in selected:
            left=left[::-1]
        if right and right[-1] in selected:
            right=right[::-1]
        out.append(left+(pivot,)+right)
    return out,old

def terms(paths):
    return {e for p in paths for e in (edge(p[0],p[1]),edge(p[-2],p[-1]))}

def brush(n):
    m=n//2
    return {edge(0,1), edge(0,m)} | {edge(1,j) for j in range(3,n,2)} | {edge(n-1,j) for j in range(2,n,2)}

def cover(n,paths,want):
    actual=Counter(e for p in paths for e in seq_edges(p))
    assert set(actual)==want and all(k==1 for k in actual.values())
    assert all(len(set(p))==len(p) and len(p)>=2 and min(p)>=0 and max(p)<n
               for p in paths)
    assert len(paths)==n//2

def trim(paths,removed):
    out=[]
    for p in paths:
        l=int(edge(p[0],p[1]) in removed)
        r=int(edge(p[-2],p[-1]) in removed)
        out.append(p[l:len(p)-r])
    return out

def reach(n,edges):
    a={i:set() for i in range(n)}
    for i,j in edges:
        a[i].add(j)
        a[j].add(i)
    seen={0}
    queue=[0]
    while queue:
        i=queue.pop()
        for j in a[i]-seen:
            seen.add(j)
            queue.append(j)
    return seen,a

def cycle_obstruction(n,missing):
    visited=set()
    adj={i:set() for i in range(n)}
    for i,j in missing:
        adj[i].add(j)
        adj[j].add(i)
    if max(map(len,adj.values()))>=3:
        return True
    for i in range(n):
        if i in visited:
            continue
        part={i}
        queue=[i]
        while queue:
            v=queue.pop()
            for u in adj[v]-part:
                queue.append(u)
                part.add(u)
        visited|=part
        if len(part)<n and all(len(adj[v])==2 for v in part):
            return True
    return False

def direct_label(n,missing):
    # Undirected cycles identified up to rotation and reflection.
    for suffix in permutations(range(1,n)):
        if suffix[0]>suffix[-1]:
            continue
        ordering=(0,)+suffix+(0,)
        if missing <= set(seq_edges(ordering)):
            return True
    return False

def witness_order(n):
    m=n//2
    x,y,p,t=1,n-1,0,m
    A=[j for j in range(3,n-1,2) if j!=t]
    B=[j for j in range(2,n,2) if j!=t]
    if m%2==0:
        return [p,t,x,A[0],*A[2:],y,B[0],*B[2:],B[1],A[1]]
    return [p,x,A[0],*A[2:],y,B[0],*B[4:],*B[1:4],A[1],t]

def direct_runs(label_order,missing):
    n=len(label_order)
    count=0
    for p in rows(n):
        live=False
        for a,b in pairwise(p):
            e=edge(label_order[a],label_order[b])
            if e not in missing:
                count+=not live
                live=True
            else:
                live=False
    return count

def contributions(order,missing):
    n=len(order)
    loc={v:i for i,v in enumerate(order)}
    neighbors={v:set() for v in order}
    for a,b in missing:
        neighbors[a].add(b)
        neighbors[b].add(a)
    D=0
    C={w:[] for w in order}
    for i,a in enumerate(order):
        b=order[(i+1)%n]
        D+=b in neighbors[a]
        for w in neighbors[a] & neighbors[b]:
            if (loc[w]+i)%2:
                C[w].append((a,b))
    return D,C

def check_count_formula(order, F, sharp=False):
    n=len(order)
    m=n//2
    D,C=contributions(order,F)
    degrees={x:len(pairs) for x,pairs in C.items()}
    for A in C.values():
        assert len({v for e in A for v in e})==2*len(A)
    assert D+sum(degrees.values())<=m+4
    runs=direct_runs(order,F)
    assert runs==3*m-D-sum(degrees.values())
    assert runs>=2*m-4
    if sharp:
        assert runs==2*m-4

def run():
    rng=Random(583)
    checks=0
    ordinary=0
    for n in range(8,129,2):
        paths=rows(n)
        E=complete(n)
        cover(n,paths,E)
        fixed,mapping=switch(paths,0)
        target=brush(n)
        assert terms(fixed)==target and len(target)==n
        assert all(mapping[u]==((2*u-1) if u<=n//2 else (2*u-n)) for u in mapping)
        for u in mapping:
            t=n-u; tprime=n-mapping[u]
            assert (tprime-2*t)%(n-1)==0
        cover(n,fixed,E)
        cover(n,trim(fixed,target),E-target)
        seen,a=reach(n,E-target)
        assert len(seen)==n and len(a[2])==n-2
        matching={edge(0,n//2),edge(1,3),edge(2,n-1)}
        assert matching<=target and len({v for e in matching for v in e})==6
        assert cycle_obstruction(n,target)
        first=[1,2,0,n-1,3]
        original_hamilton=first+[v for v in range(n) if v not in first and v != 4]+[4]
        assert sorted(original_hamilton)==list(range(n))
        assert set(seq_edges(original_hamilton+[1])) <= E-target
        W=witness_order(n)
        assert sorted(W)==list(range(n))
        check_count_formula(W,target,sharp=True)
        ordinary+=1
        for j in range(24):
            O=list(range(n));rng.shuffle(O)
            check_count_formula(O,target)
            ordinary+=1
        for rep in range(12):
            chosen={e for e in sorted(target) if rng.randrange(2)}
            cover(n,trim(fixed,chosen),E-chosen)
            checks+=1
        for pivot in (0,rng.randrange(n),n-1):
            _,p=switch(paths,pivot)
            selected=set().union(*(O for O in all_orbits(p) if rng.randrange(2)))
            P,_=switch(paths,pivot,selected)
            cover(n,P,E)
            checks+=1
    print(f'All orders 8..128 even: 61 complete/full examples, {checks} seeded subset/switch checks.')
    print(f'Ordinary-Walecki run formula checked on {ordinary} cyclic orders, including 61 sharp witnesses.')
    for n in (8,10,12,14):
        E=complete(n)
        fixed,_=switch(rows(n),0)
        terminal=sorted(brush(n))
        blocked=0
        for flags in range(1<<n):
            missing={e for k,e in enumerate(terminal) if flags>>k&1}
            cover(n,trim(fixed,missing),E-missing)
            forb=cycle_obstruction(n,missing)
            blocked+=forb
            if n==8:
                assert forb != direct_label(n,missing)
        m=n//2
        A=1+(m-1)+comb(m-1,2)
        expected=(1<<n)-2*(A*A+m*m)+(1 if m%2==0 else A)
        assert blocked==expected
        print(f'n={n}: {1<<n} masks, {blocked} literally H3; all exact valid covers'
              + ('; every cyclic-label test also directly enumerated.' if n==8 else '.'))

if __name__ == '__main__':
    run()
