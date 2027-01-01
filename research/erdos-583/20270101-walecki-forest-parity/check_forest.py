"""Explicit compound-fork construction and independent edge cover check."""
from collections import defaultdict
from itertools import combinations
from random import Random
from math import comb

def edge(a, b): return (min(a,b),max(a,b))

def certificate(n,F):
    adj=[[] for _ in range(n)]
    for a,b in F: adj[a].append(b);adj[b].append(a)
    branch=[len(a)>1 for a in adj]
    internal=[sum(branch[y] for y in ad) for ad in adj]
    even=any(len(a)%2==0 for a in adj)
    if not even and any(2*k>len(ad)+1 for k,ad in zip(internal,adj)):
        return None
    depths=[None]*n
    E0=set()
    forks={}
    left=set(range(n))
    while left:
        start=min(left)
        todo=[start]; remaining={start}
        for v in todo:
            for y in adj[v]:
                if y not in remaining:remaining.add(y);todo.append(y)
        assert sum(len(adj[v]) for v in todo)==2*(len(todo)-1)
        left-=remaining
        if even:
            root=min(todo,key=lambda v:(len(adj[v])%2,v))
        else:
            root=min((v for v in todo if branch[v] and 2*internal[v]<=len(adj[v])-1),default=start)
        parent={root:None}
        depths[root]=0
        todo=[root]
        for v in todo:
            children=sorted(y for y in adj[v] if y!=parent[v])
            for y in children:
                parent[y]=v;depths[y]=depths[v]+1;todo.append(y)
            if even:
                if len(children)%2:E0.add(edge(v,children.pop()))
                pairs=list(zip(children[::2],children[1::2]))
            else:
                B=[y for y in children if branch[y]]
                L=[y for y in children if not branch[y]]
                if len(children)%2:E0.add(edge(v,L.pop()))
                pairs=[(y,L.pop()) for y in B]
                pairs+=list(zip(L[::2],L[1::2]))
            for a,b in pairs:
                sh=edge(a,b)
                assert sh not in F and sh not in forks
                forks[sh]=v
    assert len(F)==len(E0)+2*len(forks)
    A=[[] for _ in range(n)]
    for x,y in E0|forks.keys():A[x].append(y);A[y].append(x)
    paths=[]
    E=set()
    for v in range(n):
        if v in E or len(A[v])>=2:continue
        C=[]
        x=v
        while x not in E:
            E.add(x);C.append(x)
            nexts=[y for y in A[x] if y not in E];assert len(nexts)<=1
            if not nexts:break
            x=nexts[0]
        ss=[(i+1,forks[edge(x,y)]) for i,(x,y) in enumerate(zip(C,C[1:])) if edge(x,y) in forks]
        assert len(ss)<=1
        paths.append((C,ss[0] if ss else None))
    assert len(E)==n
    if not even:
        assert all(len(C)==2 for C,_ in paths)
        order=[]
        for C,s in paths:
            if branch[C[0]]:C=C[::-1]
            assert not branch[C[0]]
            order+=C
        return order,E0,forks
    odds=[i for i,(C,s) in enumerate(paths) if len(C)%2]
    assert len(odds)>=2 and len(odds)%2==0
    odd_pos={i:j%2 for j,i in enumerate(odds)}
    even_groups=[[],[]]
    parity={}
    scheduled={}
    for i in sorted(range(len(paths)),key=lambda i:min(depths[v] for v in paths[i][0])):
        C,s=paths[i]
        r0,center=s if s else (0,None)
        if i in odd_pos:
            p=odd_pos[i]
            if s and (p+r0)%2!=parity[center]:C=C[::-1]
        else:
            p=(parity[center]-r0)%2 if s else 0
            even_groups[p].append(i)
        for j,v in enumerate(C):parity[v]=(p+j)%2
        scheduled[i]=C
    order=[]
    for i in even_groups[0]+odds[:1]+even_groups[1]+odds[1:]:order+=scheduled[i]
    assert len(set(order))==n and all(parity[v]==j%2 for j,v in enumerate(order))
    return order,E0,forks

def constructive_paths(n,F):
    out=certificate(n,F)
    if out is None:return None
    order,E0,forks=out
    pos={x:i for i,x in enumerate(order)}
    trim=E0|forks.keys()
    for a,b in trim:
        assert (pos[b]-pos[a])%n in (1,n-1)
    pair_legs=set()
    for (a,b),v in forks.items():
        if (pos[b]-pos[a])%n!=1:a,b=b,a
        assert (pos[v]-pos[b])%2==0
        assert edge(a,v) in F and edge(b,v) in F
        assert edge(a,v) not in pair_legs and edge(b,v) not in pair_legs
        pair_legs.update((edge(a,v),edge(b,v)))
    assert F==E0|pair_legs and E0.isdisjoint(pair_legs)
    m=n//2
    results=[]
    used=set()
    n_surgery=0
    for i in range(m):
        lab=[i]+[x for a in range(1,m) for x in ((i-a)%n,(i+a)%n)]+[i+m]
        row=[order[v] for v in lab]
        assert len(row)==len(set(row))==n
        if edge(*row[:2]) in trim:row=row[1:]
        if edge(*row[-2:]) in trim:row=row[:-1]
        drop={v for a,v,b in zip(row,row[1:],row[2:]) if forks.get(edge(a,b))==v}
        n_surgery+=len(drop)
        row=[v for v in row if v not in drop]
        if len(row)<=1:continue
        for x,y in zip(row,row[1:]):
            key=edge(x,y)
            assert key not in F and key not in used
            used.add(key)
        results.append(row)
    assert len(results)<=m and len(used)==comb(n,2)-len(F)
    assert n_surgery==len(forks)
    return results

def all_forests(n):
    edges=list(combinations(range(n),2))
    for mask in range(1<<len(edges)):
        if mask.bit_count()>=n:continue
        p=list(range(n));F=set()
        def root(i):
            while p[i]!=i:i=p[i]
            return i
        for j,(a,b) in enumerate(edges):
            if (mask>>j)&1:
                x,y=root(a),root(b)
                if x==y:break
                p[x]=y;F.add((a,b))
        else:yield F

def binary_core(N):
    F=set()
    adj=[0]*N
    for i in range(1,N):
        j=(i-1)//2;F.add((j,i));adj[j]+=1;adj[i]+=1
    v=N
    for i,d in enumerate(adj):
        for _ in range((3-d) if d>1 or i==0 else 0):
            F.add((i,v));v+=1
    assert v%2==0
    return v,F

if __name__=="__main__":
    done=skipped=outside=0
    for n in (4,6):
        before=done
        for F in all_forests(n):
            assert constructive_paths(n,F) is not None
            done+=1
        print(f"all labelled forests n={n}: {done-before}")
    rng=Random(28102730)
    for n in (8,10,12,14,18,24,30,40,64,100,128,250):
        for _ in range(61):
            V=list(range(n));rng.shuffle(V)
            F={edge(V[i],V[rng.randrange(i)]) for i in range(1,n) if rng.randrange(17)!=0}
            D=constructive_paths(n,F)
            if D is None:skipped+=1
            else:
                done+=1
                if max(sum(x in e for e in F) for x in V)>=3:outside+=1
        for stars in (1,2,4):
            F=set()
            for c in range(stars):
                for v in range(stars+c,n,stars):
                    F.add((c,v))
            assert constructive_paths(n,F) is not None
            done+=1
    for l in (5,7,9,11,15,23,47,63,127):
        n,F=binary_core(l)
        assert constructive_paths(n+2,F) is not None
        # Infinite family outside the stated unpadded certificate criterion.
        if l>=11:
            assert constructive_paths(n,F) is None
            skipped+=1
        done+=1
    print(f"checked={done} out-of-scope={skipped} sampled-cases-beyond-cycle={outside}")

