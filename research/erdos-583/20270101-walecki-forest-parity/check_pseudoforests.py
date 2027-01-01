"""Pseudoforest extension: dependency-cycle parity and edge-sum audit."""
from itertools import combinations
from random import Random

def canon(a,b):return (a,b) if a<b else (b,a)

def make_order(n,F):
    adj=[[] for _ in range(n)]
    for a,b in F:adj[a].append(b);adj[b].append(a)
    seen=set();out=[[] for _ in range(n)];succ={};must_fold=set()
    for v in range(n):
        if v in seen:continue
        comp=[v];sett={v}
        for x in comp:
            for y in adj[x]:
                if y not in sett:sett.add(y);comp.append(y)
        seen|=sett
        e=sum(len(adj[x]) for x in comp)//2
        if e>len(comp):return None
        if e<len(comp):
            queue=[next((x for x in comp if len(adj[x])%2==0),v)];queued=set(queue)
        else:
            deg={x:len(adj[x]) for x in comp}
            Q=[x for x in comp if deg[x]==1]
            for x in Q:
                deg[x]=0
                for y in adj[x]:
                    if deg[y]:
                        deg[y]-=1
                        if deg[y]==1:Q.append(y)
            core={x for x in comp if deg[x]==2}
            assert len(core)>=3
            if len(core)==len(comp):return None
            chosen=next(x for x in core if len(adj[x])>=3);must_fold.add(chosen)
            cycle=[min(core)];prev=-1
            while True:
                x=cycle[-1]
                y=next(y for y in adj[x] if y in core and y!=prev)
                if y==cycle[0]:break
                prev=x;cycle.append(y)
            assert set(cycle)==core
            for a,b in zip(cycle,cycle[1:]+cycle[:1]):succ[a]=b;out[a].append(b)
            queue=cycle;queued=set(core)
        for x in queue:
            for y in adj[x]:
                if y not in queued:queued.add(y);queue.append(y);out[x].append(y)
        assert queued==sett

    singles=set();mark={}
    for v,children0 in enumerate(out):
        children=children0[:]
        s=succ.get(v)
        if s is not None and (v in must_fold or not len(children)%2):
            assert children[0]==s and len(children)>=2
            a=children.pop(0);b=children.pop(0)
            mark[canon(a,b)]=v
        if len(children)%2:singles.add(canon(v,children.pop(0)))
        for a,b in zip(children[::2],children[1::2]):mark[canon(a,b)]=v
    assert len(F)==len(singles)+2*len(mark)
    assert not F.intersection(mark)
    assert singles.isdisjoint(mark)

    L=[[] for _ in range(n)]
    for a,b in singles|mark.keys():L[a].append(b);L[b].append(a)
    remaining=set(range(n));comp_of={};ref_index={};strings=[];dep=[]
    for s in range(n):
        if s not in remaining or len(L[s])>1:continue
        x=s;v=[]
        while x is not None:
            remaining.remove(x);comp_of[x]=len(strings);ref_index[x]=len(v)
            v.append(x)
            x=next((y for y in L[x] if y in remaining),None)
        hits=[(i+1,mark[canon(a,b)]) for i,(a,b) in enumerate(zip(v,v[1:])) if canon(a,b) in mark]
        assert len(hits)<=1
        dep.append(hits[0] if hits else None);strings.append(v)
    assert not remaining

    odds=[i for i,V in enumerate(strings) if len(V)%2]
    if len(odds)<2:return None
    assert not len(odds)%2
    starts={i:j%2 for j,i in enumerate(odds)}
    revs={i:0 for i in odds}
    parents=[None if d is None else comp_of[d[1]] for d in dep]
    evens=set(range(len(strings)))-set(odds)
    done=set();cycle_stats=[0,0]
    for i in evens:
        track={};x=i
        while x in evens and x not in done and x not in track:
            track[x]=len(track);x=parents[x]
        if x in track:
            cyc=[j for j,k in track.items() if k>=track[x]]
            cycle_stats[0]+=1;cycle_stats[1]+=len(cyc)==1
            for j in cyc:
                starts[j]=0
                right,v=dep[j]
                revs[parents[j]]=(right-ref_index[v])%2
        done.update(track)
    def parity(v):
        z=comp_of[v];i=ref_index[v]
        return (starts[z]+(len(strings[z])-1-i if revs[z] else i))%2
    todo=sorted(evens-set(starts))
    while todo:
        nexttodo=[]
        for x in todo:
            if parents[x] is not None and parents[x] not in starts:
                nexttodo.append(x);continue
            starts[x]=0 if dep[x] is None else (parity(dep[x][1])-dep[x][0])%2
            revs[x]=0
        assert len(nexttodo)<len(todo)
        todo=nexttodo
    for x in odds:
        if dep[x] is not None:
            right,v=dep[x];revs[x]=(parity(v)-starts[x]-right)%2
    group0=[i for i in sorted(evens) if not starts[i]]
    group1=[i for i in sorted(evens) if starts[i]]
    order=[]
    for i in group0+odds[:1]+group1+odds[1:]:
        assert len(order)%2==starts[i]
        order+=strings[i][::-1] if revs[i] else strings[i]
    assert len(order)==len(set(order))==n
    return order,singles,mark,cycle_stats

def audit(n,F):
    result=make_order(n,F)
    if result is None:return None
    order,singles,mark,cycles=result
    pos={v:i for i,v in enumerate(order)}
    legs=set()
    for (a,b),v in mark.items():
        if (pos[b]-pos[a])%n!=1:a,b=b,a
        assert (pos[b]-pos[a])%n==1 and (pos[v]-pos[b])%2==0
        legs.add(canon(a,v));legs.add(canon(b,v))
    assert len(legs)==2*len(mark) and legs.isdisjoint(singles) and F==legs|singles
    for a,b in singles:assert abs(pos[a]-pos[b]) in {1,n-1}
    def color(a,b):return ((pos[a]+pos[b]+1)%n)//2
    colors=[[] for _ in range(n//2)]
    for a,b in combinations(range(n),2):
        k=canon(a,b)
        if k not in F:
            if k in mark:
                v=mark[k];c=color(a,v)
                assert c==color(b,v)!=color(a,b)
            else:c=color(a,b)
            colors[c].append((a,b))
    for E in colors:
        if not E:continue
        local={}
        for a,b in E:
            local.setdefault(a,[]).append(b);local.setdefault(b,[]).append(a)
        assert max(map(len,local.values()))<=2
        assert sum(len(x)==1 for x in local.values())==2
        todo=[next(v for v,e in local.items() if len(e)==1)];vis=set(todo)
        for x in todo:
            for y in local[x]:
                if y not in vis:vis.add(y);todo.append(y)
        assert len(vis)==len(local) and len(E)==len(vis)-1
    return cycles

def expected_input(n,F):
    p=list(range(n))
    def root(a):
        while p[a]!=a:a=p[a]
        return a
    degrees=[0]*n
    for a,b in F:
        p[root(a)]=root(b);degrees[a]+=1;degrees[b]+=1
    D={}
    for x in range(n):D.setdefault(root(x),[]).append(degrees[x])
    ncyc=0;guarantee=False
    for deg in D.values():
        s=sum(deg)
        if s>2*len(deg):return None
        if s==2*len(deg):
            ncyc+=1
            if all(d==2 for d in deg):return None
            guarantee|=len(deg)%2==1
        else:guarantee|=any(d%2==0 for d in deg)
    return guarantee,ncyc

if __name__=='__main__':
    got=guaranteed=with_cycle=cycle_eq=self_eq=extra=0
    def run(n,F):
        global got,guaranteed,with_cycle,cycle_eq,self_eq,extra
        expected=expected_input(n,F)
        if expected is None:return
        yes,ncycles=expected
        hit=audit(n,F)
        if yes:assert hit is not None
        if hit is not None:
            got+=1;guaranteed+=yes;extra+=not yes;with_cycle+=ncycles>0
            cycle_eq+=hit[0];self_eq+=hit[1]
    for n in (4,6):
        E=list(combinations(range(n),2))
        for b in range(1<<len(E)):
            if b.bit_count()>n:continue
            run(n,{e for i,e in enumerate(E) if b>>i&1})
    rng=Random(583122026)
    for n in (8,10,12,20,30,40,60,96,128):
        for j in range(90):
            F=set()
            off=0
            while off+4<=n:
                a=min(n-off,rng.randrange(4,16))
                cyclic=j%7!=0
                for x in range(1,a):F.add(canon(off+x,off+rng.randrange(x)))
                if cyclic:
                    new=[canon(a0,b0) for a0,b0 in combinations(range(off,off+a),2) if canon(a0,b0) not in F]
                    rng.shuffle(new)
                    for cand in new:
                        if expected_input(n,F|{cand}) is not None:
                            F.add(cand);break
                off+=a
            run(n,F)
    sample={(0,1),(1,2),(0,2),(2,3),(4,5),(5,6),(6,7)}
    assert audit(8,sample) is not None
    print(dict(checked=got,theorem_conditions=guaranteed,
       additional_constructive_only=extra,cyclic_missing=with_cycle,
       cyclic_even_dependencies=cycle_eq,even_self_loops=self_eq))

