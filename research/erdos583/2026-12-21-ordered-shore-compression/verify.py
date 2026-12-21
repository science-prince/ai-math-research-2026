from collections import Counter, deque
from functools import lru_cache
from itertools import combinations

def e(a,b): return (a,b) if a<b else (b,a)
def ef(p): return [e(a,b) for a,b in zip(p,p[1:])]
def ends(P): return Counter(v for p in P for v in (p[0],p[-1]))
def cert(P,E):
    assert all(len(p)>1 and len(set(p))==len(p) for p in P)
    assert Counter(x for p in P for x in ef(p))==Counter({x:1 for x in E})
def nb(E):
    ans={}
    for a,b in sorted(E):
        ans.setdefault(a,[]).append(b); ans.setdefault(b,[]).append(a)
    return ans

def fan_add(P, sources, v):
    arr={}; exit_at={}
    for i,row in enumerate(P):
        for flip in (False,True):
            p=row[::-1] if flip else row
            if p[0]==v: continue
            if v in p: arr.setdefault(p[0],[]).append((p[p.index(v)-1],i,flip))
            else: exit_at[p[0]]=(i,flip)
    todo=deque(sources); pred={x:None for x in todo}
    while todo and todo[0] not in exit_at:
        x=todo.popleft()
        for y,i,f in arr.get(x,()):
            if y not in pred:
                pred[y]=(x,i,f); todo.append(y)
    assert todo
    z=todo[0]; i,f=exit_at[z]
    changes=[(z,None,i,f)]
    while pred[z] is not None:
        x,i,f=pred[z]; changes.append((x,z,i,f)); z=x
    for x,y,i,f in reversed(changes):
        p=P[i][::-1] if f else P[i]
        assert p[0]==x
        if y is None:
            assert v not in p; q=(v,)+p
        else:
            j=p.index(v); assert p[j-1]==y
            q=p[:j][::-1]+p[j:]
        P[i]=q[::-1] if f else q
    return z

def short_cycle(E):
    N=nb(E); best=None
    for a,b in sorted(E):
        todo=deque([a]); prev={a:None}
        while todo and b not in prev:
            x=todo.popleft()
            for y in N[x]:
                if e(x,y)==(a,b) or y in prev: continue
                prev[y]=x; todo.append(y)
        if b in prev:
            p=[]; z=b
            while z is not None: p.append(z); z=prev[z]
            if best is None or len(p)<len(best): best=p
            if len(best)==3: return best
    return best

def marked_partition(T,M,E):
    EI={x for x in E if x[0] in T and x[1] in T}
    N=nb(E)
    assert all(len(N.get(x,()))%2==1 and sum(y in M for y in N[x])<=1 for x in T)
    assert all(not(set(N.get(x,())) & M) for x in M)
    C=short_cycle(EI)
    if C is None:
        links={}; starts=[]
        for v,vs in nb(EI).items():
            for a,b in zip(vs[::2],vs[1::2]): links[(a,v)]=b; links[(b,v)]=a
            if len(vs)%2: starts.append((v,vs[-1]))
        seen=set(); P=[]
        for v,w in starts:
            if e(v,w) in seen: continue
            p=[v,w]
            while (p[-2],p[-1]) in links: p.append(links[p[-2],p[-1]])
            P.append(tuple(p)); seen.update(ef(p))
        assert seen==EI
        for c in sorted(M):
            vs=N.get(c,[])
            P.extend((a,c,b) for a,b in zip(vs[::2],vs[1::2]))
            if len(vs)%2: P.append((c,vs[-1]))
    else:
        P=marked_partition(T,M,E-set(ef(C+[C[0]])))
        first=fan_add(P,(C[1],C[-1]),C[0])
        route=[C[0]]+(C[:0:-1] if first==C[1] else C[1:])
        for a,b in zip(route,route[1:]): assert fan_add(P,(a,),b)==a
    cert(P,E)
    want={v:len(N.get(v,()))%2 for v in T|M}
    assert all(ends(P)[v]==x for v,x in want.items())
    assert all(len(set(p)&M)<=1 for p in P)
    return P

def restore_order(W,N,H,unavailable,prior=()):
    if not W: return ()
    for r in sorted(W):
        if r in unavailable or set(N.get(r,())) & (H|set(prior)): continue
        for d in sorted(W & set(N.get(r,()))):
            rem=restore_order(W-{r,d},N,H,unavailable,prior+(d,))
            if rem is not None: return ((d,r),)+rem
    return None

def lift(E,T,H,order,cut,P):
    caps={i:x for i,x,_ in cut}
    groups=[tuple(v for v in p if v in caps) for p in P]
    groups=list(filter(None,groups))
    assert sorted(z for g in groups for z in g)==sorted(caps)
    j0=max(T|set(caps)|H)+1
    extra={j0+j:g for j,g in enumerate(groups)}
    matched={e(d,r) for d,r in order}
    EI={x for x in E if x[0] in T and x[1] in T}
    E0=(EI-matched)|{e(c,caps[i]) for c,g in extra.items() for i in g}
    all_marks=H|set(extra)
    Q=marked_partition(T-H,all_marks,E0)
    for d,r in order: assert fan_add(Q,(d,),r)==d
    cert(Q,E0|matched)
    assert all(len(set(p)&all_marks)<=1 for p in Q)
    choose=ends(Q)
    assert all(choose[x]==0 and choose[y]==2 for x,y in order)
    assert all(choose[x]==0 for x in H)
    q=len(cut); m=len(T); h=len(H)
    inner=[]; arms={}
    for p in Q:
        z=next((x for x in p if x in extra),None)
        if z is None: inner.append(p); continue
        at=p.index(z)
        part=[p[:at][::-1],p[at+1:]]
        for arm in filter(None,part):
            i,=filter(lambda i:caps[i]==arm[0],extra[z]); assert i not in arms
            arms[i]=arm
    assert set(arms)==set(caps)
    for p in P:
        begin,finish=p[0],p[-1]
        if begin in arms: p=arms[begin][::-1]+p[1:]
        if finish in arms: p=p[:-1]+arms[finish]
        inner.append(p)
    cert(inner,E)
    assert 2*len(inner)+h+q==2*len(P)+m
    assert all(ends(inner)[a]==ends(P)[a] for a in set(nb(E))-T)
    assert all(ends(inner)[a]==choose[a] for a in T)
    return inner

@lru_cache(None)
def exact(n, E):
    if not E: return ()
    N=nb(E); a,b=min(E)
    @lru_cache(None)
    def extensions(v,seen):
        out=[(v,)]
        for w in N[v]:
            if w not in seen:
                out.extend((v,)+q for q in extensions(w,seen|{w}))
        return out
    best=tuple(E)
    # Every decomposition has one path through the lexicographically first edge.
    for p in extensions(a,frozenset((a,b))):
        for q in extensions(b,frozenset(p+(b,))):
            path=p[::-1]+q
            rem=E-frozenset(ef(path))
            # No heuristic pruning: every anchored path is tested.
            c=(path,)+exact(n,rem)
            if len(c)<len(best): best=c
    return best

def exact_opt(n,E):
    vertices=sorted({v for x in E for v in x}); idx={v:i for i,v in enumerate(vertices)}
    P=exact(len(vertices),frozenset(e(idx[a],idx[b]) for a,b in E))
    return [tuple(vertices[i] for i in p) for p in P]

def connected(n,E):
    if not E: return False
    N=nb(E); seen={0}; todo=[0]
    while todo:
        for v in N.get(todo.pop(),()):
            if v not in seen: seen.add(v); todo.append(v)
    return len(seen)==n

def main():
    stat=Counter()
    for n in range(2,7):
        pairs=list(combinations(range(n),2)); local=Counter()
        for bm in range(1<<len(pairs)):
            if bm.bit_count()<n-1: continue
            E=frozenset(x for i,x in enumerate(pairs) if bm>>i&1)
            if not connected(n,E): continue
            local['connected']+=1; N=nb(E)
            for m in range(1,n):
                T=set(range(m)); F=[(a,b) for a,b in sorted(E) if a<m<=b]
                if len({a for a,_ in F})!=len(F): continue
                q=len(F); S={a for a,_ in F}
                cross=[(n+i,a,b) for i,(a,b) in enumerate(F)]
                EO={x for x in E if x[0]>=m}|{e(leaf,y) for leaf,_,y in cross}
                P=exact_opt(n+q,EO); cert(P,EO)
                ev={x for x in T if len(N[x])%2==0}
                avail=sorted(ev-S)
                widths=[set(x) for k in range(len(avail)+1) for x in combinations(avail,k)]
                local['cuts']+=1
                for H in widths:
                    if any(v in H for u in H for v in N[u]): continue
                    if any(sum(w in H for w in N[v])+(v in S)>1 for v in T-H): continue
                    order=restore_order(ev-H,N,H,S)
                    if order is None:
                        labels={i:a for i,a,_ in cross}
                        paired={labels[z] for p in P if p[0] in labels and p[-1] in labels for z in (p[0],p[-1])}
                        order=restore_order(ev-H,N,H,paired)
                        if order is None: continue
                        local['adaptive_only']+=1
                    Q=lift(E,T,H,order,cross,P)
                    local['profiles']+=1
                    if m>q: local['strict']+=1
                    if order: local['matching']+=1
                    if H: local['hidden']+=1
                    if H and order: local['combined']+=1
                    if not order:
                        assert len(Q)==len(exact_opt(n,E))
                        local['exact_unrestricted']+=1
                    # Validate a deliberately non-minimum outer partition when possible.
                    idx=next((i for i,p in enumerate(P) if len(p)>2),None)
                    if idx is not None:
                        p=P[idx]; PP=P[:idx]+[p[:2],p[1:]]+P[idx+1:]
                        assert len(lift(E,T,H,order,cross,PP))==len(Q)+1
                        local['lifted_nonminimum']+=1
        stat.update(local); print(n,dict(sorted(local.items())))
    print('TOTAL',dict(sorted(stat.items())))
    # All-even shore from two K_k's, matched across, with q even contacts
    # in the donor K_k; delete a donor-internal matching at physical ports.
    for k,q in ((4,2),(4,4),(6,2),(6,6),(8,4)):
        T=set(range(2*k)); outside=[2*k,2*k+1]; n=2*k+2
        order=tuple(zip(range(k),range(k,2*k)))
        E={e(a,b) for a,b in combinations(range(k),2)}|{e(a,b) for a,b in combinations(range(k,2*k),2)}
        E|=set(order); E-={e(i,i+1) for i in range(0,q,2)}
        E|={e(i,outside[0]) for i in range(q)}|{tuple(outside)}
        assert all(len(nb(E)[x])%2==0 for x in T)
        cross=[(n+i,i,outside[0]) for i in range(q)]
        P=[(n+i,outside[0],n+i+1) for i in range(0,q,2)]+[tuple(outside)]
        Q=lift(E,T,set(),order,cross,P)
        assert len(Q)==n//2
        print('all-even shore',dict(k=k,crossings=q,vertices=n,edges=len(E),simple_paths=len(Q)))

    mixed={(0,1),(0,2),(1,3),(1,4),(2,3),(2,4),(3,4),(3,5),(4,5),(5,6),(6,7)}
    Q=lift(mixed,set(range(6)),{0},((3,4),),[(8,5,6)],[(7,6,8)])
    assert len(Q)==3 and len(exact_opt(8,mixed))==2
    print('mixed hidden+restored',Q,'ordinary optimum',2)
    for n in (8,10,12):
        last=n-3; T={0,last,n-2,n-1}
        E={(i,i+1) for i in range(last)}|{(0,last),(0,n-2),(0,n-1)}
        cut=[(n,0,1),(n+1,last,last-1)]
        P=[(n,)+tuple(range(1,last))+(n+1,)]
        assert restore_order({0,last},nb(E),set(),{0,last}) is None
        Q=[tuple(range(last,-1,-1))+(n-2,), (last,0,n-1)]
        cert(Q,E)
        assert ends(Q)[last]==2 and ends(Q)[0]==0
        # Impossible reverse endpoint profile: each 0-to-private-leaf path is
        # forced to be a singleton edge, leaving the cycle's edges uncovered.
        assert set(nb(E)[n-2])==set(nb(E)[n-1])=={0}
        print('paired-port reverse obstruction',n,Q)

if __name__=='__main__': main()
