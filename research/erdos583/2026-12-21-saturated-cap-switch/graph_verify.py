# R57 graph routines reused verbatim below, except the R57 runner and match-only lift are omitted.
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

