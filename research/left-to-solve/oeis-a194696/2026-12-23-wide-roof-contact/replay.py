from collections import defaultdict
from itertools import product
from math import comb
from sys import argv


def edge(u, v):
    return (u, v) if u < v else (v, u)


def add(p, q):
    return (p[0]+q[0], p[1]+q[1])


def sub(p, q):
    return (p[0]-q[0], p[1]-q[1])


def cross(e):
    a, b = e
    if a[0] != b[0] and a[1] != b[1]:
        return edge((a[0], b[1]), (b[0], a[1]))


def offered(d):
    dx, dy = d
    if dx and dy:
        return (dx,0), (0,dy)
    return ((1,dy),(-1,dy)) if dy else ((dx,1),(dx,-1))


def make_roof(h, N):
    def w(x): return x, N-(x % 2)
    return {edge(w(x),w(x+1)) for x in range(-h,h)}


def endpoint_machine(old_edges, tips, limit, active):
    # Edges by endpoints; blockers independently tested using the crossed edge.
    es = set(old_edges)
    adjacent = defaultdict(set)
    for a,b in es:
        adjacent[a].add(b)
        adjacent[b].add(a)
    for t in range(1,limit+1):
        raw = set()
        for v in tips:
            if not active(v) or len(adjacent[v]) != 1:
                continue
            (u,) = adjacent[v]
            for d in offered(sub(v,u)):
                raw.add(edge(v,add(v,d)))
        free = {e for e in raw if e not in es and cross(e) not in es}
        # The second kind rejects both if both opposite diagonals are free.
        births = {e for e in free if cross(e) not in free}
        assert births == free
        tips = set()
        for a,b in births:
            if a not in adjacent: tips.add(a)
            if b not in adjacent: tips.add(b)
        for a,b in births:
            adjacent[a].add(b)
            adjacent[b].add(a)
        es |= births
        yield t,births,tips,adjacent,es


def old_all_endpoints_machine(initial, front, limit, active, target=None):
    # Independent midpoint collision filter and dot-product turn predicate.
    # If target is provided, use latest oriented arrivals and a target gate
    # in place of the source clipping (comparison with pending #227427).
    ds = tuple(set(product(range(-1,2),repeat=2))-{(0,0)})
    old = {add(a,b): (a,b) for a,b in initial}
    assert len(old) == len(initial)
    for t in range(1,limit+1):
        adj = defaultdict(list)
        for a,b in old.values():
            adj[a].append(b)
            adj[b].append(a)
        sources = adj.keys() if target is None else front
        queued = defaultdict(set)
        for v in sources:
            if len(adj[v])!=1 or not active(v):
                continue
            (u,) = adj[v]
            d = sub(v,u)
            for z in ds:
                if d==z or d[0]*z[0]+d[1]*z[1]!=1: continue
                w = add(v,z)
                s = add(v,w)
                if s in old or (target is not None and not target(w)): continue
                queued[s].add(edge(v,w))
        insert = {m:next(iter(l)) for m,l in queued.items() if len(l)==1}
        front = {p for e in insert.values() for p in e if p not in adj}
        old.update(insert)
        yield t,set(insert.values())


def w_active(p): return p!=(0,0) and 2*abs(p[0])<=p[1]
def c_active(p): return 2*p[0]<=p[1]


def checkerboard_fixtures():
    crossnumber=0
    for h in range(4,22,2):
        N=2*h
        def R(q):return N-q[0]%2
        for x in range(-h-2,h+3):
            for y in range(N-3,N+4):
                for a,b in product(range(-1,2),repeat=2):
                    u,v = x+a,y+b
                    if y<R((x,y)) and v>R((u,v)):
                        assert abs(a)==b==1 and y==R((u,v)) and v==R((x,y))
                        crossnumber+=1
                        if w_active((x,y)): assert -h<=x<=h and -h<=u<=h
                        if w_active((u,v)): assert -h<=x<=h and -h<=u<=h
                    for root in [(h,N),(-h,N)]:
                        if (u,v)==root and w_active((x,y)):
                            assert y>=R((x,y))
    return crossnumber


def main(H=1024):
    sample = [2**k for k in range(3,H.bit_length()) if 2**k<=H]
    maxT=H//2+2
    C = [None]*(maxT+1)
    topinfo={}
    cornerset = {edge((x,-(x%2)),(x+1,-((x+1)%2))) for x in range(-maxT-2,0)}
    Ccounts = [2,2,4,6,8,8,12,13,12,10,16,20,32,20,24,27,20,10,16,24,36,41,48,48,54,34,44,50,80,48,48,55,36,10,16,24,36,41,48,54,68,62,80,80,124,95,104,89,94,44,48,68]
    Wcounts = [2,4,4,4,4,8,8,4,4,8,12,16,8,16,16,4,4,8,12,16,16,24,26,24,12,20,28,40,20,32,32,4,4,8,12,16,16,24,26,24,20,32,40,64,40,48,54,40,12,20,32,48,48,64,70,76,30,44,64,88,44,64,64,4,4,8,12]
    Cother = list(old_all_endpoints_machine(cornerset,{(0,0)},68,lambda p: c_active(p) and p[0]!=-maxT-2))
    Bcells=0
    for t, births, tips, adj, es in endpoint_machine(cornerset,{(0,0)},maxT,c_active):
        C[t]=births
        if t<=len(Ccounts): assert len(births)==Ccounts[t-1]
        if t<=len(Cother): assert births==Cother[t-1][1]
        assert all(x>=1-t for e in births for x,y in e)
        if t%2==1 and t>=3:
            s=t//2
            expected=set()
            for j in range(s+2):
                y=s+1-2*j
                inside = (comb(s-1,j) if 0<=j<=s-1 else 0) ^ (comb(s-1,j-2) if 2<=j<=s+1 else 0)
                if y>0 and inside%2==1: expected.add((1-t,y))
                Bcells+=1
            actual={p for p in tips if p[0]==1-t and c_active(p) and len(adj[p])==1}
            assert actual==expected, (t,actual,expected)
        if t-1 in {N//2 for N in sample}:
            h=t-1
            tips_tight={p for p in tips if p[0]==-h and len(adj[p])==1}
            assert tips_tight=={(-h,h//2-1),(-h,h//2+1)}
            topinfo[h]=tips_tight
    seed={edge((0,0),(0,1))}
    checks=0; edgecount=0; comparisons=0; summary=[]
    wl=list(old_all_endpoints_machine(seed,{(0,1)},96,w_active))
    wr=list(old_all_endpoints_machine(seed,{(0,0),(0,1)},96,lambda q: True,lambda q: 2*abs(q[0])<=q[1]+2))
    # Each test interval [N+1,N+N/2+2] ends before the next dyadic.
    for m,births,tips,adj,es in endpoint_machine(seed,{(0,1)},H+maxT-1,w_active):
        n=m+1
        if m<=len(Wcounts): assert len(births)==Wcounts[m-1]
        if m<=len(wl): assert births==wl[m-1][1]==wr[m-1][1]
        if n in sample:
            N=n; h=N//2
            roof=make_roof(h,N)
            assert roof<=es and births==roof # equality of full births is finite evidence only
            assert {p for p in tips if p[1]==N and len(adj[p])==1}=={(-h,N),(h,N)}
            assert {p for p in adj if p[1]==N}=={(x,N) for x in range(-h,h+1,2)}
            assert {p for p in adj if p[1]==N-1}=={(x,N-1) for x in range(1-h,h,2)}
        N=2**(n.bit_length()-1)
        if N not in sample: continue
        h=N//2
        t=n-N
        if not 1<=t<=h+2:continue
        def embed(p,sgn):return sgn*(p[0]+h),p[1]+N
        pred={edge(embed(a,sgn),embed(b,sgn)) for a,b in C[t] for sgn in [-1,1]}
        assert len(pred)==2*len(C[t])
        exterior={e for e in births if any(y>N-(x%2) for x,y in e)}
        assert births==exterior # reported finite sample only
        if t<=h+1: assert exterior==pred,(N,t,len(births),len(pred))
        else:
            suppressed={edge(embed(p,s),embed((p[0]-1,p[1]+d),s)) for p in topinfo[h] for s in [-1,1] for d in [-1,1]}
            assert len(suppressed)==8 and exterior==pred-suppressed,(N,t)
            summary.append((N,t,len(exterior),len(pred),len(suppressed)))
        checks+=1
        edgecount+=len(pred)
        comparisons+=len(exterior)
    assert len(summary)==len(sample)
    print(f"Published rows matched: wide {len(Wcounts)+2}, corner {len(Ccounts)}; independent all-tip/midpoint transitions: wide 96, corner 68")
    print(f"Unconditional isolated-corner positive-front ballot cells: {Bcells}")
    print(f"Exact local crossing fixtures: {checkerboard_fixtures()}")
    print(f"Dyadic trials {sample}; {checks} compared layers, {edgecount} predicted and {comparisons} actual exterior edges")
    print("First exterior differences (N,t,actual,isolated,suppressed):",summary)
    print("These finite trials additionally have zero interior births in the tested layers; that is not evidence of a general proof.")
if __name__=="__main__":
    main(int(argv[1]) if len(argv)>1 else 1024)
