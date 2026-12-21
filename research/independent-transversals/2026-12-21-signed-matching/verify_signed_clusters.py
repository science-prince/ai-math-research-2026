from functools import lru_cache
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

def make(m):
    parts=[[] for _ in range(3*m)]
    cells={}
    for i in range(m):
        a,b,r,s,t=2*i,2*i+1,3*i,3*i+1,3*i+2
        cells[r,a]=[19,1]; cells[r,b]=[19,1]
        cells[s,a]=[19,1]; cells[s,b]=[1,19]
        cells[t,b]=[10,10]; cells[t,(a+2)%(2*m)]=[10,10]
    vertices={}
    info=[]
    for (i,j),(x,y) in sorted(cells.items()):
        for side, size in enumerate((x,y)):
            for k in range(size):
                v=len(info)
                vertices[i,j,side,k]=v
                info.append((i,j,side))
                parts[i].append(v)
    assert all(len(p)==40 for p in parts)
    adj=[set() for _ in info]
    def edge(u,v):
        adj[u].add(v); adj[v].add(u)
    out=[]; inc=[]
    for j in range(2*m):
        w=3*((j//2-(j%2==0))%m)+2
        v=vertices[w,j,0,0]
        out.append(v); inc.append(vertices[w,j,0,1])
        ll=[u for u,(_,c,s) in enumerate(info) if c==j and s==0 and u!=v]+[v]
        rr=[u for u,(_,c,s) in enumerate(info) if c==j and s==1]
        assert len(ll)>=len(rr) and len(ll)+len(rr)==60
        for k,r in enumerate(rr):
            edge(r,ll[k])
            if k: edge(ll[k-1],r)
        for k in range(len(rr),len(ll)):
            edge(ll[k],rr[k%len(rr)])
        assert len(adj[v])==1
        if j==0:
            for u in ll:
                if len(adj[rr[0]])==20: break
                if u not in (out[-1],inc[-1]): edge(u,rr[0])
            assert len(adj[rr[0]])==20
    assert len(set(out+inc))==4*m
    for j in range(2*m-1): edge(out[j],inc[j+1])
    assert max(map(len,adj))==20
    return parts,info,adj,set(out[:-1])

def reachable(adj, allowed):
    seen={min(allowed)}; stack=list(seen)
    while stack:
        for v in (adj[stack.pop()] & allowed)-seen:
            seen.add(v); stack.append(v)
    return seen

def restricted(bags):
    ans=0
    for f in product(*[list(row) for row in bags]):
        clusters=set(f)
        ans+=prod(sum(prod(bags[i][j][s] for i,k in enumerate(f) if k==j)
                      for s in range(2)) for j in clusters)
    return ans

def matchcheck(bags,k):
    n=len(bags)
    mu=[Q(sum(sum(c) for c in row.values()),2) for row in bags]
    u=[{j:Q(a-b,2)/mu[i] for j,(a,b) in row.items()} for i,row in enumerate(bags)]
    w=[[sum((u[i][j]*u[t].get(j,0) for j in u[i]),Q(0)) for t in range(n)] for i in range(n)]
    rho=Q(19,20)
    eta=max(sum((-min(0,w[i][t]) for t in range(n) if t!=i),Q(0)) for i in range(n))
    assert eta<=Q(9,190)<rho*(1-rho)
    @lru_cache(None)
    def z(S):
        if not S: return Q(1)
        i=S[0]
        return z(S[1:])+sum(w[i][j]*z(tuple(t for t in S[1:] if t!=j)) for j in S[1:])
    for h in range(1,n+1):
        for S in combinations(range(n),h):
            for i in S:
                assert z(S)>=rho*z(tuple(t for t in S if t!=i))
    signs=sum(prod(1+sum(q*eps[j] for j,q in row.items()) for row in u)
              for eps in product((-1,1),repeat=k))/2**k
    assert signs==z(tuple(range(n)))
    ncover=min(len(set(f)) for f in product(*[list(row) for row in bags]))
    assert ncover>=n//3
    ans=restricted(bags)
    assert ans>=2**ncover*prod(mu)*signs>=2**ncover*prod(mu)*rho**n>2*20**n
    return ncover,eta,ans

def literal_it(parts,adj):
    # All independent half-transversals, joined by exact compatibility bitsets.
    a,b=parts[:len(parts)//2],parts[len(parts)//2:]
    T=[p for p in product(*b) if all(v not in adj[u] for u,v in combinations(p,2))]
    as_verts=[u for part in a for u in part]
    hits={u:0 for u in as_verts}
    opposite={v:[u for u in as_verts if u in adj[v]] for part in b for v in part}
    for i,t in enumerate(T):
        bit=1<<i
        for v in t:
            for u in opposite[v]: hits[u]|=bit
    return sum(len(T)-(hits[u]|hits[v]|hits[w]).bit_count()
               for u,v,w in product(*a)
               if v not in adj[u] and w not in adj[u] and w not in adj[v])

for m in (2,3,4):
    parts,info,adj,deleted=make(m)
    assert len(reachable(adj,set(range(len(info)))))==len(info)
    bags=[{} for _ in parts]
    sizes=[]
    for j in range(2*m):
        C={v for v,(_,c,_) in enumerate(info) if c==j and v not in deleted}
        assert reachable(adj,C)==C
        sizes.append(len(C))
        for v in C:
            i,c,s=info[v]
            assert all(u in deleted or (info[u][1]==c and info[u][2]!=s) for u in adj[v])
            bags[i].setdefault(j,[0,0])[s]+=1
    assert sizes==[59]*(2*m-1)+[60]
    assert all(sum(j in row for row in bags)==3 for j in range(2*m))
    assert all(len(b)==2 for b in bags)
    for i,b in enumerate(bags):
        if i%3!=2: assert all(sorted(l)==[1,19] for l in b.values())
    tau,eta,ans=matchcheck(bags,2*m)
    print('m',m,'sizes',sizes,'tau',tau,'neg',eta,'shore selections',ans)
    if m==2:
        c1=literal_it(parts,adj)
        c2=literal_it(parts[1:]+parts[:1],adj)
        assert c1==c2 and c1>ans
        print('n=6 literal original transversals, two split orders',c1)
