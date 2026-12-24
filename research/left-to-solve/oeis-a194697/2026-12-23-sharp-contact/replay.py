"""Exact geometric replay; no test is a proof of eventual stabilization."""
from collections import defaultdict, Counter
from itertools import product
from math import comb

def edge(a,b):
    return (a,b) if a<b else (b,a)
def cross(e):
    (a,b),(c,d)=e
    return edge((a,d),(c,b)) if a!=c and b!=d else None
def proposed(u,v):
    dx,dy=v[0]-u[0],v[1]-u[1]
    if dx==0: return ((v[0]+k,v[1]+dy) for k in (-1,1))
    if dy==0: return ((v[0]+dx,v[1]+k) for k in (-1,1))
    return iter(((v[0]+dx,v[1]),(v[0],v[1]+dy)))
def narrow(v):
    x,y=v
    return v!=(0,0) and x<=2*y and y<=2*x
def active_corner(m):
    return lambda v: v!=(-m,m) and v[0]<=2*v[1]
def staircase(m):
    return {edge((-i,i),(-i-1,i)) for i in range(m)} | {
            edge((-i-1,i),(-i-1,i+1)) for i in range(m)}

class Local:
    def __init__(self,initial,active):
        self.edges=set()
        self.adj=defaultdict(set)
        self.active=active
        self.live=set()
        self.insert(initial)
    def insert(self,born):
        for u,v in born:
            self.edges.add((u,v))
            for p,q in ((u,v),(v,u)):
                self.adj[p].add(q)
                if len(self.adj[p])==1 and self.active(p):
                    self.live.add(p)
                else:
                    self.live.discard(p)
    def step(self):
        free=set()
        for v in tuple(self.live):
            u,=self.adj[v]
            cand={edge(v,z) for z in proposed(u,v)}-self.edges
            cand={e for e in cand if cross(e) not in self.edges}
            if not cand:
                # These blockers are permanent because edges never leave.
                self.live.remove(v)
            free.update(cand)
        born={e for e in free if cross(e) not in free}
        assert born==free
        self.insert(born)
        return born

dirs=((1,0),(1,1),(0,1),(-1,1),(-1,0),(-1,-1),(0,-1),(1,-1))
dirof={u:i for i,u in enumerate(dirs)}

def oracle_step(S,active):
    """Independently build degree and cell occupancy with unordered edges."""
    adj=defaultdict(list)
    cells={}
    def cell(u,v):
        if u[0]!=v[0] and u[1]!=v[1]:
            return (min(u[0],v[0]),min(u[1],v[1]))
        return None
    for u,v in map(tuple,S):
        adj[u].append(v)
        adj[v].append(u)
        k=cell(u,v)
        if k is not None:
            assert k not in cells
            cells[k]=frozenset((u,v))
    good=set()
    for v,ns in adj.items():
        if len(ns)!=1 or not active(v): continue
        u=ns[0]
        j=dirof[v[0]-u[0],v[1]-u[1]]
        for t in ((j+1)%8,(j+7)%8):
            a,b=dirs[t]
            w=v[0]+a,v[1]+b
            f=frozenset((v,w))
            if f not in S and cell(v,w) not in cells:
                good.add(f)
    counts=Counter(k for u,v in map(tuple,good)
                     if (k:=cell(u,v)) is not None)
    return {f for f in good if counts[cell(*tuple(f))]<2}

def to_unordered(a): return set(map(frozenset,a))
def reflect(e): return edge(*(p[::-1] for p in e))
def translate(e,h):
    (a,b),(c,d)=e
    return edge((2*h+a,h+b),(2*h+c,h+d))
def pc(n,j): return comb(n,j) if 0<=j<=n else 0
def ballot(s):
    return {j for j in range((s+1)//2+1)
            if ((j & ~(s-1))==0) ^ (j>=3 and ((j-3) & ~(s-1))==0)}
def contact(N):
    h=N//2
    return 2*((h+2)//3)+1
def formula(k):
    return 2**((k-1)//2) if k%2 else 3*2**(k//2)

def tests():
    seed={edge((0,0),(1,1))}
    for S,A,T in ((seed,narrow,127),(staircase(65),active_corner(65),64)):
        g=Local(S,A)
        q=to_unordered(S)
        for _ in range(T):
            b=oracle_step(q,A)
            q|=b
            assert b==to_unordered(g.step())
            assert q==to_unordered(g.edges)

    # Reachability DP with no geometry, independent mod-8 headings.
    path={(0,0,0)}
    path_states=0
    for t in range(1,121):
        path={(j,(x+dirs[j][0]),(y+dirs[j][1]))
              for i,x,y in path for j in ((i+1)%8,(i-1)%8)}
        path_states+=len(path)
        D={y-x for i,x,y in path}
        assert max(D)==3*(t-1)//2 and all(d%2==(t//2)%2 for d in D)

    Ns=tuple(2**j for j in range(4,11))
    T=contact(max(Ns))
    c=Local(staircase(T+1),active_corner(T+1))
    cb={}
    above={}
    corner_front_checks=0
    for t in range(1,T+1):
        cb[t]=c.step()
        C={p for e in cb[t] for p in e}
        lim=3*(t-1)//2
        assert max(y-x for x,y in C)==lim
        r=t//2
        if r:
            section={2*r+(t%2)-y: next(iter(c.adj[x,y]))
                    for x,y in C if y-x==lim and x+y>0 and len(c.adj[x,y])==1}
            assert set(section)==ballot(r),(t,sorted(section),sorted(ballot(r)))
            corner_front_checks+=len(section)
            if t%2==0:
                for j,u in section.items():
                    if r==1: d=(0,1)
                    else:
                        p=ballot(r-1)
                        assert (j in p) != (j-1 in p)
                        d=(0,1) if j in p else (-1,0)
                    v=(2-r-j,2*r-j)
                    assert u==(v[0]-d[0],v[1]-d[1])
                above[r]=section

    # Exact ballot/reflection comparison not dependent on the simulation.
    p={0}
    ballot_checks=0
    for r in range(1,121):
        if r>1:
            p={j for j in (p ^ {i+1 for i in p}) if 2*j<=r+1}
        actual={j for j in range((r+1)//2+1)
                if (pc(r-1,j)+pc(r-1,j-3))%2}
        assert p==actual==ballot(r)
        ballot_checks+=(r+1)//2+1
    for k in range(3,18):
        h=2**k
        r=(h+2)//3
        b=ballot(r)
        p=ballot(r-1)
        dup=sum(j+2 in p and j+1 not in p for j in p)
        assert b and (k%2 or dup==0)
        assert (len(b) if k%2 else 4*len(b)-2*dup)==formula(k)

    # Compare all added edge sets, not only counts.
    g=Local(seed,narrow)
    pairs={N:contact(N) for N in Ns}
    N_idx=0
    verified_edges=0
    H1_offtips=0
    total_front_cells=0
    periods=0
    print("N | last equal offset | first deficit | right frontier tips | duplicates or removals")
    for stage in range(1,max(Ns)+contact(max(Ns))+1):
        born=seed if stage==1 else g.step()
        if stage in Ns:
            h=stage//2
            right,left=(2*h,h),(h,2*h)
            assert g.adj[right]=={(2*h-1,h)}
            assert g.adj[left]=={(h,2*h-1)}
            assert all(max(sum(u),sum(v))<=3*h and sum(u)+sum(v)<6*h
                       for u,v in g.edges)
            for level in (3*h-1,3*h):
                assert all((x,level-x) in g.adj
                    for x in range(level+1) if narrow((x,level-x)))
            for v,ns in g.adj.items():
                if len(ns)==1 and narrow(v) and v not in (right,left):
                    H1_offtips+=1
                    u,=ns
                    assert all(cross(edge(v,w)) in g.edges for w in proposed(u,v))
        if stage>=2:
            q=stage//2
            if stage%2:
                H=3*q+2
                lo=q+1
                J=q
                support={i for i in range(J+1) if (i & ~J)==0}
                assert {(x-lo) for e in born for x,y in e if x+y==H}==support
            else:
                H=3*q
                support={i for i in range(q) if (i & ~(q-1))==0}
                candidates={edge((q+i,2*q-1-i),w) for i in support
                        for w in ((q+i+1,2*q-1-i),(q+i,2*q-i))}
                assert {e for e in born if max(map(sum,e))==H}==candidates
                total_front_cells+=len(candidates)
        if N_idx<len(Ns):
            N=Ns[N_idx]
            h=N//2
            t=stage-N
            r=(h+2)//3
            if 1<=t<=pairs[N]:
                A={translate(e,h) for e in cb[t]}
                B={reflect(e) for e in A}
                if t<pairs[N]:
                    assert not A&B
                    assert born==A|B,(N,t)
                    verified_edges+=len(born)
                    periods+=1
                else:
                    k=h.bit_length()-1
                    E=above[r]
                    D=set()
                    for j,u in E.items():
                        p=(2-r-j,2*r-j)
                        d={(0,1):((1,1),(-1,1)),(-1,0):((-1,-1),(-1,1))}
                        for w in d[(p[0]-u[0],p[1]-u[1])]:
                            e=translate(edge(p,(p[0]+w[0],p[1]+w[1])),h)
                            assert e in A
                            D.add(e)
                    if h%3==2:
                        X={translate(edge((2-r-j,2*r-j),(1-r-j,2*r-j+1)),h)
                           for j in E}
                        assert A&B==X and born==A|B
                        misc=f"{len(X)} duplicate seam diagonals"
                    else:
                        M={reflect(e) for e in D}
                        assert born==(A-D)|(B-M)
                        assert not (A-D)&(B-M)
                        misc=f"{len(D)} + {len(M)} removed choices"
                    assert 2*len(A)-len(born)==formula(k)
                    print(f"{N:4d} | {t-1:4d} | {formula(k):4d} | {len(E):4d} | {misc}")
                    N_idx+=1
    assert N_idx==len(Ns)
    print(f"independent literal edge-set oracle: {127+64} transitions")
    print(f"heading walk DP: {path_states} exact states; {ballot_checks} independent ballot cells")
    print(f"corner: {T} stages, {corner_front_checks} exposed inward-front labels")
    print(f"narrow: {stage} stages, {H1_offtips} nonextreme dyadic trapped tips and "
          f"{total_front_cells} maximal axial edges checked")
    print(f"separated birth-set replay: {periods} layers, {verified_edges} exact edges")
    print("Finite replay only; the all-scale contact and scalar reduction proofs are on paper.")
if __name__=="__main__":
    tests()
