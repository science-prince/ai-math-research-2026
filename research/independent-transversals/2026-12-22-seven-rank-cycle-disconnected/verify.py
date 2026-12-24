"""Exact replay for the seven-label rank-six cycle / disconnected branches."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

N = 7
cycles = tuple((j, (j+1)%N) for j in range(N))
L = tuple(range(N))
bit = lambda i: 1<<i
all_labels = (1<<N)-1
edge_bits = tuple(bit(i)|bit(j) for i,j in cycles)
pair_masks = tuple(bit(i)|bit(j) for i,j in combinations(L,2))
match = {
    k: tuple(S for S in combinations(L,k)
             if all(not (edge_bits[i]&edge_bits[j]) for i,j in combinations(S,2)))
    for k in (2,3)
}
w_mask = []
r_mask = []
q_mask = []
marked = 0
for m in range(1<<N):
    E = tuple(edge_bits[i] for i in L if m&bit(i))
    del1 = sum(all(e&bit(i) for e in E) for i in L)
    del2 = sum(all(e&B for e in E) for B in pair_masks)
    p,q = (sum(all(m&bit(i) for i in S) for S in match[k]) for k in (2,3))
    Q = 8*del1-del2
    R = 35-30*len(E)+21*p-8*q
    W = tuple(i for i in L if m&bit(i) and m&bit((i+1)%N))
    if not W:
        assert Q == R
    for i in W:
        A,B,C,D,E = (int(bool(m&bit((i+j)%N))) for j in (2,6,3,4,5))
        rhs2 = 52-21*(A+B)+4*A*B-30*(C+D+E)
        assert 2*(Q-R) >= len(W)*rhs2
        marked += 1
    w_mask.append(len(W))
    r_mask.append(Q-R)
    q_mask.append(Q)
assert marked == 224

def pulse(xs,scale=1):
    """16 E R, scaled by scale^3 for masses xi/scale."""
    p = sum(xs[i]*xs[j] for i,j in match[2])
    q = sum(xs[i]*xs[j]*xs[k] for i,j,k in match[3])
    return 560*scale**3 -120*sum(xs)*scale**2 +21*p*scale -2*q

def fence_vectors(k):
    for i in range(2*k+1):
        yield from _extend((i,),k)

def _extend(xs, k):
    if len(xs)==N:
        if xs[0]+xs[-1] <= 2*k:
            yield xs
        return
    for j in range(2*k-xs[-1]+1):
        yield from _extend(xs+(j,),k)

poly_count = max_checks = 0
for d in (1,2,3,4,5):
    for x in fence_vectors(d):
        p = pulse(x,d)
        assert p >= 36*(7*d-sum(x))*d*d
        assert (p==0)==(x==(d,)*7)
        poly_count += 1
        if d<=3:
            y=list(x)
            for i in L:
                before=pulse(y,d)
                k = 2*d-max(y[(i-1)%N], y[(i+1)%N])
                inc=k-y[i]
                assert inc>=0
                y[i]=k
                assert pulse(y,d)<=before-36*inc*d*d
            assert any(y[i]+y[(i+1)%N]==2*d for i in L)
            assert all(y[i]+max(y[(i-1)%N],y[(i+1)%N])==2*d for i in L)
            assert pulse(y,d)>=42*(7*d-sum(y))*d*d
            max_checks+=1

def shapes(rem, lo=1):
    if rem<=0:
        if rem==0:
            yield ()
        return
    for m in range(lo,min(4,rem)+1):
        for r in shapes(rem-m,m):
            yield (m,*r)

a=(F(0),F(4),F(15,4),F(10,3),F(11,4))
corner_count=0
corner_min={}
for shape in shapes(7):
    z=[]
    for r in product(*(sorted({F(m,2),F(m*m,2)}) for m in shape)):
        value=sum(a[m]*u for m,u in zip(shape,r))-sum(p*q for p,q in combinations(r,2))
        assert value>=1
        z.append(value)
    corner_count+=len(z)
    corner_min[shape]=min(z)
assert len(corner_min)==11 and corner_count==43 and min(corner_min.values())==1

rng=Random(20261222)
def make(d, groups, seed_cycle=False):
    w=2*d
    graph=[0]*(N*w)
    deg=[0]*(N*w)
    def edge(u,v):
        if (graph[u]>>v)&1 or deg[u]>=d or deg[v]>=d:
            return
        graph[u]|=bit(v)
        graph[v]|=bit(u)
        deg[u]+=1
        deg[v]+=1
    feasible=set()
    for group in groups:
        if seed_cycle and len(group)>=3:
            for i,j in zip(group, group[1:]+group[:1]):
                edge(w*i,w*j)
        feasible.update(tuple(sorted(pair)) for pair in combinations(group,2))
    pool=[(w*i+p,w*j+q) for i,j in feasible for p,q in product(range(w),repeat=2)]
    rng.shuffle(pool)
    for u,v in pool[:rng.randrange(1,len(pool)+1)]:
        edge(u,v)
    return graph
def cycle_fixture(d, mode):
    w=2*d
    G=[0]*(w*N)
    def add(i,j,x,y):
        u=i*w+x; v=j*w+y
        G[u]|=bit(v); G[v]|=bit(u)
    if mode=="split":
        for i,j in cycles:
            for x,y in product(range(d),range(d,w)):
                add(i,j,x,y)
    elif mode=="track":
        for i,j in cycles:
            for x in range(w):
                for s in range(d//2):
                    add(i,j,x,(x+s)%w)
    else:
        pool=[(i,j,x,y) for (i,j),x,y in product(cycles,range(w),range(w))]
        rng.shuffle(pool)
        for i,j,x,y in pool[:rng.randrange(1,len(pool)+1)]:
            if G[i*w+x].bit_count()<d and G[j*w+y].bit_count()<d:
                add(i,j,x,y)
    return G
def count_ranks(G,d):
    w=2*d
    def rec(groups, blocker):
        if not groups:
            return 1
        group,*rest=groups
        ans=0
        allowed=((1<<w)-1)&~(blocker>>(w*group))
        while allowed:
            b=allowed&-allowed
            allowed-=b
            ans+=rec(rest,blocker|G[w*group+b.bit_length()-1])
        return ans
    return tuple(sum(rec(Q,0) for Q in combinations(L,k)) for k in (5,6))
def statistics(G,d):
    w=2*d
    assert all(x.bit_count()<=d for x in G)
    deg = sum(x.bit_count() for x in G)
    U=F(2*N*d*d-deg,d*d)
    setparts=tuple(((1<<w)-1)<<(w*i) for i in L)
    W=sum(sum(x*y for x,y in combinations(((g&P).bit_count() for P in setparts),2))
          for g in G)
    return U,F(W,d**3)
count_test=count_connected4=count_eq=0
for d,mode in [*( (d,"split") for d in (1,2,3)),(2,"track"),
                *((1+i%3,"random") for i in range(36))]:
    G=cycle_fixture(d,mode)
    A5,A6=count_ranks(G,d)
    U,W=statistics(G,d)
    S=F(4*A6-d*A5,4*d**6)
    assert S>=9*U+W
    if mode=="split":
        assert S==0
    if mode=="track":
        assert all(G[2*d*i]&bit(2*d*(i+1)) for i in range(3))
        assert U==0 and W>0
    count_eq+=S==0
    # Independent full-draw moment calculation on each d=1,2 cyclic control.
    if d<=2:
        ns=nr=nw=0
        w=2*d
        for x in product(range(w),repeat=N):
            vs=tuple(w*i+x[i] for i in L)
            m=sum(bit(i) for i,j in cycles if G[vs[i]]&bit(vs[j]))
            ns+=q_mask[m]; nr+=r_mask[m]; nw+=w_mask[m]
        assert 8*F(ns,w**7)==S
        assert nr>=nw
        assert 8*F(nw,w**7)==W
        count_connected4+=mode=="track"
    count_test+=1
assert count_connected4==1

disc_count=0
for Gs in (
    [(0,1,2,3,4,5),(6,)], [(0,1,2,3,4),(5,6)],[(0,1,2,3,4),(5,),(6,)],
    [(0,1,2,3),(4,5,6)],[(0,1,2),(3,4,5),(6,)],[(0,1),(2,3),(4,5,6)],
):
    for d in (2,3):
        for _ in range(3):
            G=make(d,Gs,seed_cycle=True)
            A5,A6=count_ranks(G,d)
            assert 4*A6>d*A5
            disc_count+=1

chords=0
for d in range(6,61,2):
    G=cycle_fixture(d,"track")
    w=2*d
    u0,u1,u3,u4=(i*w for i in (0,1,3,4))
    for i,j in ((u0,u1),(u3,u4)):
        assert G[i]&bit(j) and G[j]&bit(i)
        G[i]^=bit(j); G[j]^=bit(i)
    U0,W0=statistics(G,d)
    assert U0==F(4,d*d) and W0==F(7,2)-F(2,d*d)
    for i,j in ((u0,u3),(u1,u4)):
        assert not G[i]&bit(j) and not G[j]&bit(i)
        G[i]|=bit(j); G[j]|=bit(i)
    assert all(row.bit_count()==d for row in G)
    beta=F(2,d*d)
    assert W0-42*beta>0
    chords+=1

print("seven-cycle masks",len(q_mask),"marked wedges",marked)
print("matching polytope feasible grid points",poly_count,"lift-to-maximal controls",max_checks)
print("disconnected rational box shapes",len(corner_min),"distinct corners",corner_count,
      "minimum",min(corner_min.values()))
print("literal cycle controls",count_test,"equality fixtures",count_eq,
      "with explicitly certified rainbow four-path",count_connected4)
print("literal disconnected graph controls",disc_count,"strict")
print("saturated chord perturbation formula controls",chords,"strict")

