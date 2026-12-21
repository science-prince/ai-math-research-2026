from itertools import product
from random import Random
from fractions import Fraction as Q

def graph(d,rng):
    m=2*d;n=3*m
    ds=[rng.randrange(3) for _ in range(2*m)]
    while max(ds.count(j) for j in range(3))>m:
        ds=[rng.randrange(3) for _ in range(2*m)]
    groups=[[v for v,j in enumerate(ds) if j==k] for k in range(3)]
    tail=list(range(2*m,n));rng.shuffle(tail)
    for g in groups:
        k=m-len(g);g.extend(tail[:k]);tail=tail[k:];rng.shuffle(g)
    E={(v,j*m+(i+h)%m) for j,g in enumerate(groups) for i,v in enumerate(g) for h in range(d)}
    for _ in range(75*d):
        a,b=rng.sample(sorted(E),2);x,y=a;u,v=b
        if x==u or y==v or (x,v) in E or (u,y) in E:continue
        if x<2*m and ds[x]!=v//m or u<2*m and ds[u]!=y//m:continue
        E.remove(a);E.remove(b);E.add((x,v));E.add((u,y))
    return E

def audit(E,d,direct):
    m=2*d;n=3*m;L=[set() for _ in range(n)];R=[set() for _ in range(n)]
    for u,v in E:L[u].add(v);R[v].add(u)
    assert all(len(A)<=d for A in L+R)
    assert all(len(A)==d and len({v//m for v in A})==1 for A in L[:2*m])
    C=[{i for i in range(j*m,(j+1)*m)} for j in range(3)]
    def count(F):
        N=0
        for r in product(*(sorted(c) for c in C)):
            D=F[r[0]]|F[r[1]]|F[r[2]]
            p=1
            for s in C:p*=m-len(D&s)
            N+=p
        return N
    actual=count(R)
    V=[[tuple([len(A&C[0]),len(A&C[1]),d-len(A&C[0])-len(A&C[1])]) for A in R[j*m:(j+1)*m]] for j in range(3)]
    fake=0
    for x,y,z in product(*V):
        fake+=(m-x[0]-y[0]-z[0])*(m-x[1]-y[1]-z[1])*(m-x[2]-y[2]-z[2])
    assert actual>=fake>=2*d**6
    rho=Q()
    for B in V:
        a=sum(Q(x[0],m*d) for x in B);b=sum(Q(x[1],m*d) for x in B)
        val=Q()
        for i,j,k in B:
            u=Q(i,d)-a;v=Q(j,d)-b
            val+=(u*u+v*v+u*v-u*v*(u+v))/m
        assert val<=Q(1,4);rho+=val
    assert Q(fake,8*d**6)==1-rho
    if direct:assert count(L)==actual
    return actual,any(len({v//m for v in A})>1 for A in L[2*m:]),any(len({v//m for v in A})>1 for A in R)

rng=Random(1721);both=thinned=alt=0
for d in range(2,7):
    for test in range(15):
        E=graph(d,rng)
        if test%2:
            E={e for e in sorted(E) if e[0]<4*d or rng.randrange(4)}
            thinned+=1
        _,left,right=audit(E,d,test<4);alt+=test<4;both+=left and right
for d in range(1,6):
    E={(j*2*d+h,k*2*d+t) for j in range(3) for k in range(3) if k in (j,(j+1)%3)
       for h in (range(d) if k==j else range(d,2*d))
       for t in (range(d) if k==j else range(d,2*d))}
    assert audit(E,d,True)[0]==2*d**6
assert both>0
print("75 random graphs",thinned,"thinned only outside saturated rows",both,"bilaterally mixed",alt,"alternate-order replays; 5 additional tight cycles")
