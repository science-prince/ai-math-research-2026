from fractions import Fraction as F
from itertools import product
from math import prod
import random
R=random.Random(20270101)
delta=F(1,112); q=F(21,200); a=F(221,224); b=F(71,60)
L=delta*(10+45*delta+36*delta**2)
gamma=delta*(9+6*delta)
assert L<q*(1-q)
assert (1+q/(2*(1-q)))/(1-q)<b
gain=F(4,3)*(a-b*gamma)-b
assert gain>F(1,256)
print("PASS exact constants: L =",L,"gain =",gain)

def blocks(n,s):
    k=n//3
    assert k>=n%3
    x=[(s+i)%n for i in range(n)]
    out=[]
    for j in range(k):
        size=3+int(j<n%3)
        out.append(tuple(x[:size]));x=x[size:]
    assert not x and all(len(J) in (3,4) for J in out)
    return out

def gtot(bs,r):
    return 2*sum(r[i] for J in bs for i in J[:-1])

for n in range(6,133):
    r=[delta*F(R.randrange(17),16) for _ in range(n)]
    gs=[gtot(blocks(n,s),r) for s in range(n)]
    assert max(gs)>=sum(gs)/n>=F(4,3)*sum(r)
print("PASS weighted cyclic coverage: 127 sizes")

def edge(i,u,j,v):
    return tuple(sorted(((i,u),(j,v))))

def ring(n):
    return {edge(i,u,(i+1)%n,v) for i in range(n) for u in (0,1) for v in (2,3)}

def fixture(n,t):
    rg=ring(n)
    i=R.randrange(n); j=(i+R.randrange(2,n-1))%n
    D=set();A=set()
    if t%5:
        D={edge(i,0,(i+1)%n,2),edge(j,0,(j+1)%n,2)}
        if t%3:
            A={edge(i,0,j,0),edge((i+1)%n,2,(j+1)%n,2)}
    if t%5>=2:
        k=R.randrange(n)
        D.add(edge(k,1,(k+1)%n,3))
    if t%5==4:
        k=R.randrange(n)
        D.update(edge(k,u,(k+1)%n,v) for u in (0,1) for v in (2,3))
    return rg,D,A

def states(J,H,r,nu,D,n,W):
    others=(H,)*len(J)
    yield (others,None,F(1))
    for i in J[:-1]:
        if not nu[i]: continue
        place=J.index(i)
        h=list(others); h[place+(H==0)]=1-H
        yield (tuple(h),i,r[i]/nu[i])

def masks(J,H,r,nu,D,n,w):
    X={}; mi={(i,j):F(0) for i in J for j in range(4)}
    de=mi.copy()
    dmass=F(0)
    for K,i,c in states(J,H,r,nu,D,n,sum(w)//2):
        for v in product(range(4),repeat=len(J)):
            if tuple(j//2 for j in v)!=K: continue
            if i is not None:
                p=J.index(i)
                if edge(i,v[p],(i+1)%n,v[p+1]) not in D: continue
            assert v not in X
            X[v]=c
            weight=c*prod(w[j] for j in v)
            for t,j in enumerate(v):
                mi[J[t],j]+=weight/w[j]
                if i is not None: de[J[t],j]+=weight/w[j]
            if i is not None: dmass+=weight
    assert dmass==sum(r[i] for i in J[:-1])
    assert max(de.values())<=1+dmass and max(mi.values())<=2+dmass
    return X,mi,de,dmass

cases=0; complete=0; outside=0
for n in (6,7,8,9):
  for t in range(14):
    W=112;w=[F(1,W),F(W-1,W)]*2
    rg,D,A=fixture(n,t); graph=(rg-D)|A
    loads={(i,j):F(0) for i in range(n) for j in range(4)}
    al=loads.copy()
    for e in graph:
        (i,u),(j,v)=e
        loads[i,u]+=w[v];loads[j,v]+=w[u]
        if e in A: al[i,u]+=w[v];al[j,v]+=w[u]
    assert max(loads.values())<=1 and max(al.values())<=delta
    outside+=bool(A)
    nu=[sum(w[u]*w[v] for u in (0,1) for v in (2,3) if edge(i,u,(i+1)%n,v) in D) for i in range(n)]
    r=[min(delta,nv) for nv in nu];total=sum(r)
    bs=max((blocks(n,s) for s in range(n)),key=lambda x:gtot(x,r))
    owner={i:k for k,J in enumerate(bs) for i in J}
    Ms=[]
    for H in (0,1):
        Ls=[masks(J,H,r,nu,D,n,w) for J in bs]; Ms.append([z[0] for z in Ls])
        Lj=[F(0) for J in bs];allcost=F(0);R_H=F(0)
        for (i,u),(j,v) in A:
            I,J=owner[i],owner[j]
            if u//2==H and v//2==H: R_H+=w[u]*w[v]
            if I!=J:
                cost=Ls[I][1][i,u]*Ls[J][1][j,v]*w[u]*w[v]
                Lj[I]+=cost;Lj[J]+=cost; allcost+=cost
            else:
                cost=sum(c*prod(w[x] for x in val) for val,c in Ls[I][0].items() if val[bs[I].index(i)]==u and val[bs[I].index(j)]==v)
                Lj[I]+=cost;allcost+=cost
        gg=sum(z[3] for z in Ls)
        assert max(Lj)<=L
        assert allcost<=R_H+gamma*gg

    # Exhaustive original graph and weighted block-family counts, with independent exact weights.
    Q=F(0);Z=[F(0),F(0)]
    if n<=8 or t in (0,1):
        Wnum=[1,W-1]*2
        T=0; Znum=[F(0),F(0)]
        for vals in product(range(4),repeat=n):
            if any(vals[i]==u and vals[j]==v for (i,u),(j,v) in graph): continue
            f=prod(Wnum[u] for u in vals);T+=f
            c=[prod(M.get(tuple(vals[i] for i in J),0) for M,J in zip(Hmask,bs)) for Hmask in Ms]
            assert sum(c)<=1
            Znum[0]+=f*c[0];Znum[1]+=f*c[1]
        Q=F(T,W**n);Z=[v/W**n for v in Znum]
        assert Q>=sum(Z)>=2+gain*total
        complete+=1
    cases+=1
print("PASS exact block marginals, local/global cost budgets:",cases,"graphs;",outside,"with added conflicts")
print("PASS exact exhaustive graph counts and disjoint block-state integrals:",complete,"graphs")
