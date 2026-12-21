from itertools import combinations, product
from math import comb
from random import Random
from collections import Counter
rng = Random(58312076)

def cyclecoeff(n,k,d=1):
    if n==0: return int(k==0)
    return 2*n*comb(2*n-k,k)//(2*n-k)*d**k if 0<=k<=n else 0

def arm_cycles(sizes,d):
    es=set(); at=0
    for t in sizes:
        if t==1:
            at+=1
            continue
        for i in range(t):
            u=at+i; v=at+(i+1)%t
            for a in range(d):
                for b in range(d,2*d):
                    es.add(tuple(sorted((2*d*u+a,2*d*v+b))))
        at+=t
    return es

def matching_graphs(V):
    if not V:
        yield frozenset()
        return
    z,*R=V
    yield from matching_graphs(R)
    for y in R:
        if z//2==y//2: continue
        for es in matching_graphs([v for v in R if v!=y]):
            yield es|{(z,y)}

def switch(n,d,es,steps):
    A=sorted(es); E=set(es); m=2*d
    for _ in range(steps):
        p,q=rng.sample(range(len(A)),2)
        a,b=A[p];c,w=A[q]
        if rng.randrange(2): a,b=b,a
        if rng.randrange(2): c,w=w,c
        if len({a,b,c,w})<4 or a//m==w//m or c//m==b//m: continue
        x=tuple(sorted((a,w))); y=tuple(sorted((c,b)))
        if x in E or y in E: continue
        E.remove(A[p]); E.remove(A[q]); A[p]=x;A[q]=y;E.add(x);E.add(y)
    return E

def generated(n,d):
    E=set(); deg=[0]*(2*d*n)
    cand=list(combinations(range(2*d*n),2))
    rng.shuffle(cand)
    take=rng.randrange(1,11)
    for v,w in cand:
        if deg[v]<d and deg[w]<d and rng.randrange(11)<take:
            E.add((v,w)); deg[v]+=1;deg[w]+=1
    return E

from fractions import Fraction as F

def fixtures_n5():
    tags=[{1,2},{2,4},{4,3},{3,1}]
    E=set()
    for i,j in combinations(range(5),2):
        A=[i*4+a for a in range(4) if (j-i)%5 in tags[a]]
        B=[j*4+b for b in range(4) if (i-j)%5 in tags[b]]
        E.update(zip(A,B))
    return E

def pair_patterns():
    arcs=list(combinations(range(4),2))
    checked=0; strictly=0
    for mask in range(64):
        E={e for i,e in enumerate(arcs) if mask>>i&1}
        cnt=len(E)
        w=t=0
        for S in combinations(range(4),3):
            e=sum(ij in E for ij in combinations(S,2));w+=comb(e,2);t+=e==3
        m=sum(len(set(e+f))==4 for e,f in combinations(E,2))
        val=int(cnt==0)-1+cnt-w+t
        assert val<=m
        checked+=1;strictly+=val<m
    return checked,strictly

record=Counter()
def check(n,d,E):
    m=2*d; N=m*n
    adj=[0]*N; eij=[[0]*n for j in range(n)];degree=[0]*N
    for v,w in E:
        degree[v]+=1;degree[w]+=1
        if v//m==w//m: continue
        adj[v]|=1<<w;adj[w]|=1<<v;eij[v//m][w//m]+=1;eij[w//m][v//m]+=1
    assert max(degree)<=d
    nr=[z.bit_count() for z in adj]
    D=m*n*d-sum(nr)
    U=F(D,d**2)
    H=sum(max(F(eij[i][j],d**2)-1,0)*F(eij[i][j],d**2) for i,j in combinations(range(n),2))
    maski=[((1<<m)-1)<<(i*m) for i in range(n)]
    W=sum(sum(x*y for x,y in combinations([(z&g).bit_count() for g in maski],2)) for z in adj)
    T=sum(((adj[a]&adj[b])>>(b+1)).bit_count() for a,b in E if adj[a]>>b&1)
    P=0; es=[sum(x) for x in eij]
    for i,j,k,l in combinations(range(n),4):
        P+=eij[i][j]*eij[k][l]+eij[i][k]*eij[j][l]+eij[i][l]*eij[j][k]
    eps=sum(es)//2
    gapP=(eps*eps-sum(x*x for x in es)+sum(eij[i][j]**2 for i,j in combinations(range(n),2)))//2
    assert gapP==P
    P0=n*(n-3)*d**4//2
    assert P-P0<=d**4*(H/2+((2-F(n+1,4)-F(eps,4*d*d))*U))
    A=[0]*(n+1);R=0
    def rec(i,k,b):
        if i==n:
            A[k]+=1
            return
        rec(i+1,k,b)
        if k>=5:return
        picks=maski[i]&~b
        while picks:
            z=picks&-picks;picks^=z
            v=z.bit_length()-1
            rec(i+1,k+1,b|adj[v])
    rec(0,0,0)
    S=5*A[5]-d*(2*n-12)*A[4]
    C=(n-3)*(2*n-7); base=2*n*C*d**5; B4=cyclecoeff(n,4,d)
    assert A[4]-B4<=(n-2)*(n-3)*d**2*D+2*d*(n-3)*(W-T)+(P-P0)
    if n>=7:
        lower=d**3*D*(F((n-3)*(4*n*n-30*n+47),3)-4)+2*(n-3)*(2*n-11)*d**2*W+2*(2*n-8)*d**5*H
        assert S>=base+lower
    if n==6:
        lower=d**5*U*(22+F(3,2)*U)+(12-U)*d**2*W+8*d**5*H
        assert S>=base+lower
        record['n6 U above 12/7']+=U>F(12,7)
    lhs=(2*n-5)*5*A[5]-(2*n-8)*(2*n-9)*d*A[4]
    if n>=6:
        assert lhs>=0
        assert (lhs==0)==(D==0 and W==0 and H==0)
        record['n6_9 total']+=1;record['strict quartic ratio']+=lhs>0
        record['heavy interface cases']+=H>0
        record['literal independent quartets']+=A[4]
    if n==5:
        assert A==[1,20,140,420,525,214] and D==0 and W==20 and H==0
        assert S==3170
        method=base+3*d**2*W
        assert method==2160 and 12*d*A[4]==2520*(2*n-5)
        print('five-part proof-gap fixture',A,'actual slack',S,'bound',method,'needed',2520)

print('literal 4-choice patterns, strict',pair_patterns())
check(5,2,fixtures_n5())
for n in range(6,10):
    for d in range(1,4):
        layouts=[(n,),(2,)*(n//2)+((1,) if n%2 else ()),(3,n-3), (4,n-4)]
        for sz in layouts:
            G=arm_cycles(sz,d)
            check(n,d,G)
            check(n,d,G-{min(G)})
        C=arm_cycles((n,),d)
        for _ in range(18):
            check(n,d,generated(n,d))
            check(n,d,switch(n,d,C,rng.randrange(1,20)))
for k,v in sorted(record.items()): print(k,v)
