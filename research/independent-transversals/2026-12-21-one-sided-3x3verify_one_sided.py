from fractions import Fraction as F
from itertools import product
from random import Random
R = Random(290517)
def graph(d, mode):
    w=2*d
    if mode=='C6':
        target=[[i if k<d else (i-1)%3 for k in range(w)] for i in range(3)]
        edges=[[(target[i][k],y) for y in range((0 if target[i][k]==i else d), (d if target[i][k]==i else w))] for i in range(3) for k in range(w)]
        return target,edges
    if mode=='saturated':
        pool=[j for j in range(3) for _ in range(w)]
        R.shuffle(pool)
    elif mode=='overloaded':
        pool=R.choices(range(3), weights=[7,2,1], k=3*w)
    elif mode=='two-overloads':
        pool=R.choices(range(3), weights=[5,5,1], k=3*w)
    else:
        pool=R.choices(range(3), k=3*w)
    target=[pool[w*i:w*(i+1)] for i in range(3)]
    load=[[0]*w for _ in range(3)]
    if mode=='saturated':
        rank=[0]*3
        edges=[]
        for j in pool:
            k=rank[j]
            rank[j]+=1
            edges.append([(j,(k+r)%w) for r in range(d)])
        return target,edges
    edges=[[] for _ in pool]
    left=list(range(3*w)); R.shuffle(left)
    for k in left:
        j=pool[k]; seq=list(range(w)); R.shuffle(seq)
        for y in seq:
            if len(edges[k])==d: break
            if load[j][y]<d and R.randrange(4):
                edges[k].append((j,y)); load[j][y]+=1
    return target,edges

def check(d, mode, brute):
    w=2*d
    A,E=graph(d,mode)
    C=[[F(A[i].count(j),w) for j in range(3)] for i in range(3)]
    Rv=[[[0]*w for _ in range(3)] for _ in range(3)]
    for k,row in enumerate(E):
        assert len(row)<=d and len(set(row))==len(row)
        for j,y in row:
            assert j==A[k//w][k%w]
            Rv[k//w][j][y]+=1
    assert max(sum(Rv[i][j][y] for i in range(3)) for j in range(3) for y in range(w)) <= d
    q=[sum(C[i][j] for i in range(3)) for j in range(3)]
    V=[[[C[i][j]-F(Rv[i][j][y],d) for y in range(w)] for j in range(3)] for i in range(3)]
    T=[[sum(V[i][j])/w for j in range(3)] for i in range(3)]
    assert min(sum(T,[]))>=0
    ex, N=F(0),0
    for y in product(range(w),repeat=3):
        a=[2*d-sum(Rv[i][j][y[j]] for j in range(3)) for i in range(3)]
        assert min(a)>=0
        N+=a[0]*a[1]*a[2]
    assert N>=2*d**6
    if mode=='saturated':
        assert all(qj==1 for qj in q)
        assert N>=d**6*(2+sum(min(C[i][j] for i in range(3)) for j in range(3)))
    if mode=='C6':
        assert N==2*d**6
    if brute:
        B=0
        S=list(map(set,E))
        for x in product(range(w),repeat=3):
            for y in product(range(w),repeat=3):
                B+=all((j,y[j]) not in S[i*w+x[i]] for i in range(3) for j in range(3))
        assert B==N
    cols=[]
    for j in range(3):
        total=F(0)
        for a,b,c in zip(*(V[i][j] for i in range(3))):
            total+=a*b+a*c+b*c+a*b*c
            assert a*b+a*c+b*c+a*b*c>=-q[j]**2/4
        cols.append(total/w)
    slack=sum(sum(row) for row in T)
    samepair=F(0)
    mixed_other=F(0)
    for i,k,h in [(0,1,2),(0,2,1),(1,2,0)]:
        for j in range(3):
            pair=sum(a*b for a,b in zip(V[i][j],V[k][j]))/w
            assert pair >= -C[i][j]*C[k][j]
            for l in range(3):
                if l!=j:
                    samepair+=pair*T[h][l]
                    mixed_other+=T[i][j]*T[k][l]
    for j,k,l in product(range(3),repeat=3):
        if len({j,k,l})==3:
            mixed_other+=T[0][j]*T[1][k]*T[2][l]
    assert 1+sum(cols)+slack+samepair+mixed_other==F(N,8*d**6)
    return sum(qj>1 for qj in q)

dist={}
for d in range(1,6):
    check(d,'C6',d<=3)
for mode in ('saturated','overloaded','two-overloads','generic'):
    dist[mode]=[0,0,0]
    for k in range(80):
        d=2+k%4
        dist[mode][check(d,mode,k<5 and d<=3)]+=1
assert sum(x[1] for x in dist.values()) and sum(x[2] for x in dist.values())
print('PASS: 320 exact general/saturated tests and 5 tight cycles; 15 direct whole-graph comparisons.')
print('Counts by number of overloaded columns:',dist)
