from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

pairs=list(combinations(range(4),2))
opp=[(0,5),(1,4),(2,3)]
wed=[(i,j,k,6-i-j-k) for i in range(4) for j,k in pairs if i not in (j,k)]

def pattern(mask):
    b=[(mask>>i)&1 for i in range(6)]
    e=lambda i,j: b[pairs.index(tuple(sorted((i,j))))]
    K=sum(b)
    D=sum(b[i]*b[j] for i,j in opp)
    L=[0,0,0]
    for i,j,k,l in wed:
        if e(i,j)*e(i,k): L[e(j,l)+e(k,l)]+=1
    w=sum(L)
    assert 4*max(0,K-1)-4*D-w-L[0]+L[2]>=0
    return K,D,w,L[0]-L[2]
pat=list(map(pattern,range(64)))

def verify(d,G):
    m=2*d
    G={tuple(sorted(edge)) for edge in G}
    e=lambda v,w: int(tuple(sorted((v,w))) in G)
    r={(i,j,x):Q(sum(e((i,x),(j,y)) for y in range(m)),m)
       for i in range(4) for j in range(4) if i!=j for x in range(m)}
    A=lambda F: sum(map(F,range(m)),Q(0))/m
    assert all(sum(r[i,j,x] for j in range(4) if i!=j)<=Q(1,2)
               for i in range(4) for x in range(m))
    p={(i,j):A(lambda x:r[i,j,x]) for i,j in pairs}
    r2=sum(A(lambda x:r[i,j,x]**2) for i in range(4) for j in range(4) if i!=j)
    T=sum(p.values())
    E=T/2+2*sum(z*z for z in p.values())-r2
    D=sum(p[pairs[i]]*p[pairs[j]] for i,j in opp)
    W=sum(A(lambda x:r[i,j,x]*r[i,k,x]) for i,j,k,l in wed)
    R=Q(0)
    for i,j,k,l in wed:
        for x,y,z in product(range(m),repeat=3):
            if e((i,x),(j,y))*e((i,x),(k,z)):
                R+=(r[j,i,y]+r[k,i,z])/m**3
    assert E>=W-R
    abst=conf=ds=ws=ls=0
    for t in product(range(m),repeat=4):
        mask=sum(e((i,t[i]),(j,t[j]))<<k for k,(i,j) in enumerate(pairs))
        abst+=mask==0
        K,dis,w,ld=pat[mask]
        conf+=K
        ds+=dis
        ws+=w
        ls+=ld
    Z=Q(abst,m**4)
    assert (Q(conf,m**4),Q(ds,m**4),Q(ws,m**4))==(T,D,W)
    assert Q(ls,m**4)>=R
    t=1-T
    assert Z>=1-T+D+W/2-E/4
    assert Z>=Q(1,8)+t*(Q(5,8)-t/2)
    return Z

def d1_matchings():
    U={(i,a) for i in range(4) for a in range(2)}
    def rec(U):
        if not U:
            yield ()
        else:
            v=min(U); W=U-{v}
            yield from rec(W)
            for w in W:
                if v[0]!=w[0]:
                    for s in rec(W-{w}): yield ((v,w),)+s
    return rec(U)

samples=0; minimum=Q(1)
for G in d1_matchings():
    minimum=min(minimum,verify(1,G)); samples+=1
assert minimum==Q(1,8)
print('64 patterns; d=1 all matchings:',samples,'minimum probability',minimum)

rng=Random(1211)
checks=0
for d in (2,3,4):
    v=[(i,x) for i in range(4) for x in range(2*d)]
    E=[(a,b) for a,b in combinations(v,2) if a[0]!=b[0]]
    for n in range(200):
        rng.shuffle(E); deg=dict.fromkeys(v,0); G=[]
        for a,b in E:
            if deg[a]<d and deg[b]<d and rng.randrange(10)>=n%8:
                G.append((a,b)); deg[a]+=1; deg[b]+=1
        verify(d,G); checks+=1
    cycle=[((i,x),((i+1)%4,d+y)) for i in range(4)
           for x,y in product(range(d),repeat=2)]
    assert verify(d,cycle)==Q(1,8)
print('exact randomized graph checks:',checks,'(d=2,3,4); cycle equality controls passed')
