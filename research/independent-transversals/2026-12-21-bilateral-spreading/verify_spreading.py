from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

R=Random(731620)

def instance(d,kappa,mode):
    w=2*d; n=3*w; cap=int(kappa*d)
    sizes=[cap,(d-cap+1)//2,(d-cap)//2]
    R.shuffle(sizes)
    S=sum([R.sample(list(range(r,n,3)),sizes[r]) for r in range(3)],[])
    N=[{(y+k)%n for k in S} for y in range(n)]
    R.shuffle(N)
    C=[[sum(x%3==i for x in a) for i in range(3)] for a in N]
    for _ in range(0 if mode=='boundary' else 4*n*d):
        p,q=R.sample(range(n),2)
        X=sorted(N[p]-N[q]); Y=sorted(N[q]-N[p])
        if not X or not Y: continue
        x=R.choice(X); y=R.choice(Y); i,j=x%3,y%3
        if i!=j:
            if C[p][j]>=cap or C[q][i]>=cap: continue
            C[p][i]-=1; C[p][j]+=1; C[q][j]-=1; C[q][i]+=1
        N[p].remove(x); N[p].add(y); N[q].remove(y); N[q].add(x)
    if mode=='unsaturated':
        N=[{x for x in sorted(a) if R.randrange(5)} for a in N]
    return N

def check(d,kappa,mode,brute):
    w=2*d; n=3*w; N=instance(d,kappa,mode)
    assert all(len(a)<=d for a in N)
    assert all(sum(x in a for a in N)<=d for x in range(n))
    A=[[sum(x%3==i for x in a) for i in range(3)] for a in N]
    assert all(max(z)<=kappa*d for z in A)
    assert sum(len({x%3 for x in a})>1 for a in N)>0
    assert any(len({y//w for y in range(n) if x in N[y]})>1 for x in range(n))
    B=[[sum(1<<(x//3) for x in a if x%3==i) for i in range(3)] for a in N]
    cnt,sgn=0,0
    for p,q,r in product(range(w),range(w,2*w),range(2*w,3*w)):
        cnt+=prod(w-(B[p][i]|B[q][i]|B[r][i]).bit_count() for i in range(3))
        sgn+=prod(w-A[p][i]-A[q][i]-A[r][i] for i in range(3))
    if brute:
        got=0
        for X in product(*(range(i,n,3) for i in range(3))):
            got+=prod(sum(not set(X)&N[y] for y in range(j*w,(j+1)*w)) for j in range(3))
        assert got==cnt
    L=[]; mus=[]; xs=[]; pairs=[]
    triples=[(0,1,2),(1,0,2),(2,0,1)]
    for j in range(3):
        Y=[tuple(F(x,d) for x in row) for row in A[j*w:(j+1)*w]]
        mu=[sum(z[i] for z in Y)/w for i in range(3)]
        mus.append(mu)
        s=sum(mu); m=min(mu)
        H=[]
        for z in Y:
            h=sum((1+mu[i])*z[k]*z[l] for i,k,l in triples)-prod(z)
            assert h>=(1+m)*kappa*max(F(0),sum(z)-kappa)
            H.append(h)
        L.append(sum(mu[k]*mu[l] for _,k,l in triples)+2*prod(mu)-sum(H)/w)
        x=[tuple(z[i]-mu[i] for i in range(3)) for z in Y]
        xs.append(sum(prod(z) for z in x)/w)
        pairs.append([sum(z[k]*z[l] for z in x)/w for _,k,l in triples])
        if kappa==F(17,20):
            assert L[-1]-F(51,200)*(1-s)<=F(3349,13500)
        else:
            assert L[-1]<=F(95,432)
    a=[2-sum(mu[i] for mu in mus) for i in range(3)]
    exp=prod(a)+sum(sum(a[i]*p[i] for i in range(3))-x for p,x in zip(pairs,xs))
    assert F(cnt,8*d**6)>=F(sgn,8*d**6)==exp
    assert F(cnt,d**6)>=(F(2302,1125) if kappa==F(17,20) else F(49,18))
    return F(cnt,d**6), F(max(max(z) for z in A),d)

for k in (F(3,4),F(17,20)):
    out=[check(d,k,mode,d<=3) for mode in ('saturated','unsaturated')
        for d in range(2,12) for _ in range(4)]
    print(k, '80 exhaustive right-tuple counts, 16 independent direct left-tuple checks,',
        'minimum normalized count', min(x for x,z in out), 'max target concentration',max(z for x,z in out))
    if k==F(17,20):
        assert any(z>F(3,4) for x,z in out)

value,cap=check(20,F(17,20),'boundary',False)
assert cap==F(17,20)
print('Exact 17/20 boundary instance:',value)
roundprod=sum(prod(max(0,2-z.count(i)) for i in range(3)) for z in product(range(3),repeat=3))
signed=sum(prod(2-z.count(i) for i in range(3)) for z in product(range(3),repeat=3))
assert F(roundprod,27)==F(2,9) and F(signed,27)==F(-2,9)
print('Uncapped uniform pure relaxation checked:',F(roundprod,27),F(signed,27))
