from fractions import Fraction as F
from itertools import product

def phi(s):
    return (2-s/2)*(1-s/2)

def regular(q,k):
    return [{(i+t)%q for t in range(k)} for i in range(q)]

def grouped(q):
    return [{3*((i//5+t)%7)+j for t in (0,1) for j in range(3)}
            if i<35 else set() for i in range(q)]

def run(d,P,Q,E,C,L):
    q=2*d
    ix=range(q)
    a=[F(len(P[0][x])+len(P[1][x]),d) for x in ix]
    b=[F(len(Q[0][y])+len(Q[1][y]),d) for y in ix]
    S=max(a)+max(b)
    assert L>=1 and phi(S)>=L*(1-C*max(a)*max(b))
    assert L*C*max(max(a),max(b)) <= (3-S)/2
    for side in range(2):
        for t in ix:
            n=sum(t in W[side][j] for W in (P,Q) for j in ix)
            n+=sum((xy[side]==t) for xy in E)
            assert n<=d
    assert all(3+d*x<=d for x in a+b)
    old=0; new=F(0)
    skx=[F(0)]*q; sky=[F(0)]*q
    true_dx=[F(0)]*q; true_dy=[F(0)]*q
    for x,y in product(ix,repeat=2):
        us=P[0][x]|Q[0][y]; vs=P[1][x]|Q[1][y]
        o=F(len(P[0][x]&Q[0][y])+len(P[1][x]&Q[1][y]),d)
        r=F(q-len(us),d); t=F(q-len(vs),d)
        n=(q-len(us))*(q-len(vs))-sum(u not in us and v not in vs for u,v in E)
        f=F(n,d*d)
        assert f>=min(r,t)*(max(r,t)-1)>=phi(a[x]+b[y]-o)
        loss=max(F(0),1-f/L)
        assert loss<=C*a[x]*(b[y]-o) and loss<=C*b[y]*(a[x]-o)
        skx[x]+=C*(b[y]-o)/d
        sky[y]+=C*(a[x]-o)/d
        if x!=y:
            old+=n*(q-2)*(q-3)
            new+=(1-loss)*(q-2)*(q-3)
            true_dx[x]+=loss
            true_dy[y]+=loss
    assert all(skx[i]<=1 or a[i]==0 for i in ix)
    assert all(sky[i]<=1 or b[i]==0 for i in ix)
    assert all(3+z<=d for z in true_dx+true_dy)
    assert old>=L*d*d*new
    alpha=sum(a)/d; beta=sum(b)/d
    print(f'd={d}, cap=({max(a)},{max(b)}), total=({alpha},{beta}), lambda={L}: original={old}, reduced={new}')
    return old,alpha,beta

q=10
n,_,_=run(5,[regular(q,1)]*2,[regular(q,1)]*2,{(i,i) for i in range(q)},F(5,4),F(6,5))
assert n==282240
q=24
run(12,[regular(q,4)]*2,[regular(q,1)]*2,{(i,i) for i in range(q)},F(3,4),F(133,132))
q=40
_,a,b=run(20,[grouped(q)]*2,[grouped(q)]*2,{(i,i) for i in range(21,q)},F(5,4),F(56,55))
assert a==b==F(21,20)

cases=0
for k in range(1,21):
    h=F(k,40); lam=2*(1-h)
    for i,j in product(range(k+1),repeat=2):
        a,b=F(i,40),F(j,40)
        assert phi(a+b)>=lam*(1-a*b/(2*h))
        cases+=1
print(cases,'exact symmetric scalar checks, plus 3 complete graph counts')
