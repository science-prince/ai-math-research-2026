"""Audit the CSS Cayley pivot formula and the <4/5 coefficient."""
from fractions import Fraction as F
from itertools import permutations
from math import factorial
from random import Random

def backward(order,p,S):
    pos={v:i for i,v in enumerate(order)}
    return sum(pos[v]>pos[(v+s)%p] for v in order for s in S)

def audit(p,S,allorders=False):
    k=len(S)
    A={-s%p for s in S};B=set(S);C=set(range(p))-A-B-{0}
    assert len(A)==len(B)==k and A.isdisjoint(B)
    E=sum((a+b)%p in S for a in B for b in B)
    assert E==sum((b-a)%p in S for a in A for b in B)
    assert not any((a-b)%p in S for a in A for b in B)
    h=4*k+1-p
    if h>0:assert E>=h*h//4
    target=F(k*p-2*k-E,2)
    if allorders:
        total=0
        for a in permutations(A):
            for b in permutations(B):
                for c in permutations(C):
                    total+=backward(c+a+(0,)+b,p,S)+backward(a+(0,)+b+c,p,S)
        assert F(total,2*factorial(k)**2*factorial(len(C)))==target
    return E

eta=F(47,150)
assert (4*eta-1)**2/4-F(13,5)*eta+F(4,5)==F(31,22500)
assert (eta-(4*eta-1)**2/4)/(1-2*eta)==F(6689,8400)
assert F(31,22500)*5000>F(3,10)
scalar=0
for p in [5003,5051,6007,7001,7993,10007,20011]:
    for k in range(1,47*p//150+1):
        gamma=F(p*(p-1-2*k),2)
        assert gamma>0
        h=4*k+1-p
        if h<=0:upper=F(k*p,2)
        else:upper=F(k*p-2*k-h*h//4,2)
        assert upper<F(4,5)*gamma
        scalar+=1
r=Random(833119)
checked=0;positive=0
for p in [5,7,11,13,17,19,23,29,31,37,43,47,53,61,79,97,101,131,173,211,313]:
    for j in range(40):
        Z=list(range(1,p));r.shuffle(Z)
        S=set();Q=set()
        for s in Z:
            if p-s in S or (p-s)%p in Q or (p-2*s)%p in S or 3*s%p==0:continue
            Q.update((s+t)%p for t in S);Q.add(2*s%p);S.add(s)
        E=audit(p,S,allorders=(p<=11 and j<5 and len(S)>=2))
        checked+=1;positive+=E>0
print(dict(scalars=scalar,actual_pivots=checked,with_positive_crossings=positive))

