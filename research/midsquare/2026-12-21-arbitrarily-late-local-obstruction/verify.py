from fractions import Fraction
from math import isqrt, prod

def prime(n):
    return n >= 2 and all(n%d for d in range(2, isqrt(n)+1))

def check(p):
    assert prime(p) and p%8 in (3,5) and p != 5
    small=[q for q in range(3,p) if prime(q)]
    D=4*prod(small)
    while D<=p: D*=2
    assert D%p and D%4==0
    M=7*D+1
    x,y=Fraction(1,M),Fraction(7,M)+Fraction(p,D)
    assert 0<x<1 and 0<y<1
    T,U,V=D*M,D,7*D+p*M
    four=[(U-i*T)**2+(V-j*T)**2 for i in range(2) for j in range(2)]
    assert all(n%8==1 for n in four)
    checks=4
    for q in small:
        assert D%q==0
        for n in four:
            assert M%q and n%q==(p*M)**2%q!=0
            checks+=1
    sq={r*r%p for r in range(p)}
    assert 2 not in sq and 50%p not in sq
    for r in range(1,p):
        assert 50*r*r%p not in sq and 2*r*r%p not in sq
        checks+=2
    return D,checks

ps=[p for p in range(3,1000) if prime(p) and p%8 in (3,5) and p!=5]
assert len(ps)==86
assert sum(check(p)[1] for p in ps)==105320
assert check(101)[0]==4611135927891036849506204294663512140
print('86 primes, 105320 exact checks; p=101 denominator verified')
