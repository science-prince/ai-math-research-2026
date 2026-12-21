from fractions import Fraction as Q
from itertools import product
from math import inf

def pw(p, n):
    return Q(p) ** n

def v(p, a):
    if not a:
        return inf
    a = Q(a)
    n, d, k = abs(a.numerator), a.denominator, 0
    while n % p == 0:
        n, k = n // p, k + 1
    while d % p == 0:
        d, k = d // p, k - 1
    return k

def square(p, a):
    if not a:
        return False
    k = v(p, a)
    if k % 2:
        return False
    u = a / pw(p, k)
    m = 8 if p == 2 else 3
    return (u.numerator * pow(u.denominator, -1, m)) % m == 1

def norms(L, x, y):
    return tuple((x-i*L)**2 + (y-j*L)**2 for i, j in product(range(2), repeat=2))

def actual(p,x,y):
    return all(square(p,n) for n in norms(1,x,y))

def cone(p,k,x,y):
    a,b = sorted((v(p,x),v(p,y)))
    return a <= -k and b >= a+k

def predicted(p,k,m,b):
    if not m:
        return True
    a = v(p,m)
    return abs(a) >= k or v(p,b) <= -k+max(0,a)

def choose(p,k,m,b):
    beta = v(p,b)
    if not m:
        return pw(p, min(-k,beta-k))
    mu = v(p,m)
    if abs(mu) >= k:
        return pw(p, min(-k,-k-mu,beta-mu-1))
    if beta <= -k:
        return Q(0)
    assert beta <= mu-k
    return -b/m

def main():
    for p,k,M in ((2,2,16),(3,1,3)):
        primitive_hits = 0
        residues = {r*r%M for r in range(M)}
        for L,x,y in product(range(M), repeat=3):
            if L%p==x%p==y%p==0:
                continue
            observed = all(n%M in residues for n in norms(L,x,y))
            rule = L%(p**k)==0 and (
                (x%(p**k)==0 and y%p!=0) or (y%(p**k)==0 and x%p!=0))
            assert observed==rule,(p,L,x,y)
            primitive_hits += observed
        points={Q(n,p**j) for n in range(-14,15) for j in range(7)}
        for x,y in product(points,repeat=2):
            assert actual(p,x,y)==cone(p,k,x,y),(p,x,y)
        units=[u for u in (-7,-5,-1,1,5,7) if u%p]
        coeff={Q(0)}|{u*pw(p,j) for u in units for j in range(-5,6)}
        probes={Q(0)}|{u*pw(p,j) for u in (-1,1) for j in range(-8,9)}
        yes=no=neg_samples=0
        for m,b in product(coeff,repeat=2):
            if predicted(p,k,m,b):
                x=choose(p,k,m,b)
                assert actual(p,x,m*x+b),(p,m,b,x)
                yes+=1
            else:
                xs=probes|{-b/m+x for x in probes}
                assert not any(actual(p,x,m*x+b) for x in xs),(p,m,b)
                no+=1
                neg_samples+=len(xs)
        for b in coeff:
            y=pw(p,min(-k,v(p,b)-k))
            assert actual(p,b,y)
        print(f'p={p}: {M**3} residue triples, {primitive_hits} primitive square-compatible; '
             f'{len(points)**2} valuation cone checks; {yes} witness-positive lines; '
             f'{no} obstruction-negative lines ({neg_samples} exact rational samples); '
             f'{len(coeff)} vertical witnesses')
    assert actual(2,Q(-1,4),Q(0))
    assert not actual(3,Q(-1,4),Q(0))
    assert actual(2,Q(0),Q(1,12)) and actual(3,Q(0),Q(1,12))
    print('Both exact slope-threshold boundary examples verified.')

if __name__ == '__main__':
    main()
