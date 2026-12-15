"""Exact rational replication of the constants in Complete.lean and Ladder.lean.
This script is explanatory only; neither Lean proof uses its output as an axiom.
"""
from fractions import Fraction as Q
from math import prod, gcd, isqrt, lcm

if not __debug__:
    raise SystemExit('Enable assertions.')
L=10**10
def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def s(p,k):
    return (p**(k+1)-1)//(p-1)
def compatible(m,d):
    b=d//gcd(d,m**16)
    return b==1 or gcd(b,m)!=1
def fee(P,forbid=1,support=0,skip=2):
    def local(p):
        if p==skip or any(q<p and p%q==0 for q in (3,5,7,11)): return 0
        h=8 if p==3 else 5 if p<=5 else 4 if p<=11 else 3 if p<=19 else 2 if p<=55 else 1
        cost=L//p**(h+2)+1
        for k in range(1,h+1):
            a=s(p,2*k)
            b=p**k*s(p,k)
            if gcd(a,forbid)!=1 or (support and not compatible(support,a)):continue
            cost=max(cost,L*(a-b)//a+1)
        return cost
    w=sum(local(p) for p in range(3,P,2))+L//(2*P-2)+1
    assert 0<w<L
    return w
def I(q,k=None): return Q(q,q-1) if k==None else Q(s(q,k),q**k)
def ratio(p): return Q(s(p,2),p*s(p,1))
def ceiling(w):return Q(L,L-w)
def below(m):
    assert m<2, m
    return f'{float(m):.10f}'
def above(m):
    assert m>2, m
    return f'{float(m):.10f}'

print('Broad boxes: lower endpoints in Euler product, forbidden divisors, w, upper bound')
for primes,cuts in [
 ((5,7,11),[]),((3,5,61),[13,11,1093,31,19,7]),
 ((3,7,17),[13,11,31,19]),((3,7,19),[13,11,31,1093]),
 ((3,7,31),[13,11,19]),((3,17,17),[13]),
 ((3,11,17),[13,31]),((3,11,31),[13]),
 ((3,13,31),[7,19,11]),((3,13,19),[7,11,31]),((3,13,17),[7,11,31,19])]:
    w=fee(17,forbid=prod(cuts))
    print(primes,cuts,w,below(prod(I(p) for p in primes)*ceiling(w)))
print('Four narrow boxes:')
for a,b,P,skip in [(7,11,151,2),(11,13,23,2),(7,13,151,3),(5,31,3001,5)]:
    w=fee(P,support=3*a*b,skip=skip)
    hi=I(3)*I(a)*I(b)
    print((3,a,b),P,skip,w)
    if skip==2:
        print('  upper',below(hi*ceiling(w)))
        continue
    print('  distinguished exponent not 1:',below(hi*ceiling(w)*Q(skip**3,skip**3-1)))
    if skip==3:
        uppers=[I(3,2)*I(7)*I(13),I(3,3)*I(7,1)*I(13)]
        lowers=[I(3,3)*I(7,2)*I(13,1), I(3,4)*I(7,1)*I(13,2)]
    else:
        uppers=[I(3,5)*I(5)*I(31),I(3)*I(5,3)*I(31)]
        lowers=[I(3,6)*I(5,4)*I(31,2)]
    print('  upper',*[below(ceiling(w)*ratio(skip)*z) for z in uppers])
    print('  lower',*[above(ratio(skip)*z) for z in lowers])

print('p, lcm(1,...,p-1), w, number of distinct primes forced, last threshold prime, upper bound')
for p in [5,7,11,13,17,19,23,29,31,37,41]:
    d=lcm(*range(1,p))
    w=fee(801,forbid=d)
    r=ceiling(w);thresholds=[]
    for v in range(p,3000):
        if prime(v):
            if r*I(v)>=2:break
            thresholds.append(v)
            r*=I(v)
    else: raise ArithmeticError('Insufficient range.')
    print(p,d,w,len(thresholds)+1,thresholds[-1],below(r))
