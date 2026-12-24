from fractions import Fraction as F
from math import factorial
assert __debug__

def at_bounds(p):
    terms=[F((-1)**j,(2*j+1)*p**(2*j+1)) for j in range(20)]
    lower=sum(terms)
    return lower,lower+F(1,41*p**41)

a,b=at_bounds(5);c,d=at_bounds(239)
lo,hi=16*a-4*d,16*b-4*c
l,u=F(3141592653,10**9),F(3141592654,10**9)
assert l < lo < hi < u
x=u/7
upper=sum(((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(7)),F(0))
assert 0<x<1 and F(2304,1000)*upper<1
assert 16*128188>2000000
for q in [2,3,7]:
    has=(28%q==1)
    assert (28-int(has))%q==0 and 28-int(has)>15
    assert (15//q)*128188 < F(2000000,q)
print('Exact rational prime-orbit endpoint checks passed.')
