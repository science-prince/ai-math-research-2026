#!/usr/bin/env python3
"""Rational interval certificate for Green–Sawhney profile derivatives up to 15."""
from fractions import Fraction as F
from math import factorial,prod

def log_interval(x,J=12):
    x=F(x)
    if x<1:
        a,b=log_interval(1/x,J)
        return -b,-a
    y=(x-1)/(x+1)
    a=2*sum(y**(2*j+1)/(2*j+1) for j in range(J))
    return a,a+2*y**(2*J+1)/((2*J+1)*(1-y*y))

def atan_interval(x,J=14):
    assert J%2==0
    a=sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(J))
    return a,a+x**(2*J+1)/(2*J+1)

def exp_lower(x,J=56):
    return sum(x**j/factorial(j) for j in range(J+1))

lo,hi=log_interval(2)
L,H=F(693147,10**6),F(693148,10**6)
assert L<lo<=hi<H
a0,a1=atan_interval(F(1,5));b0,b1=atan_interval(F(1,239))
pl,ph=16*a0-4*b1,16*a1-4*b0
assert F(3141592,10**6)<pl<ph<F(3141593,10**6)
assert 2*pl/hi>9 and 2*ph/lo<F(907,100)
assert exp_lower(pl*pl/hi)>F(10**8,66)
llo,_=log_interval(lo); _,lhi=log_interval(hi)
assert F(528,1000) < (-lhi)/hi <= (-llo)/lo < F(53,100)
assert F(86,1000)<1-(1+lhi)/lo<=1-(1+llo)/hi<F(87,1000)
print("proved log2, pi, c, delta, angular frequency, and exp(-pi^2/log2) rational enclosure")

cL,cH=F(528,1000),F(53,100)
base0=sum(F((-1)**(j+1),factorial(j))/(j-cL) for j in range(1,7))
tail=sum(F(1,10)*F(2,1)/((F(j,10))**2*exp_lower((F(j,10))**2)) for j in range(10,30))
tail+=1/exp_lower(F(9))
assert base0+1/cH-tail>5*H
assert (F(100,47)+F(3,8))*F(5,3)*F(3,2)/(3*L)<F(301,100)
print("proved ghat(0)>5 and rotated-contour prefactor<301/100")
a=F(66,10**8)
K=[]
for j in range(15):
    z=(F(j)+F(87,1000))**2+F(907,100)**2
    K.append(next(F(i,100) for i in range(907,1700) if F(i,100)**2>z))
print("K hundredths",[int(x*100) for x in K])
for r in range(16):
    pole=1-(2**r)*a
    assert pole>0
    lower=5*prod(F(86,1000)+j for j in range(r))
    upper=F(602,100)*a*prod(K[:r])/pole
    assert upper*50<lower*49,(r,upper,lower)
    print(r,"ratio_ceil_per_million=", -(-(upper/lower*10**6).numerator//(upper/lower*10**6).denominator))
print("all 16 derivative comparisons have certified >2% margin over the estimated error")