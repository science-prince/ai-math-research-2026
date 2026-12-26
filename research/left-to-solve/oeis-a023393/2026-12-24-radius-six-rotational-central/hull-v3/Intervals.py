"""Exact enclosing intervals for the finite comparisons in OUTER.md.
Integer endpoints represent multiples of 10^-24. No floating point in tests.
Run under normal Python 3 (not -O)."""
from math import isqrt
from fractions import Fraction
assert __debug__
S=10**24
def ceildiv(a,b): return -((-a)//b)
def I(x):
    if isinstance(x,B):return x
    a=Fraction(x)*S
    return B(a.numerator//a.denominator,ceildiv(a.numerator,a.denominator))
class B:
    def __init__(self,l,h):
        assert type(l)==type(h)==int and l<=h
        self.l,self.h=l,h
    def __neg__(x):return B(-x.h,-x.l)
    def __add__(x,y):
        y=I(y)
        return B(x.l+y.l,x.h+y.h)
    __radd__=__add__
    def __sub__(x,y):return x+(-I(y))
    def __rsub__(x,y):return I(y)+(-x)
    def __mul__(x,y):
        y=I(y)
        z=[a*b for a in (x.l,x.h) for b in (y.l,y.h)]
        return B(min(z)//S,ceildiv(max(z),S))
    __rmul__=__mul__
    def __truediv__(x,y):
        y=I(y)
        assert y.l>0
        return x*B(S*S//y.h,ceildiv(S*S,y.l))
    def __rtruediv__(x,y):return I(y)/x
    def __lt__(x,y):return x.h<I(y).l
    def __gt__(x,y):return x.l>I(y).h
    def __repr__(x):
        s=10**12
        return '[%d,%d] e-12'%(x.l//s,ceildiv(x.h,s))
def rt(x):
    x=I(x)
    return B(isqrt(x.l*S),isqrt(x.h*S)+1)
def trig(x,j): # j=0 cosine; j=1 sine. Alternating, decreasing for |x|<=1.
    x=I(x)
    assert x.l>=0 and x.h<=S
    term=x if j else I(1)
    s=term
    for k in range(1,24):
        term=-term*x*x/((2*k+j)*(2*k-1+j))
        prev=s
        s+=term
    return B(min(prev.l,s.l),max(prev.h,s.h))
def sin(x):return trig(x,1)
def cos(x):return trig(x,0)
def atan(x):
    x=I(x)
    assert x.l>=0 and x.h<S
    z=s=x
    for k in range(1,121):
        z=-z*x*x
        prev=s
        s+=z/(2*k+1)
    return B(min(prev.l,s.l),max(prev.h,s.h))
pi=16*atan(I(1)/5)-4*atan(I(1)/239) # Machin
from functools import lru_cache
d=2*atan(1/rt(24))
W=I('.602032');u=rt(24)-rt(3)
R=I('3.2360679')
assert R < 1+rt(5) and 2*pi/d < 15+W and pi/d > '7.801'
M=1000000
@lru_cache(None)
def rho(k):
 z=(1+I(k)/M)*d/2
 return 5*cos(z)-rt(4-25*sin(z)*sin(z))
assert rho(165000)<R
