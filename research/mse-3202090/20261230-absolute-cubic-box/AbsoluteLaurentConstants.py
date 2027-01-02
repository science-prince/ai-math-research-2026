"""Rational checks for the cubic weighted-two-logarithm paper."""
from fractions import Fraction as F
from math import factorial

def exp_floor(x,n=100):
    return sum((x**i/F(factorial(i)) for i in range(n+1)),F(0))

eta=F(331,250)
z=(eta-1)/(eta+1)
assert eta**3-eta-1<0
assert 2*(z+z**3/3)>F(7,25)
assert F(3001,999)<F(601,200)
assert F(601,200)/(1-F(601,200000))<F(151,50)
assert F(2)/(F(101,100)**2)>1
assert F(1000,1)-F(1,1000)>F(4,5)*1000
assert F(10,1000**12)< F(14,100)
assert F(3,100)+3==F(303,100)
assert F(303,100)/F(63,10)/1000<F(1,100)
assert F(5,1000)<F(1,10)
assert F(25,21)*F(21,10)==F(5,2)
C=F(179,10)*3**4*F(5,2)
assert C==F(14499,4)
assert C*F(7,6)<4300
assert C*F(2000,1998)<3630
assert exp_floor(F(14)) > 909000
assert exp_floor(F(68,5)) > 732250
assert 4300*F(719,50)**2 < 900000
assert 3630*F(699,50)**2 < 725000
assert 909000**3 < 8*10**17
assert 732250**3 < 4*10**17
assert exp_floor(F(42)) > 4*10**17
assert 725000*6*4*10**17*42**2 < 4*10**27

# Direct Laurent Theorem 2 constants (stronger than its Corollary 2).
def exp_ceiling(x,n=100):
    assert 0<x<n+2
    return exp_floor(x,n)+x**(n+1)/F(factorial(n+1))/(1-x/F(n+2))

assert exp_ceiling(F(299,100))<20<exp_floor(F(3))
assert exp_floor(F(21,20))>F(14,5)
assert exp_ceiling(F(10))<26000
assert exp_floor(F(51,5))>26000
assert exp_floor(F(52,5))>32000
assert exp_floor(F(31))>2*10**13
mu,sigma=F(5,8),F(119,128)
assert sigma==(1+2*mu-mu**2)/2 and sigma>F(9,10)
lam_lo,lam_hi=F(11,4),F(14,5)
assert lam_lo<sigma*F(299,100)<sigma*3<lam_hi
assert 3*(F(21,20)+F(7,4)-F(299,100))+F(3,50)<0
assert F(303,100)/(13*1000*6)+F(1,21)<F(1,20)
assert F(19)*F(151,50)/1000+F(30,1000)<6
assert 21*F(7,25)*13*6>21**2
assert 21*F(7,25)*13*6>lam_hi**2
assert 1/(21*F(7,25))+F(1,78)<F(1,5)
assert 30/lam_hi+1>11>F(33,10)**2
om_hi,the_hi=F(401,100),F(21,20)
assert 4+F(1,484)<om_hi
assert 1+F(1,968)+F(1,22)<the_hi
assert om_hi**5<6**4 and om_hi*the_hi<9
rad=om_hi**2/9+(8*lam_hi*6*the_hi)/(3*21*F(33,10))+F(4,3)*F(1,5)*lam_hi*om_hi/11
assert rad<F(5,3)**2
Cmax=mu/(lam_lo**3*F(9,10))*(om_hi/6+F(5,6))**2
assert Cmax<F(2,25)
assert F(2,25)*om_hi*the_hi/(lam_lo**3*mu)<1
assert 5/(F(7,25)*6)<3
lead=F(2,25)*273
assert lead==F(546,25)
for f,quad,affine,v,logbound in ((F(7,6),26,319,32000,F(52,5)),
                                 (F(1000,999),22,274,26000,F(51,5))):
    assert lead*f<quad and 3*f<4 and 273*f<affine
    assert 4*33+affine<33**2
    assert (quad+1)*(3*logbound+3)**2<v
assert 32320**3<34*10**12
assert 26260**3<2*10**13
assert 26000*6*2*10**13*31**2<3*10**21
print("Laurent Corollary 2 cross-check: q<8e17 universally; q<4e17 for m>=2000")
print("Laurent Theorem 2 direct: q<",32320**3," universally for m>=14",sep="")
print("m>=2000: q<",26260**3,", and if t>=1000 then m<3e21",sep="")
print("weighted parameters and rational constants all PASS")
