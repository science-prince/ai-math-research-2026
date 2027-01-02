"""Rational margins for ArchimedeanQRecovery.md."""
from fractions import Fraction as F
u=F(4455)
e=F(1,100000)
Q=88448270253
kap=F(9999,10000)
assert (F(22261,2))**3==F(11031485765581,8)
assert F(22261,2)+1/(3*u)<11131
assert (u*u-1)/(3*u*u-1)>F(3333,10000)
assert u*u/((3*u*u-1)*(1-e*e))<F(335,1000)
assert 2/(F(2999,1000)*(1-e))<F(668,1000)
assert F(1336,1000)+F(670,1000)*e<F(1337,1000)
v=F(1337,1000)/F(3333,10000)
assert v/(1-v*e)<F(402,100)
assert e/(1-e*e)+2/(1-e)<F(2001,1000)
assert F(584,1000)**2*kap*F(50,17)>1
assert F(6022,1000)*F(584,1000)<F(36,10)
assert F(151,300)/u<F(1,1000)
assert 14*F(99,1000)>1
assert F(10,3)/u**6<F(1,1000)
assert F(999,1000)*24*Q/(Q+24)>F(72,10)
assert F(300348,3*11131)*F(9999,10000)>F(899,100)
assert 1-1/u**2>F(999,1000)
assert F(9,2)*Q/(Q+F(1,2))>F(36,10)
assert F(4,10)/(1-F(4,10)/Q)<F(401,1000)
print("All archimedean q-recovery rational margins verified.")
