"""Exact arithmetic for the special |k|=3 Laurent bound."""
from fractions import Fraction as F

def expb(x,n=170):
    assert 0<x<n+2
    s=t=F(1)
    for j in range(1,n+1):
        t=t*x/j
        s+=t
    return s,s+t*x/(n+1)/(1-x/(n+2))

def explt(x,y):assert expb(F(x))[1]<F(y),(x,y)
def expgt(x,y):assert expb(F(x))[0]>F(y),(x,y)

Q=8*10**10
assert Q>7*10**10 and 4300**3<Q
assert (1+F(1,10**5)+F(1,10**10))*(1+F(1,300)+F(1,10**5))**2<F(101,100)
explt(25,F(100,101)*Q)
explt(F(25,2),F(9999,10000)*Q)
explt(F(209,25),4300)
rho,mu,sig=28,F(7,12),F(263,288)
assert sig==(1+2*mu-mu**2)/2
explt(F(33322,10000),28)
expgt(F(3333,1000),28)
lo,hi=F(7607,2500),F(761,250)
assert lo<sig*F(33322,10000)<sig*F(3333,1000)<hi
expgt(F(223,200),hi)
explt(F(6733,2000),F(2899,100))
assert F(1,29)+F(303,100)/(12*4300*F(209,25)) < F(100,2899)
assert 3*(F(223,200)+F(7,4)-F(6733,2000))+F(6,100) < -F(36,25)
assert (27*F(151,50)+30)/4300 < F(1,250)*F(209,25)
Rmin,tlog=F(25,2),F(209,25)
Acoef=29*F(3001,250)
assert Acoef*Rmin*tlog>36100>hi**2
assert 1/(29*Rmin)+1/(F(3001,250)*tlog)<F(8,625)
explt(F(19,2),13365)
expgt(F(9501,1000),13365)
H=F(499,50)
assert (3*F(19,2)-F(36,25))/hi+1/sig>H
om,th=F(4003,1000),F(263,250)
om54,th14=F(2833,500),F(1013,1000)
assert 4+1/(4*H**2)<om
assert 1+1/(8*H**2)+1/(2*H)<th
assert om**5<om54**4 and th<th14**4
assert F(63,20)**2<H
rad=om**2/9+8*hi*om54*th14/(3*190*F(63,20))+F(4,3)*F(8,625)*hi*om/H
assert rad<F(1371,1000)**2
C=F(4149,10**5)
assert mu/(lo**3*sig)*(om/6+F(1371,2000))**2<C
assert C*om*th/(lo**3*mu)<1
assert om*th<F(21,10)**2
expgt(11,36100)
assert 11<F(36100,2000)
factor=F(33058,33056)
assert factor*Acoef*C<F(2889,200)
assert factor*(F(21,10)+2)/(Rmin*tlog)<F(4,100)
assert factor*Acoef/2000<F(18,100)
Lmin=3*F(19,2)+F(1893,1000)
assert F(4,100)+F(18,100)/Lmin<F(2,1000)*Lmin
assert F(14447,1000)*(3*F(9501,1000)+F(1893,1000))**2<13365
cut=(F(13365,3)+F(1,2))**3
assert cut==F(707586162031,8)
assert cut.__floor__()==88448270253
print('special |k|=3 exact parameter audit passed')
print('q >=',Q,'and |k|=3 implies v < 13365 and q <',cut)
print('largest possible integer q:',cut.__floor__())
