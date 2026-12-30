"""Exact rational checks for the norm-refined Laurent constants."""
from fractions import Fraction as F

def expb(x,n=160):
    assert 0<x<n+2
    s=t=F(1)
    for j in range(1,n+1):
        t=t*x/j
        s+=t
    return s,s+t*x/(n+1)/(1-x/(n+2))

def explt(x,y): assert expb(F(x))[1] < F(y),(x,y)
def expgt(x,y): assert expb(F(x))[0] > F(y),(x,y)

# t>2000, log t>7.5, dR>log(5*kappa*q)>24.
assert 2000**3 < 10**10
explt(F(15,2),2000)
explt(24,5*F(9999,10000)*10**10)
Rlog=F(24,11)*F(15,2)
sigma=F(119,128)
lamlo,lamhi=F(139,50),F(14,5)
explt(F(2991,1000),20)
expgt(3,20)
assert lamlo < sigma*F(2991,1000) < sigma*3 < lamhi
expgt(F(103,100),lamhi)
explt(F(761,250),F(2099,100))
assert F(1,21)+F(303,100)/(12*2000*F(15,2)) < F(100,2099)
assert 3*(F(103,100)+F(7,4)-F(761,250))+F(6,100) < -F(7,10)
assert (19*F(151,50)+30)/2000 < F(1,100)*F(15,2)
acoef=21*F(1201,100)
assert acoef*Rlog>4096>lamhi**2
assert 1/(21*F(24,11))+1/(F(1201,100)*F(15,2)) < F(33,1000)
explt(F(48,5),15000)
expgt(F(481,50),15000)
assert (3*F(48,5)-F(7,10))/lamhi+1>11

om,th=F(4003,1000),F(1047,1000)
om54,th14=F(567,100),F(253,250)
assert 4+F(1,4*11**2) < om
assert 1+F(1,8*11**2)+F(1,22) < th
assert om**5 < om54**4
assert th < th14**4
assert F(33,10)**2<11
inside=om**2/9+8*lamhi*om54*th14/(3*64*F(33,10))+F(4,3)*F(33,1000)*lamhi*om/11
assert inside < F(57,40)**2
C=F(3,50)
assert F(5,8)/(lamlo**3*sigma)*(om/6+F(57,80))**2 < C
assert C*om*th/(lamlo**3*F(5,8)) < 1
assert om*th < F(21,10)**2
expgt(F(7,10),2)
assert 12*F(7,10) < F(4096,400)
assert (F(21,10)+2)/Rlog < F(26,100)
assert acoef/400 < F(64,100)
assert 33058*acoef*C/33056 < F(1514,100)
assert F(33058,33056)*F(26,100)<F(27,100)
assert F(33058,33056)*F(64,100)<F(65,100)
Lmin=3*F(48,5)+F(23,10)
assert F(27,100)+F(65,100)/Lmin<F(1,100)*Lmin
assert F(1515,100)*(3*F(481,50)+F(23,10))**2 < 15000
upper=F(30001,2)**3
assert upper<F(34,10)*10**12
expgt(29,F(34,10)*10**12)
assert 15000*6*F(34,10)*10**12*29**2 < F(26,10)*10**20
K5=(F(15000,5)+F(1,2))**3
assert K5.__ceil__()==27013502251 and K5<5*10**10
K3=(F(15000,3)+F(1,2))**3
assert K3.__ceil__()==125037503751
print('norm-refined Laurent exact constants passed')
print('v < 15000; q <', upper, '; m < 260000000000000000000')
print('|k| <= 3 for q >=',K5.__ceil__(),'; only |k|=1 for q >=',K3.__ceil__())
