
from fractions import Fraction
from math import isqrt
import hashlib,json

M=1_000_000
a,b=1_618_033,1_618_034
F=[0,1]
for _ in range(25):F.append(F[-1]+F[-2])
assert (F[24],F[25],F[26])==(46368,75025,121393)
assert a*a-a*M-M*M<0<b*b-b*M-M*M
for n in (24,25):assert a*F[n] < M*F[n+1] < b*F[n]
assert 55*Fraction(13,8)+34 < 128
assert Fraction(13,8)**2-Fraction(13,8)-1>0
assert a-1_600_000==18_033
N=[]
for k,eta,d,q0,J,C_want,U_want,example in (
    (3,9,1,257,43,4_350_018,22_728,257),
    (6,10,2,572,118,10_704_372,8_404,751)):
    C=d*sum((M+j-1)//j for j in range(1,J+1))
    U=(M+J)//(J+1)
    assert (C,U)==(C_want,U_want)
    assert 2*q0-1 >= 2**eta
    c=10*eta
    A=18_033*(2*c*M)-a*(7*k*U)
    negB=18_033*c*M+a*c*C
    assert A>0 and A*q0-negB>0
    assert all(example%d for d in range(2,isqrt(example)+1))
    assert (k*example-1)%5==0
    N.append(dict(k=k,gap=q0,eta=eta,candidatesPerJ=d,J=J,C=C,U=U,
       positiveSlope=A,negativeIntercept=-negB,gapAtThreshold=A*q0-negB,
       examplePrime=example,firstIndex=k*example-1,nextIndex=k*example,
       maxBoundAtThreshold=str(Fraction(c*C+7*k*U*q0,c*M*(2*q0-1)))))
assert 1501==19*79 and 1503==3*501 and 3003==3*1001 and 3005==5*601
assert 1501**3010 > 2**31542
assert 4*96+300==684 and 684*100 < 72_000
assert a*49_500>80_000*M
print(json.dumps(dict(scale=M,ratioLaw=[a,b],fibonacciBase=F[24:27],families=N,
    marginGate=[18_033,a],smallCheck="m=4506: 1501^3010 > 2^31542 and 684/72000 < 1/100"),sort_keys=True))
