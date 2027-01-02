"""Exact arithmetic checks for the direct |k|=1 Laurent Theorem 1 descent."""
from fractions import Fraction as F
from hashlib import sha256
from json import dumps

def expb(x,n=170):
    assert 0<x<n+2
    s=t=F(1)
    for j in range(1,n+1):
        t=t*x/j
        s+=t
    return s,s+t*x/(n+1)/(1-x/(n+2))

def explt(x,y):
    assert expb(F(x))[1]<F(y),(x,y)
def expgt(x,y):
    assert expb(F(x))[0]>F(y),(x,y)

mu=F(29,50)
sigma=(1+2*mu-mu**2)/2
a2=F(3001,250)
R0=F(134,5)
x0=F(209,25)
x1=10
Q=88448270253
explt(R0,5*F(9999,10000)*Q)
assert 4300**3<Q
explt(x0,4300)
expgt(10,F(30001,2))
assert (28*F(151,50)+30)/4300 < (a2-12)*x0
assert 335*R0*x0>70000 and R0*x0>224
assert 12<F(70000,1000)
expgt(12,70000)
expgt(15,18*70000)
expgt(5,20)  # log(2N)<N/2 for N>=10 by derivative
assert F(4*15+3,70000) < F(1,1000)
expgt(8,1500)
assert F(2,1)/R0 < F(1,10) and F(9,10)*R0*x0>45

rows=[
    [15000,12000,28,18,344,F('48.8'),F('126.9'),F('3.3322'),F('3.333'),F('8.472')],
    [12000,11400,29,17,343,F('42.5'),F('137.21'),F('3.3672'),F('3.3674'),F('8.114')],
    [11400,11200,29,17,337,F('42.15'),F('135.93'),F('3.3672'),F('3.3674'),F('8.072')],
    [11200,11130,29,17,335,F('42'),F('135.6'),F('3.3672'),F('3.3674'),F('8.057')],
]
out=[]
for j,(U,V,rho,L,c,r,s,lr,ur,beta) in enumerate(rows):
    assert j==0 or U==rows[j-1][1]
    assert 1<rho<=29 and V<U and (F(1,3)<=mu<=1)
    explt(lr,rho)
    expgt(ur,rho)
    assert r*s>c*L and V>3*s and c*R0*x0>70000
    rp=r+1/x0
    sp=s+F(L,1)/R0
    z=(r*U+3*(s+(L-1)/R0)/x0)/(2*c)
    expgt(beta-F(1501,1000),z)
    g=F(1,4)-F(c*L,12)/(rp*sp)
    assert F(1,6)<g<F(1,4)
    margin=(sigma*L-1)*lr-3*beta-L*g*((rho+1)*rp+a2*sp)/c-F(1,1000)
    assert margin>0
    assert mu*L*ur<36 and mu*L*ur*c < V-1
    assert L*sp/(2*V)<1 and L*rp*x1/6<1500
    lower=(margin*10**6).__floor__()
    assert lower>0
    out.append([U,V,lower])
    print('v descent',U,'to',V,'certified positive margin >',lower,'/10^6')
qend=(F(rows[-1][1])+F(1,2))**3
assert qend == F(11031485765581,8) and qend<F(138,100)*10**12
expgt(28,F(138,100)*10**12)
assert 11130*6*F(138,100)*10**12*28**2<F(723,100)*10**19
print('q <',qend,'and m < 72300000000000000000/I')
print('descent row SHA-256',sha256(dumps(out,separators=(",",":")).encode()).hexdigest())
