"""Exact finite coefficient and margin audit for the cyclotomic cofactor."""
from fractions import Fraction as F
from itertools import product

K=13
Q=238448270253
def inv_coeffs():
    b=[1]
    for k in range(1,K+1):
        c=sum(b[i]*b[j]*b[k-1-i-j] for i in range(k) for j in range(k-i))
        s=sum(b[i]*b[k-i] for i in range(1,k))
        assert (4*c-s)%4==0
        b.append((4*c-s)//2)
    return b

b=inv_coeffs()
partition=[1]+[0]*K
for d in range(1,K+1):
    for j in range(d,K+1): partition[j]+=partition[j-d]

env=[sum(abs(b[j])*4**(k-j)*partition[k-j] for j in range(k+1)) for k in range(K+1)]
assert all(v<2334*4**k for k,v in enumerate(env[:13]))
assert all(v<5187*4**k for k,v in enumerate(env))

def factor(d,e):
    a=[1]+[0]*K
    if e==1: a[d]=-1
    if e==-1:
        for k in range(d,K+1,d): a[k]=1
    return a

def mul(a,b):
    return [sum(a[k]*b[n-k] for k in range(n+1)) for n in range(K+1)]

mi={1:None,-1:None}
ma={1:None,-1:None}
n=0
for es in product((-1,0,1),repeat=5):
    a=[1]+[0]*K
    for d,e in zip([1,5,7,11,13],es): a=mul(a,factor(d,e))
    for s in (1,-1):
        z=sum(s**(j+1)*b[j]*4**(K-j)*a[K-j] for j in range(K+1))
        if mi[s] is None or z<mi[s]: mi[s]=z
        if ma[s] is None or z>ma[s]: ma[s]=z
    n+=1
assert n==243 and min(mi.values())>=0
print("b",*b)
print("partition",*partition)
print("envelope_numerators",*env)
print("h13_4^13_minmax",mi[1],ma[1],mi[-1],ma[-1],"patterns",n,"per_sign")

lo=6201
assert lo**3<Q
assert F(9999,10000)*lo>5188
assert F(5187)*Q/(Q-1)<5188
assert F(2334)*Q/(Q-1)<2335
assert F(1,1)/(1-F(1,Q-1))<F(10001,10000)
assert (1-F(1,Q-1))/(1+F(1,Q))>F(9999,10000)
bds=[
  2**(2*6-1)*(F(10001,10000*lo)+F(5188,Q)),
  2**(2*12-1)*(F(10001,10000*lo**2)+F(5188,Q)),
  2**(2*13-1)*(F(10001,10000*lo**2)+F(2335,Q**2)),
]
for bnd in bds: assert bnd<1
print("strict_upper_ratio_ppm_ceil",*[(-(-a.numerator*10**6//a.denominator)) for a in bds])
assert 3*36495360<111546435 and 3*5*7*11*13*17*19*23==111546435
print("EXIT: exact arithmetic assertions passed")
