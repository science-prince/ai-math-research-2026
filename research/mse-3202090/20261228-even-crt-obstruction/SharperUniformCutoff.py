"""Exact constants for the (20m/33)^3 cutoff; no floats."""
from fractions import Fraction as F
x=F(33,20)
y=x*x/28
G=[F(1),x]
for n in range(2,10):
    G.append((x*G[n-1]+2*y*G[n-2])/n)
upper=[None,F(2),F(2),F(91,100),F(1,2),F(1,5),F(13,200),F(3,100),F(3,500),F(3,2000)]
assert all(v<b for v,b in zip(G[1:],upper[1:]))
assert x+2*y<2 and upper[8]>upper[9]
rho=F(1,5)
tail=2*upper[8]*rho/(1-rho)
assert tail==F(3,1000)
assert 1+sum(upper[1:])+tail<8
T0=F(20,33)*14
assert T0>8
assert F(20,33)**2*F(28,13)<1
assert 4<T0**2 and 4<F(20,33)**4*14**2
small=F(16,8**4)
assert upper[3]+upper[6]+upper[9]+tail==F(1959,2000)
assert sum(upper[5:])+tail==F(611,2000)
assert F(1959,2000)+small<1 and F(611,2000)+small<1
assert F(20,33)*1650==1000
print('exact coefficient-tail and size constants verified')
