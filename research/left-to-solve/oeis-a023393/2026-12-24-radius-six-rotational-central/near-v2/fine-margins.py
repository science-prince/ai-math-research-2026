from fractions import Fraction as F
from math import factorial
assert __debug__
S=10**6
P=F(3141592654,10**9)
ticks={(3523,5000):102717,(3170,5000):64624,(3520,5000):102508,
       (3026,5000):26311,(3064,5000):40843,(3170,3170):204314,
       (3170,3523):190330,(3026,3523):191748,(3064,3523):191467}
for (r,s),a in ticks.items():
 assert r+s>2000 and abs(r-s)<2000 and 0<P*a/S<F(3141592653,10**9)
 x=P*a/S
 lo=sum((F((-1)**j,factorial(2*j))*x**(2*j) for j in range(12)),F(0))
 assert 2*r*s*lo>=r*r+s*s-4*1000**2
d, delta=128188, 77180
ah=ticks[3520,5000]
e=delta+d-2*ah
assert e==352 and 2*ticks[3523,5000]-d>delta and 2*ticks[3170,5000]-d>e
for t in [3026,3064]:
 am=ticks[t,5000]
 b=ticks[3170,3170]
 c=min(ticks[3170,3523],ticks[t,3523])
 assert b+2*am>2*d+e and c+am+ah>d+delta
 if t==3064: assert c+am+ah>2*d+delta
print("all 9 fine Taylor entries and exact slot margins passed")
