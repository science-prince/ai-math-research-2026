#!/usr/bin/env python3
"""Independent exact arithmetic replay for the circular packing orbit bounds."""
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import product

PI_LO, PI_HI = Q(31, 10), Q(22, 7)
def sine_enclosure(k):
    x, y = PI_LO/k, PI_HI/k
    assert Q(0) < x < y < 1
    return x-y**3/6, y-x**3/6+y**5/120

s7, s14, s9 = [sine_enclosure(k) for k in (7, 14, 9)]
assert Q(2,5) < s7[0] < s7[1] < Q(10,23)
assert Q(21,100) < s14[0] < s14[1] < Q(223,1000)
assert Q(1,3) < s9[0] and 9/PI_HI > Q(14,5)
c7_pair, c7_triple, c7_quad = Q(1,5), Q(9,100), Q(81,1600)
c9_pair = Q(1,8)
assert 4*s14[1]**2 < c7_pair
assert (2*PI_HI/21)**2 < c7_triple
assert (PI_HI/14)**2 < c7_quad
assert (PI_HI/9)**2 < c9_pair

lo7, mid7, split7, U7 = Q('2.3'), Q('3.6'), Q('3.8'), Q('5.28')
lo9, split9, U9 = Q('2.8'), Q('4.36'), Q('5.39')
boxes = [
    ('7 low+other', (lo7,mid7), (lo7,split7), c7_pair),
    ('7 four high', (mid7,U7), (mid7,U7), c7_quad),
    ('7 three high', (split7,U7), (split7,U7), c7_triple),
    ('9 two low', (lo9,split9), (lo9,split9), c9_pair),
    ('9 two high', (split9,U9), (split9,U9), c9_pair),
]
with localcontext() as c:
    c.prec=24
    for name, r, s, cmax in boxes:
        scores=[(x-y)**2+cmax*x*y for x,y in product(r,s)]
        peak=max(scores)
        assert peak<4
        print(name, ": max corner =", peak, "=", Decimal(peak.numerator)/peak.denominator)

r,s,t=map(Q,('2.5','4','5'))
cmin=4*s14[0]**2
assert r >= 2 and 2*r*s7[0] > 2
assert (r-s)**2+cmin*r*s > 4
assert (s-t)**2+cmin*s*t > 4
assert (r-t)**2 > 4
assert 2*3*s9[0] > 2 and (5-3)**2 >= 4
orders=[m for m in range(5,29) if 28%m==0 or 27%m==0]
assert all(m%7==0 or m%9==0 for m in orders)
print('possible orders at least 5:', orders)
print('exact rational checks passed; constructions give 22 and 19')
