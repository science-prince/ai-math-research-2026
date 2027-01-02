"""Exact arithmetic caps in PrimitiveUnitExponent.md."""
from fractions import Fraction as F
from math import gcd
from hashlib import sha256
from json import dumps

assert F(5, 3)**3 < 7**2  # q>=7 implies t^2>5/3
assert F(6, 5)*2 < 7**4   # t^13>=q^4, so p>2u
assert F(12,5) < 3 <= 7
assert 144*F(6,5)**4 < 299 < 343 == 7**3

B=26260
D=B**3
assert D == 18108570376000
assert 13**3*10**10 > D
assert 2000**3 < 10**10
assert 11 < 2000 and 2*11 < 33058
rows=[]
for k in range(1,13,2):
    ceiling=(D-1)//k**3
    assert k**3*ceiling < D <= k**3*(ceiling+1)
    rows.append([k,ceiling])
    print(f"|k|={k:2d}  maximum integer q from this inequality: {ceiling}")
assert 27*(D//27) <= D <= 27*((D+26)//27)
print("only |k|=1 if q >=", (D+26)//27)
print("row SHA-256",sha256(dumps(rows,separators=(",",":")).encode()).hexdigest())
