from math import comb
from fractions import Fraction
assert 8**10 > 7680*3**10
for r in range(2,15):
 for k,d in [('cubic',120*r**3),('log-integer',240*r*r*(2*r-1).bit_length())]:
    assert d>=4*r and d+1>=8*r*r
    J=d//(2*r)+1
    small=Fraction(2*r*r,comb(d+1,2))
    tail=(r+1)*Fraction(comb(d,J),comb(d-1+J,J))
    assert (small+tail)*d<=1
    print(k,'r',r,'d',d,'cut',J,'proven_leak_under_reserve_exact')
print('PASS 26 exact thresholds')
