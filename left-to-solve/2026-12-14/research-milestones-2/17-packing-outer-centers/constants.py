from fractions import Fraction as Q
from math import factorial
assert __debug__
def arc(q):
 # atan(1/q), 20 terms (last negative), next positive
 v=sum(Q((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(20))
 return v,v+Q(1,41*q**41)
a,b=arc(5);c,d=arc(239)
P=Q(31415926535,10**10);R=Q(31415926536,10**10)
assert P<16*a-4*d<16*b-4*c<R
assert (10**6-1)*R<10**6*P
assert (2*10**6-1)*Q(3141592654,10**9)<2*10**6*P
# A pair with both radii in [1,2.1] must span >.3 pi.
x=R*Q(3,10)
t=sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(12))
for i in (10,21):
 for j in (10,21):
  assert i*i+j*j-2*i*j*t<400
print("PASS Machin bounds, Taylor-domain upper endpoints and four low-annulus corners")
