"""Exact constants and threshold replay for SplitPrimeNormExponent.md."""
from fractions import Fraction as F
from hashlib import sha256
from json import dumps
from sys import argv

K=F(9999,10000)
assert F(2,30000)+F(3,10**9) < 1-K
assert 4**11 < K*10**9
assert K*1000**2-F(1,1000)>F(6,5)
assert F(63,80)*4**2*F(7,12)**2 > 1
assert ((1+F(1,64))/(1-F(1,4)))*((1+F(1,8))/(1-F(1,2)))**2 < 7
assert 1+1+F(5,4) < 7
assert F(1000,999)+F(1,1000) < F(3,2)
assert 10000 < 14*1000**11

def root_floor(n):
    lo,hi=0,1
    while hi**3<=n: hi*=2
    while hi-lo>1:
        j=(lo+hi)//2
        if j**3<=n:lo=j
        else:hi=j
    assert lo**3<=n<(lo+1)**3
    return lo

def log_unit(v,steps=40):
    assert 1<=v<=2
    w=(v-1)/(v+1)
    lo=2*sum((w**(2*i+1)/F(2*i+1) for i in range(steps)),F(0))
    hi=lo+2*w**(2*steps+1)/((2*steps+1)*(1-w*w))
    return lo,hi

def log_pos(v):
    i=0
    while v>=2: v/=2;i+=1
    x,y=log_unit(v);u,w=log_unit(F(2))
    return x+i*u,y+i*w


Q=88448270253;T=F(root_floor(Q*10**18),10**6)
U=F(29,5)
assert T==F(4455499999,10**6) and T**3<=Q<(T+F(1,10**6))**3
assert 2*232413-3<Q and U<Q and F(34,100)*U<2 and 2*U<12<4300
a,b=((T-F(1,2))*v for v in log_pos(U*K*Q**2))
assert 232413<a<b<232414
l=(a*10**7).__floor__();h=(b*10**7).__ceil__()
assert [l,h]==[2324134532254,2324134532255]
ends=[s+6*((232413-s)//6) for s in (14,16)]
cnt=[1+(e-s)//6 for e,s in zip(ends,(14,16))]
assert ends==[232412,232408] and cnt==[38734,38733]
print(l,h,ends,cnt,sum(cnt))
