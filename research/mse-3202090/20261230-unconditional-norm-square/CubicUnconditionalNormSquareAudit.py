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


Q=88448270253
T=F(root_floor(Q*10**18),10**6)
assert T==F(4455499999,10**6) and T**3<=Q<(T+F(1,10**6))**3
e=F(1,10**5)
assert K*Q>10**10 and F(1001,1000)**2*K>1
assert 3-F(4,4300**2)>F(2999,1000)
assert F(1,1)/(3*(1+F(1,10**10)))-2*F(1001,1000)*e/F(2999,1000)>F(33,100)
assert F(1,1)/(F(2999,1000)*(1-F(1,10**10)))+2*F(1001,1000)*e/F(2999,1000)<F(35,100)
assert F(1,1)/F(29,10)+4/(K*Q)+3*F(1001,1000)/65<1
assert F(34,100)*F(29,10)<1
assert F(29,10)*2<6
assert 420<4300**2 and 1400<4300
assert K*4300**4-F(1,4300**2)>4 and (4300-1)**2>2
assert 1<6<4300 and F(1,10**10)+F(2,10**5)<F(1,2)
args=[['baseline',5*K*Q],['integral_order',F(29,10)*K*T**4],['strong_norm',F(29,10)*K*Q**2]]
rows=[]
for tag,y0 in args:
    a,b=((T-F(1,2))*v for v in log_pos(y0))
    n=a.__floor__();assert n<a<b<n+1
    L=(a*10**7).__floor__();H=(b*10**7).__ceil__();assert H-L==1
    ends=[r+6*((n-r)//6) for r in (14,16)]
    counts=[1+(v-r)//6 for v,r in zip(ends,(14,16))]
    rows.append([tag,n,*ends,*counts,sum(counts),L,H])
    print(tag,n,ends,counts,sum(counts),L,H)
print('rows SHA-256',sha256(dumps(rows,separators=(",",":")).encode()).hexdigest())
