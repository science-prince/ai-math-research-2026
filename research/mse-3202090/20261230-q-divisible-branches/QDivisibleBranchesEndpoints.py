"""Exact rational atanh series for each bounded norm-quotient stage."""
from fractions import Fraction as F
K=F(9999,10000)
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
assert T==F(4455499999,10**6) and F(4455)<T
assert Q>297000**2 and Q>10**10
assert F(49,40)**2>F(3,2)
assert F(9000,4455**2)<F(454,10**6)
assert 24*F(49,40)/297000<F(100,10**6)
assert F(6006,1000*4455)+16*F(49,40)/(Q*297000)<F(1350,10**6)
assert 2*F(1499,1000)+F(454+100+1350,10**6)<3
assert (F(2001,1000)**2*F(249,1000))<F(999,1000)**2
assert 2/(K*Q**2)<F(1,1000)
assert F(2)/(K*(1-F(1,10**5)))<F(2001,1000)
for name,U,e in (('negative',F(1499,1000),3),('positive',F(249,1000),4)):
    a,b=[(T-F(1,2))*v for v in log_pos(U*K*Q**e)]
    m=a.__floor__()
    assert m<a<b<m+1
    a,b=(a*10**7).__floor__(),(b*10**7).__ceil__()
    assert b==a+1
    L=[14,16]
    counts=[(m-r)//6+1 for r in L]
    last=[r+6*(c-1) for r,c in zip(L,counts)]
    print(name,m,a,b,*last)
