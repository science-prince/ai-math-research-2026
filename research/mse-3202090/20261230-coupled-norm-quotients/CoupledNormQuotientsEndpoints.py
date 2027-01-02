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


from math import isqrt
CUTS=[[65536,278733],[131072,281821],[262144,284908],[524288,287996],[1048576,291084],[2097152,294172],[4194304,297260],[8388608,300348]]
Q=88448270253
T=F(root_floor(Q*10**18),10**6)
assert T==F(4455499999,10**6) and T>4455
def ceil(a,b):
    return (a+b-1)//b
def cap(m,J):
    s=isqrt(116*(J+1)//5)
    if 5*s*s<116*(J+1):s+=1
    assert 5*(s-1)**2<116*(J+1)<=5*s*s
    return s+ceil(58*(J+1),50*4455)+ceil(J+m*m+m+5,Q)+1
for J,m in CUTS:
    U=F(29,10)*(J+1)
    assert U<Q and m<338676
    lo,hi=[(T-F(1,2))*v for v in log_pos(U*K*Q**2)]
    assert m<lo<hi<m+1
    a,b=(lo*10**7).__floor__(),(hi*10**7).__ceil__()
    assert b==a+1
    print(J,m,a,b,cap(m,J))
first=[14,16]
last=[r+6*((m-r)//6) for r in first]
cnt=[(m-r)//6+1 for r in first]
print(m,*last,*cnt,sum(cnt))
