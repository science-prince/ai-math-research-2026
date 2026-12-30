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


# Exact constants for both new estimates.
e=F(1,10**5);u=4300;q=88448270253
assert K*q>10**10 and F(1001,1000)**2*K>1
assert (1-e)**5>F(4,5)
assert (1+e)**2 < F(36,25)*(1-F(1,u**2))
assert (1-F(1,u**2))/(1+e)**2>F(9,10)
assert F(3,4)-F(1,u**2)>F(25,36)
assert F(3,4)-F(1,u**2)>F(2,3)
assert max(5*e,F(6,5)*e,F(4,q)) < F(1,1000)
assert F(1001,1000)**3 < F(101,100)
assert (5+F(1001,1000)*F(6,5))*F(1001,1000)+F(404,100*10**5)<7
assert F(101,100)<2
assert 1/(1-e)<F(1001,1000)
assert 3-F(4,u**2)>F(2999,1000)
assert F(1001,1000)*(1+2*e)/F(2999,1000)<F(17,50)
assert F(17,50)*F(29,10)<1
assert F(1001,1000)*F(6,5)<F(121,100)
assert F(121,100)*F(29,10)*F(1001,1000)<4
assert F(1001,1000)*e<F(1,2)
Q=q
T=F(root_floor(Q*10**18),10**6)
assert T==F(4455499999,1000000) and T**3<=Q<(T+F(1,10**6))**3
base=log_pos(5*K*Q)
rows=[]
for J in [0,1,11,13,23,37,61,100,300,1000,2000,2500,2900]:
    A={'base':base}
    if J:
        A['adj']=log_pos(F(29,10)*K*T**4/J)
        d0,d1=log_pos(K*T**4); x0,x1=log_pos(F(9*J))
        A['disc']=(d0-F(2,3)*x1, d1-F(2,3)*x0)
    tag=max(A,key=lambda z:A[z][0])
    lo,hi=((T-F(1,2))*x for x in A[tag])
    assert all(A[k][1]<A[tag][0] for k in A if k!=tag)
    n=lo.__floor__()
    assert n<lo<hi<n+1
    x=(lo*10**7).__floor__();y=(hi*10**7).__ceil__()
    assert y-x==1
    ends=[r+6*((n-r)//6) for r in (14,16)]
    counts=[1+(v-r)//6 for v,r in zip(ends,(14,16))]
    rows.append([J,tag,n,*ends,*counts,sum(counts),x,y])
    print(J,tag,n,ends,counts,sum(counts),x,y)
print("rows SHA-256",sha256(dumps(rows,separators=(",",":")).encode()).hexdigest())
