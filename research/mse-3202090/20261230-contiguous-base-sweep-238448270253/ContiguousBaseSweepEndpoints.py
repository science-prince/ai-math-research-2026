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


from sys import argv
Q=int(argv[1])
assert Q>=153448270253 and (Q-153448270253)%(5*10**9)==0
T=F(root_floor(Q*10**18),10**6)
for name,y in (
    ("all_signs_baseline",F(29,10)*K*Q**2),
    ("q_divides_n_negative",F(1499,1000)*K*Q**3),
    ("q_divides_n_positive",F(249,1000)*K*Q**4)):
    a,b=[(T-F(1,2))*x for x in log_pos(y)]
    n=a.__floor__()
    assert n<a<b<n+1
    al,bu=(a*10**7).__floor__(),(b*10**7).__ceil__()
    assert bu==al+1
    endpoints=[r+6*((n-r)//6) for r in (14,16)]
    counts=[(n-r)//6+1 for r in (14,16)]
    print(name,n,al,bu,*endpoints,*counts,sum(counts))
