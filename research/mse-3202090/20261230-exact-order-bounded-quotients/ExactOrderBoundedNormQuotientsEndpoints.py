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

CUTS=[[1,232413],[2,234219],[3,235501],[4,236495],[5,237307],[6,237994],[7,238589],[8,239114],[9,239583],[10,240008],[11,240395],[12,240752],[13,241082],[14,241389],[15,241677],[16,241947],[24,243665],[32,244902],[48,246663],[64,247922],[96,249705],[128,250975],[192,252770],[256,254046],[384,255847],[512,257125],[768,258929],[1024,260209],[2048,263295],[4096,266382],[8192,269469],[16384,272557],[32768,275645],[65536,278733]]
Q=88448270253
T=F(root_floor(Q*10**18),10**6)
assert T==F(4455499999,10**6)
prev=0
for J,m in CUTS:
    U=F(29,10)*(J+1)
    assert m<10**6 and U<Q and m>prev
    a,b=[(T-F(1,2))*c for c in log_pos(U*K*Q**2)]
    assert F(m)<a<b<m+1
    a=(a*10**7).__floor__();b=(b*10**7).__ceil__()
    assert b==a+1
    print(J,m,a,b)
    prev=m
L=[14,16]
counts=[(m-r)//6+1 for r in L]
last=[r+6*(c-1) for r,c in zip(L,counts)]
print(m,*last,*counts,sum(counts))
