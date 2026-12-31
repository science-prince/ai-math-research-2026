#!/usr/bin/env python3
"""Exact constants for the 645 quantile-capacity paper proof. No q sweep."""
from fractions import Fraction as Q
from math import factorial

def ln_between(x, pieces=24):
    assert x > 0
    if x < 1:
        low, high = ln_between(1/x, pieces)
        return -high, -low
    power = 0
    while x >= 2:
        x /= 2
        power += 1
    def small(y):
        z = (y-1)/(y+1)
        lo = sum((2*z**(2*k+1)/(2*k+1) for k in range(pieces)), Q())
        hi = lo + 2*z**(2*pieces+1)/((2*pieces+1)*(1-z*z))
        return lo, hi
    a,b=small(x)
    c,d=small(Q(2))
    return a+power*c,b+power*d

def exp_lower(x,pieces=20):
    return sum((x**j/factorial(j) for j in range(pieces)),Q())

T=645
L=6
x0=Q(6469,1000)
m0=12045
K0=9851
r0=Q(53,8)
s0=Q(573,5000)
c0=Q(7909,1000)
rho=Q(129,10)
mu=Q(103,200)
E=Q(601,200)
A=Q(1579,500)
C2=Q(279,50)
beta=Q(247,500)
rplus=r0+1/x0
splus=s0+Q(L,m0)
shape=rplus*splus*c0/L

assert ln_between(Q(T))[0] > x0
assert 3/(1-Q(1,T)-Q(1,T*T)) < E
assert 1+Q(1,3*T*T)<Q(1001,1000)
assert Q(1001,1000)/T**13<Q(1,100)
assert 3*Q(1001,1000)/(1-Q(1,100))<4
assert 5/T**13 < Q(1,1000)
assert 5*Q(T)**(1-14) < Q(14,T)
assert 2 < T**15
assert 1+Q(1,3*T) < T and Q(T**3,8)>16
assert Q(17,16)*Q(5,4)**2<2
assert ln_between(Q(2))[1]<Q(7,10)
assert ((9*x0-Q(2101,1000))*T/E)>m0
assert (m0*x0/c0).__floor__()==K0
assert r0*x0>42
assert r0*s0*c0>L
assert rplus<7 and splus<1
assert (1-Q(L,1)/c0)*m0*x0 > L
assert 1<shape<Q(19,72)/(Q(3,4)-beta)
assert (Q(3,4)-Q(19,72)/shape)<beta
assert 5*beta*7<20

assert rho*E*c0*(r0+splus/x0)/T < A
assert c0*(r0+splus/x0)/2 < exp_lower(Q(3269,1000))
assert ln_between(Q(10370))[1]<Q(925,100)
assert ln_between(Q(6*10370))[1]<Q(1105,100)
assert K0<10370
a=Q(7902,1000)
assert mu*L*ln_between(rho)[1]<a
assert 1-a/c0>Q(67,10*m0)
assert ln_between(Q(m0))[1]<Q(154,100)*x0
assert ln_between(x0)[1]<2 and x0>4
assert ln_between(Q(20))[1]<3
assert a+3+(2-Q(67,10)+Q(154,100))*x0<0

vnums=(
 (135,218,269,309,344,374,402,428,452,475,496),
 (406,446,480,511,539,564,588,611,632,653,672),
 (676,702,725,748,769,790,809,828,846,863,880),
)
nodes=[]
mean=Q()
scale=10**6
for tau,vals in zip((Q(1,2),Q(3,2),Q(5,2)),vnums):
    row=[]
    for j,n in enumerate(vals):
        d=Q(j,10)
        v=Q(n,1000)
        log_upper=ln_between(v)[1]
        up=2*d*(log_upper-1)+(A*tau+2*d/v)**2/(4*C2)
        b=(scale*up).__floor__()+1
        assert up < Q(b,scale)
        row.append(b)
    assert all(a>b for a,b in zip(row,row[1:]))
    nodes.append(tuple(row))
    mean+=(Q(row[0]+row[-1],2)+sum(row[1:-1]))/(10*scale)
    mean+=Q(row[0]-row[-1],scale*K0)
row_bound=mean/3
col_bound=C2*shape*Q(44,126)
norm_bound=8*beta*c0*splus
width_bound=Q(3269,1000)+Q(3,2)+Q(975,100*K0)
small_bound=Q(221,10*K0)+Q(2,L*K0*K0)
budget=row_bound+col_bound+norm_bound+width_bound+small_bound
literal_upper=Q(109767,10000)
sigma=1-(1-mu)**2/2
assert ln_between(rho)[0]>Q(2557,1000)
lower=(sigma*L-1)*Q(2557,1000)
assert row_bound<Q(602609799,10**9)
assert budget<literal_upper<lower
assert lower-literal_upper==Q(155561,40000000)

for S in range(1,18):
    for n in range(0,90):
        d,z=divmod(n,S)
        w=sum(j//S for j in range(n))
        assert w==S*d*(d-1)//2+z*d
        assert 2*S*w == n*n-S*n+z*(S-z)
        assert n*n-S*n <= 2*S*w

before=(675**3-2)//24
after=(T**3-2)//24
assert (T**3,after,before-after)==(268336125,11180671,1633782)
print("nodes/1e6:",nodes)
print("capacities: R>=43, K>9851, G1=.494*N*R, G2=.494*N*S")
print("row / column / norm / width / small:",*[round(float(x),10) for x in (row_bound,col_bound,norm_bound,width_bound,small_bound)])
print("budget rounded:",round(float(budget),12))
print("exact upper/ lower:",literal_upper,lower,"margin >=",lower-literal_upper)
print("q cutoff:",T**3,"grid lanes:",after,"removed:",before-after)
print("PASS: exact scalar, tangent and floor-identity checks; no q enumeration, no Lean.")
