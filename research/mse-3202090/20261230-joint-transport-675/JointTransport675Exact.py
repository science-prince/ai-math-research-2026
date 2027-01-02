#!/usr/bin/env python3
"""Exact arithmetic checks for the joint transport determinant at t=675."""
from fractions import Fraction as F

def exp_interval(x, steps=100):
    assert 0 <= x < steps+2
    term = acc = F(1)
    for j in range(1,steps+1):
        term *= x/j
        acc += term
    return acc, acc + (term*x/(steps+1))/(1-x/(steps+2))

Y = [
 [135,218,269,309,344,374,402,428,452,475,496],
 [406,446,480,511,539,564,588,611,632,653,672],
 [676,702,725,748,769,790,809,828,846,863,880],
]
B = [
 [102020,-240872,-523069,-771151,-994908,-1199637,-1388693,-1564399,-1728464,-1882205,-2026662],
 [918178,747604,593741,453411,324515,205553,95392,-6855,-101905,-190351,-272687],
 [2550494,2475981,2408506,2347417,2292180,2242352,2197554,2157464,2121799,2090311,2062782],
]
A,C=F('3.018'),F('5.58')
T,x0,m0,L,K0,R0=675,F('6.514'),12600,6,10370,44
rho,mu,c,r,s,g,E,ap = map(F,['12.9','.515','7.909','6.625','.1146','.16902','3.005','7.902'])
rp,sp=r+1/x0,s+F(L,m0)
Q=rp*sp*c/L
xB=c*(r+sp/x0)/2
qcut=T**3
for key,x,z,upper in [
    ('x0',x0,T,True),('log2',F('.7'),2,False),('rho-lower',F('2.557'),rho,True),
    ('a-upper',ap/(mu*L),rho,False),('b-arg',F('3.269'),xB,False),
    ('log-K0',F('9.25'),K0,False),('log-N0',F('11.05'),L*K0,False),
    ('log-m0',F(10),m0,False),('log-x0',F(2),x0,False),('log-20',F(3),20,False),
]:
    lo,hi=exp_interval(x)
    assert (hi<z if upper else lo>z), key
    print('exp',key,'strict')
rows = []
for i in range(3):
    tau=F(2*i+1,2)
    bounds=[F(b,10**6) for b in B[i]]
    assert all(l>r for l,r in zip(bounds,bounds[1:]))
    for j,(n,upper) in enumerate(zip(Y[i],bounds)):
        x=F(n,1000)
        d=F(j,10)
        z=(1-x)/(1+x)
        log_upper=-2*sum((z**(2*k+1)/F(2*k+1) for k in range(32)),F(0))
        trial=2*d*(log_upper-1)+(A*tau+2*d/x)**2/(4*C)
        assert trial<upper,(i,j)
    integral=(bounds[0]+2*sum(bounds[1:-1])+bounds[-1])/20
    defect=(bounds[0]-bounds[-1])/K0
    rows.append(integral+defect)
    print('row',i+1,'points',len(bounds),'trap+end-over-K0',rows[-1])
row_avg=sum(rows)/3
col_cap=C*Q*F(R0+1,3*(R0-1))
factorial_loss=(F('9.25')+F('.5'))/K0
b_worst=F('3.269')+F('1.501')
small=2*F('11.05')/K0+F(2,L*K0*K0)
err=ap+3+(2-F('6.7')+F('1.54'))*x0
qcost=4*g*L*c*sp
sigma=1-(1-mu)**2/2
rhs=F('.0022')+F('4.77')+F('3.692')+F('.463')+F('2.002')
lhs=(sigma*L-1)*F('2.557')
checks=[
 ('root-log',3/(1-F(1,T)-F(1,T*T))<E),
 ('lambda-floor',F(5,T**13)<F('.001')),
 ('norm-2',(1+F(1,16))*(1+F(1,4))**2<2),
 ('q-forces-gamma16',qcut>8*16),
 ('m-floor',T*(9*x0-F('2.101'))/E>m0),
 ('K-floor',m0*x0/c>K0),
 ('R-floor',r*x0>R0-1),
 ('rank',r*s*c>L),
 ('geometry',1<Q<(L*g)**2),
 ('small-N',L/c+F(L,m0)/x0<1),
 ('small-R',rp<7),
 ('small-S',sp<1),
 ('scale-G',5*g*L*7/2<20),
 ('scale-gap',1-ap/c>F('6.7')/m0),
 ('scale-m',10<F('1.54')*x0),
 ('scale-x',x0>4),
 ('scale-error',err<0),
 ('transport-A',rho*E*c*(r+sp/x0)/T<A),
 ('transport-row',row_avg<F('.463')),
 ('transport-col',col_cap<F('2.002')),
 ('factorials',factorial_loss<F('.001') and b_worst<=F('4.77')),
 ('tiny-terms',small<F('.0022')),
 ('denominator',qcost<F('3.692')),
 ('terminal',lhs>rhs),
]
for name,ok in checks:
    assert ok,name
    print('rational',name,'strict')
floor6=lambda a:(10**6*a).__floor__()
lanes=(qcut-1-25)//24+1
assert 25+24*(lanes-1)<qcut<=25+24*lanes
print('qcut',qcut,'lanes',lanes,'last',25+24*(lanes-1),
      'rowfloor6',floor6(row_avg),'colfloor6',floor6(col_cap),'A-floor6',floor6(rho*E*c*(r+sp/x0)/T))
print('lhs',lhs,'rhs',rhs,'margin',lhs-rhs)
