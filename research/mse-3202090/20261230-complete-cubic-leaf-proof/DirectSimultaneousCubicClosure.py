"""Exact rational numerical checks for the direct determinant proof."""
from fractions import Fraction as F
T=6000
Q=238448270253
checks=[]
def ok(label,c):
    assert c,label
    checks.append(label)
def exp_bounds(x,N=145):
    x=F(x)
    term=lo=F(1)
    for k in range(1,N+1):
        term*=x/k
        lo+=term
    r=x/F(N+2)
    assert r<1
    return lo,lo+term*x/(N+1)/(1-r)
def el(x,y): return exp_bounds(x)[1]<y
def eg(x,y): return exp_bounds(x)[0]>y
ok("domain_logt_and_gamma",el(8,T) and el(23,F(T**3,8)))
w=F(1000001,1000000)
u=1+F(1,3*T*T)
ok("reciprocal_roots",F(1)/(1-F(1,T*T))<w and w/T<F(1,5900))
ok("complex_log",3*w/(1-F(1,5900))<F(3002,1000))
ok("real_log",u+F(1,T)<2 and u<2)
ok("perturbation",3*u/(1-u/T**13)<4 and F(2,T**15)<1 and F(5,T**13)<F(1,1000))
ok("real_unit_nontrivial",14>F(5,T**12))
ok("m_floor",(69-F(1,1000))*T/F(3002,1000)>135000)
ok("rank",F(1,3)>F(20,61) and F(1,36)<1)
ok("rounding",135000>20*6444 and F(97,8)>12)
ok("capacity",F(97,8)*F(5,179)*F(61,20)<F(51,50)**2)
ok("Taylor_row_perturbation",F(97,8)*10*5<607 and F(607,T**12)<1 and el(1,3) and 607*3<2000)
ok("direct_small_error",eg(8,2000) and eg(3,20) and (F(135000,61)-3)*8>60)
ok("factorial_and_logN",F(135000*8,61)>17000 and eg(11,17000) and F(23,34000)<F(1,1000))
ok("coefficient_b",eg(F(5999,1000),F(61,2)*(12+F(5,179*8))))
ok("logN",eg(14,40*17000) and F(28,17000)<F(2,1000))
rhs=F(2,1000)+F(75,10)+F(17,100)*20*61*(
    F(97,8)*20*F(3002,1000*T)+F(5,179)*(4+20*F(3002,1000*T*8))
)
lhs=19*F(299,100)
ok("determinant_gap",rhs<F(55847,1000)<lhs and el(F(299,100),20))
ok("joins_prior_q_cover",T**3==216000000000 and T**3<Q)
print("all exact margin checks passed:",len(checks))
print("lower left",lhs,"upper right",rhs,"gap",lhs-rhs)
print("q strict endpoint",T**3,"covered through",Q)
