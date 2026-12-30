"""Exact rational margin replay; no determinant, external theorem or Lean check."""
from fractions import Fraction as F
Q=88448270253
qchecked=323448270253
T=4455
R0=26
X0=8
m0=14
records=[]
def do(label,condition):
    assert condition,label
    records.append(label)
def exp_bounds(x,N=140):
    x=F(x)
    a=b=F(1)
    for j in range(1,N+1):
        a*=x/j
        b+=a
    r=x/F(N+2)
    assert r<1
    return b,b+a*x/(N+1)/(1-r)
def explt(x,y): return exp_bounds(x)[1]<y
def expgt(x,y): return exp_bounds(x)[0]>y
def doint():
    do("domain_t_lower",T**3<Q and expgt(8,0) and explt(8,T))
    do("domain_x_upper",expgt(10,F(30001,2)))
    do("domain_R_lower",explt(26,F(49995,10000)*Q))
    w=F(1000001,1000000)
    do("root_reciprocal",F(1)/(1-F(1,T*T))<w and w/T<F(1,4400))
    do("upper_complex_log",3*w/(1-F(1,4400))+w*w/(T*(1-F(1,4400**2)))<F(3002,1000))
    do("real_log_remainder",F(3,2)/(1-F(1,T))+1/(1-F(1,T*T))<F(2501,1000))
    do("lower_real_log",3/(1+F(1,3*T*T))-F(2501,1000*T)>F(2998,1000))
    u=1+F(1,3*T*T)
    do("lambda_bound",3*u/(1-u/T**(m0-1))<4 and F(2,T**(m0+1))<1 and F(5,T**(m0-1))<F(1,1000))
    do("m_scaled_log",(3+F(1,1000*R0))/F(2998,1000)<F(1002,1000) and F(1002,1000)*F(3002,1000)<F(301,100))
    do("grid_rounding",F(1,X0)==F(1,8) and 185+F(20,R0)<186 and 12*185>2200 and 110*R0*X0>22000)
    do("cauchy_capacity",F(97,8)*186/2200 < F(51,50)**2)
    do("row_error_bound",F(97,8)*10*10*5<6100 and F(6100,T**13)<1 and 6100*3<20000 and explt(1,3))
    do("small_vs_determinant",expgt(10,20000) and explt(F(299,100),20) and expgt(3,20)
       and 100*R0*X0>80)
    do("factorial_bound",expgt(11,22000) and F(23,44000)<F(1,1000))
    do("weight_b_bound",expgt(F(6799,1000),F(12*15000+F(186,8),220)))
    do("log_n_bound",expgt(14,40*22000) and F(28,22000)<F(2,1000))
    do("a2_bound",20*F(3002,1000*T)<F(2,1000)*X0)
    rhs=F(2,1000)+F(83,10)+F(17,550)*(F(97,8)*F(602,10)+186*F(4002,1000))
    lhs=19*F(299,100)
    do("determinant_gap",rhs==F(5387118,100000) and lhs-rhs==F(293882,100000) and rhs<lhs)
    endpoint=F(13401,2)**3
    do("box_joins_full_base_coverage",endpoint==F(2406642720201,8) and endpoint<qchecked)
    print("all exact margin checks passed:",len(records))
    print("lower left",lhs,"upper right",rhs,"gap",lhs-rhs)
    print("q strict endpoint",endpoint,"covered through",qchecked)
doint()
