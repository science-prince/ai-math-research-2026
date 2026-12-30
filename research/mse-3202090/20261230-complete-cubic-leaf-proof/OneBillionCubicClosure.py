"""Exact positive-Taylor arithmetic for the single-interval cubic proof."""
from fractions import Fraction as F
T=1000
Q=1000000000
x0,m0=F(69,10),18600
rho,L,mu=F(131,10),6,F(209,250)
c,r,s,g=F(323,25),F(603,100),F(7703,100000),F(1691,10000)
rp,sp=r+1/x0,s+F(L,m0)
checks=[]
def ok(k,c):
    assert c,k
    checks.append(k)
def exp_bounds(x,N=130):
    t=z=F(1)
    for j in range(1,N+1):
        t*=x/j
        z+=t
    ratio=x/F(N+2)
    assert 0<=ratio<1
    return z,z+t*x/(N+1)/(1-ratio)
def el(x,y): return exp_bounds(F(x))[1]<y
def eg(x,y): return exp_bounds(F(x))[0]>y
ok("t_and_unit_lower",el(x0,T) and el(F(466,25),F(T**3,8)))
w=F(1000002,1000000)
u=1+F(1,3*T*T)
ok("root_reciprocals",1/(1-F(1,T*T))<w and w/T<F(1,999))
ok("ell_upper",3*w/(1-F(1,999))<F(3004,1000))
ok("ell_real_lower",u+F(1,T)<2 and u<2)
ok("nontriviality_and_lambda",3*u/(1-u/T**13)<4 and F(2,T**15)<1 and F(5,T**13)<F(1,1000) and F(5,T**12)<14)
ok("m_lower",(3*F(466,25)-F(1,1000))*T/F(3004,1000)>m0)
ok("rank_and_capacity",r*s>F(L)/c and s<1 and rp*sp*c/L<(6*g)**2)
ok("K_and_factorial",m0*x0/c>9900 and eg(F(93,10),9900) and F(98,10)/9900<F(1,1000))
ok("determinant_b",eg(F(3669,1000),c*(r+sp/x0)/2))
ok("N_log_term",eg(F(12),12*9900) and F(24,9900)<F(25,10000))
ok("error_row",F(L,2)*rp*5<93 and F(93,T**12)<1 and el(1,3) and 93*3<300 and eg(6,300) and x0>6)
# Explicit two strict exponential comparisons for rho bound in use.
ok("rho_log_upper_and_margin",eg(F(12905,1000)/(mu*L),rho)
   and (m0*(1-F(12905,1000)/c)-3)*x0>F(12905,1000))
sigma=2*mu-mu*mu
left=(sigma*L-1)*F(2572,1000)
right=F(25,10000)+F(517,100)+g*L*c*(rp*rho*F(3004,1000*T)+sp*(4+rho*F(3004,1000*T)/x0))
ok("rho_log_lower_and_main_gap",el(F(2572,1000),rho) and right<F(12419604,1000000)<left
   and left==F(12444940928,1000000000))
ok("portable_cutoff",T**3==Q and Q<1000000001)
print("all exact margin checks passed:",len(checks))
print("left lower",left,"right upper",right,"gap",left-right)
print("strict base bound",T**3,"portable interval upper exclusive",1000000001)
