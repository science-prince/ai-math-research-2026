#!/usr/bin/env python3
"""Exact arithmetic for the bivariate Taylor bound at t>=750."""
from fractions import Fraction as F

def R(s): return F(str(s))
def exp_bounds(x):
    assert 0 <= x < 101
    term=total=F(1)
    for j in range(1,101):
        term=term*x/j
        total+=term
    a=x/101
    return total,total+term*a/(1-a)

def check(name, a, b):
    assert a<b, (name,a,b)
    print(f"OK {name}")

t,x,m,k,L=750,R("6.62"),13300,11100,6
d=R("3.005")
rho,mu,c,r,s,g=map(R,("12.9",".515","7.906","6.625",".114555",".1689"))
xlog,gammalog,a,logrho=map(R,("6.62","17.78","7.902","2.557"))
rp,sp=r+1/x,s+F(L,m)
Q=rp*sp*c/L
sig=1-(1-mu)**2/2

check("log t lower",exp_bounds(xlog)[1],t)
check("nonreal relative modulus",1,R("1.000002")*(1-F(1,t*t)))
check("real relative modulus",1+F(1,3*t*t),R("1.000001"))
check("log argument modulus",R("1.000002")/t,F(1,749))
check("ell absolute",3*R("1.000002")/(1-F(1,749)),d)
check("lambda complex part",3*R("1.000001")/(1-R("1.000001")/t**13),4)
check("lambda real part",2,t**15)
check("lambda tiny",F(5,t**13),R(".001"))
check("U nontrivial",5,14)
check("log gamma lower",exp_bounds(gammalog)[1],F(t**3,8))
check("m lower",m,(3*gammalog-R(".001"))*t/d)
check("rank rectangle strict",F(L)/c,r*s)
check("capacity lower",1,Q)
check("capacity strict",Q,(6*g)**2)
check("r+ ceiling",rp,7)
check("width s+ less than one",sp,1)
check("K lower",k,m*x/c)
check("N<mx",L/c+F(L,m*x),1)
check("selected-grid low count delta",Q-1+2*sp*c/L/x,R(".08"))
check("row-multiplicity correction",F(1,4*(k-1)),R(".00003"))
gain=sum((((F(j,20)-R(".08"))**2-R(".00003"))/(j+1) for j in range(2,20)),F())
check("20-band weighted product saving",R(".315"),gain)
check("mu > 1/3",F(1,3),mu)
check("mu < 1",mu,1)
check("mu L log rho upper",rho,exp_bounds(a/(mu*L))[0])
check("rho lower log",exp_bounds(logrho)[1],rho)
check("lambda weighted radius slack",R("6.7")/m,1-a/c)
check("5G1 coefficient",5*g*L*7/2,20)
check("log20",20,exp_bounds(F(3))[0])
check("log m0",m,exp_bounds(F(10))[0])
check("slope for log m",10,R("1.52")*x)
check("scale for log x",x,exp_bounds(F(2))[0])
check("log x derivative startup",4,x)
check("scaled lambda log negative",a+3+(2-R("6.7")+R("1.52"))*x,0)
check("factorial log K0",k,exp_bounds(R("9.4"))[0])
check("factorial slope endpoint",R("9.4")+F(1,2),R(".001")*k)
check("log b upper",c/2*(r+sp/x),exp_bounds(R("4.77")-R("1.501"))[0])
check("log N0",L*k,exp_bounds(R("11.2"))[0])
check("small normalized terms",2*R("11.2")/k+F(2,L*k*k),R(".0021"))
cost=g*L*c*(rp*rho*d/t+sp*(4+rho*d/t/x))
check("archimedean and denominator sum",cost,R("6.5"))
rhs=R(".0021")+R("4.77")-R(".315")+R("6.5")
lhs=(sig*L-1)*logrho
check("uniform normalized contradiction",rhs,lhs)
print(f"EXACT sigma={sig} lhs>{lhs}={float(lhs):.9f} rhs<{rhs}={float(rhs):.9f}")
print(f"EXACT low_band_gain={gain} ~= {float(gain):.12f}")
print(f"EXACT cube_cutoff={t**3}")
