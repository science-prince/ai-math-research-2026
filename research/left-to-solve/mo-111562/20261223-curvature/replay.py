from fractions import Fraction as F
from math import comb
from itertools import product
from random import Random

rng = Random(111562)
def integ(p):
    return sum((F(2)*p[i]/(i+1) for i in range(0,len(p),2)), F())
def mul(p,q):
    x=[F()]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            x[i+j]+=a*b
    return x

# Directly integrate two independently squared polynomials, not a beta recursion.
moments=0
for n in range(1,51):
    x=[F() for _ in range(2*n+1)]
    for i in range(n+1):
        x[2*i]=F((-1)**i*comb(n,i))
    d=[i*x[i] for i in range(1,len(x))]
    norm=integ(mul(x,x))
    K=integ(mul(d,d))/norm
    P=integ([F(),F()]+mul(x,x))/norm
    assert K==F(n*(4*n+1),2*(2*n-1))
    assert P==F(1,4*n+3)
    assert 4*K*P==1+F(3,(2*n-1)*(4*n+3))
    for h in [(1,), (1,3), (2,3,7), (1,2,5,8)]:
        # Separate slit scales a_i^2=h_i: squared gradient norm gains h_i
        # and each weighted moment h_i^2 Var_i gains h_i.
        Ks=sum(k*K for k in h)
        Ps=sum(k*k*P/k for k in h)
        assert 4*Ks*Ps==sum(h)**2*(1+F(3,(2*n-1)*(4*n+3)))
        moments+=1

# Discrete-from-continuum check: independent direct integrals of piecewise
# linear u and affine drift x, with exact inner product and boundary flux.
paths=0
for length in range(3,21):
    for _ in range(50):
        u=[F()]+[F(rng.randrange(-15,16),rng.randrange(1,10)) for _ in range(length-2)]+[F()]
        nodes=[F(-3)]
        for i in range(len(u)-1): nodes.append(nodes[-1]+F(rng.randrange(1,7),rng.randrange(1,9)))
        mass=F(); drift=F(); kin=F(); weighted=F()
        for a,b,p,q in zip(nodes,nodes[1:],u,u[1:]):
            h=b-a
            ul=[p,q-p]
            xl=[a,h]
            def int01(poly):return sum((c/F(i+1) for i,c in enumerate(poly)),F())
            ss=mul(ul,ul)
            mass+=h*int01(ss)
            drift+=(q-p)*int01(mul(xl,ul))
            kin+=(q-p)**2/h
            weighted+=h*int01(mul(mul(xl,xl),ss))
        assert mass+2*drift==0
        assert mass*mass<=4*kin*weighted
        paths+=1

# Compare exact differences and directly calculated remainder in ball and
# square. All formulas divide out pi^2, so the oracle is rational.
chords=0
for R,n in product([F(1,3),F(1),F(3,2),F(11,4),F(5)],range(2,402)):
    z=R/n
    s=z*z
    vg=1/(R*R-s)
    lin=1/(R*R)+s/R**4
    assert vg-lin==s*s/(R**4*(R*R-s))>=0
    vg=1/(R-z)**2
    lin=1/R**2+2*z/R**3
    assert vg-lin==z*z*(3*R-2*z)/(R**3*(R-z)**2)>0
    chords+=1

scales=0
for E in [F(i,j) for i in range(1,26) for j in range(1,20)]:
    for p in (1,2,3,4,5,6):
        K=F(p,p+2)*E
        P=F(2,p+2)*E
        if p==1:
            assert (P*P)*(4*K)==F(16,27)*E**3
        if p==2:
            assert P*(4*K)==E*E
        assert 2*K==p*P and K+P==E
        assert K**p*P**2 == F(p,2)**p*P**(p+2)
        scales+=1
print("direct polynomial tensor uncertainty:",moments,"instances, 50 orders")
print("exact piecewise-linear integration by parts:",paths,"paths")
print("ball and square local Taylor residuals:",chords,"pairs")
print("variational virial/dilation:",scales,"exact cases")

