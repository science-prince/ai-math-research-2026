"""Exact independent finite checks for the Hessian-defect packet."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from random import Random
from math import comb, prod

def moment(key, par):
    a,b,c,d,e = par
    occ = [key.count(i) for i in range(4)]
    s = sorted(occ)
    if s == [0,0,0,4]:
        return d if occ[3] == 4 else a
    if s == [0,0,2,2]:
        return c if occ[3] == 2 else b
    if s == [1,1,1,1]:
        return e
    return 0

base = (8,2,2,1,2)
iso = (3,1,1,3,0)
mix = (99,25,25,15,24)
basis = [(0,0),(1,1),(2,2),(3,3),(0,1),(1,2),(2,0),(2,3),(0,3),(1,3)]
mat = lambda par: [[moment(i+j,par) for j in basis] for i in basis]
A,B,C=map(mat,(base,iso,mix))
assert all(C[i][j] == 12*A[i][j]+B[i][j] for i,j in product(range(10),repeat=2))
assert len(set(combinations_with_replacement(range(4),4)))==35

def eval_q(get):
    return sum(y*get(k) for y,k in [(1,(0,0,1,1)),(1,(1,1,2,2)),(1,(2,2,0,0)),(1,(3,)*4),(-4,(0,1,2,3))])

trace=lambda f: sum(f((i,i,j,j)) for i,j in product(range(4),repeat=2))
got=tuple((trace(lambda k:moment(k,q)),eval_q(lambda k:moment(k,q))) for q in (base,iso,mix))
assert got == ((49,-1),(24,6),(612,-6))
assert -F(-6,8*612)==F(1,816)
entry_checks = 0
for k in product(range(4),repeat=4):
    assert moment(k,mix)==moment(tuple(reversed(k)),mix)==moment(tuple(sorted(k)),mix)
    assert moment(k,mix) == 12*moment(k,base)+moment(k,iso)
    entry_checks += 1

# The 10 leading principal minors, without any SOS formula.
def det(L):
    L = [list(map(F,row)) for row in L]
    d=F(1)
    for i in range(len(L)):
        p=next((j for j in range(i,len(L)) if L[j][i]),None)
        if p is None:
            return F(0)
        if p != i:
            L[i],L[p] = L[p],L[i]
            d=-d
        u=L[i][i]
        d *= u
        for j in range(i+1,len(L)):
            k=L[j][i]/u
            for h in range(i+1,len(L)):
                L[j][h]-=k*L[i][h]
            L[j][i]=0
    return d

minors=[det([r[:k] for r in C[:k]]) for k in range(1,11)]
assert min(minors)>0
assert all(d.denominator==1 for d in minors)
print(f"full tensor: {entry_checks} ordered entries and 35 symmetrized monomials, all match")
print(f"trace/Q separation: {got}; unit-trace coordinate gap >= {F(1,816)}")
print("10 exact positive leading minors:", *(d.numerator for d in minors))

def form(M,v): 
    return sum(M[i][j]*v[i]*v[j] for i,j in product(range(10),repeat=2))

rng=Random(132087)
coefficient_tests=0
for v in [tuple(1 if i==j else 0 for i in range(10)) for j in range(10)]+[tuple(F(rng.randrange(-15,16),rng.randrange(1,12)) for _ in range(10)) for _ in range(512)]:
    a,b,c,d,*u=v
    S=a+b+c
    d3=(a-b)**2+(b-c)**2+(c-a)**2
    A0=2*d3+(2*S+d)**2+2*sum((u[i]+u[i+3])**2 for i in range(3))
    B0=(S+d)**2+2*sum(t*t for t in v[:4])+sum(t*t for t in u)
    assert form(A,v)==A0 and form(B,v)==B0
    assert form(C,v)==12*A0+B0>=sum(t*t for t in v)>0
    coefficient_tests += 1
print(f"{coefficient_tests} exact rational quadratic forms agree with independently assembled matrix blocks")

nonneg_tests = 0
for a in product(range(-5,6),repeat=4):
    x,y,z,w=a
    val=eval_q(lambda k:prod(a[i] for i in k))
    if x*z>=0:
        comp=y*y*(x-z)**2+(x*z-w*w)**2+2*x*z*(y-w)**2
    else:
        comp=y*y*(x+z)**2+(x*z+w*w)**2-2*x*z*(y+w)**2
    assert val==comp>=0
    if any(a):
        sqnorm=sum(t*t for t in a)
        v=lambda k:F(prod(a[i] for i in k),sqnorm**2)
        assert trace(v)==1 and eval_q(v)>=0
        assert max(abs(v(k)-F(moment(k,mix),612)) for k in ((0,0,1,1),(1,1,2,2),(2,2,0,0),(3,3,3,3),(0,1,2,3)))>=F(1,816)
    nonneg_tests += 1
print(f"{nonneg_tests} quartic sign checks; {nonneg_tests-1} exact normalized directional tensors")

# Integrate polynomials exactly on [-1,1]^2. The factor (1-x²)^3(1-y²)^3
# makes the diagnostic functions compact C² after zero extension.
def mul(P,Q):
    R={}
    for (i,j),a in P.items():
        for (k,l),b in Q.items():
            ix=(i+k,j+l)
            R[ix]=R.get(ix,0)+a*b
    return {ij:x for ij,x in R.items() if x}
def der(P,index):
    R={}
    for ij,a in P.items():
        if ij[index]:
            ik=list(ij)
            ik[index]-=1
            R[tuple(ik)]=ij[index]*a
    return R
def integ(P):
    return sum(F(4*x,(i+1)*(j+1)) for (i,j),x in P.items() if i%2==j%2==0)
bump={(2*i,2*j):(-1)**(i+j)*comb(3,i)*comb(3,j) for i,j in product(range(4),repeat=2)}

scores=[]
for k in range(40):
    P=mul(bump,{ij:rng.randrange(-5,6) for ij in product(range(3),repeat=2)})
    Hess={(i,j):der(der(P,i),j) for i,j in product(range(2),repeat=2)}
    for i,j,k,l in product(range(2),repeat=4):
        assert integ(mul(Hess[i,j],Hess[k,l]))==integ(mul(Hess[i,k],Hess[j,l]))
    fro=sum(integ(mul(H,H)) for H in Hess.values())
    tr=sum(integ(mul(Hess[i,i],Hess[j,j])) for i,j in product(range(2),repeat=2))
    assert fro==tr>0
    scores.append(fro)
print(f"{len(scores)} exact C² compact polynomial diagnostics and {len(scores)*16} local Hessian-integral index checks")
print("Finite checks only; analytic weak-* classification is a paper proof.")
