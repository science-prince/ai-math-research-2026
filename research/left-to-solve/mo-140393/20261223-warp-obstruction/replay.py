"""Exact rational Laurent arithmetic, then direct evaluation of six Lie rows."""
from fractions import Fraction as Q
from itertools import product
import random

CAP, OUT = 23, 14
def add(*ps):
    z = {}
    for p in ps:
        for j,v in p.items():
            z[j]=z.get(j,Q(0))+v
    return {j:v for j,v in z.items() if v}
def mon(j,v=1):
    return {j:Q(v)} if v else {}
def mul(*ps):
    z=mon(0)
    for p in ps:
        w={}
        for j,v in z.items():
            for k,u in p.items():
                if j+k<=CAP:
                    w[j+k]=w.get(j+k,Q(0))+v*u
        z={j:v for j,v in w.items() if v}
    return z
def sc(a,p):
    return {j:Q(a)*v for j,v in p.items() if a*v}
def dr(p):
    return {j+1:-j*v for j,v in p.items() if j*v}
def integ_inf(p):
    assert all(j>=2 for j in p)
    return {j-1:v/(j-1) for j,v in p.items()}
def c(p,j):
    return p.get(j,Q(0))
def inv_unit(p):
    assert c(p,0)==1 and all(j>=0 for j in p)
    w=mon(0)
    for j in range(1,CAP+1):
        w.update(mon(j,-sum(c(p,i)*c(w,j-i) for i in range(1,j+1))))
    return w
def sqrt_unit(p):
    assert c(p,0)==1 and all(j>=0 for j in p)
    w=mon(0)
    for j in range(1,CAP+1):
        w.update(mon(j,(c(p,j)-sum(c(w,i)*c(w,j-i) for i in range(1,j)))/2))
    assert mul(w,w)==p
    return w
def build(cf,ch,tailF,tailH):
    ff=add(mon(0),mon(2,cf),tailF); hh=add(mon(0),mon(2,ch),tailH)
    sqrtH=mul(mon(-1),sqrt_unit(hh))
    F=mul(mon(-2),ff)
    invF=mul(mon(2),inv_unit(ff))
    invH=mul(mon(2),inv_unit(hh))
    invS=mul(mon(1),inv_unit(sqrt_unit(hh)))
    I=integ_inf(mul(invF,invS))
    J=integ_inf(mul(mon(2),invS))
    return F, invH, sqrtH, I,J

def residuals(meta, params, addt=({},)*3, addp=({},)*3, extra=({},)*3):
    F,G,SQ,I,J=meta
    s,V,st,sp,stt,spp,stp=params
    R=add(sc(s,SQ),extra[0]); T=add(sc(-st,I),extra[1]); P=add(sc(sp,J),extra[2])
    Rt=add(sc(st,SQ),addt[0]); Rp=add(sc(sp,SQ),addp[0])
    Tt=add(mon(0,-s),sc(-stt,I),addt[1]); Tp=add(mon(0,V),sc(-stp,I),addp[1])
    Pt=add(mon(0,V),sc(stp,J),addt[2]); Pp=add(mon(0,-s),sc(spp,J),addp[2])
    rr=add(mul(R,dr(G)),sc(2,mul(G,dr(R))))
    rt=add(sc(-1,mul(F,dr(T))),mul(G,Rt))
    rp=add(mul(G,Rp),mul(mon(-2),dr(P)))
    tt=add(sc(-1,mul(R,dr(F))),sc(-2,mul(F,Tt)))
    tp=add(sc(-1,mul(F,Tp)),mul(mon(-2),Pt))
    pp=add(sc(2,mul(mon(-1),R)),sc(2,mul(mon(-2),Pp)))
    return rr,rt,rp,tt,tp,pp

def nothing_below(p,m):
    return all(j>=m for j in p)

rng=random.Random(140393)
count0=count1=count2=count3=0
for c0,c1 in product(range(-3,6),repeat=2):
    mt=build(c0,c1,{}, {})
    for s,V,A,B in [(1,0,2,3),(0,1,4,5),(3,-2,7,1),(-4,6,-7,9)]:
        R=residuals(mt,(s,V,2,-3,A,A,B))
        assert all(nothing_below(r,OUT) for r in R[:3])
        assert all(nothing_below(r,0) for r in R[3:])
        assert [c(r,0) for r in R[3:]]==[(2*c0-c1)*s+A,-c0*V+B,c1*s+A]
        count0+=1
        if c0==c1:
            R=residuals(mt,(s,V,2,-3,-c0*s,-c0*s,c0*V))
            assert all(nothing_below(r,OUT) for r in R),R
            count1+=1

for k,c0,a,b in product(range(1,10),[-3,0,1,4],range(-2,3),range(-2,3)):
    if not (a or b):
        continue
    p=add(mon(k+2,a),mon(k+3,rng.randrange(-3,4)),mon(k+5,rng.randrange(-3,4)))
    q=add(mon(k+2,b),mon(k+3,rng.randrange(-3,4)),mon(k+5,rng.randrange(-3,4)))
    mt=build(c0,c0,p,q)
    s,V,st,sp=(rng.randrange(-8,9) for _ in range(4))
    P=(s,V,st,sp,-c0*s,-c0*s,c0*V)
    raw=residuals(mt,P)
    assert all(nothing_below(r,OUT) for r in raw[:3])
    assert all(nothing_below(r,k) for r in raw[3:])
    oracle=[((k+2)*a-b)*s,-a*V,b*s]
    assert [c(r,k) for r in raw[3:]]==oracle
    count2+=1
    for l in {1,k,max(1,k-1),k+1}:
        j=l+2
        e,u,v,dt,dp,et,ep,ft,fp=(rng.randrange(-9,10) for _ in range(9))
        E=(mon(l+1,e),mon(l+2,u),mon(l+2,v))
        dT=(mon(l+1,dt),mon(l+2,et),mon(l+2,ft))
        dP=(mon(l+1,dp),mon(l+2,ep),mon(l+2,fp))
        corr=residuals(mt,P,dT,dP,E)
        ell=[c(corr[i],l+(4 if i==0 else 1)) for i in range(3)]
        assert ell==[-2*j*e,j*u,-j*v]
        W=[c(r,l) for r in corr[3:]]
        adj=[W[0]-Q(ell[0]-2*j*et,j),W[1]+Q(j*ep-j*ft,j),
             W[2]+Q(ell[0]-2*j*fp,j)]
        assert adj==[c(r,l) for r in raw[3:]]
        count3+=1
print("direct six-row rational Laurent checks: constant",count0,"quadratic truncated",count1,
      "first tail",count2,"arbitrary gauge correction",count3)
