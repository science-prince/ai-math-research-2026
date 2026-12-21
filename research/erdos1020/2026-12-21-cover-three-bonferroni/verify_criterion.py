#!/usr/bin/env python3
"""Exact rational certificates for the rank-five third-cover criterion."""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import comb, isqrt

@dataclass(frozen=True)
class P:
    m: int
    n: int
    @property
    def R(self): return self.m+2
    @property
    def N(self): return self.n-self.R

def fields(P):
    m,N,R=P.m,P.N,P.R
    C=comb(N,4)
    theta=Q(comb(N,3),C)
    phi=Q(comb(N,2),C)
    E=Q(C,comb(N-4,4))
    E2=Q(C,comb(N-8,4))
    beta=comb(m,2)*E
    gamma=4*theta*beta
    kappa=comb(m,3)*E*E2
    B=comb(R,2)
    B3=comb(R,3)
    K=comb(m,2)-1
    Ccap=2*m+1
    T=3*m+3*m*theta+m*phi
    a=(T-(2*m+1))/m
    b=Q(m-1,m)
    A=theta*(K-Ccap)
    V=theta*(B-K)
    G=phi*(B3-m)
    return theta,phi,beta,gamma,kappa,a,b,A,V,G

def scale_roots(D,S=10**6):
    u=isqrt(isqrt(S**4//D))
    up=Q(u+(u**4*D < S**4),S)
    low3=Q(isqrt(isqrt(S**4//D**3)),S)
    low2=Q(isqrt(S**2//D),S)
    assert up**4>=Q(1,D) and low3**4<=Q(1,D**3) and low2**2<=Q(1,D)
    return up,low3,low2

def bernstein(poly,lo,hi):
    d=max(poly)
    span=hi-lo
    power=[sum((q*comb(i,j)*lo**(i-j)*span**j for i,q in poly.items() if i>=j), Q(0)) for j in range(d+1)]
    return [sum((power[j]*Q(comb(k,j),comb(d,j)) for j in range(k+1)),Q(0)) for k in range(d+1)]

def prove_poly(pol,up,max_depth=7):
    pending=[(Q(0),up,0)]
    minima=[]
    while pending:
        lo,hi,d=pending.pop()
        ys=bernstein(pol,lo,hi)
        y=min(ys)
        if y>=0:
            minima.append(y)
        else:
            if d==max_depth: return None
            mid=(lo+hi)/2
            pending.extend([(lo,mid,d+1),(mid,hi,d+1)])
    return len(minima),min(minima)

def certify(P):
    m,N,R=P.m,P.N,P.R
    if m<7 or N<4*m:
        return 'size',None
    theta,phi,beta,gamma,kappa,a,b,A,V,G=fields(P)
    if not (3*m*theta+m*phi<=3 and (m-2)*theta+m*phi<=2 and a>0 and A>0 and V>0 and G>0):
        return 'hole',None
    D=m-5
    up,l3,l2=scale_roots(D)
    basic=[A-a*gamma/D,A*l3-a,(A+V)*l3+G*l2-a-b]
    if min(basic)<0: return 'linear',basic
    polys=[{0:A,1:-a*m,4:-a*gamma,5:a*beta,9:-a*kappa},
           {0:G,1:V,2:-b*m,5:-b*gamma,6:b*beta,10:-b*kappa},
           {0:Q(1),4:-m-gamma*b/V,6:gamma*G/V,8:beta,12:-kappa}]
    bounds=[prove_poly(poly,up) for poly in polys]
    if any(t is None for t in bounds): return 'poly',bounds
    return 'ok',(up, l3,l2,basic,bounds)

def crossover(m):
    c=comb(5*m-1,5)
    lo=5*m+1
    hi=(14*(m-1)-1)//2
    assert comb(hi,5)-comb(hi-m+1,5)>=c
    while lo<hi:
        v=(lo+hi)//2
        if comb(v,5)-comb(v-m+1,5)>=c: hi=v
        else: lo=v+1
    cut=lo
    assert 5*m<cut and 2*cut<14*(m-1)
    assert comb(cut,5)-comb(cut-m+1,5)>=c
    assert comb(cut-1,5)-comb(cut-m,5)<c
    return cut

if __name__=='__main__':
    ref=P(41,224)
    assert crossover(41)==224
    key,res=certify(ref)
    print('benchmark',key)
    if key=='ok':
        u,l3,l2,basic,bounds=res
        print('grid bounds',u,l3,l2)
        print('linear exact lower bounds',*(str(x) for x in basic))
        for i,(count,val) in enumerate(bounds,1):
            print('Bernstein polynomial',i,'intervals',count,'minimum',val,'(~%.9f)'%val)
    th,ph,*_=fields(ref)
    print('theta',th,'phi',ph,'star',comb(224,5)-comb(184,5),'clique',comb(204,5))
    from collections import Counter
    for label,data in [
        ('fixed M41',[(41,n) for n in range(206,(14*40-1)//2+1)]),
        ('all first crossovers',[(m,crossover(m)) for m in range(41,301)])
    ]:
        ans=[(m,n,certify(P(m,n))[0]) for m,n in data]
        yes=[x[:2] for x in ans if x[2]=='ok']
        print(label,Counter(x[2] for x in ans),'success endpoints',yes[:3],yes[-3:])
        no=[x for x in ans if x[2]!='ok']
        print('remaining sample',no[:6],no[-6:])
