from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

class G:
    def __init__(self, x=0, y=0):
        if isinstance(x,G):
            self.x,self.y=x.x,x.y
        else:
            self.x,self.y=F(x),F(y)
    def __add__(self,v):
        v=G(v);return G(self.x+v.x,self.y+v.y)
    __radd__=__add__
    def __neg__(self): return G(-self.x,-self.y)
    def __sub__(self,v):return self+-G(v)
    def __rsub__(self,v):return G(v)+-self
    def __mul__(self,v):
        v=G(v);return G(self.x*v.x-self.y*v.y,self.x*v.y+self.y*v.x)
    __rmul__=__mul__
    def __truediv__(self,v):
        v=G(v);return (self*v.conj()).scale(1/v.abs2())
    def __pow__(self,n):return prod([self]*n,start=G(1))
    def scale(self,c):return G(self.x*c,self.y*c)
    def conj(self):return G(self.x,-self.y)
    def abs2(self):return self.x*self.x+self.y*self.y
    def __eq__(self,v):
        v=G(v);return (self.x,self.y)==(v.x,v.y)

def kernel(x,y):return G(1)/(1+x+y.conj())
def conj_prod(vals):return prod(vals,start=G(1))
def solve(A,b):
    C=[list(row)+[v] for row,v in zip(A,b)];n=len(C)
    for j in range(n):
        i=next(i for i in range(j,n) if C[i][j]!=0)
        C[i],C[j]=C[j],C[i]
        d=C[j][j];C[j]=[z/d for z in C[j]]
        for i in range(n):
            if i==j:continue
            d=C[i][j]
            if d!=0:C[i]=[x-d*y for x,y in zip(C[i],C[j])]
    return [row[-1] for row in C]

def vprod(x,j):return prod((x[j]-v for k,v in enumerate(x) if k!=j),start=F(1))
def W(x):return sum(1/abs(vprod(x,j)) for j in range(len(x)))

def projection(z,ws):
    ss=[G(0,x) for x in ws]
    A=[[kernel(sj,si) for sj in ss] for si in ss]
    b=[kernel(z,s) for s in ss];weights=solve(A,b)
    res=kernel(z,z)-sum(w*kernel(s,z) for w,s in zip(weights,ss))
    assert res.y==0
    return weights,res.x

def explicit(z,ws):
    ss=[G(0,x) for x in ws]
    V=conj_prod((z-s)/(1+z+s.conj()) for s in ss)
    return [V*conj_prod(1+s+t.conj() for t in ss)/
            ((z-s)*conj_prod(s-t for i,t in enumerate(ss) if i!=j))
            for j,s in enumerate(ss)]

def persistence(x):
    # Weights of the linear combination of exact Newton differences,
    # not only of the projection. The normalizer is the full denominator.
    m=len(x)-1
    a=[G(j+1,1-2*j) for j in range(m+1)]
    weights=[sum(a[k].scale(1/vprod(x[:k+1],j)) for k in range(j,m+1))
             for j in range(m+1)]
    for j,w in enumerate(weights):
        assert w.scale(vprod(x,j))==sum(
            a[k].scale(prod(x[j]-x[l] for l in range(k+1,m+1))) for k in range(j,m+1))
    for d in range(m+1):
        md=sum(w.scale(xj**d) for w,xj in zip(weights,x))
        alt=sum(a[k].scale(sum(xj**d/vprod(x[:k+1],j)
                   for j,xj in enumerate(x[:k+1]))) for k in range(d+1))
        assert md==alt

rng=Random(894623)
nproj=nw=0
for n in range(2,7):
    for i in range(45):
        ws=[F(x,19) for x in sorted(rng.sample(range(-20,21),n))]
        z=G(F(rng.choice([-4,-2,2,3,7]),11),F(rng.randint(-19,19),13))
        w,e=projection(z,ws)
        assert explicit(z,ws)==w
        C=1+2*z.x
        assert e==prod((z.x*z.x+(z.y-s)**2)/(z.x*z.x+(z.y-s)**2+C)
                       for s in ws)/C
        nproj+=1;nw+=n
        persistence(ws)
print('Gauss-rational projections and independent residue formula',nproj,'entries',nw)

conv=hom=0
for n in range(2,9):
    for it in range(100):
        x=[F(j,17) for j in sorted(rng.sample(range(-30,31),n))]
        y=[F(j,13) for j in sorted(rng.sample(range(-30,31),n))]
        h=F(rng.randrange(1,10),11);a=F(rng.randrange(-10,11),7)
        val=W(x)
        assert W([a+h*v for v in x])*h**(n-1)==val
        assert W([-v for v in reversed(x)])==val
        hom+=2
        t=F(rng.randrange(1,8),9)
        c=W([(1-t)*u+t*v for u,v in zip(x,y)])
        ref=(1-t)*val+t*W(y)
        if len(set(v-u for u,v in zip(x,y)))>1:assert c<ref
        else:assert c==ref
        conv+=1
print('profile homogeneity/reflection',hom,'strict convex combinations',conv)

moved=out=0
for n,a,beta in product(range(2,6),(F(-2,7),F(1,3),F(5,7)),(F(-7,5),F(-2,3),F(0),F(2,5),F(2))):
    x=[F(j*j+j+1,7) for j in range(n)]
    C=1+2*a;q0=a*a/(a*a+C);K=q0**(n-1)/(a*a+C)**2
    Fbeta=sum((v+beta)**2-max(beta,0)**2 for v in x)
    for h in (F(1,2**16),F(1,2**20)):
        w,e=projection(G(a,1+h*beta),[1-h*v for v in x])
        d=h*max(beta,0)
        q0h=(a*a+d*d)/(a*a+d*d+C)
        c0=(G(a)**(n-1)/(G(1+a)**n)).abs2()
        assert abs((e-q0h**n/C)/(h*h)-K*Fbeta)<K*Fbeta/10000
        for j,v in enumerate(w):
            assert abs(v.abs2()*h**(2*(n-1))*vprod(x,j)**2-c0)<c0/10000
        moved+=1
for n,a,d in product(range(2,6),(F(0),F(-1,4),F(1,3)),(F(1,3),F(2,3),F(4,3))):
    x=[F(j*j+j+1,7) for j in range(n)]
    C=1+2*a;D=a*a+d*d;q=D/(D+C);K=q**(n-1)/(D+C)**2
    h=F(1,2**20);z=G(a,1+d)
    w,e=projection(z,[1-h*v for v in x])
    expect=2*d*K*sum(x)
    assert abs((e-q**n/C)/h-expect)<expect/10000
    c0=(G(a,d)**(n-1)/(G(1+a,d)**n)).abs2()
    for j,v in enumerate(w):
        assert abs(v.abs2()*h**(2*(n-1))*vprod(x,j)**2-c0)<c0/10000
    out+=1
print('moving-edge exact Taylor checks',moved,'fixed outside',out)

examples=0
for k,b in product((F(1,7),F(1,3),F(2),F(3,2)),(F(j,7) for j in range(-15,16))):
    u=max(0,-b-k);v=u+2*k
    assert k*W([u,v])==1
    opt=(u+b)**2+(v+b)**2
    for d in (F(0),F(1,19),F(1,2),F(2)):
        g=2*k+d
        for off in (F(0),F(1,11),F(1,4),F(2)):
            x=max(0,-b-g/2)+off
            assert (x+b)**2+(x+g+b)**2>=opt
            examples+=1
for a,b in product((F(j,7) for j in range(1,37)),repeat=2):
    assert W([F(0),a,a+b])==2/(a*b)
    assert (2*a+b)**2-8*a*b==(2*a-b)**2
    examples+=1
print('explicit profile/shape fixtures',examples)
