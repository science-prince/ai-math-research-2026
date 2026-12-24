"""Independent standard-library exact checks; no network or external packages."""
from fractions import Fraction as F
from math import gcd, factorial
from itertools import product
from dataclasses import dataclass

@dataclass(frozen=True)
class Q3:
    x:F=F(0)
    y:F=F(0)
    def __add__(self,b):return Q3(self.x+b.x,self.y+b.y)
    def __neg__(self):return Q3(-self.x,-self.y)
    def __sub__(self,b):return self+-b
    def __mul__(self,b):return Q3(self.x*b.x+3*self.y*b.y,self.x*b.y+self.y*b.x)
    def inv(self):
        n=self.x*self.x-3*self.y*self.y
        assert n
        return Q3(self.x/n,-self.y/n)

@dataclass(frozen=True)
class C3:
    x:Q3=Q3()
    y:Q3=Q3()
    def __add__(self,b):return C3(self.x+b.x,self.y+b.y)
    def __neg__(self):return C3(-self.x,-self.y)
    def __sub__(self,b):return self+-b
    def __mul__(self,b):return C3(self.x*b.x-self.y*b.y,self.x*b.y+self.y*b.x)
    def conj(self):return C3(self.x,-self.y)
    def inv(self):
        n=(self.x*self.x+self.y*self.y).inv()
        return C3(self.x*n,-self.y*n)
    def __truediv__(self,b):return self*b.inv()
    def __pow__(self,k):
        if k<0:return self.inv()**(-k)
        out=c(1)
        while k:
            if k&1:out=out*self
            self=self*self;k//=2
        return out

def c(a=0,b=0,e=0,f=0):return C3(Q3(F(a),F(b)),Q3(F(e),F(f)))
ii=c(0,0,1);g=c(0,1);one=c(1);zero=c()
A=[c(2)+ii+sig*g*(one+ii) for sig in (one,-one)]
B=[ii+sig*g*(one-ii) for sig in (one,-one)]
A += [a.conj() for a in A];B += [b.conj() for b in B]
sg=(1,1,-1,-1)
assert len(set(A+B))==8
def ev(r,roots,j=0):
    group=roots[2*j:2*j+2]
    return (r-group[0])*(r-group[1])
def U(r):return -ii*ev(r,A)/ev(r,A,1)
def Z(r):return ev(r,B)/ev(r,B,1)
assert all(Z(a)**12==one for a in A)
assert all(U(b)**6==one for b in B)
assert [c(2)*Z(a) for a in A[:2]]==[g-ii,-g-ii]
assert [c(2)*U(b) for b in B[:2]]==[one+ii*g,one-ii*g]
assert U(c(3))==ii and Z(c(3))==one

rows=set()
for j in range(-20,21):
    for k in range(1,20):
        rows.add(c(F(j,k)))
for u in range(-4,5):
    for v in range(-4,5):
        rows.add(c(u,F(v,3),F(v,7),F(u,5)))
tested=0;cross=0
for r in rows.difference(A+B+[one,-one]):
    x=(c(6)-c(2)*r)/(r*r-one);y=one+r*x
    assert y*y==x*x+c(6)*x+one
    u=(c(2)*x+ii*(x+one)*y)/(x*x+c(4)*x+one)
    z=(one+ii*x)/(one-ii*x)
    assert u==U(r) and z==Z(r)
    assert z+(-z)==zero and (u+u.inv())*(x*x+c(4)*x+one)==c(4)*x
    tested+=1
    for a,b in product(A,B):
        w=(r-b)/(a-b)
        assert w!=zero and w!=one
        assert (one-w)*(a-b)==a-r
        assert w*(a-b)==r-b
        cross+=1

# Monodromy classes in units 1/12 for the central coordinate.  Do not
# assume a normal form: directly enumerate generated finite quotients.
def compose(p,q):
    a,b,c=p; d,e,f=q
    return a+d,b+e,c+f+12*a*e
def inv(p):
    a,b,c=p
    return -a,-b,12*a*b-c
g0=(1,0,1);g1=(0,1,2);g2=(0,1,-2)
checks=0
for m in range(2,19):
    def red(z):
        a,b,h=z
        return a%m,b%m,h%(12*m)
    # For m not divisible by 4, quotienting the first two coordinates by m
    # affects the congruence. Use the adjusted coordinates h-a-2b instead.
    def central_step(p,q):
        a,b,c=p;d,e,f=q
        return red((a+d,b+e,c+f+12*a*e))
    generators=((1,0,0),(0,1,0),(0,1,-4))
    seen={(0,0,0)}; todo=[(0,0,0)]
    for v in todo:
        for w in generators:
            out=central_step(v,w)
            if out not in seen:seen.add(out);todo.append(out)
    assert seen=={(a,b,h) for a in range(m) for b in range(m)
                  for h in range(0,12*m,4)}
    checks+=len(seen)
assert compose(compose(compose(g0,g1),inv(g0)),inv(g1))==(0,0,12)
assert compose(g1,inv(g2))==(0,0,4)

# Independent test of the elementary cyclotomic selection and exceptions.
orders=0;ex=set();rr=0
for n in range(1,2049):
    if n not in (1,2,3,4,6,10):
        ks=range(n//3+1,(n+1)//2)
        assert any(gcd(k,n)==1 and n<3*k and 2*k<n for k in ks)
        orders+=1
    for k in range((n+4)//5, (3*n)//10+1):
        if gcd(n,k)!=1:continue
        rr+=1
        if n in (1,2,3,4,6,10):ex.add((k,n))
assert ex=={(1,4),(3,10)}

# Exact interval certification of the trigonometric threshold at a
# separate selection of primitive sectors. Machin and alternating bounds.
def atan_bounds(q):
    s=sum((F((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(20)),F(0))
    return s,s+F(1,41*q**41)
a,b=atan_bounds(5);d,e=atan_bounds(239)
pilo=16*a-4*e; pihi=16*b-4*d
# Use a small enclosing rational interval to keep powers low-degree.
lo=F(314159265358979323846,10**20)
hi=F(314159265358979323847,10**20)
assert lo<pilo<pihi<hi
def cos_bounds(x):
    s=sum(((-1)**j*x**(2*j)/factorial(2*j) for j in range(16)),F(0))
    return s,s+x**32/factorial(32)
hist={};sectors=0
for n in (4,5,9,10,11,17,31,64,127,257):
    v=w=0
    for k in range(1,(n+1)//2):
        if gcd(k,n)!=1:continue
        a=F(2*k,n)
        low=cos_bounds(hi*a)[0]; high=cos_bounds(lo*a)[1]
        assert high<F(-1,3) or low>F(-1,3)
        v+=1;w+=high<F(-1,3)
    hist[n]=(2*w,2*v);sectors+=v
assert hist[4]==(0,2) and hist[10]==(0,4) and hist[9]==(2,6)
assert cos_bounds(8*hi/9)[1]<F(-1,2)
assert 23**2>2*16**2
print(f"rational conic samples {tested} cross-ratios {cross} special opposite values 8")
print(f"independent reduced monodromy groups {checks} elements across 17 quotients")
print(f"primitive orders {orders}, reduced original-window fractions {rr}, exact cosine sectors {sectors}")
print("regulator nonzero/total at selected orders",hist)
