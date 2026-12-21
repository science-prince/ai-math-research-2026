from math import comb
from fractions import Fraction as Q
def star(r,m,n):return comb(n,r)-comb(n-m+1,r)
def cross(r,m):
    c=comb(r*m-1,r); lo=r*m+1; hi=(3*r-1)*(m-1)//2+1
    while lo<hi:
        j=(lo+hi)//2
        if star(r,m,j)>=c:hi=j
        else:lo=j+1
    assert r*m < lo and 2*lo < (3*r-1)*(m-1)
    assert star(r,m,lo)>=c and star(r,m,lo-1)<c
    return lo
def cert(r,m,n,R):
    N=n-R; L=N//(r-1); a=R-m+1; M=m-1
    if not (a>=1 and L>=m and m>=4): return None
    C=comb(N,r-1)
    D=L*sum(comb(a,j)*comb(N,r-j) for j in range(2,min(a,r)+1))
    C2=comb(N,r-2)
    g=L-R
    if g>=1 and D<C*(L-a-1):return (g,a,Q(D,C))
    if g==0 and a>=2 and D<C*(m-2) and D<a*comb(R,2)*C2:return (g,a,Q(D,C))
    if g==-1 and a>=3 and D<C*(m-3) and (a-1)*comb(R-1,2)*C2>M*C+D and (a*C+C2*min((a-1)*comb(R,2),a*comb(R-2,2)))>D:return (g,a,Q(D,C))
    return None
def best(r,m,n):
    return max((R for R in range(m,(n+1)//r+1) if cert(r,m,n,R)),default=None)
for m in [41,42,43,50,60,80,100,125,150,200,250,300]:
    n=cross(5,m); R=best(5,m,n)
    print(m,n,R,cert(5,m,n,R))
cases5=[(m,cross(5,m),best(5,m,cross(5,m))) for m in range(41,301)]
assert len(cases5)==260 and all(R is not None and R>=m+4 for m,n,R in cases5)
assert cases5[0] == (41,224,45) and cases5[-1]==(300,1642,323)
for r in range(5,17):
    a=[(m,cross(r,m),best(r,m,cross(r,m))) for m in range(41,301)]
    assert all(2*n<(3*r-1)*(m-1) for m,n,R in a)
    vals=[R-m+1 for m,n,R in a if R is not None]
    print(r,len(vals),min(vals,default=None),max(vals,default=None),sum(x>=5 for x in vals))
print("benchmark R45",cert(5,41,224,45))
C=comb(179,4); d=44*sum(comb(5,j)*comb(179,5-j) for j in range(2,6)); th=Q(comb(179,3),C)
print("extra",Q(d,C),"pair charge",4*comb(44,2)*th,"5 empty charge",5+th*min(4*comb(45,2),5*comb(43,2)))
for n in range(211,230):
    print(n,best(5,41,n),end="; ")
print()
