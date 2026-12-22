"""Independent exact coefficient and optimal-rational-envelope replay."""
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt
from random import Random

DEGREE = 96
SCALE = 2**1024

def quotient_coefficients(n):
    h = [F(comb(2*j,j)**2, 16**j) for j in range(n+1)]
    v = []
    for i in range(n):
        v.append(F(h[i+1]*(i+1), 2*i+1)
                 - sum(h[i-j]*v[j] for j in range(i)))
    return v

def multiply(a, b, n):
    out = [F(0)]*n
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b[:n-i]):
                if y:
                    out[i+j] += x*y
    return out

def landens(n):
    # psi=Phi(sqrt(z)); odd powers appear in 1/2 U(psi(z)).
    psi = [F(0)]+[F(comb(2*j,j), (j+1)*4**j) for j in range(1,n)]
    psi2 = multiply(psi,psi,n)
    powers = [psi]
    for j in range(1,n//2):
        powers.append(multiply(powers[-1],psi2,n))
    v = [F(1,4)]
    for i in range(1,n):
        v.append(sum(powers[j][i]*v[j] for j in range((i+1)//2))/2)
    return v

def differences(v):
    tab = [v]
    for _ in v[1:]:
        tab.append([a-b for a,b in zip(tab[-1],tab[-1][1:])])
    return tab

def determinant(mat):
    mat=[row[:] for row in mat]
    out=F(1)
    for i,row in enumerate(mat):
        pivot=row[i]
        assert pivot
        out*=pivot
        for j in range(i+1,len(mat)):
            q=mat[j][i]/pivot
            mat[j]=[x-q*y for x,y in zip(mat[j],row)]
    return out

def envelopes(z, S, a, d):
    b, c = d/a, (S-a-d)/(S-a)
    assert 0 < b < c < 1
    lo, hi = a/(1-b*z), a+z*d/(1-c*z)
    assert hi-lo == z*z*d*(c-b)/((1-c*z)*(1-b*z))
    return lo,hi

def rational_horner(z,v):
    out=F(0)
    for x in v[::-1]:
        out=x+z*out
    return out

def error_bounds(v, n, r):
    z=r*r
    p=rational_horner(z,v[:n])
    lo,hi=envelopes(z,F(1,2)-sum(v[:n]),v[n],v[n+1])
    return F(1,2)+r*(p+z**n*lo), F(1,2)+r*(p+z**n*hi)

def ceil(a,b):
    return -((-a)//b)

def const(x):
    v=F(x)*SCALE
    return v.numerator//v.denominator,ceil(v.numerator,v.denominator)

def add(a,b): return a[0]+b[0],a[1]+b[1]
def sub(a,b): return a[0]-b[1],a[1]-b[0]
def half(a): return a[0]//2,ceil(a[1],2)

def mul(a,b):
    vals=[x*y for x,y in product(a,b)]
    return min(vals)//SCALE,ceil(max(vals),SCALE)

def sqrt(a):
    assert a[1]>=0
    low,high=max(0,a[0])*SCALE,a[1]*SCALE
    l,u=isqrt(low),isqrt(high)
    return l,u+int(u*u<high)

def direct(a,b,z,n=18):
    xi,eta,ze=const(z+a),const(z+b),const(z)
    for _ in range(n):
        u,v=sub(xi,ze),sub(eta,ze)
        u,v=(max(u[0],0),u[1]),(max(v[0],0),v[1])
        assert u[0]<=u[1] and v[0]<=v[1]
        w=sqrt(mul(u,v))
        xi,eta,ze=half(add(xi,eta)),add(ze,w),sub(ze,w)
    return F(eta[0],SCALE),F(xi[1],SCALE)

def ratio_bracket(a,b):
    ll,uu=add(sqrt(const(a)),sqrt(const(b)))
    assert ll>0
    d=(a-b)*SCALE**2
    return d/uu**2,min(F(1),d/ll**2)

def check_direct(v, a,b,z, n):
    rl,rh=ratio_bracket(a,b)
    lo,hi=error_bounds(v,n,rl)[0],error_bounds(v,n,rh)[1]
    dlo,dhi=direct(a,b,z)
    assert z+a-(a-b)*hi<=dlo<=dhi<=z+a-(a-b)*lo, (float(rl),float(rh),float(dlo-(z+a-(a-b)*hi)),float((z+a-(a-b)*lo)-dhi))

def check_extremizers(rng, cases):
    counts=0
    for _ in range(cases):
        xs=[F(x,81) for x in rng.sample(range(1,81),4)]
        ws=[F(rng.randint(1,25),rng.randint(1,25)) for _ in xs]
        S=sum(ws)
        a=sum(w*(1-x) for w,x in zip(ws,xs))
        d=sum(w*x*(1-x) for w,x in zip(ws,xs))
        m1,m2=S-a,S-a-d
        b,c=d/a,m2/m1
        wb,wc=a/(1-b),m1/c
        assert 0<wb<S and 0<wc<S
        for k,m in enumerate((S,m1,m2)):
            # 0^0 means 1 for the total mass.
            assert m==wb*b**k+S-wb
            assert m==wc*c**k+(S-wc)*(F(0)**k)
        for z in (F(0),F(1,41),F(1,2),F(40,41),F(999,1000)):
            lo,hi=envelopes(z,S,a,d)
            f=lambda s:(1-s)/(1-z*s)
            true=sum(w*f(x) for w,x in zip(ws,xs))
            assert lo==wb*f(b)+(S-wb)*f(F(1))
            assert hi==wc*f(c)+(S-wc)*f(F(0))
            assert lo<=true<=hi and (z==0 or lo<true<hi)
            counts+=1
    return counts

def main():
    v=quotient_coefficients(DEGREE)
    assert landens(DEGREE)==v
    assert v[:6]==[F(1,4),F(1,32),F(1,64),F(41,4096),F(59,8192),F(727,131072)]
    assert sum(v)<F(1,2)
    tab=differences(v)
    assert all(x>0 for row in tab for x in row)
    sym=0
    for k,row in enumerate(tab):
        for n,x in enumerate(row[1:],1):
            assert x==tab[n-1][k+1]
            sym+=1
    h=0
    for k,n in product(range(1,8),range(16)):
        assert determinant([[v[n+i+j] for j in range(k)] for i in range(k)])>0
        h+=1
    print(f"Two exact coefficient routes: {DEGREE}; positive differences {sum(map(len,tab))}; reflection checks {sym}; positive Hankel determinants {h}.")
    rng=Random(1306382)
    ext=check_extremizers(rng,256)
    print(f"Sharp bounds attained by exact two-point quadratures: {ext} rows.")
    c=0
    for n in range(13):
        for j in range(1,81):
            z=F(j,100)
            a,d,S=v[n],v[n+1],F(1,2)-sum(v[:n])
            low,high=envelopes(z,S,a,d)
            p=rational_horner(z,v[n:])
            t=(F(1,2)-sum(v))*z**(len(v)-n)
            assert a<low<p<=p+t<high<S
            c+=1
    print(f"Exact nested finite-tail checks: {c}.")
    rs=[F(i,258) for i in range(1,258)]
    rs += [r for k in (1,2,3,4,6,8,10,15)
           for r in (F(1,10**k),1-F(1,10**k))]
    rs += [1-F(1,10**k) for k in (20,30,40,60)]
    for i,r in enumerate(rs):
        s,z=F(i%7+1,i%11+1),F((i%17)-8,19)
        check_direct(v,s*(1+r)**2,s*(1-r)**2,z,4)
    for _ in range(128):
        a,b=sorted((F(rng.randint(1,1000),rng.randint(1,100)) for _ in range(2)),reverse=True)
        check_direct(v,a,b,F(rng.randint(-30,30),29),4)
    print(f"Direct non-normalized MAGM: {len(rs)} prescribed ratios and 128 arbitrary seed pairs, 18 outward-rounded steps at 1024 bits.")
    n,r=4,F(1,100)
    lo,hi=error_bounds(v,n,r)
    before=(F(1,2)-sum(v[:n+1]))*r**(2*n+1)
    assert F(1,10**12) < (hi-lo)/before < F(1,10**8)
    print(f"N=4, r=1/100: exact rational new/old width ratio {(hi-lo)/before} (~{float((hi-lo)/before):.12g}).")
    print("PASS")

if __name__=="__main__":
    main()
