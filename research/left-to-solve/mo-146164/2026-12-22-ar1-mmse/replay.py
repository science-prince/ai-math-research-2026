"""Run with Python 3, NumPy and SciPy; finite matrix and Markov tests use Fraction."""
from fractions import Fraction as Q
from itertools import product
from random import Random
from math import log

def scalar(a, lam, ts, p=Q(1)):
    b = 1-a
    for t in ts[::-1]:
        p = b+a*lam*p/(lam+t*p)
    return p

# Exact Gaussian rationals as real / imaginary pairs. No shared recursion.
Z, O = (Q(0),Q(0)),(Q(1),Q(0))
def plus(x,y): return x[0]+y[0], x[1]+y[1]
def minus(x,y): return x[0]-y[0], x[1]-y[1]
def mul(x,y): return x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]
def cj(x): return x[0],-x[1]
def div(x,y):
    d=y[0]**2+y[1]**2
    z=mul(x,cj(y))
    return z[0]/d,z[1]/d

def direct(rho,lam,x):
    n=len(x)
    powers=[O]
    for _ in range(n):
        powers.append(mul(powers[-1],rho))
    w=[mul(x[i],powers[i+1]) for i in range(n)]
    mat=[]
    for i in range(n):
        row=[]
        for j in range(n):
            c=powers[i-j] if i>=j else cj(powers[j-i])
            row.append(plus(mul(mul(x[i],c),cj(x[j])),(lam if i==j else Q(0),Q(0))))
        mat.append(row+[w[i]])
    for i in range(n):
        pi=mat[i][i]
        assert pi[1]==0 and pi[0]>0
        mat[i]=[div(t,pi) for t in mat[i]]
        for j in range(n):
            if i!=j:
                c=mat[j][i]
                mat[j]=[minus(u,mul(c,v)) for u,v in zip(mat[j],mat[i])]
    value=O
    for i in range(n):
        value=minus(value,mul(cj(w[i]),mat[i][-1]))
    assert value[1]==0
    return value[0]

def finite():
    rng=Random(9771022)
    trials=0
    for n in range(9):
        for _ in range(130):
            m=rng.choice([4,7,11,17])
            rho=(Q(rng.randint(-m,m),m),Q(rng.randint(-m,m),m))
            a=mul(rho,cj(rho))[0]
            if a>=1: continue
            x=[(Q(rng.randint(-5,5),3),Q(rng.randint(-3,3),4)) for _ in range(n)]
            lam=Q(rng.randint(1,13),rng.randint(1,11))
            t=[mul(z,cj(z))[0] for z in x]
            top=scalar(a,lam,t)
            bottom=scalar(a,lam,t,1-a)
            bound=a
            for y in t:
                bound*=a*lam**2/(lam+(1-a)*y)**2
            assert 1-a<=bottom<=top<=1
            assert top-bottom<=bound
            assert top==direct(rho,lam,x)
            trials+=1
    print('exact Gaussian-rational matrix matches',trials)

B=1<<64
def rnd(x,up):
    q=x*B
    n,d=q.numerator,q.denominator
    return Q((n+d-1 if up else n)//d,B)

def exp_interval(x):
    """Enclose exp(-x) by positive series for exp(x/2^k) and squaring."""
    assert x>=0
    k=0
    while x>1:
        k+=1
        x/=2
    s=t=Q(1)
    for j in range(1,22):
        t*=x/j
        s+=t
    tail=t*x/22/(1-x/23)
    lo,hi=rnd(1/(s+tail),False),rnd(1/s,True)
    for _ in range(k):
        lo,hi=rnd(lo*lo,False),rnd(hi*hi,True)
    return lo,hi

def quantized(a, lam, j, n):
    b=1-a
    hs=[b+a*Q(i,j) for i in range(j+1)]
    kernels=[]
    for p in hs:
        cdf=[(Q(0),Q(0))]
        for y in hs[1:]:
            z=(y-b)/a
            cdf.append((Q(1),Q(1)) if z>=p else exp_interval(lam*(1/z-1/p)))
        kernels.append([(max(Q(0),l1-h0),h1-l0) for (l0,h0),(l1,h1) in zip(cdf,cdf[1:])])
    def run(upper):
        k=int(upper)
        v=[Q(0)]*(j+1)
        v[j if upper else 0]=Q(1)
        for _ in range(n):
            w=[Q(0)]*(j+1)
            for i,vi in enumerate(v):
                for m,ij in enumerate(kernels[i]):
                    w[m+k]+=vi*ij[k]
            v=w
        return sum(p*pi for p,pi in zip(hs,v))
    return run(False),run(True)

def kernel_tests():
    for a,lam in product([Q(1,4),Q(1,2),Q(3,4)],[Q(1,20),Q(1,2),Q(2)]):
        lo,hi=quantized(a,lam,12,6)
        l2,h2=quantized(a,lam,24,8)
        assert 1-a<=lo<=hi and 1-a<=l2<=h2
        assert hi-lo<=a*a**6+2*(a/12)/(1-a)+Q(1,10**12)
        assert h2-l2<=a*a**8+2*(a/24)/(1-a)+Q(1,10**12)
        assert max(lo,l2)<=min(hi,h2)
    l,h=quantized(Q(1,2),Q(1,10),128,8)
    def outward(x,up):
        q=x*10**12
        k=(q.numerator+(q.denominator-1 if up else 0))//q.denominator
        return f'{k//10**12}.{k%10**12:012d}'
    print('9 exact rational paired-grid certificates; outward example a=1/2, lambda=1/10:',
          outward(l,False),outward(h,True))

def numerical():
    # Logarithmic coordinate t=lambda*expm1(v), integrate t in [0,50].
    # Orders 112 and 176 must independently agree; not interval certificates.
    import numpy as np
    from scipy.special import roots_legendre, exp1
    def samples(n,lam):
        z,w=roots_legendre(n)
        v=np.log1p(50/lam)
        k=v*(z+1)/2
        t=lam*np.expm1(k)
        return t,w*(v/2)*np.exp(-t)*(lam+t)
    def numbers(a,lam,n):
        b=1-a
        t,w=samples(n,lam)
        c=b+a*lam/(lam+t)
        d=b+a*lam*c[None,:]/(lam+t[:,None]*c[None,:])
        z=lam/d
        m1=b+a*lam*np.exp(lam)*exp1(lam)
        f=lam/c
        m2=b+a*lam*(w@(np.exp(f)*exp1(f)))
        m3=b+a*lam*(w@(np.exp(z)*exp1(z))@w)
        # Direct Gaussian one-step quadrature as an independent integrator
        direct2=b+(w@(d-b)@w)
        return m1,m2,m3,direct2
    gamma=0.577215664901532860606512090082
    for a in [0.25,0.5,0.75]:
        for lam in [1e-2,1e-3,1e-4,1e-5]:
            m1,m2,m3,m2d=numbers(a,lam,176)
            n1,n2,n3,_=numbers(a,lam,112)
            assert max(abs(m1-n1),abs(m2-n2),abs(m3-n3),abs(m2-m2d))<2e-12
            b=1-a
            L=log(1/lam)
            s2=b+a*lam*(L+log(b)-gamma)+(a*(1+a)/b)*lam**2*(L+log(b)-gamma+1-log(1+a))
            # m3-m_infty <= a*(a*lambda/b)^3, so the scaled leading correction can be seen.
            s=(m3-s2)/(lam**3 * L**2)
            c1=(m1-m3)/lam
            c2=(m2-m3)/lam**2
            print('numeric',a,lam,'C1',format(c1,'.9f'),'C2',format(c2,'.9f'),
                  'L^2 coeff',format(s,'.8f'))
            if lam==1e-5:
                assert abs(c1+a*log(b))<0.01
                assert abs(c2-a*((1+a)/b*log(1+a)+log(b)))<0.01
                # Constants for the O(lambda^3 log(1/lambda)) remainder may be large.
                assert abs(s+a*a/b**2)<0.65*max(1,a*a/b**2)

if __name__=='__main__':
    finite()
    kernel_tests()
    numerical()
