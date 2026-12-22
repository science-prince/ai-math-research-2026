#!/usr/bin/env python3
"""Independent exact integer/Fraction checks; no numerical evidence used as a limit proof."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, isqrt, prod

def sieve(n):
    a=bytearray(b'\x01')*(n+1)
    a[0:2]=b'\x00\x00'
    for i in range(2,isqrt(n)+1):
        if a[i]:
            a[i*i::i]=b'\x00'*((n-i*i)//i+1)
    return a,[i for i,x in enumerate(a) if x]

_, small = sieve(211)
def chi(p,a):
    return 0 if a%p==0 else (1 if pow(a%p,(p-1)//2,p)==1 else -1)
def goodnum(p,n):
    return p*((p-1)-len({r for r in range(1,p) if r*r%p==n%p}))
def fc(p,n):
    return p-1-p*(1+chi(p,n)-(n%p==0))
def sn(p,n):
    return (p-1)**2+fc(p,n)
def C(p,h):
    return (F(p+1,(p-1)**3) if h%p==0 else
            F(-(p+1+p*chi(p,h)+p*chi(p,-h)),(p-1)**4))

local=autocorr=shiftpairs=hyperbola=0
for p in small:
    # Enumerate all unit pairs without using Euler's criterion.
    got=Counter((a+b*b)%p for a in range(1,p) for b in range(1,p))
    f=[p*got[n]-(p-1)**2 for n in range(p)]
    assert sum(f)==0
    if p<5:
        assert [n for n in range(p) if got[n]] == ([0] if p==2 else [0,2])
        continue
    assert Counter(f)=={p-1:(p+1)//2,-(p+1):(p-1)//2}
    assert sum(x*x for x in f)==p*(p+1)*(p-1)
    for n in range(p):
        assert p*got[n]==goodnum(p,n)==sn(p,n)
        local+=1
    c=[chi(p,n) for n in range(p)]
    for h in range(p):
        assert sum(c[n]*c[(n+h)%p] for n in range(p)) == (p-1 if h==0 else -1)
        cov=F(sum(f[n]*f[(n+h)%p] for n in range(p)),p*(p-1)**4)
        assert cov==C(p,h)
        autocorr+=1
        shiftpairs+=p
        if h and p<=43:
            curve={(x,y) for x in range(p) for y in range(p) if y*y%p==x*(x+h)%p}
            via_ab={(x,y) for b in range(1,p)
                    for a in [h*h*pow(b,-1,p)%p]
                    for x,y in [(((a+b)*pow(4,-1,p)-h*pow(2,-1,p))%p,
                                  ((b-a)*pow(4,-1,p))%p)]}
            assert curve==via_ab and len(curve)==p-1
            hyperbola+=len(curve)
print('local residues', local, 'cyclic shift checks', autocorr, 'shift products', shiftpairs,
      'hyperbola bijection points', hyperbola)

# Direct Ramanujan sums by inclusion-exclusion over the known squarefree modulus,
# versus the product of centered one-prime factors. (No integer factor search.)
def all_subsets(ps):
    for k in range(len(ps)+1):
        yield from combinations(ps,k)
ram_tests=ram_atoms=0
for ps in all_subsets((2,3,5,7)):
    q=prod(ps)
    mobius=(-1)**len(ps)
    units=[x for x in range(q) if gcd(x,q)==1]
    divisors=[(prod(ds),(-1)**(len(ps)-len(ds))) for ds in all_subsets(ps)]
    rc=[sum(d*m for d,m in divisors if n%d==0) for n in range(q)]
    fnums={}
    for p in ps:
        qs=Counter(x*x%p for x in range(1,p))
        fnums[p]=[p-1-p*qs[a] for a in range(p)]
    for n in range(q):
        lhs=mobius*sum(rc[(b*b-n)%q] for b in units)
        assert lhs==prod(fnums[p][n%p] for p in ps)
        ram_tests+=1
        ram_atoms+=len(units)
print('composite Ramanujan sum checks', ram_tests, 'unit atom sums',ram_atoms)

# Independent two descriptions of complete CRT expectations, including powers
# and three shifts with shared local residues (not independent across shifts).
crt_rows=moment_checks=0
exps=((1,0,0),(1,1,0),(1,0,1),(2,0,0),(1,1,1),(2,1,1),(3,0,0),(2,2,0),(0,0,4))
for ps in ((5,7),(5,11),(7,11),(5,7,11),(5,7,11,13)):
    q=prod(ps)
    for es in exps:
        h=(0,6,30)
        rows=range(q)
        numerator=sum(prod(sn(p,6*n+2+x)**e for p in ps for x,e in zip(h,es)) for n in rows)
        expected=prod(sum(prod(goodnum(p,n+x)**e for x,e in zip(h,es)) for n in range(p)) for p in ps)
        assert numerator==expected
        crt_rows+=q
        moment_checks+=1
print('CRT exact residue rows',crt_rows,'mixed-moment tests',moment_checks)

# Finite ordinate orthogonality at a multi-prime CRT modulus.
q=5*7*11
ortho=0
label=list(all_subsets((5,7,11)))
for ps,rs in product(label,repeat=2):
    got=sum(prod(fc(p,n) for p in ps)*prod(fc(p,n) for p in rs) for n in range(q))
    rhs=q*prod(F(p+1,(p-1)**3)*(p-1)**4 for p in ps) if ps==rs else 0
    assert got==rhs
    ortho+=1
print('orthogonality pairs',ortho,'residue evaluations',ortho*q)

assert 1+C(5,6)==F(15,16) and 1+C(5,30)==F(35,32)
assert F(15,16)*F(54,53)<1<F(35,32)*F(101,108)
assert F(1,216)+F(1,72)==F(1,54)
assert 3*(F(1,216)+F(1,72))+4*(F(1,1296)+F(1,648))==F(7,108)
K=F(1)
for p in small:
    if p>=5:
        hi=F(p,p-1)
        lo=F(p*(p-3),(p-1)**2)
        assert hi*lo==1-F(3*p-1,(p-1)**3)
        K*=hi*lo
    if p>=7:
        assert 0<=max(F(0),C(p,6))<=F(1,(p-1)**3)
        assert 0<=max(F(0),-C(p,30))<=F(3*p+1,(p-1)**4)
print('signed product bound and extrema fixtures',len(small)-2,
      'K partial rational bits',K.numerator.bit_length(),K.denominator.bit_length())

# Prior finite data are controls, not credited newly.
N=32768
isprime, primes=sieve(184000)
count=[0]*(N+1)
pairs=0
for q in primes:
    if q*q+2>N: break
    for p in primes:
        n=p+q*q
        if n>N: break
        count[n]+=1
        pairs+=1
smallq=[p for p in primes if p*p+2<=N]
indep=0
for n in range(N+1):
    got=sum(isprime[n-q*q] for q in smallq if q*q+2<=n)
    assert got==count[n]
    indep+=sum(q*q+2<=n for q in smallq)
assert [n for n in range(1,N+1) if n%6 in (0,2) and isqrt(n)**2!=n and count[n]==0] == \
       [2,8,18,24,74,170,614,704,1010,1164,15054,21774,24476]
print('finite prior control',N,'ordered prime pairs',pairs,'independent checked candidates',indep)

X,Y,H=180000,7200,500
qlo=(isqrt(Y)+1)//2
while 4*qlo*qlo<Y: qlo+=1
qhi=isqrt(Y)
qrs=[q for q in primes if qlo<=q<=qhi]
box=Counter()
for q in qrs:
    for n in range(X+1,X+H+1):
        p=n-q*q
        if X-Y<=p<X and isprime[p]:
            box[n]+=1
assert all(box[n]==sum(1 for q in range(qlo,qhi+1)
                       if isprime[q] and X-Y<=n-q*q<X and isprime[n-q*q])
           for n in range(X+1,X+H+1))
assert all(n%6 in (0,2) for n in box)
print('restricted box rows',H,'actual representation pairs',sum(box.values()),'squared-prime bases',len(qrs))
