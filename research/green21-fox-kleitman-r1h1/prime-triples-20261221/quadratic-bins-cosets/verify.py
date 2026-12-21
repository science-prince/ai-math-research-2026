"""Exact checks for Green 21 quadratic+interval and pure coset obstructions."""
from fractions import Fraction
from itertools import product
from math import isqrt
from random import Random

W = [(12,21,11),(10,11,7),(7,11,6),(11,16,9),
     (9,12,7),(7,8,5),(4,5,3)]
P = [2,3,5,7,11]

def factor_vector(n):
    row = []
    for p in P:
        k = 0
        while n % p == 0:
            n //= p
            k += 1
        row.append(k)
    assert n == 1
    return row

def bits_color(n, s):
    return sum(x*y for x,y in zip(factor_vector(n),s)) % 2

assert all(0<z<x<y<2*z and y<=21 and x+y==3*z for x,y,z in W)
for s in product(range(2),repeat=len(P)):
    assert any(bits_color(x,s)==bits_color(y,s)==bits_color(z,s) for x,y,z in W)
print("7 comparable distinct witnesses; all 32 multiplicative signs covered")

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def next_prime(n, m=1):
    while not (n%m==1%m and prime(n)):
        n += 1
    return n

R = Random(2117)

def centered(x,p):
    x %= p
    return x-p if 2*x>p else x

def sign(x,p):
    assert x%p
    return pow(x,(p-1)//2,p)

def quadratic_bins(p, bs, cuts):
    B=sum(map(len,cuts)); Q=42*2**B
    assert p>21 and p>Q**len(bs)
    seen={}
    for t in range(p):
        key=tuple(Q*(b*t%p)//p for b in bs)
        if key in seen:
            d=t-seen[key]
            break
        seen[key]=t
    else: raise AssertionError("missing pigeonhole collision")
    es=[centered(b*d,p) for b in bs]
    assert all(Q*abs(e)<p for e in es)
    w=next(W0 for W0 in W if len({sign(x,p) for x in W0})==1)
    for s in range(B+1):
        ys=[x*d*2**s%p for x in w]
        I=[sorted(x*e*2**s for x in w) for e in es]
        assert len(set(ys))==3 and all(ys)
        assert (ys[0]+ys[1]-3*ys[2])%p==0
        assert len({sign(x,p) for x in ys})==1
        assert all(2*abs(c)<p for row in I for c in row)
        assert all(sorted(centered(b*y,p) for y in ys)==row for b,row in zip(bs,I))
        if all(e==0 or not any(row[0]<=v<=row[-1] for v in T)
               for e,row,T in zip(es,I,cuts)):
            return
    raise AssertionError("cutpoint budget violated")

count=0
for r,B,ncases in [(0,0,4),(1,0,24),(1,1,24),(1,2,24),(1,3,24),
                    (2,0,12),(2,1,12),(2,2,8),(3,0,4)]:
    Q=42*2**B
    for i in range(ncases):
        p=next_prime(max(23,Q**r+1)+R.randrange(90))
        bs=[R.randrange(p) for _ in range(r)]
        if r and i%7==0: bs[0]=0
        cuts=[set() for _ in bs]
        for j in range(B):
            c=j%r
            while True:
                w=Fraction(R.randrange(-p,p),2)
                if w not in cuts[c]:break
            cuts[c].add(w)
        quadratic_bins(p,bs,cuts)
        count+=1
print(f"{count} exact quadratic/interval profiles, up to r=3 and B=3")

def cosets(p,m,repairs):
    H={pow(x,m,p) for x in range(1,p)}
    assert len(H)*m==p-1 and 1 in H
    samples=([1,b,c] for b in range(1,p) for c in range(1,p)) if p<=19 else (
             [1,R.randrange(1,p),R.randrange(1,p)] for _ in range(60))
    checked=protected=0
    for a,b,c in samples:
        inv=pow(b,-1,p)
        U=[(u,(-c-a*u)*inv%p) for u in H if ((-c-a*u)*inv%p) in H]
        D=p-2-3*(m-1)-m*m*len(U)
        # Equivalent exact comparison when D is positive.
        assert D<=0 or D*D<=p*((m-1)*(m-2))**2
        checked+=1
        if p>=(m*m+4)**2 and (a+b)%p:
            assert len(U)>3
            u,v=next((u,v) for u,v in U if len({u,v,1})==3)
            protected+=1
            if repairs and protected==1:
                # Ordered orbit; each vertex is encountered once in each position.
                orbit=[(t*u%p,t*v%p,t) for t in H]
                for j in range(3): assert {e[j] for e in orbit}==H
    return checked,protected

nc=nr=0
for p in [5,7,11,13,17,19,29,53,113]:
    for m in range(1,min(8,p)):
        if (p-1)%m==0:
            a,b=cosets(p,m,False)
            nc+=a; nr+=b
for m in range(1,8):
    for i in range(3):
        p=next_prime((m*m+4)**2+1+50*i,m)
        a,b=cosets(p,m,True)
        nc+=a; nr+=b
print(f"{nc} exact Jacobi-bound arithmetic checks; {nr} witness instances above cutoff")
