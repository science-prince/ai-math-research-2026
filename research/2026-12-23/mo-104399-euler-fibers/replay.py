#!/usr/bin/env python3
"""Exact modular replay for normalized Euler fibers. Standard library only."""
from collections import Counter
from math import comb, isqrt
from random import Random

def prime(p):
    return p >= 2 and all(p % d for d in range(2, 1+isqrt(p)))

def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a

def coeffs(lam, p, n):
    mod = p**n
    a, c = [0], -1 % mod
    for j in range(1, p*n+1):
        a.append(c)
        c = -(lam+j)*c % mod
    assert c == 0
    return trim(a)

def forward(lam, p, n, x):
    # Whole product and exact power lists; no modular Horner or EGF arithmetic.
    c, s, d, e = 1, 0, 0, 0
    for j in range(1, p*n+1):
        b = c * (-1 if j & 1 else 1)
        s += b*x**j
        d += j*b*x**(j-1)
        if j > 1:
            e += j*(j-1)*b*x**(j-2)
        c *= lam+j
    mod = p**n
    return s % mod, d % mod, e % mod

def ev(a,x,mod):
    b = 0
    for c in reversed(a):
        b = (b*x+c) % mod
    return b

def deriv(a,mod):
    return trim([i*a[i] % mod for i in range(1,len(a))])

def add(a,b,mod):
    out = list(a) + [0]*max(0,len(b)-len(a))
    for i,v in enumerate(b):
        out[i] = (out[i]+v) % mod
    return trim(out)

def scale(a,s,mod):
    return trim([c*s % mod for c in a])

def mul(a,b,mod):
    if not a or not b:
        return []
    out=[0]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        if c:
            for j,d in enumerate(b):
                out[i+j] += c*d
    return trim([c % mod for c in out])

def comp(a,b,mod):
    out=[]
    for c in reversed(a):
        out=add(mul(out,b,mod),[c % mod],mod)
    return out

def divmodpoly(a,b,p):
    assert b
    a=list(a)
    u=[0]*max(0,len(a)-len(b)+1)
    ib=pow(b[-1],-1,p)
    while len(a)>=len(b):
        k=len(a)-len(b)
        c=a[-1]*ib % p
        u[k]=c
        for j,e in enumerate(b):
            a[k+j]=(a[k+j]-c*e) % p
        trim(a)
    return trim(u),a

def normal(lam,p,n):
    a=coeffs(lam,p,n)
    base=scale(a,1,p)
    d=deriv(base,p)
    assert d
    P,phi=list(base),[0,1]
    for k in range(1,n):
        m=p**k
        # Quotient and remainder in F_p[X], not equivalence only as functions.
        err=add(scale(a,1,p*m),scale(comp(P,phi,p*m),-1,p*m),p*m)
        assert all(c % m == 0 for c in err)
        r=[c//m for c in err]
        u,v=divmodpoly(r,d,p)
        assert add(mul(d,u,p),v,p) == r
        assert len(v)<len(d)
        phi=add(phi,scale(u,m,p*m),p*m)
        P=add(P,scale(v,m,p*m),p*m)
        assert comp(P,phi,p*m) == scale(a,1,p*m)
    assert scale(phi,1,p)==[0,1]
    assert len(P)==len(base)
    assert all(P[i]==base[i] for i in range(len(d)-1,len(P)))
    return P,phi

def liftCrit(a,p,n,c):
    d=deriv(a,p**n)
    for i in range(1,n):
        m=p**i
        cs=[c+j*m for j in range(p) if ev(d,c+j*m,p*m)==0]
        assert len(cs)==1
        c=cs[0]
    return c

def critParams(a,lam,p,n):
    q=p**n
    d=deriv(a,q)
    e=deriv(d,q)
    reg=Counter()
    critical={}
    for x in range(p):
        y=ev(a,x,p)
        if ev(d,x,p):
            reg[y]+=1
            continue
        assert p>2 and x and (1+lam*x)%p
        c=liftCrit(a,p,n,x)
        beta=ev(a,c,q)
        C=ev(e,c,q)*pow(2,-1,q)%q
        assert ((1+lam*c)*beta+c)%q == 0
        assert (2*c*c*(1+lam*c)*C+1)%q==0
        assert C%p and y not in critical
        assert beta%p==y
        critical[y]=(x,c,beta,C)
    return reg,critical

def pred(y,reg,Crit,p,n):
    out=reg[y%p]
    if y%p not in Crit:
        return out
    x,c,beta,C=Crit[y%p]
    diff=(y-beta) % p**n
    if diff==0:
        return out + p**(n//2)
    k=0
    while diff%p==0:
        diff//=p
        k+=1
    if k>=2 and k%2==0 and pow(diff*pow(C,-1,p)%p,(p-1)//2,p)==1:
        return out+2*p**(k//2)
    return out

def sqrt1(z,p,n):
    assert z%p==1
    r=1
    for k in range(1,n):
        m=p**k
        assert (r*r-z)%m==0
        r += m*((z-r*r)//m*pow(2*r,-1,p)%p)
    assert (r*r-z)%p**n==0
    return r

def shift(a,c,mod):
    return [sum(a[i]*comb(i,j)*pow(c,i-j,mod)
                for i in range(j,len(a)))%mod for j in range(len(a))]

def tests():
    norm_lifts=norm_values=0
    for p in (2,3,5,7,11,13,17,19,23,29,31):
        for n in range(1, 6 if p<=7 else 4):
            q=p**n
            for lam in sorted(set([-p-1,-3,-2,-1,0,1,2,p,p+1,2*p-2]+list(range(min(p,5))))):
                P,phi=normal(lam,p,n)
                assert normal(lam+q,p,n)==(P,phi)
                a=coeffs(lam,p,n)
                rng=Random(535227 + 11*p+ n)
                for x in (*range(min(q,31)), *(rng.randrange(q) for _ in range(31))):
                    assert ev(P,ev(phi,x,q),q)==forward(lam,p,n,x)[0]
                    norm_values+=1
                norm_lifts+=2*n
                if lam % p == p-1:
                    assert P == [0,p-1]
                if lam % p == p-2:
                    assert len(P)==3 and P[1:]==[p-1,p-1]

    models=coins=targets=reference=charts=chartpoints=0
    sample={}
    for p in (2,3,5,7,11,13,17,19,23,29,31):
        for n in range(1, 8 if p==2 else 6 if p<=5 else 5 if p<=11 else 4):
            q=p**n
            params=sorted(set(list(range(p)) if p<=7 else [-3,-2,-1,0,1,2,p+3]))
            for lam in params:
                a=coeffs(lam,p,n)
                d=deriv(a,q); e=deriv(d,q)
                reg,crit=critParams(a,lam,p,n)
                vals=[ev(a,x,q) for x in range(q)]
                hist=Counter(vals)
                for y in range(q):
                    assert hist[y] == pred(y,reg,crit,p,n), (p,n,lam,y)
                for x in range(0,q,max(1,q//23)):
                    assert (vals[x],ev(d,x,q),ev(e,x,q)) == forward(lam,p,n,x)
                    assert (x*x*ev(d,x,q)+(1+lam*x)*vals[x]+x)%q==0
                    assert (x*x*ev(e,x,q)+(1+(lam+2)*x)*ev(d,x,q)+lam*vals[x]+1)%q==0
                    reference+=1
                targets+=q
                image=len(reg)*p**(n-1)+sum(not reg[y] for y in crit)*(
                    1+(p-1)//2*sum(p**(n-2*k-1) for k in range(1,(n-1)//2+1)))
                assert image == len(hist)
                pair=sum(c*c for c in hist.values())
                if n>=2:
                    assert pair==q//p*(sum(c*c for c in reg.values())+2*sum(reg[y] for y in crit)) + len(crit)*(q+(n-2)*(p-1)*(q//p))
                else:
                    assert pair==sum((reg[y]+(y in crit))**2 for y in range(p))
                if p==2:
                    assert not crit
                    assert len(hist)==(q if lam%2 else q//2)
                    assert set(hist.values())==({1} if lam%2 else {2})
                    if not lam%2:
                        assert set(hist)==set(range(0,q,2))
                if (p,lam,n) in ((2,0,5),(2,1,5),(3,1,5),(5,1,5),(7,1,4),(11,1,4),(13,1,3)):
                    sample[p,lam] = (n,len(crit),len(hist),pair)
                if p in (3,5,7,11) and n<=3:
                    for y,(x,c,beta,C) in crit.items():
                        a_shift=shift(a,c,q)
                        assert a_shift[0]==beta and a_shift[1]==0
                        assert a_shift[2]==C
                        chart=set()
                        for x0 in range(x,q,p):
                            h=(x0-c)%q
                            u=sqrt1(ev(a_shift[2:],h,q)*pow(C,-1,q)%q,p,n)
                            t=h*u%q
                            chart.add(t)
                            assert (beta+C*t*t)%q==vals[x0]
                            chartpoints+=1
                        assert chart==set(range(0,q,p))
                        charts+=1
                models+=1; coins+=q
    pure2=[]
    folds=[]
    odd_missed=0
    truncated=0
    for p in filter(prime,range(2,252)):
        q=p
        a=coeffs(1,p,1)
        vals=[(1+ev(a,x,q))%p for x in range(p)]
        if p!=2:
            assert sum(vals)%p!=0 and len(set(vals))<p
            if not (1-2*vals[1])%p:
                folds.append(p)
            odd_missed+=1
        for lam in (0,1,p-1,p-2):
            a=coeffs(lam,p,1)
            d0=p-(lam%p)
            invfact=[1]
            fact=1
            for i in range(1,d0):
                fact=fact*i%p
                invfact.append(pow(fact,-1,p))
            assert len(a)==d0+1 and a[-1]==-fact%p
            for x in range(1,p):
                assert ev(a,x,p)==-fact*pow(x,d0,p)*ev(invfact,pow(x,-1,p),p)%p
                truncated+=1
    for p,n,w in ((2,3,4),(5,2,20)):
        assert (1+forward(1,p,n,1)[0])%p**n==w
        pure2.append((p,n,w))
    print('normal-form lifting checks',norm_lifts,'independent exact evaluation comparisons',norm_values)
    print('complete modular models',models,'fiber residues and source evaluations',targets,coins,
          'exact ODE/value/derivative fixtures',reference)
    print('exact Morse chart permutations',charts,'all chart points',chartpoints)
    for (p,lam),row in sorted(sample.items()):
        print('example p,lambda,n,critical,image,ordered collisions',p,lam,*row)
    print('odd-prime non-surjectivity examples',odd_missed,'truncated exponential comparisons',truncated)
    print('critical at x=1 for primes <=251',folds)
    print('fixed-argument moduli and residues',pure2)

if __name__ == '__main__':
    tests()
