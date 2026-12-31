"""Exact finite-field replay for the degree-87 mixed-dilation example.
Uses only the Python standard library, no numerical root approximations."""
from functools import reduce
from math import gcd, isqrt, lcm
from fractions import Fraction

P = (1,0,1,0,1,1)
Q = (1,0,0,0,1,0,1,1)
ROWS = {
 3: ((P,), (Q,)),
 137: (((57,1),(91,1),(36,129,127,1)),
       ((69,1),(86,1),(51,36,108,126,120,1))),
 353: (((85,1),(54,261,80,269,1)),
       ((229,1),(234,1),(237,322,111,58,244,1)))
}

def prime(q):
    return q >= 2 and all(q % d for d in range(2,isqrt(q)+1))

def trim(u,q):
    a = [x%q for x in u]
    while a and a[-1] == 0: a.pop()
    return tuple(a)

def mul(a,b,q):
    if not a or not b: return ()
    c = [0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            c[i+j] += u*v
    return trim(c,q)

def sub(a,b,q):
    return trim([(a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0)
                 for i in range(max(len(a),len(b)))], q)

def rem(a,b,q):
    a = list(trim(a,q))
    inv = pow(b[-1],-1,q)
    while a and len(a) >= len(b):
        start = len(a)-len(b)
        u = a[-1]*inv % q
        for i,v in enumerate(b): a[start+i] = (a[start+i]-u*v)%q
        while a and a[-1] == 0: a.pop()
    return tuple(a)

def pgcd(a,b,q):
    while b: a,b = b,rem(a,b,q)
    return trim((v*pow(a[-1],-1,q) for v in a),q)

def pmow(a,n,f,q):
    b = (1,)
    while n:
        if n%2: b=rem(mul(b,a,q),f,q)
        a=rem(mul(a,a,q),f,q)
        n//=2
    return b

def rabin(f,q):
    n = len(f)-1; X = rem((0,1),f,q)
    v = X
    for i in range(1,n+1):
        v = pmow(v,q,f,q)
        if n%i==0 and prime(n//i):
            assert pgcd(f,sub(v,X,q),q) == (1,)
    assert v == X

def dilate(a,t):
    c=[0]*((len(a)-1)*t+1)
    for j,v in enumerate(a):c[j*t]=v
    return tuple(c)

A,B=dilate(P,2),dilate(Q,11)
F=mul(A,B,10**6) # no wrap: every coefficient is <= 4
assert all(a in (0,1) for a in F) and sum(F)==16
assert len(F)-1 == 87 and F[2]==0 and F[-3]==1
assert [sum(c*Fraction(-7,5)**j for j,c in enumerate(h)) for h in (P,Q)] == [
    Fraction(4448,3125),Fraction(142952,78125)]
print("binary support",tuple(i for i,v in enumerate(F) if v))
for q, rr in ROWS.items():
    assert prime(q)
    for src, factors in zip((P,Q),rr):
        assert reduce(lambda a,b:mul(a,b,q),factors,(1,)) == src
        for f in factors: rabin(f,q)
    print("factorizations and Rabin",q,rr)
    if q==3:continue
    k,t,which = (2,5,0) if q==137 else (11,1,1)
    D=lcm(t, *(len(f)-1 for grp in rr for f in grp))
    assert pow(q,D,22)==1 and (q-1)%k==0 and gcd(D,k)==1
    der = trim((i*F[i] for i in range(1,len(F))),q)
    assert pgcd(trim(F,q),der,q)==(1,)
    values=tuple(pow((-1)**(len(f)-1)*f[0],(q-1)//k,q) for f in rr[which])
    assert values == ((136,136,1) if q==137 else (131,256,1))
    print("squarefree, D, norm symbols",q,D,values)
    HH=dilate((1,1),103)
    assert prime(103) and 103>len(F)-1 and gcd(102,5*7)==1
    FH=mul(F,HH,10**6)
    assert sum(FH)==32 and len(FH)==191 and all(c in (0,1) for c in FH)
    assert pgcd(trim(FH,q),trim((i*FH[i] for i in range(1,len(FH))),q),q)==(1,)
    order=(17 if q==137 else 102)
    assert all(pow(q,j,206)!=1 for j in range(1,order))
    DD=lcm(order,D)
    assert pow(q,order,206)==1 and pow(q,DD,22*103)==1 and gcd(DD,k)==1
    assert DD==(255 if q==137 else 1020)
    print("cyclotomic extension squarefree, order, D",q,order,DD)
print("all exact finite-field audits passed")
