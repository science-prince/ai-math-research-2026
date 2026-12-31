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
# For the infinite family the proof in the paper uses only these fixed data.
assert sum(c*(-1)**i for i,c in enumerate(F))==8
for q,D0,t in ((137,15,17),(353,20,102)):
    assert all(pow(q,j,103)!=1 for j in range(1,t))
    assert pow(q,t,103)==1 and t%17==0 and (22*D0)%17!=0
    assert pow(q,22*D0,103)!=1
print("infinite-family fixed prime/order checks passed")
# An additional overlap example: replace 11 by 7, not by a gap dilation.
F7=mul(A,dilate(Q,7),10**6)
supp7=(0,4,8,10,28,32,36,38,42,46,49,50,52,53,57,59)
assert tuple(i for i,c in enumerate(F7) if c)==supp7 and sum(F7)==16
f281=(((113,216,1),(189,243,66,1)),
      ((47,1),(227,1),(241,1),(249,124,18,48,1)))
for q,rr,ordq,D,k in ((137,ROWS[137],3,15,2),(281,f281,1,12,7)):
    assert prime(q)
    assert all(pow(q,j,14)!=1 for j in range(1,ordq)) and pow(q,ordq,14)==1
    assert lcm(ordq, *(len(f)-1 for grp in rr for f in grp)) == D
    for src,factors in zip((P,Q),rr):
        assert reduce(lambda a,b:mul(a,b,q),factors,(1,)) == src
        for f in factors: rabin(f,q)
    assert gcd(k,D)==1 and (q-1)%k==0
    df=trim((i*F7[i] for i in range(1,len(F7))),q)
    assert pgcd(trim(F7,q),df,q)==(1,)
    vals=tuple(pow((-1)**(len(f)-1)*f[0],(q-1)//k,q) for f in rr[k!=2])
    assert vals == ((136,136,1) if q==137 else (59,165,1,59))
    print("overlap F7 squarefree, D, norm symbols",q,D,vals)
print("all exact finite-field audits passed")
