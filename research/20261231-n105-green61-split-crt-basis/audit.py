#!/usr/bin/env python3
"""Exact Green61 split-CRT bases and exhaustive old one-end comparison."""
from math import gcd,isqrt

def square_set(M):
    return {x*x%M for x in range(M)}

def halves(P1,P2):
    P=P1*P2
    assert gcd(P1,P2)==1
    S1=square_set(P1)
    S2=square_set(P2)
    # Compute representatives as suitable multiples, without modular inverses.
    L={r%P1:r for r in range(0,P,P2) if r%P1 in S1}
    R={r%P2:r for r in range(0,P,P1) if r%P2 in S2}
    assert set(L)==S1 and set(R)==S2
    assert len(L)==len(S1) and len(R)==len(S2)
    return L,R

def cover(n,P1,P2,t,details=True):
    P=P1*P2
    assert P<=n*n and t>=1
    U=n*n//P
    cut=isqrt(P-1)
    L,R=halves(P1,P2)
    A={a+P*t*i for a in L.values() for i in range(U//t+1)}
    B={b+P*j for b in R.values() for j in range(t)}
    C={k*k for k in range(1,cut+1)}
    joined=A|B|C|{0}
    assert A&B=={0}
    assert len(A)==len(L)*(U//t+1)
    assert len(B)==len(R)*t
    assert len(joined)<=len(A)+len(B)+cut
    seen=[]
    carry=0
    for k in range(1,n+1):
        s=k*k
        if s<P:
            assert s in joined and 0 in joined
            continue
        a,b=L[s%P1],R[s%P2]
        assert a+b<2*P
        x=s-a-b
        assert x>-P and x%P==0
        u=x//P
        assert 0<=u<=U
        hi,lo=divmod(u,t)
        X,Y=a+P*t*hi,b+P*lo
        assert X in A and Y in B and X>=0 and Y>=0 and X+Y==s
        seen.append(u)
        carry+=(a+b>=P)
    if details:
        print(f"n={n} P={P} split={P1},{P2} R={len(L)},{len(R)} t={t} U={U} prefix={cut} parts={len(A)},{len(B)} |basis|={len(joined)} actual_quotient={min(seen)}..{max(seen)} raw_carry={carry}")
    if n<=10000:
        # Separate exhaustive membership search, not using the chosen witnesses.
        order=sorted(joined)
        assert all(any(k*k-a in joined for a in order if a<=k*k) for k in range(1,n+1))
    return len(joined)

def primes(B):
    s=bytearray(b"\x01")*(B+1)
    s[0]=s[1]=0
    for k in range(2,isqrt(B)+1):
        if s[k]:
            s[k*k:B+1:k]=b"\x00"*(((B-k*k)//k)+1)
    return [p for p in range(3,B+1,2) if s[p]]

def one_end(n):
    ps=primes(2*(n+1))
    best=n+1
    data=None
    visits=0
    def f(i,P,R,parts):
        nonlocal best,data,visits
        visits+=1
        c=R+n*n//P
        if c<best:
            best,data=c,(P,R,n*n//P,parts)
        for j in range(i,len(ps)):
            p=ps[j]
            Rp=R*((p+1)//2)
            # Subsequent prime choices are larger and cannot decrease R.
            if Rp>=best:
                break
            f(j+1,P*p,Rp,parts+(p,))
    f(0,1,1,())
    print(f"one-ended optimal n={n}: {best} (modulus, residue count, quotient count, factors)={data}, nodes={visits}")
    return best

# Include both P=1 and empty half as harmless finite normalization.
for n in range(1,16):
    for P1 in (1,3,5,7,11,15):
        for P2 in (1,3,5,7,11,15):
            if gcd(P1,P2)==1 and P1*P2<=n*n:
                for t in (1,2,3):
                    cover(n,P1,P2,t,False)
print("small exact carry and independently searched pair coverage passed")

for fixture in ((1000,55,273,4),(10000,273,935,12),(100000,935,5187,24)):
    n,*rest=fixture
    improved=cover(n,*rest)
    old=one_end(n)
    assert improved<old

def prime_power_squares(p,a):
    unit=(lambda b: 2**max(0,b-3)) if p==2 else (lambda b: (p-1)*p**(b-1)//2)
    return 1+sum(unit(b) for b in range(a,0,-2))

for p in (2,3,5,7,11):
    for a in range(1,5):
        assert prime_power_squares(p,a)==len(square_set(p**a))

def one_end_any_modulus(n):
    ps=[2]+primes(2*(n+1))
    best=n+1
    data=None
    visits=0
    def f(i,P,R,parts):
        nonlocal best,data,visits
        visits+=1
        val=R+n*n//P
        if val<best:
            best,data=val,(P,R,n*n//P,parts)
        for j in range(i,len(ps)):
            p=ps[j]
            if R*prime_power_squares(p,1)>=best:
                break
            power,a=p,1
            while R*(Rp:=prime_power_squares(p,a))<best:
                f(j+1,P*power,R*Rp,parts+((p,a),))
                power*=p
                a+=1
    f(0,1,1,())
    print(f"one-ended optimal over ALL positive moduli n={n}: {best} (modulus, residues, quotients, factorization)={data}, nodes={visits}")
    return best

assert one_end_any_modulus(10000)==2870
extended=cover(100000,1001,12240,19)
old=one_end_any_modulus(100000)
assert old==20978 and extended<old
