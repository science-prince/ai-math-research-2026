"""Two exact AP-prime replays and rational logarithm brackets for N71."""
from array import array
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
Y=10**6
Z=8*10**9
D=10**12

def primes_a(n):
    v=bytearray(b"\1")*(n+1)
    v[:2]=b"\0\0"
    for p in range(2,isqrt(n)+1):
        if v[p]:
            v[p*p:n+1:p]=b"\0"*(((n-p*p)//p)+1)
    return [p for p in range(2,n+1) if v[p]]

def primes_b(n):
    # Linear least-prime sieve: each composite marked by its least prime factor.
    lp=array("I",[0])*(n+1); primes=[]
    for x in range(2,n+1):
        if lp[x]==0:
            lp[x]=x
            primes.append(x)
        for p in primes:
            px=p*x
            if px>n or p>lp[x]:break
            lp[px]=p
    return primes

def log_core(z):
    assert 1<=z<=2
    t=(z-1)/(z+1)
    K=16
    partial=2*sum((t**(2*k+1)/F(2*k+1) for k in range(K)),F(0))
    bound=2*t**(2*K+1)/(F(2*K+1)*(1-t*t))
    return partial,partial+bound

def logs(z):
    assert z>=1
    z=F(z); k=0
    while z>2:
        z/=2;k+=1
    a,b=log_core(z)
    l,u=log_core(F(2))
    return a+k*l,b+k*u

def interval_string(l,u,d=10**9):
    return (l.numerator*d//l.denominator,
            (u.numerator*d+u.denominator-1)//u.denominator)

def main():
    A=primes_a(Y);B=primes_b(Y);assert A==B
    counts={}
    for a in [1,11]:
        P=[p for p in A if p%12==a]
        C=sum((D+p-1)//p for p in P)
        counts[a]=(len(P),P[-1],C)
    assert counts=={1:(19564,999961,398480955688),11:(19654,999983,470219153095)}
    U0=logs(F(Y,12));U1=logs(F(Z,12))
    zL,zU=logs(F(Z))
    # Monotone comparison of endpoints in the BT/partial-summation bound.
    l0,u0=U0;l1,u1=U1
    btL=F(1,2)/u1+logs(l1/u0)[0]/2
    btU=F(1,2)/l1+logs(u1/l0)[1]/2
    assert btU<F(317,1000)
    assert F(1,4)+F(1,160)/zL < F(251,1000)
    theta={}
    for exponent,target in ((20,188),(26,254)):
        xL,xU=logs(F(10**exponent))
        low=F(251,1000)*(logs(xL/zU)[0]+1/zU)
        up=F(251,1000)*(logs(xU/zL)[1]+1/zL)
        assert up<F(target,1000)
        theta[exponent]=interval_string(low,up)
    assert F(471+317+188+10,1000)<1-F(1,143)
    assert F(399+317+254+10,1000)<1-F(1,143)
    print("Eratosthenes == linear least-prime sieve through 1,000,000:",len(A),"primes")
    print("class -> (count, max, sum of ceilings at 10^12):",counts)
    print("rational BT interval, scaled by 10^9:",interval_string(btL,btU))
    print("rational theta tail intervals, scaled by 10^9:",theta)
    print("positive/negative signed mass bounds: 986/1000, 980/1000")
    print("prime-list digest SHA256",sha256(",".join(map(str,A)).encode()).hexdigest())
    print("PASS: finite constants only; cited prime bounds and Chebyshev reduction are separate.")

if __name__=="__main__":
    main()
