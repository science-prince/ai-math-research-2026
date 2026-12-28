"""Independent exact replay of the 1,301 certified exponent set.

Uses a matrix sixth power for each residue class and closed binomial formulas
for top coefficients of a fixed linear multiplier. No nullspace/Aars/float.
The independent proof does not need to examine any auxiliary degree >1.
"""
from hashlib import sha256
from math import comb
from time import monotonic
import json
T,N=1000,5000
Q=T**3
M=((-1,0,-Q),(1,-1,1),(0,1,-1))
I=((1,0,0),(0,1,0),(0,0,1))

def mm(A,B):
    return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(3))
                       for j in range(3)) for i in range(3))

def power(A,n):
    V=I
    while n:
        if n%2:V=mm(V,A)
        A=mm(A,A)
        n//=2
    return V

def mv(A,u):
    return tuple(sum(x*y for x,y in zip(row,u)) for row in A)

started=monotonic()
M6=power(M,6)
cert={}
for r,m0,end in ((2,14,4100),(4,16,3724)):
    v=mv(power(M,m0),(1,0,0))
    h=(m0-2)//3
    Qh=Q**h
    y=T**m0
    for m in range(m0,N+1,6):
        B,A,C=map(abs,v)
        c=1 if r==2 else comb(m,2)+h+1
        t0=c*Qh
        assert C>=t0
        tail0=B+A*y+(C-t0)*y**2
        z=None
        if tail0<t0*y**2 and 4*c<=T**(m-3*h):
            z=[0,[1],h]
        elif r==2:
            # F=(m+1)R_m+R_(m+1). The leading X^h Y^2 cancels.
            assert 3*(h-1)+2*m==3*m-5>2*m
            D,E,G=map(abs,mv(M,v))
            a=comb(m,3)+m*h
            b=comb(m+1,4)+comb(m+1,2)*h+comb(h+1,2)
            c=(m+1)*a-b
            assert c==3*comb(m+1,4)+comb(m+1,2)*h-comb(h+1,2)>0
            Qh1=Qh//Q
            u=C-Qh-a*Qh1
            v1=G-(m+1)*Qh-b*Qh1
            assert u>=0 and v1>=0
            tail1=(m+1)*(B+A*y+u*y**2)+D+E*y+v1*y**2
            if tail1<c*Qh1*y**2 and 4*c<=T**5:
                z=[1,[m+1,1],h-1]
        cert[m]=z
        h+=2
        Qh*=Q**2
        y*=T**6
        v=mv(M6,v)
    ok=[m for m in range(m0,N+1,6) if cert[m] is not None]
    assert ok==list(range(m0,end+1,6))
    print('class',r,len(ok),ok[0],ok[-1],flush=True)
bits=json.dumps(sorted(cert.items()),separators=(',',':')).encode()
digest=sha256(bits).hexdigest()
assert digest=='a44b1bdda8e1d8c69520f4896e07f795faab7a95e2ea71d38f0737ed7c4814ed'
assert sum(x is not None for x in cert.values())==1301
print('total 1301; independent SHA',digest,'seconds',monotonic()-started)
