"""Independent scalar-matrix replay for the exact T=1000 cutoff batch.

At fixed X=10^9 the multiplication-by-(Y-1) matrix is explicit. Step
through each exponent class with its sixth power, rather than constructing
polynomials. The coefficient path sign formula justifies treating the sum
of absolute polynomial coefficients at positive X as abs of this scalar
evaluation, row by row.
"""
from hashlib import sha256
from time import monotonic
T,N=1000,3100
Q=T**3
M=((-1,0,-Q),(1,-1,1),(0,1,-1))
I=((1,0,0),(0,1,0),(0,0,1))

def mul(A,B):
    return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(3)) for j in range(3)) for i in range(3))
def mpow(A,n):
    R=I
    while n:
        if n&1:R=mul(R,A)
        A=mul(A,A)
        n//=2
    return R
def mv(A,V):
    return tuple(sum(A[i][k]*V[k] for k in range(3)) for i in range(3))

started=monotonic()
M6=mpow(M,6)
flags={}
for r,m0 in ((2,14),(4,16)):
    v=mv(mpow(M,m0),(1,0,0))
    powT=T**m0
    powQ=Q**((m0-2)//3)
    yes=[]
    for m in range(m0,N+1,6):
        B,A,C=map(abs,v)
        # leading coefficient from explicit path enumeration
        i=(m-2)//3
        c=1 if r==2 else m*(m-1)//2+i+1
        lead=c*powQ
        assert C>=lead
        top=lead*powT**2
        lower=B+A*powT+(C-lead)*powT**2
        gap=2 if r==2 else 4
        ok=2*lower<top and 4*c<=T**gap
        flags[m]=ok
        if ok:yes.append(m)
        v=mv(M6,v)
        powT*=T**6
        powQ*=Q**2
    assert yes==list(range(m0,(1430 if r==2 else 3022)+1,6))
    print(r,len(yes),yes[0],yes[-1],flush=True)
digest=sha256(';'.join(f'{m}:{int(flags[m])}' for m in sorted(flags)).encode()).hexdigest()
assert digest=='5a4d859ce1ad88de1caee895b9068b50a6d5b99a148cb7488b0bdfc9f9b9efc8'
print('both complete exponent runs exact; SHA',digest,'seconds',monotonic()-started)
