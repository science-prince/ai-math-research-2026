"""Search short order-m polynomial multipliers, exact tail bound after top cancellations."""
from math import comb,gcd,lcm
from fractions import Fraction
from functools import reduce
from sympy import Matrix
import sys,json
T=int(sys.argv[1]) if len(sys.argv)>1 else 1000
Q=T**3
N=int(sys.argv[2]) if len(sys.argv)>2 else 3000

def scalar(n_list):
    M=((-1,0,-Q),(1,-1,1),(0,1,-1))
    def mm(A,B):
        return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(3)) for j in range(3)) for i in range(3))
    def mp(M,n):
        R=((1,0,0),(0,1,0),(0,0,1))
        while n:
            if n&1:R=mm(R,M)
            M=mm(M,M);n//=2
        return R
    x=tuple(a[0] for a in mp(M,min(n_list)))
    for j in range(min(n_list),max(n_list)+1):
        yield x
        B,A,C=x
        x=(-B-Q*C,B-A+C,A-C)

def c2(n,i):
    r=n-3*i-2
    if i<0 or r<0:return 0
    # All decrement orders are permissible when degree ends at 2.
    return (-1 if n%2 else 1)*sum(comb(n,r-2*a)*comb(i+a,a) for a in range(r//2+1))

def try_d(m,d,vals):
    J=list(range(m,m+d+1));h=(m+d-2)//3
    high=[h-k for k in range(d)]
    if d:
        A=[[c2(n,i) for n in J] for i in high]
        G=Matrix(A).nullspace()
    else:G=[Matrix([1])]
    for gl in G:
        Z=list(map(Fraction,gl))
        D=lcm(*(z.denominator for z in Z))
        Z=[int(z*D) for z in Z]
        g=reduce(gcd,Z)
        Z=[z//g for z in Z]
        assert all(sum(z*c2(n,i) for z,n in zip(Z,J))==0 for i in high)
        i=h-d
        c=abs(sum(z*c2(n,i) for z,n in zip(Z,J)))
        if not c:continue
        exponent=3*i+2*m
        if exponent>=3*m or exponent<=m+d +m-1:continue
        if 4*c>T**(3*m-exponent):continue
        low=sum(abs(z)*(abs(B)+abs(A)*T**m+(abs(C)-sum(abs(c2(n,j))*Q**j for j in range(i,h+1)))*T**(2*m)) for z,n,(B,A,C) in zip(Z,J,vals))
        assert low>=0
        top=c*T**exponent
        if low<top:
            return Z,i,c,low,top
    return None

from hashlib import sha256
from time import monotonic
started=monotonic()
V=list(scalar(list(range(14,N+7))))
choice=[]
for m in range(14,N+1):
    if m%6 not in (2,4):continue
    found=None
    for d in range(6):
        r=try_d(m,d,V[m-14:m-14+d+1])
        if r is not None:
            Z,i,c,lo,top=r
            found=[d,Z,i]
            break
    choice.append((m,found))
for k in (2,4):
    ok=[m for m,z in choice if m%6==k and z is not None]
    fails=[m for m,z in choice if m%6==k and z is None]
    contiguous=[m for m in ok if not fails or m<fails[0]]
    print('class',k,'all proofs',len(ok),'contiguous',[contiguous[0],contiguous[-1]] if contiguous else None,
          'first failure',fails[0] if fails else None,'largest',ok[-1],flush=True)
print('counts by multiplier degree',[(j,sum(z is not None and z[0]==j for m,z in choice)) for j in range(6)],flush=True)
raw=json.dumps(choice,separators=(',',':')).encode()
print('exact degree<=5 coverage SHA',sha256(raw).hexdigest(),'seconds',monotonic()-started,flush=True)
