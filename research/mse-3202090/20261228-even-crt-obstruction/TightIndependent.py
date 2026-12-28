
"""Independent exact audit of the additional 57 fixed exponents.

Use the coefficient formulas for only a short near-leading block of the
combined C row; bound the entire rest by the original coefficient triangle.
No assertion of same-sign coefficients of the combined A/B/C rows is needed.
"""
from math import comb
from hashlib import sha256
from time import monotonic
T=1000
Q=T**3
M=((-1,0,-Q),(1,-1,1),(0,1,-1))
I=((1,0,0),(0,1,0),(0,0,1))

def mul(A,B):
    return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(3))
                       for j in range(3)) for i in range(3))
def powm(A,n):
    R=I
    while n:
        if n%2:R=mul(R,A)
        A=mul(A,A)
        n//=2
    return R
def act(A,v):
    return tuple(sum(a*b for a,b in zip(row,v)) for row in A)
def c2(n,i):
    r=n-3*i-2
    if i<0 or r<0:return 0
    return (-1)**n*sum(comb(n,r-2*a)*comb(i+a,a) for a in range(r//2+1))

st=monotonic()
m0=4106
U=act(powm(M,m0),(1,0,0))
M6=powm(M,6)
data=[]
for m in range(m0,4448,6):
    V=act(M,U)
    h=(m-2)//3
    w=m-3*(h-1)
    coeff=sum(k*c2(n,h-1) for k,n in [(m+1,m),(1,m+1)])
    assert w==5 and coeff>0 and 4*coeff<=T**w
    assert (m+1)*c2(m,h)+c2(m+1,h)==0
    B,A,C=map(abs,U)
    D,E,F=map(abs,V)
    plainY=T**m
    left=0
    # Form the known near-leading tail exactly, account for row parts already
    # used and bound all smaller unknown positions by the individual rows.
    for j in range(h,h-12,-1):
        z=Q**j
        a,b=c2(m,j),c2(m+1,j)
        C-=abs(a)*z
        F-=abs(b)*z
        if j<h-1:left+=abs((m+1)*a+b)*z
    assert C>=0 and F>=0
    upper=((m+1)*(B+A*plainY)+D+E*plainY)+((m+1)*C+F+left)*plainY**2
    top=coeff*Q**(h-1)*plainY**2
    assert upper<top,m
    data.append((m,coeff))
    U=act(M6,U)
assert len(data)==57 and data[-1][0]==4442
print('57 new high-base exponents verified, range',data[0][0],data[-1][0],
      'SHA',sha256(repr(data).encode()).hexdigest(),'seconds',monotonic()-st)
