"""Independent exact gap-eight replay; isolate the interval in t=q**(1/3)."""
from itertools import product
from math import comb
D,Q,U=32768,238448270253,1378935720697
S=10**14
EPS=100000

def ceil(a,b):
    return -(-a//b)
    
def binom_inv(k):
    if k==0: return 1
    n=sum((-1)**(k-1-i)*comb(3*k,i)*2**i*comb(2*k-2-i,k-1-i) for i in range(k))
    assert (2*n)%k==0
    return 2*n//k

def poly_product(A,B):
    return [sum(A[j]*B[i-j] for j in range(i+1)) for i in range(9)]
    
def fval(t,a,h,b):
    den=S**3*t
    num=D*t**3*S+D*a*S**4-h*den-b*t**4
    return num,den

def first(L,H,cond):
    while L<H:
        M=(L+H)//2
        if cond(M): H=M
        else: L=M+1
    return L

def candidates(a,h,b):
    L=D*50000*S//(50000*b+1)
    H=ceil(D*50000*S,50000*b-1)
    assert 6201*S<L<H<11131*S
    assert 40000*abs(D*S-b*L)<L and 40000*abs(D*S-b*H)<H
    def below(T,negative):
        n,d=fval(T,a,h,b)
        return EPS*n < -d if negative else EPS*n<=d
    i=first(L,H+1,lambda T:below(T,False))
    j=first(L,H+1,lambda T:below(T,True))
    if i>H or j<i: return []
    lo=max(Q+1,ceil((i-1)**3,S**3))
    hi=min(U,min(j,H)**3//S**3)
    return list(range(lo+(1-lo)%24,hi+1,24))

patterns=trials=hits=0
for es in product((-1,0,1),repeat=4):
    p=[1]+[0]*8
    for d,e in zip((1,3,5,7),es):
        factor=[0]*9
        factor[0]=1
        if e==1: factor[d]=-1
        if e==-1:
            for j in range(d,9,d): factor[j]=1
        p=poly_product(p,factor)
    a=-es[0]
    for s in (1,-1):
        num=D*sum(s**(j+1)*binom_inv(j)*4**(8-j)*p[8-j] for j in range(9))
        assert num%4**8==0
        h=num//4**8
        patterns+=1
        for b in (3,4,5):
            trials+=1
            found=candidates(a,h,b)
            if found: print("POSSIBLE",es,s,b,found)
            hits+=len(found)
assert (patterns,trials,hits)==(162,486,0)
print("patterns",patterns,"trials",trials,"q_grid_hits",hits)
