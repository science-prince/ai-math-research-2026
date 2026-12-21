from itertools import combinations as C, product
from math import comb
import numpy as np

def rank(A,p):
    A=np.array(A,dtype=np.int32,copy=True)
    n,m=A.shape
    r=0
    for j in range(m):
        candidates=np.flatnonzero(A[r:,j])
        if not candidates.size:
            continue
        i=r+int(candidates[0])
        A[[i,r]]=A[[r,i]]
        A[r,j:]=(A[r,j:]*pow(int(A[r,j]),-1,p))%p
        if r+1<n:
            a=np.flatnonzero(A[r+1:,j])+r+1
            if a.size:
                A[a,j:]=(A[a,j:]-A[a,j,None]*A[r,j:])%p
        r+=1
        if r==n: break
    return r

def inc(n,d,t):
    columns={B:i for i,B in enumerate(C(range(n),d))}
    A=np.zeros((comb(n,t),len(columns)), dtype=np.int32)
    for i,T in enumerate(C(range(n),t)):
        for B in C(T,d): A[i,columns[B]]=1
    return A

for p in [3,5,7]:
    n,k,s=2*p-2,p-1,p-2
    D=inc(n,s,k).T
    assert rank(D,p)==comb(n,s)
    J=(D@D.T)%p
    assert np.all(J.sum(axis=1)%p==0)
    assert rank(J,p)==comb(n,s)-1
    assert comb(n,s)%p==1
    for d in range(k):
        I=inc(n,d,k)
        assert rank(I,p)==comb(n,d)
        assert rank(inc(n,d,s),p)==comb(n,d)
        assert rank((D@I)%p,p)==comb(n,d)-1
    print(f"p={p}: incidence {D.shape} full row rank; DD.T nullity 1; all {k} degrees below {k} checked")
    if p==3:
        col=np.array([0,1,2,2,1,0]) # 01,02,03,12,13,23
        U=D.T
        r=rank(U,p); tests=0
        for enc in product(range(p),repeat=p):
            c=np.array(enc)[col]
            assert np.all((D@c)%p==sum(enc)%p)
            if len(set(enc))>1:
                assert rank(np.column_stack((U,c)),p)==r+1
                tests+=1
        assert tests==24
        print("p=3: 3 perfect matchings, all 24 nonconstant re-encodings require degree 2")
p=17;n=2*p-2;s=p-2;k=p-1
assert comb(n,s)%p==1 and (comb(n,k)-comb(n,s))==35357670
assert all(((s-i)*(n-s-i)-i)%p==i*(i+1)%p!=0 for i in range(1,s+1))
print("p=17: abstract arithmetic only; 35357670-dimensional highest-degree quotient")
