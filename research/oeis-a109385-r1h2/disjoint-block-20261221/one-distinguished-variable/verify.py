
from itertools import product
from math import comb
from functools import lru_cache

def weights(m):
    return [[comb(m,r)*comb(r,l) if l<=r else 0 for r in range(m+1)] for l in range(m+1)]
def symmetric(n):
    W=weights(n); D=[0]*(n+3)
    for l in range(n,-1,-1):
        D[l]=max(D[l+1],max(W[l][r]+D[r+2] for r in range(l,n+1)))
    return D[0]

def one_distinguished(n,binate=False):
    m=n-1; W=weights(m)
    Q={(-1,-1,0):0}
    for r in range(n+1):
        N={}
        for (i,j,F),v in Q.items():
            for t in range(4 if r<n else 1):
                a,b=t>>1,t&1
                g=F
                if binate and r<n:
                    if t in (1,2):g|=t
                    if r and ((a and i<0) or (b and j<0)):g|=4
                    if r and ((not a and i>=0) or (not b and j>=0)):g|=8
                z=v
                if i>=0 and j>=0 and t!=3:z+=W[max(i,j)][r-1]
                if i>=0 and not a and (j<0 or i<j):z+=W[i][r-1]
                if j>=0 and not b and (i<0 or j<i):z+=W[j][r-1]
                ii=(i if i>=0 else r) if a else -1
                jj=(j if j>=0 else r) if b else -1
                k=(ii,jj,g)
                if z>N.get(k,-1):N[k]=z
        Q=N
    return Q.get((-1,-1,15 if binate else 0),-1)

def brute_cubes(n):
    m=n-1
    C=list(product(range(3),repeat=n)); D={}
    for F in C:
        mask=0
        for x in product(range(2),repeat=n):
            if all(y==2 or y==z for y,z in zip(F,x)):
                mask|=1<<(x[0]*n+sum(x[1:]))
        D[F]=mask
    cube=[(D[F],tuple(D[F[:j]+(2,)+F[j+1:]] for j in range(n) if F[j]!=2)) for F in C]
    best=best_bi=0
    b=2**n-1
    for T in range(1<<(2*n)):
        u,v=T&b,T>>n
        uv=(u&~v!=0 and v&~u!=0)
        other=any(s&~(s>>1)&(b>>1) for s in (u,v)) and any((s>>1)&~s for s in (u,v))
        CNT=sum(T&f==f and all(T&t!=t for t in S) for f,S in cube)
        best=max(best,CNT)
        if uv and other:best_bi=max(best_bi,CNT)
    return best,best_bi

def center(n):
    W=weights(n-1); wmax=max(max(row) for row in weights(n))
    m=n-1; c=(m+1)//2
    count=0
    for a in range(c+1):
      for b in range(c,m+1):
        for d in range(c+1):
          for e in range(c,m+1):
            if not (a<d<=b<e): continue
            assert W[a][b]+W[d][e]+W[d][b]<=wmax
            count+=1
    return count
if __name__=='__main__':
    for n in range(2,8):
        out=brute_cubes(n)
        assert out==(symmetric(n),one_distinguished(n,True))
        print('cube',n,*out,flush=True)
    A=0
    for n in range(2,61):
        A+=center(n)
    print('central interval quadruples',A,flush=True)
    for n in range(2,122):
        s=symmetric(n); t=one_distinguished(n)
        assert s==t,(n,s,t)
        if n in (2,10,30,60,90,121):print('DP',n,s,flush=True)
