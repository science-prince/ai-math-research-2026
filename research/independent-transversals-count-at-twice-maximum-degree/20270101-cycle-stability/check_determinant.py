from itertools import product
from fractions import Fraction as F
import random
R=random.Random(20270101)

def bareiss(a):
    a=[r[:] for r in a]; n=len(a); z=1; s=1
    for k in range(n-1):
        if a[k][k]==0:
            i=next((i for i in range(k+1,n) if a[i][k]),None)
            if i is None: return 0
            a[k],a[i]=a[i],a[k]; s=-s
        p=a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                top=a[i][j]*p-a[i][k]*a[k][j]
                assert top%z==0
                a[i][j]=top//z
            a[i][k]=0
        z=p
    return s*a[-1][-1]

def exact_cycle_match(p):
    # Independent direct enumeration (no continuant recurrence).
    n=len(p)
    ans=F(0)
    for s in range(1<<n):
        if s&(s<<1) or (s&1 and (s>>(n-1))&1):
            continue
        m=F(1)
        for i in range(n):
            if s>>i&1: m*= -p[i]
        ans+=m
    return ans

nmat=0
for n in range(3,12):
    for k in range(45):
        q=60
        if k<5: a=[30]*n
        elif k<10 and n%2==0: a=[18,37]*(n//2)
        else:
            a=[R.randrange(5,42) for _ in range(n)]
            for j in range(n):
                while 2*(a[j-1]**2+a[j]**2)>q*q:
                    i=j-1 if a[j-1]>a[j] else j
                    a[i]-=1
        p=[F(z*z,q*q) for z in a]
        s=[F(1,2)-p[i-1]-p[i] for i in range(n)]
        h=[F(1,16)-p[i-1]*p[i] for i in range(n)]
        assert min(s)>=0 and min(h)>=0
        M=[[q*int(i==j) for j in range(n)] for i in range(n)]
        for i in range(n): M[i][(i+1)%n]=M[(i+1)%n][i]=-a[i]
        z=exact_cycle_match(p)
        P=F(__import__("math").prod(a),q**n)
        assert F(bareiss(M),q**n)==z-2*P
        assert z>=F(2,2**n)
        assert (z==F(2,2**n))==(all(v==F(1,4) for v in p))
        if n%2==0:
            assert z*2**(n-1) >= 1 + F(n,2)*sum(s) + (2*n-4)*sum(h)
            for parity in (0,1):
                B=[[int(i==j)*q*q - sum((q*int(i==k)-M[i][k])*(q*int(k==j)-M[k][j]) for k in range(n)) for j in range(parity,n,2)] for i in range(parity,n,2)]
                assert F(bareiss(B),q**n)==z-2*P
        else:
            B=[[int(i==j)*q*q - sum((q*int(i==k)-M[i][k])*(q*int(k==j)-M[k][j]) for k in range(n)) for j in range(n)] for i in range(n)]
            W=F(bareiss(B),q**(2*n))+4*P*P
            assert W==z*z
            assert W*2**(2*n-2)>=1+n*sum(s)+ F(n-3,4)*(1-4**n*P*P)
        nmat+=1
print(f"PASS determinant identities, equality and even/odd quantitative bounds: {nmat} exact rational fixtures")

def sample(n,d,mode):
    r=2*d
    deg=[[0]*r for _ in range(n)]
    E=[set() for _ in range(n)]
    def add(i,a,b):
        j=(i+1)%n
        if (a,b) in E[i] or deg[i][a]==d or deg[j][b]==d: return
        E[i].add((a,b));deg[i][a]+=1;deg[j][b]+=1
    if mode<3:
        del_count=mode
        omit=sorted((R.randrange(n),R.randrange(d),d+R.randrange(d)) for _ in range(del_count))
        for i in range(n):
            for a in range(d):
                for b in range(d,r):
                    if (i,a,b) not in omit: add(i,a,b)
    else:
        for _ in range(22*n*d*d): add(R.randrange(n),R.randrange(r),R.randrange(r))
    return E

nactual=0
for n in range(3,8):
  for d in (1,2,3):
    for idx in range(14):
        E=sample(n,d,idx%5); r=2*d
        p=[F(len(e),r*r) for e in E]
        rho=[]
        for i in range(n):
            rho.append(F(sum(1 for a,b in E[i-1] for c,w in E[i] if b==c),r**3))
        z=exact_cycle_match(p)
        count=sum(all((t[i],t[(i+1)%n]) not in E[i] for i in range(n)) for t in product(range(r),repeat=n))
        assert count>=2*d**n
        assert F(count,r**n)>=z*(1+F(n//3,n)*sum(rho[i]/(1-p[i-1]-p[i]) for i in range(n)))
        if idx%5==0: assert count==2*d**n
        nactual+=1
print(f"PASS exhaustive transversal enumeration vs overlap bound: {nactual} explicit graphs");
