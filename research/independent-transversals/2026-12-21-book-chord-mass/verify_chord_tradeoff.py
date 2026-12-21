from fractions import Fraction as Q
from itertools import product
from random import Random

def new_book(d,m):
    n=2*d
    return [0]*n,[[0]*n for _ in range(m)],[[0]*n for _ in range(m)]
def mask(a,b): return ((1<<b)-1)^((1<<a)-1)
def link(rows,x0,x1,y0,y1):
    for x in range(x0,x1): rows[x] |= mask(y0,y1)
def witness(d,m,k):
    F,P,R=new_book(d,m); n=2*d
    if k<=d:
        link(F,0,k,0,d)
        link(P[0],k,k+d,0,d); link(R[0],d,n,d,n)
        link(P[1],k+d,n,0,d); link(R[1],0,d,d,n-k)
    else:
        for i in range(k):
            F[i]=sum(1<<((i+j)%k) for j in range(d))
        link(P[0],k,n,0,d); link(R[0],k,n,d,n)
    return F,P,R

def audit(d,m,g,brute=False):
    n=2*d; F,P,R=g
    for x in range(n):
        assert F[x].bit_count()+sum(A[x].bit_count() for A in P)<=d
    for y in range(n):
        assert sum(z>>y&1 for z in F)+sum(A[y].bit_count() for A in R)<=d
    for a,b in zip(P,R):
        for u in range(n):
            assert sum(z>>u&1 for z in a+b)<=d
    total=0
    for x,y in product(range(n),repeat=2):
        if F[x]>>y&1: continue
        h=1
        for a,b in zip(P,R): h*=n-(a[x]|b[y]).bit_count()
        total+=h
    if brute:
        assert total==sum(
           not (F[x]>>y&1) and all(not ((a[x]|b[y])>>z&1) for a,b,z in zip(P,R,ps))
           for x,y,*ps in product(range(n),repeat=m+2))
    M=Q(sum(r.bit_count() for r in F),d*d)
    lower=2**(m-2)*(2+4*M-2*M*M if M<=1 else 4*M)*d**(m+2)
    assert total>=lower
    return M,total,lower
def random_book(d,m,rng):
    n=2*d; F,P,R=new_book(d,m)
    E=[(0,i,1,j) for i,j in product(range(n),repeat=2)]
    E += [(l,i,2+p,j) for l,i,p,j in product(range(2),range(n),range(m),range(n))]
    rng.shuffle(E); D=[[0]*n for _ in range(m+2)]
    for l,i,r,j in E:
        if D[l][i]==d or D[r][j]==d or rng.randrange(4)==0: continue
        D[l][i]+=1; D[r][j]+=1
        B=F if r==1 else P[r-2] if l==0 else R[r-2]
        B[i]|=1<<j
    return F,P,R

count=brutes=0
for d,m in product(range(1,13),range(2,7)):
    for k in range(2*d+1):
        b=(d<=2 and m<=4)
        M,C,L=audit(d,m,witness(d,m,k),b)
        assert M==Q(k,d) and C==L
        count+=1; brutes+=b
rng=Random(20261221)
for i in range(240):
    d=rng.randint(1,8); m=rng.randint(2,6); b=(d<=2 and m<=4)
    audit(d,m,random_book(d,m,rng),b); brutes+=b
print(f'{count} equality graphs, 240 other exact graphs, {brutes} direct transversal checks')
