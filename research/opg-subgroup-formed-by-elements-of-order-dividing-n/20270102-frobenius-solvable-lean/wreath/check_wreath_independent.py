"""Second direct replay: literal repeated multiplication on small groups,
plus exact scalar arithmetic on finite size/quotient/exponent grids."""
from collections import Counter
from itertools import permutations,product
from math import gcd,isqrt,prod
import random

def cyclic(n):
    return tuple(tuple((x+y)%n for y in range(n)) for x in range(n))

def symmetric3():
    P=tuple(permutations(range(3))); pos={p:i for i,p in enumerate(P)}
    return tuple(tuple(pos[tuple(p[q[x]] for x in range(3))] for q in P) for p in P),P

def divisors(n):
    a=[i for i in range(1,1+isqrt(n)) if not n%i]
    return sorted(set(a)|{n//i for i in a})

def ordsrc(tab):
    ans=[]
    for a in range(len(tab)):
        n,x=0,0
        while n==0 or x:
            x=tab[x][a];n+=1;assert n<=len(tab)
        ans.append(n)
    return ans

def rotate(K,m,fixed=0):
    assert len(K)%m==0
    return tuple(tuple((a+x)%m if x<m else x for x in range(m+fixed)) for a in range(len(K)))

def audit(name,K,blocks):
    kw=len(K)
    inv=[a.index(0) for a in K]
    H=[H for H,P in blocks]
    P=[P for H,P in blocks]
    lens=[len(p[0]) for p in P]
    n=kw*prod(len(h)**m for h,m in zip(H,lens))
    pos=[(i,x) for i,m in enumerate(lens) for x in range(m)]
    base=tuple(product(*(range(len(H[i])) for i,x in pos)))
    parts={}
    for f in base:
        parts[f]=tuple(tuple(f[j] for j,(a,_) in enumerate(pos) if a==i) for i in range(len(H)))

    def mul(x,y):
        k,f=x
        l,g=y
        return (K[k][l],tuple(H[i][a][parts[g][i][P[i][inv[k]][u]]]
                              for a,(i,u) in zip(f,pos)))
    one=0,(0,)*len(pos)
    orders={}
    for k in range(kw):
        for f in base:
            w=k,f;z=w;c=1
            while z!=one:
                z=mul(z,w);c+=1;assert c<=n
            assert n%c==0;orders[w]=c
    orderK=ordsrc(K); orderH=list(map(ordsrc,H))
    exps=[];finite=0
    for e in divisors(n):
        d=gcd(e,kw);r=e//d
        u=[gcd(r,len(h)) for h in H]
        A=prod(a**m for a,m in zip(u,lens));assert A%r==0
        q=sum(d%x==0 for x in orderK)
        roots={a for a,of in orders.items() if e%of==0}
        total=0;mov=0
        for k,ok in enumerate(orderK):
            f=sum(a[0]==k for a in roots)
            if e%ok:
                assert f==0;continue
            total+=f;finite+=1
            c=0;F=1;ratio=1
            for i,H_i in enumerate(H):
                remain=set(range(lens[i]));lens_k=Counter()
                while remain:
                    a=want=min(remain);sz=0
                    while a in remain:
                        remain.remove(a);a=P[i][k][a];sz+=1
                    assert a==want and d%sz==0
                    lens_k[sz]+=1
                for sz,ct in lens_k.items():
                    F*=((len(H_i)**(sz-1))*sum((e//sz)%o==0 for o in orderH[i]))**ct
                c=lens[i]-sum(lens_k.values())
                ratio*=(len(H_i)//u[i])**c
            assert f==F>=A*ratio
            mov+=ratio>1
        assert total==len(roots)>=A*(q+mov)>=e
        if total==e:
            assert q==d and A==r and mov==0
            predicted={(k,f) for k,f in orders if d%orderK[k]==0 and
                       all(u[i]%orderH[i][z]==0 for (i,_),z in zip(pos,f))}
            assert roots==predicted
            assert all(mul(a,b) in roots for a,b in product(roots,repeat=2))
            exps.append(e)
    print(name,n,'divisors',len(divisors(n)),'fibers',finite,'equality_exponents',exps,flush=True)
    return len(orders),finite,exps

S3,P3=symmetric3();C2=cyclic(2);C3=cyclic(3);C4=cyclic(4);C6=cyclic(6)
a=[audit('mixed faithful C6',C6,((C2,rotate(C6,2)),(C3,rotate(C6,3))))]
assert a[-1][-1]==[1,8,81,648]
a.append(audit('nonfaithful C4 on C3 coordinates',C4,((C3,rotate(C4,2,1)),)))
assert 2 in a[-1][-1]
a.append(audit('natural S3 on S3 coordinates',S3,((S3,P3),)))
a.append(audit('natural S3 on C3 coords',S3,((C3,P3),)))
a.append(audit('regular C3 on C2 coordinates',C3,((C2,rotate(C3,3)),)))
R=random.Random(1680213);scalars=0
for _ in range(500):
    K=R.randint(1,30);H=[(R.randint(1,24),R.randrange(5)) for i in range(R.randrange(5))]
    N=K*prod(h**m for h,m in H)
    # Build random exact divisors without a square-root-size enumeration of N.
    for rep in range(12):
        z=N;n=1
        for p in (2,3,5,7,11,13,17,19,23,29):
            f=0
            while z%p==0:z//=p;f+=1
            n*=p**R.randint(0,f)
        assert z==1 and N%n==0
        d=gcd(n,K);r=n//d;A=prod(gcd(r,h)**m for h,m in H)
        assert A%r==0
        scalars+=1
print('EXIT0 independent repeated-multiplication elements',sum(z[0] for z in a),
      'quotient-fibers',sum(z[1] for z in a),'mixed arithmetic instances',scalars)
