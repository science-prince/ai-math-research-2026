from itertools import combinations_with_replacement, product
from math import factorial,prod
def linear(p, a):
    q=[0]*(len(p)+1)
    for i,v in enumerate(p): q[i]+=a*v;q[i+1]+=v
    return tuple(q)
def mul(f,s):
    a=(1,)
    for i in f:a=linear(a,s+i)
    return a
def add(*vs):
    return tuple(sum(v) for v in zip(*vs))
def sub(u,v):
    return tuple(x-y for x,y in zip(u,v))
def allpos(v):
    return all(x>=0 for x in v)
def pad(v):
    assert len(v)<=16
    return v+(0,)*(16-len(v))
def central_certificate(s=12):
    base=[i for i in range(1,6) for _ in range(3)]
    D=pad(mul(base,s))
    D8=tuple(8*x for x in D)
    def factor_rat(r, offsets):
        p=base[:]+[1]*r
        for x in offsets:
            if x>=0:
                for i in range(1,x+1):p.remove(i)
            else:p+=list(range(x+1,1))
        return pad(mul(p,s))
    delta=base[:];delta.remove(1)
    Delta=pad(mul(delta,s))
    counts=[]; eq_counts=[]
    for r in range(3):
        f=base[:];f.remove(1);f.remove(2 if r==2 else 1)
        small=mul(f,s)
        T=[0]*16
        for i,x in enumerate(small):
            T[i]+=x*(3*s+r+1)*(3*s+r+2)
            T[i+1]+=x*(18*s+6*r+9)
            T[i+2]+=x*9
        T=tuple(T)
        outlier_limit=sub(sub(T,D8),Delta)
        assert allpos(outlier_limit)
        for x in (-5,5):
            y=(r-x)//2;z=r-x-y
            w=factor_rat(r,(x,y,z))
            assert allpos(sub(outlier_limit,w)),(s,r,x,sub(outlier_limit,w))
        W={(x,z):factor_rat(r,(x,r-x-z,z)) for x,z in product(range(-4,5),repeat=2) if -4<=r-x-z<=4}
        good=[]; bad=[]; profiles=0
        for x,z in W:
          for X,Z in W:
           if X-x<2 or z-Z<2:continue
           mid=[(y,v) for y,v in W if x<y<X and Z<v<z and (y,z) in W and (X,v) in W]
           if (X,z) not in W:continue
           p=add(W[x,z],W[X,Z],W[X,z])
           Ws={u:add(W[u],W[u[0],z],W[X,u[1]]) for u in mid}
           for u,v in combinations_with_replacement(mid,2):
            profiles+=1
            diff=sub(T,add(p,Ws[u],Ws[v]))
            if not any(diff):good.append((x,z,u,v,X,Z))
            elif not allpos(sub(diff,Delta)):bad.append((x,z,u,v,X,Z,diff))
        assert not bad, bad[:1]
        counts.append(profiles); eq_counts.append(len(good))
        for x,z,u,v,X,Z in good:
            assert X==x+2 and Z==z-2 and u==v==(x+1,z-1)
            assert sorted((X,r-X-Z,Z+2))==[(r+2+i)//3 for i in range(3)]
        print('m mod 3:',r,'profiles:',profiles,'equality:',len(good),good)
    assert counts==[11875,16957,20692] and eq_counts==[3,1,3]

def tail_certificate():
    for m in range(120,132):
        k=m//3
        B=(m+1)//2-1
        x=(B//2,(B+1)//2,m-B)
        b=tuple((m+j)//3 for j in range(3))
        assert 36*(k+1)*prod(factorial(y) for y in b)<prod(factorial(y) for y in x)
        num=[k+5,4]; den=[k+1,4]
        def mult(f, polynomial, c):
            q=[0]*(len(polynomial)+1)
            for i,u in enumerate(polynomial):
                q[i]+=u*c; q[i+1]+=u*f
            return q
        for y in b:
            for j in range(1,5):num=mult(4,num,y+j)
        for y,s in zip(x,(3,3,6)):
            for j in range(1,s+1):den=mult(s,den,y+j)
        assert all(n<=d for n,d in zip(num,den)) and len(num)==len(den)==14
    print('tail factorial bases and ratio polynomials: 12 + 12')

if __name__=='__main__':
    central_certificate()
    tail_certificate()
