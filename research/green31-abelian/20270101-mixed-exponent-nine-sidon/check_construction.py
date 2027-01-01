#!/usr/bin/env python3
"""Exact tests of the characteristic-three Sidon and zero-fibre construction."""
from itertools import product,combinations_with_replacement
from random import Random

def irrpoly(p,m):
    def divides(a,b):
        d=len(b)-1
        a=list(a)
        for j in range(len(a)-d-1,-1,-1):
            top=a[j+d]
            for i,c in enumerate(b):a[j+i]=(a[j+i]-top*c)%p
        return not any(a)
    factors=[]
    for d in range(1,m//2+1):
        factors+= [w+(1,) for w in product(range(p),repeat=d)]
    for c in product(range(p),repeat=m):
        a=c+(1,)
        if a[0] and not any(divides(a,b) for b in factors):return a
    raise ValueError((p,m))

class FIELD:
    def __init__(self,p,m):
        self.p,self.m,self.n=p,m,p**m
        self.g=irrpoly(p,m)
        self.powers=[p**i for i in range(m)]
        self.digits=[tuple((x//g)%p for g in self.powers) for x in range(self.n)]
        self.N=[sum((-a%p)*g for a,g in zip(c,self.powers)) for c in self.digits]
        self.logical_add=[[sum(((a+b)%p)*g for a,b,g in zip(c,d,self.powers)) for d in self.digits] for c in self.digits]
        self.lookup={}
    def neg(self,x):return self.N[x]
    def add(self,x,y):return self.logical_add[x][y]
    def mul(self,x,y):
        a,b=min(x,y),max(x,y)
        key=a*self.n+b
        if key in self.lookup:return self.lookup[key]
        d=[0]*(2*self.m-1)
        for i,u in enumerate(self.digits[a]):
            for j,v in enumerate(self.digits[b]):d[i+j]+=u*v
        for j in range(len(d)-1,self.m-1,-1):
            v=d[j]%self.p
            for i,e in enumerate(self.g[:-1]):d[j-self.m+i]-=v*e
        c=sum((d[i]%self.p)*w for i,w in enumerate(self.powers))
        self.lookup[key]=c
        return c
    def pow(self,x,n):
        a=1
        while n:
            if n&1:a=self.mul(a,x)
            x=self.mul(x,x);n>>=1
        return a
    def trace(self,x,q,s):
        t=0
        for _ in range(s):t=self.add(t,x);x=self.pow(x,q)
        return t

def odd(rank,ell,rng):
    F=FIELD(3,rank*ell); Q=3**rank;N=F.n
    K=[x for x in range(N) if F.pow(x,Q)==x];assert len(K)==Q
    if ell==1:
        alpha=1; length=0
    elif ell%3==0:
        R=Q**(ell//3)
        Kp={x for x in range(N) if F.pow(x,R)==x}
        assert len(Kp)==R
        squares={F.mul(x,x) for x in Kp}
        b=next(x for x in sorted(Kp) if F.trace(x,3,rank*(ell//3)) and F.add(F.mul(x,x),1) not in squares)
        alpha=next(x for x in range(N) if F.add(F.pow(x,3),F.neg(x))==b)
        om=F.mul(alpha,alpha)
        V={F.add(F.mul(x,alpha),F.mul(y,om)) for x in Kp for y in Kp}
        assert len(V)==R*R and set(K)&V=={0}
        length=2*(ell//3)
    else:
        length=ell//2
        alpha=next(a for a in range(1,N) if all(F.pow(a,Q**i)!=a for i in range(1,ell))
                   and F.trace(F.pow(a,N-2),Q,ell))
        V={0}; e=1
        for i in range(length):
            e=F.mul(e,alpha)
            V={F.add(x,F.mul(y,e)) for x in V for y in K}
    if ell==1:V={0}
    assert len(V)==Q**length
    assert set(K)&V=={0}
    if len(V)<=100:
        assert all(F.mul(x,y) not in K for x in V-{0} for y in V-{0})
    # Find a K-linear complement containing the whole zero fibre used.
    W=set(V)
    for a in range(N):
        if len(W)==Q**(ell-1):break
        if any(F.add(a,x) in K for x in W):continue
        W={F.add(x,F.mul(y,a)) for x in W for y in K}
    assert len(W)==Q**(ell-1)
    P={}
    for y in K:
        for x in W:P[F.add(x,y)]=y
    assert len(P)==N
    T={x for x in K if x<F.neg(x)}
    assert 2*len(T)==Q-1
    A=sorted({a for a in range(N) if P[a] in T}|V)
    S=[(a,F.add(F.mul(a,a),F.neg(P[F.mul(a,a)]))) for a in A]
    assert len(S)==(Q-1)*N//(2*Q)+Q**length
    def add(a,b):
        x,z=a;y,w=b;u=F.add(x,y)
        carry=P[F.mul(F.mul(x,y),u)]
        return (u,F.add(F.add(z,w),carry))
    out=set()
    for a,b in combinations_with_replacement(S,2):
        c=add(a,b)
        assert c not in out,('Sidon collision',rank,ell,a,b,c)
        out.add(c)
    assert len(out)==len(S)*(len(S)+1)//2
    image={add(add((x,0),(x,0)),(x,0)) for x in range(N)}
    assert image=={(0,k) for k in K}
    for _ in range(640):
        a,b,c=[(rng.randrange(N),rng.randrange(N)) for _ in range(3)]
        assert add(add(a,b),c)==add(a,add(b,c))
    return rank,ell,F.g,N,len(S),len(out),len(V)

if __name__=='__main__':
    rng=Random(20270101)
    for p in [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(2,1),(2,2),(2,3),(3,1),(3,2)]:
        print(odd(*p,rng),flush=True)

# A subfamily lies strictly inside the prime-power leaf after the official
# elementary-subgroup and mixed-radix/field exclusions.
assert 1600 * 5**13 < 9**13
assert 3**4 <= 100 < 3**5
for r in range(13,61):
    assert 2500 * 20**r < 81**r and 10000 * 3**(3*r) < 81**r
    assert 100 * 16 * 5**r < 9**r
print('official exclusion inequalities checked for r=13 through 60')

