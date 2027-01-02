#!/usr/bin/env python3
"""Exact small group checks of the two branches of the elementary kernel argument."""
from itertools import permutations, product
from math import gcd
import json
from dataclasses import dataclass

@dataclass
class Gp:
    el: list
    one: object
    mul: object
    def power(self,x,k):
        a=self.one
        while k:
            if k&1: a=self.mul(a,x)
            x=self.mul(x,x)
            k>>=1
        return a
    def roots(self,n):
        return {x for x in self.el if self.power(x,n)==self.one}
    def subgroup(self,H):
        return self.one in H and all(self.mul(a,b) in H for a,b in product(H,repeat=2))

def perms(n):
    el=list(permutations(range(n)))
    return Gp(el,tuple(range(n)),lambda x,y:tuple(x[j] for j in y))

def product_gp(a,b):
    return Gp(list(product(a.el,b.el)),(a.one,b.one),
        lambda x,y:(a.mul(x[0],y[0]),b.mul(x[1],y[1])))

def cyc(n):
    return Gp(list(range(n)),0,lambda a,b:(a+b)%n)

def sgn(x):
    return sum(a>b for i,a in enumerate(x) for b in x[i+1:])%2

def smallcases():
    S4=perms(4)
    A4=Gp([x for x in S4.el if not sgn(x)],S4.one,S4.mul)
    V4={x for x in A4.el if S4.power(x,2)==S4.one}
    S3=perms(3); C3={x for x in S3.el if not sgn(x)}
    D8=Gp(list(product(range(4),range(2))),(0,0),
        lambda a,b:((a[0]+(-1)**a[1]*b[0])%4,a[1]^b[1]))
    def qmul(a,b):
        s,t=a//4,b//4;u,v=a%4,b%4
        if u==0:return 4*(s^t)+v
        if v==0:return 4*(s^t)+u
        if u==v:return 4*(s^t^1)
        w=6-u-v
        return 4*(s^t^int((u,v) not in ((1,2),(2,3),(3,1))))+w
    Q8=Gp(list(range(8)),0,qmul)
    S3C5=product_gp(S3,cyc(5))
    return [("S4/V4",S4,V4,2),("A4/V4",A4,V4,2),("S3/C3",S3,C3,3),
        ("D8/C2",D8,{(0,0),(2,0)},2),("Q8/C2",Q8,{0,4},2),
        ("S3xC5/C5",S3C5,{(S3.one,a) for a in range(5)},5)]

for name,g,A,p in smallcases():
    assert g.subgroup(A) and all(g.power(a,p)==g.one for a in A)
    base={}
    reps=[]
    for x in g.el:
        if x in base: continue
        q=len(reps);reps.append(x)
        for a in A:
            y=g.mul(a,x)
            assert y not in base
            base[y]=q
    B=Gp(list(range(len(reps))),base[g.one],lambda a,b:base[g.mul(reps[a],reps[b])])
    for x,y in product(g.el,repeat=2):
        assert base[g.mul(x,y)]==B.mul(base[x],base[y])
    results=[]
    for n in range(1,len(g.el)+1):
        if len(g.el)%n:continue
        r=g.roots(n)
        if n%p==0:
            d=gcd(n,len(A));m=n//d
            R=B.roots(m)
            assert len(reps)%m==0
            pre={x for x in g.el if base[x] in R}
            assert pre<=r and len(pre)==len(A)*len(R)>=n
            if len(r)==n:assert len(A)==d and len(R)==m and r==pre
        else:
            R=B.roots(n)
            assert len(reps)%n==0
            assert {base[x] for x in r}==R and len(R)>=n
            if len(r)==n:assert len(R)==n
        if len(r)==n:assert g.subgroup(r)
        results.append([n,len(r),len(R),len(r)==n,p in (n,0) or n%p==0])
    print(json.dumps(dict(group=name,order=len(g.el),p=p,table=results),sort_keys=True))
