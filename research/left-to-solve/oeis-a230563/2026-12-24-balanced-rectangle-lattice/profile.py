#!/usr/bin/env python3
"""Exact exclusion of balanced affine power-sum profiles, no external packages."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import combinations_with_replacement, product
from math import comb, gcd
import json

def add(a,b,scale=1):
    out=[0]*max(len(a),len(b))
    for i,x in enumerate(a): out[i]=x
    for i,x in enumerate(b): out[i]+=scale*x
    while len(out)>1 and out[-1]==0: out.pop()
    return tuple(out)

def sc(a,k):return tuple(k*x for x in a)
def mul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return tuple(out)

def power(a,n):
    out=(1,)
    for _ in range(n):out=mul(out,a)
    return out

def value(a,x):
    z=0
    for c in reversed(a):z=z*x+c
    return z

def shift(a,h):
    out=[0]*len(a)
    for i,ai in enumerate(a):
        if ai:
            v=ai
            for j in range(i,-1,-1):
                out[j]+=comb(i,j)*v
                v*=h
    return out

def lower_limit(a,b,c,d,u,v,w,z):
    start=max(1,*((1-i+j-1)//j for i,j in zip((u,v,w,z),(a,b,c,d))))
    for inc,off in ((b-a,v-u),(d-c,z-w)):
        if inc==0: assert off>=0
        else: start=max(start,(-off+inc-1)//inc)
    return start

def profiles(slopes,offsets):
    pairs=defaultdict(list)
    for a,b in combinations_with_replacement(range(1,slopes+1),2):
        pairs[a*b].append((a,b))
    ran=range(-offsets,offsets+1)
    for K in sorted(pairs):
        for a,b in pairs[K]:
            for c,d in pairs[K]:
                for u,v,w in product(ran,repeat=3):
                    num=a*v+b*u-d*w
                    if num%c:continue
                    z=num//c
                    if not -offsets<=z<=offsets or (a==b and u>v) or (c==d and w>z):continue
                    if u*v>w*z and gcd(a,b,c,d,u,v,w,z)==1:
                        yield (a,b,c,d,u,v,w,z)

def evaluate(x,d,e,t,g,n):
    f=d+e+t+g
    return (x+d)**n+(x+e)**n+(x+f)**n-x**n-(x+d+e+t)**n-(x+d+e+g)**n

def actual_root(d,e,t,g,n):
    """Return unique positive integer zero, or None, by one crossing."""
    def fun(x):return evaluate(x,d,e,t,g,n)
    if fun(0)<=0:return None
    lo=0
    hi=1
    while fun(hi)>0:lo,hi=hi,2*hi
    while hi-lo>1:
        x=(lo+hi)//2
        if fun(x)>0:lo=x
        else:hi=x
    return hi if fun(hi)==0 else None

def cert(profile,n):
    a,b,c,d,u,v,w,z=profile
    x,y,j,k=(u,a),(v,b),(w,c),(z,d)
    A=add(x,y); F=add(A,add(j,k))
    P=mul(x,y); Q=mul(j,k); delta=u*v-w*z
    assert delta>0 and add(P,Q,-1)==(delta,)
    p=n-2
    assert p>=2
    L=6*delta
    X=add(sc(add(mul(Q,add(A,F)),mul(P,A),-1),3*p),sc(add(A,F),2*delta*(p-1)))
    assert len(X)==4 and X[-1]>0
    def diff(eps):
        R=add(X,(eps,))
        plus=x,y,F
        minus=(0,),add(A,j),add(A,k)
        D=(0,)
        for form in plus: D=add(D,power(add(R,sc(form,L)),n))
        for form in minus: D=add(D,power(add(R,sc(form,L)),n),-1)
        return D
    D0=diff(0); D1=diff(-1)
    Ap,Fp,K=A[1],F[1],a*b
    gap=Ap*Ap-Ap*Fp+Fp*Fp-3*K
    C=Fraction(p*K*Fp,2*delta)
    assert D0[-1]==-Fraction(n*(n-1)*delta*(p-1)*(p+2)*gap,36)*C**(p-2)*L**n
    assert D1[-1]==Fraction(n*(n-1),6)*C**(p-1)*L**n
    assert len(D0)-1==3*p-4 and len(D1)-1==3*p-3
    start=lower_limit(*profile)
    # A binomial-shift certificate: at s=T+h, all relevant coefficients
    # have the same sign, and the constant terms have strict signs.
    def good(s):
        if value(X,s)<=1:return False
        pols=(shift(D0,s),shift(D1,s),shift(X,s))
        return max(pols[0])<=0 and pols[0][0]<0 and min(pols[1])>=0 and pols[1][0]>0 and min(pols[2])>=0
    lo=start-1; hi=start
    while not good(hi):lo,hi=hi,2*hi
    while hi-lo>1:
        s=(lo+hi)//2
        if good(s):hi=s
        else:lo=s
    assert good(hi)
    for s in (start,hi,hi+1):
        D,E,J,K=(a*s+u,b*s+v,c*s+w,d*s+z)
        assert E>=D>0 and K>=J>0
        assert value(D0,s)==evaluate(value(X,s),L*D,L*E,L*J,L*K,n)
        assert value(D1,s)==evaluate(value(X,s)-1,L*D,L*E,L*J,L*K,n)
    hs=[]
    for s in range(start,hi):
        r=actual_root(a*s+u,b*s+v,c*s+w,d*s+z,n)
        if r is not None:hs.append((s,r))
    return (delta,start,hi,tuple(hs),D0[-1],D1[-1])

def main():
    parser=ArgumentParser()
    parser.add_argument('--slopes',type=int,default=6)
    parser.add_argument('--offsets',type=int,default=3)
    parser.add_argument('--exponents',default='7,8,9,10,12,15,25')
    args=parser.parse_args()
    fs=tuple(profiles(args.slopes,args.offsets))
    exps=tuple(map(int,args.exponents.split(',')))
    report={}
    dig=sha256()
    for n in exps:
        stats=Counter(total=len(fs))
        examples=[]
        bound=[]
        for profile in fs:
            delta,start,T,hits,lc0,lc1=cert(profile,n)
            dig.update(repr((n,profile,delta,start,T,hits,lc0,lc1)).encode()+b'\n')
            stats['positive_degree_signs']+=1
            stats['finite_parameter_checks']+=T-start
            stats['noncenter_slope']+=profile[0]+profile[1]!=profile[2]+profile[3]
            stats['largest_threshold']=max(stats['largest_threshold'],T)
            stats['integer_hits']+=len(hits)
            if hits:examples.append((profile,hits))
            if not bound or T>bound[0]:bound=[T,profile]
        report[n]=dict(stats,largest_example=bound,hits=examples)
        print(json.dumps({'n':n,**report[n]},sort_keys=True),flush=True)
    print(json.dumps({'slopes':args.slopes,'offsets':args.offsets,'manifest':dig.hexdigest()},sort_keys=True),flush=True)
if __name__=='__main__':main()
