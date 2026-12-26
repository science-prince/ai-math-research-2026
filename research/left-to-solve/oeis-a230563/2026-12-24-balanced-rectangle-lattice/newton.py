#!/usr/bin/env python3
"""Independent Newton-difference exhaustive verifier for the fixed affine suite."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations_with_replacement, product
from math import gcd, isqrt
import json

def iter_families(S,O):
    for a,b in combinations_with_replacement(range(1,S+1),2):
        for c in range(1,isqrt(a*b)+1):
            if (a*b)%c: continue
            d=(a*b)//c
            if d>S:continue
            for w,z,u in product(range(-O,O+1),repeat=3):
                k=c*z+d*w-b*u
                if k%a: continue
                v=k//a
                if not -O<=v<=O or (a==b and v<u) or (c==d and z<w):continue
                if u*v>w*z and gcd(a,b,c,d,u,v,w,z)==1:
                    yield (a,b,c,d,u,v,w,z)

def split_diff(x,D,E,T,G,n):
    A=D+E
    lower=(x+A)**n-(x+D)**n-((x+E)**n-x**n)
    upper=(x+A+T+G)**n-(x+A+T)**n-((x+A+G)**n-(x+A)**n)
    return upper-lower

def get_F(profile,s):
    return tuple(profile[i]*s+profile[i+4] for i in range(4))

def base(profile,n,s,eps):
    D,E,T,G=get_F(profile,s)
    A=D+E; F=A+T+G; P=D*E; Q=T*G; delta=P-Q; p=n-2
    L=delta*6
    X=3*p*(Q*(A+F)-P*A)+2*delta*(p-1)*(A+F)
    return X, split_diff(X+eps,L*D,L*E,L*T,L*G,n)

def forward_heads(vals):
    while vals:
        yield vals[0]
        vals=[b-a for a,b in zip(vals,vals[1:])]

def validated(profile,n,s):
    p=n-2
    one=[];top=[];bot=[]
    for i in range(3*p-2):
        X,D1=base(profile,n,s+i,-1)
        bot.append(D1)
        if i<3*p-3:top.append(-base(profile,n,s+i,0)[1])
        if i<4:one.append(X-1)
    return (min(one)>0 and min(top)>0 and min(bot)>0 and
        all(h>=0 for h in forward_heads(one)) and all(h>=0 for h in forward_heads(top))
        and all(h>=0 for h in forward_heads(bot)))

def find_threshold(profile,n,start):
    h=start
    while not validated(profile,n,h):h*=2
    l=start-1
    while h-l>1:
        m=(h+l)//2
        if validated(profile,n,m):h=m
        else:l=m
    return h

def root(D,E,T,G,n):
    f=D+E+T+G
    gap=2*(D*E-T*G)
    assert gap>0
    # The full mixed-difference support gives a safe polynomial-scale bound.
    # At x>= (n-2)*f*P/(P-Q), (1+f/x)^(n-2) <= P/Q by the geometric estimate.
    x=(n-2)*f*D*E//(D*E-T*G)+1
    sign=lambda j:split_diff(j,D,E,T,G,n)
    assert sign(x)<0
    if sign(1)<0:return None
    if sign(1)==0:return 1
    # Bisect within the deterministic proven range, independent of exponential expansion.
    first,last=1,x
    while last-first>1:
        mid=(first+last)//2
        if sign(mid)>0:first=mid
        else:last=mid
    return last if sign(last)==0 else None

def main():
    p=ArgumentParser()
    p.add_argument('--slopes',type=int,default=6)
    p.add_argument('--offsets',type=int,default=3)
    p.add_argument('--exponents',default='7,8,9,10,12,15,25')
    a=p.parse_args()
    families=sorted(iter_families(a.slopes,a.offsets))
    assert len(families)==len(set(families))
    checks=0;dig=sha256()
    for n in map(int,a.exponents.split(',')):
        count=0;maxi=0;hits=[]
        for profile in families:
            s=1
            while True:
                D,E,T,G=get_F(profile,s)
                if E>=D>0 and G>=T>0:break
                s+=1
            threshold=find_threshold(profile,n,s)
            for i in range(s,threshold):
                z=root(*get_F(profile,i),n)
                if z is not None:hits.append((profile,i,z))
            count+=threshold-s
            maxi=max(maxi,threshold)
            dig.update(repr((n,profile,s,threshold,hits[-1:] if hits else [])).encode()+b'\n')
        checks+=count
        print(json.dumps({'n':n,'families':len(families),'checked':count,'max_threshold':maxi,'hits':hits},sort_keys=True),flush=True)
    print(json.dumps({'checks':checks,'sha256':dig.hexdigest()},sort_keys=True),flush=True)
if __name__=='__main__':main()
