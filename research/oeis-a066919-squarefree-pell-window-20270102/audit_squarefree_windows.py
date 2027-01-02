#!/usr/bin/env python3
"""Independent exact bounded experiments, not a proof of the unbounded orbit conjecture."""
from array import array
from collections import Counter, defaultdict
from math import isqrt, prod
import argparse
import json

def small_factors(N):
    sp=array("I",range(N+1))
    for p in range(2,isqrt(N)+1):
        if sp[p]!=p: continue
        for i in range(p*p,N+1,p):
            if sp[i]==i: sp[i]=p
    return sp

def fastfact(k,sp,primes):
    f={}
    for p in primes:
        if k<len(sp): break
        if p*p>k: break
        while k%p==0:
            f[p]=f.get(p,0)+1
            k//=p
    if k>=len(sp):
        assert not primes or primes[-1]+1>isqrt(k)
        f[k]=f.get(k,0)+1
    else:
        while k>1:
            p=sp[k]
            f[p]=f.get(p,0)+1
            k//=p
    return f

def cycle_scan(limit,sp,primes):
    hist=Counter()
    start_types=Counter()
    first={}
    for root in range(3,limit+1,2):
        F=fastfact(root,sp,primes)
        if max(F.values(),default=0)>1:continue
        r=root
        steps=[r]
        while True:
            sg=prod(p*p+p+1 for p in F)
            s=isqrt(sg)
            if s*s!=sg:break
            n=fastfact(s,sp,primes)
            if max(n.values(),default=0)>1:
                start_types["next_was_not_squarefree"]+=1
                break
            assert s>r
            assert all(q==3 or q%3==1 for q in n)
            assert len(steps)<4
            r,F=s,n
            steps.append(r)
        hist[len(steps)]+=1
        first.setdefault(len(steps),steps)
    return dict(limit=limit,odd_squarefree_starts=sum(hist.values()),lengths=dict(sorted(hist.items())),
        first=first,exit_types=start_types)

def local_shapes(limit,sp,primes):
    bins=defaultdict(list)
    for p in primes:
        if p>limit:break
        if p%3!=1:continue
        f=fastfact(p*p+p+1,sp,primes)
        k=prod(q for q,e in f.items() if e%2)
        bins[k].append((p,f))
    def conjugate(k): return k//13 if k%13==0 else 13*k
    hs=Counter()
    first={}
    arrows=[]
    for k,group in bins.items():
        j=conjugate(k)
        if k>j: continue
        for p,F in group:
            for q,G in bins.get(j,()):
                if q==p:continue
                mix=Counter(F)+Counter(G)+Counter({13:1})
                assert all(e%2==0 for e in mix.values())
                sf=all(e==2 for e in mix.values())
                s=prod(a**(e//2) for a,e in mix.items())
                assert (p*p+p+1)*(q*q+q+1)*13==s*s and mix[3]==2
                key=("squarefree",len(mix)-1) if sf else ("not-squarefree",len(mix)-1)
                hs[key]+=1
                first.setdefault(key,[min(p,q),max(p,q),s,sorted(mix)])
                if sf:
                    assert len(mix)-1>=3
                    ss=prod(a*a+a+1 for a in mix)
                    if isqrt(ss)**2==ss:
                        t=isqrt(ss)
                        assert t%9==0
                        arrows.append([p,q,s,t])
    return dict(prime_bound=limit,primes_tested=sum(map(len,bins.values())),
      square_cases=sum(hs.values()),classification=[(k,v,first[k]) for k,v in sorted(hs.items())],
      following_square_cases=arrows[:20],following_total=len(arrows))

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--root-limit",type=int,default=1_000_000)
    p.add_argument("--prime-limit",type=int,default=75_000)
    args=p.parse_args()
    sp=small_factors(max(2*args.root_limit+1,args.prime_limit+1000))
    primes=[i for i in range(2,len(sp)) if i==sp[i]]
    print(json.dumps(cycle_scan(args.root_limit,sp,primes),sort_keys=True))
    print(json.dumps(local_shapes(args.prime_limit,sp,primes),sort_keys=True))
if __name__=="__main__":main()
