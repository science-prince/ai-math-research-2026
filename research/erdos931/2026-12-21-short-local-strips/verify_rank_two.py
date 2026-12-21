#!/usr/bin/env python3
"""Complete local catalogue for H2 when one early term is p or 2p."""
from hashlib import sha256
from itertools import combinations
from math import prod
import json
from verify_doubling import (
    KMAX,EMIN, strip, supported_pairs, strip_constants, smooth, equal_support, flags, isprime
)

def slope_three_halves(k,l,e):
    D=[[e+2*j-3*i for j in range(l)] for i in range(k)]
    rows=[None if 0 in v else set(strip_constants(v)) for v in D]
    cols=[None if 0 in v else set(strip_constants(v)) for v in zip(*D)]
    J=[j for j in range(3) if (e+2*j)%3 != 0]
    assert len(J)==2
    U,V=J
    assert cols[U] is not None and cols[V] is not None
    opts=[]
    for side,tab in enumerate((rows,cols)):
        for i,j in combinations(range(len(tab)),2):
            if j-i in (1,2) and tab[i] is not None and tab[j] is not None:
                opts.append((tuple(sorted(tab[i]|tab[j])),side,i,j))
    assert any(side==1 and (i,j)==(U,V) for _,side,i,j in opts)
    opts.sort(key=lambda z:(prod(z[0]),len(z[0]),z[1:]))
    def paircheck(opt):
        primes,side,i,j=opt
        got=set()
        for s in supported_pairs(primes,j-i):
            if side==0:
                a=s-i
                num=3*a+e
                if a<1 or num%2 or num<2:
                    continue
                b=num//2
            else:
                b=s-i
                num=2*b-e
                if num%3 or num<3:
                    continue
                a=num//3
            if not a+k<=b<=2*a+2*k-1:
                continue
            if not all(S is None or smooth(a+r,S) for r,S in enumerate(rows)):
                continue
            if not all(S is None or smooth(b+c,S) for c,S in enumerate(cols)):
                continue
            if equal_support(a,b,k,l):
                got.add((a,b))
        return got
    res=paircheck(opts[0])
    extra=0
    if len(opts)>1:
        assert res==paircheck(opts[1]),(k,l,e,opts[:2])
        extra=1
    return res,extra

def has_prime_or_double(a,k):
    return any(isprime(x) or (x%2==0 and isprime(x//2)) for x in range(a,a+k))

def mode(a,k):
    if any(isprime(x) for x in range(a,a+k)):
        return 'early-prime'
    assert has_prime_or_double(a,k)
    return 'early-two-prime-only'

if __name__=="__main__":
    ncase=nalt=0
    doubles={}; triples={}; near={}
    for k in range(3,KMAX+1):
        for l in range(3,k+1):
            a2=set()
            for e in range(EMIN,2*k):
                a2|=strip(k,l,e)[0]
            a3=set()
            for e in range(2*(1-l),3*(k-1)+1):
                B,alt=slope_three_halves(k,l,e)
                ncase+=1;nalt+=alt
                a3|=B
            small={(a,b) for a in range(1,4*k+2*l-3) for b in range(a+k,2*a+2*k)
                   if equal_support(a,b,k,l)}
            D=a2|a3|small
            doubles[k,l]=a2;triples[k,l]=a3
            near[k,l]=[(a,b,mode(a,k),flags(k,l,a,b)[1]) for a,b in sorted(D) if has_prime_or_double(a,k)]
            # Independently guaranteed prime-only cut agrees with the complete doubling strip.
            assert {(a,b) for a,b,m,_ in near[k,l] if m=='early-prime'} == {
                      (a,b) for a,b in a2 if flags(k,l,a,b)[0]}
            print(k,l,"slope3/2",len(a3),"all classified",len(near[k,l]),
                  "H2",sum(v[3] for v in near[k,l]), [v for v in near[k,l] if v[3]],
                  "outside the earlier doubling strip",sorted({(a,b) for a,b,m,_ in near[k,l]}-a2))
    print("3/2 strips",ncase,"alternative pair replays",nalt)
    print("totals 3/2",sum(map(len,triples.values())),"distinct per width all",sum(map(len,near.values())),
          "H2",sum(sum(v[3] for v in row) for row in near.values()),
          "H2 twice only",sum(sum(v[3] and v[2]=='early-two-prime-only' for v in row) for row in near.values()))
    digest=sha256(json.dumps([(k,l,near[k,l]) for k,l in near],separators=(',',':')).encode()).hexdigest()
    print("canonical SHA256",digest)
