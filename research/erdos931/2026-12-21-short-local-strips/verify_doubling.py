#!/usr/bin/env python3
"""Erdos 931: exact fixed-offset almost-doubling strips (short intervals only)."""
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from math import isqrt, prod
import json, sys

KMAX = 10
EMIN = -48
# The finite offset grid below has |e + j - 2 i| <= 66.
PRIMES = (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61)
assert PRIMES == tuple(p for p in range(2,67) if all(p%d for d in range(2,isqrt(p)+1)))

def strip_constants(constants):
    assert all(0 < abs(d) <= 66 for d in constants)
    return tuple(p for p in PRIMES if any(d%p == 0 for d in constants))

def smooth(x, primes):
    assert x > 0
    for p in primes:
        while x % p == 0:
            x //= p
    return x == 1

@lru_cache(None)
def fundamental(D):
    t = isqrt(D)
    assert t*t < D
    m,q,a = 0,1,t
    hp,h,kp,k = 1,a,0,1
    while h*h-D*k*k != 1:
        m = q*a-m
        q = (D-m*m)//q
        a = (t+m)//q
        hp,h = h,a*h+hp
        kp,k = k,a*k+kp
    assert h>1 and k>0
    return h,k

@lru_cache(None)
def supported_pairs(primes, dist):
    # Lehmer Theorems 1 (dist=1) and 2 (dist=2).
    assert dist in (1,2)
    if not primes or (dist==1 and 2 not in primes):
        return ()
    M = max(3,(max(primes)+1)//2)
    out=set()
    for n in range(len(primes)+1):
        for t in combinations(primes,n):
            A = prod(t)
            D = 2*A if dist==1 else A
            if isqrt(D)**2 == D:
                continue
            u,v = fundamental(D)
            if not smooth(v,primes):
                continue
            x,y=1,0
            for j in range(1,M+1):
                x,y=x*u+D*y*v, x*v+y*u
                assert x*x-D*y*y == 1
                s=(x-1)//2 if dist==1 else x-1
                if s>0 and smooth(y,primes) and smooth(s,primes) and smooth(s+dist,primes):
                    out.add(s)
    return tuple(sorted(out))

def row_sets(k,l,e):
    D=[[e+j-2*i for j in range(l)] for i in range(k)]
    T=list(zip(*D))
    return [None if 0 in v else set(strip_constants(v)) for v in D], [None if 0 in v else set(strip_constants(v)) for v in T]

def choices(k,l,e):
    rs,cs=row_sets(k,l,e)
    all_choices=[]
    for side,ls in enumerate((rs,cs)):
        for i,A in enumerate(ls):
            for d in (1,2):
                if i+d<len(ls) and A is not None and ls[i+d] is not None:
                    all_choices.append((tuple(sorted(A|ls[i+d])),d,side,i))
    return sorted(all_choices,key=lambda t:(len(t[0]),max(t[0],default=0),t[1],t[2],t[3]))

def start_candidates(k,l,e,choice):
    ps,d,side,i=choice
    if side==0:
        return {s-i for s in supported_pairs(ps,d) if s>i}
    return {(s-e-i)//2 for s in supported_pairs(ps,d) if s>e+i and (s-e-i)%2==0}

def equal_support(a,b,k,l):
    # Established primitive arithmetic: check support inclusion by modular divisibility.
    # No general factoring is needed. A|B^r with r=bit_length(A) iff rad(A)|rad(B).
    A,B=prod(range(a,a+k)),prod(range(b,b+l))
    return not pow(B,A.bit_length(),A) and not pow(A,B.bit_length(),B)

def exceptions(k,l,e):
    # See PROOF.md for derivations of these elementary scalar cases.
    return {(3,3,0):{1,4},(3,3,2):{3,12},(4,3,2):{3,12}}[(k,l,e)]

def strip(k,l,e,audit_alt=False):
    opts=choices(k,l,e)
    rs,cs=row_sets(k,l,e)
    def valid(a):
        b=2*a+e
        return (b>=a+k and b-1<=2*(a-1+k)
                and all(S is None or smooth(a+i,S) for i,S in enumerate(rs))
                and all(S is None or smooth(b+i,S) for i,S in enumerate(cs))
                and equal_support(a,b,k,l))
    if not opts:
        return {(a,2*a+e) for a in exceptions(k,l,e) if valid(a)},'exception',None,0
    starts=start_candidates(k,l,e,opts[0])
    got={(a,2*a+e) for a in starts if valid(a)}
    checked_alt=0
    if audit_alt and len(opts)>1:
        alt={(a,2*a+e) for a in start_candidates(k,l,e,opts[1]) if valid(a)}
        assert alt==got,(k,l,e,opts[:2],alt,got)
        checked_alt=1
    return got,'ordinary',opts[0],checked_alt

def isprime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def flags(k,l,a,b):
    pp=[p for p in range(a,a+k) if isprime(p)]
    return (bool(pp),len(pp)<2 or 2*(max(pp)-min(pp))<l)

if __name__=="__main__":
    kmax=int(sys.argv[1]) if len(sys.argv)>1 else KMAX
    emin=int(sys.argv[2]) if len(sys.argv)>2 else EMIN
    assert 3<=kmax<=KMAX and EMIN<=emin<=-2*kmax
    audit_alt='--alt' in sys.argv
    data=[]; cases=0;alt=0;mx=0;special=[]
    # Known published Table A by D. H. Lehmer, include 1,2.
    for ps,N,max_s in [((2,),1,1),((2,3),4,8),((2,3,5),10,80),((2,3,5,7),23,4374),((2,3,5,7,11),40,9800)]:
        p=supported_pairs(ps,1)
        assert (len(p),max(p))==(N,max_s),(ps,p)
    assert supported_pairs((3,5),2)==(1,3,25)
    for k in range(3,kmax+1):
        for l in range(3,k+1):
            pair=[]
            for e in range(emin,2*k):
                got,kind,ch,chk=strip(k,l,e,audit_alt)
                if ch is not None:
                    mx=max(mx,len(ch[0]))
                else:
                    special.append((k,l,e))
                pair.extend((a,b,*flags(k,l,a,b)) for a,b in got)
                cases+=1;alt+=chk
            pair=sorted(pair)
            data.append((k,l,pair))
            print(k,l,"count",len(pair),"prime-containing",sum(q[2] for q in pair),
                  "H2",sum(q[3] for q in pair),"H2_prime-containing",sum(q[2] and q[3] for q in pair),pair)
    assert special==[(3,3,0),(3,3,2)] + ([(4,3,2)] if kmax>=4 else [])
    print("offsets",cases,"alternative pair replays",alt,"max primary support",mx,"special",special)
    print("totals",sum(len(r) for _,_,r in data),*[sum(sum(1 for v in r if f(v)) for _,_,r in data) for f in (lambda z:z[2],lambda z:z[3],lambda z:z[2] and z[3])])
    print("canonical SHA256",sha256(json.dumps(data,separators=(',',':')).encode()).hexdigest())
