"""Paper/exact-integer test of a sorted covering prefix; no Lean or official verdict."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from heapq import heapify, heappop, heappush
from math import gcd, isqrt, prod
from pathlib import Path
import json, os, resource, time

os.nice(19)
os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(120*2**20,)*2)
resource.setrlimit(resource.RLIMIT_CPU,(9,9))
P=Path(__file__).resolve().parent
route=(P/'h2-route-4501-31504-v1.bin').read_bytes()
assert len(route)==27004 and sha256(route).hexdigest()=='276313c912520957919b71ad0a046fbbce4ff41e18979c644eaaa938a99bffe4'

# Every F_r for r in this established list has only prime factors <=1001.
smooth={1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,19,20,21,22,24,26,27,28,30,36,42,44,88}
small=[x for x in range(2,1002) if all(x%a for a in range(2,isqrt(x)+1))]
assert len(small)==168
args=ArgumentParser()
args.add_argument('--wheel-prime-limit',type=int,choices=(13,47,1001),required=True)
wheelLimit=args.parse_args().wheel_prime_limit
wheelFactors=[p for p in small if p<=wheelLimit]
wheel=prod(wheelFactors)
assert 0<wheel and all(1<p<=1001 for p in wheelFactors)
fib=[0,1]
while len(fib)<=31505:fib.append(fib[-1]+fib[-2])
for d in sorted(smooth):
    t=fib[d]
    for a in small:
        while t%a==0:t//=a
    assert t==1

def divisors(m):
    d=set()
    for a in range(1,isqrt(m)+1):
        if m%a==0:d.update((a,m//a))
    return sorted(d)

def front_ratio(n,m):
    o=n if m==n+1 else n+1
    hi,lo=(1000000,1618033) if m==n+1 else (1618034,1000000)
    # Independent direct verification of the same rational Fibonacci ratio bound.
    assert lo*fib[o]<=hi*fib[m]
    L=[p for p in small if fib[m]%p==0]
    U=[p for p in small if fib[o]%p==0]
    return hi*prod(p-1 for p in U)*prod(L),lo*prod(p-1 for p in L)*prod(U)

def candidates(m):
    # Any distinct prime >1001 of F_m lies in this union by its rank r | m,
    # the two established AP anchors, and the small-prime exclusion wheel.
    h=[]
    for r in divisors(m):
        if r in smooth:continue
        s=(4 if m%2 else (2 if r%2 else 1))*r
        for a in (1,2*r-1 if m%2 else s-1):
            q=a+s*max(0,(1001-a)//s+1)
            assert q>1001
            h.append((q,s))
    assert h
    heapify(h)
    last=0
    while True:
        q,s=heappop(h)
        heappush(h,(q+s,s))
        if q>last and gcd(q,wheel)==1:
            last=q
            yield q

def digest_nat(n):
    return sha256(n.to_bytes(max(1,(n.bit_length()+7)//8),'big')).hexdigest()

GRID=10**12

def lower(m,C):
    # If q_1<q_2<... is the deduplicated candidate set and p_1<...<p_r
    # are the true large primes, p_i >= q_i. Their product divides F_m,
    # hence no prefix whose product exceeds the simple power-of-two bound
    # can fit. The Euler tail is therefore >= the product (q_i-1)/q_i
    # over the largest not-yet-excluded prefix, even if actual r is smaller.
    ceiling=1<<((7*m)//10)
    assert fib[m]<ceiling and fib[m]<1002**(C+1)
    D=N=S=0
    D=N=1
    used=[]
    rejected=None
    for q in candidates(m):
        if len(used)==C:break
        if D*q>=ceiling:
            rejected=q
            break
        assert not used or used[-1]<q
        used.append(q)
        D*=q;N*=q-1
        S+=(GRID+q-1)//q
    assert D<ceiling and all(gcd(q,wheel)==1 for q in used)
    if rejected is not None:assert D*rejected>=ceiling
    h=sha256(json.dumps(used,separators=(',',':')).encode()).hexdigest()
    return D,N,S,used,rejected,h

started=time.monotonic()
rows=[]
for n,v in enumerate(route,4501):
    if v<66:continue
    for m in (n,n+1):
        H,A=front_ratio(n,m)
        if H>=A:continue
        C=100*((7*m)//10)//996
        D,N,S,used,rejected,h=lower(m,C)
        union=GRID*H+S*A<GRID*A
        margin=N*A-H*D
        if margin>0:
            gap=Fraction(margin,D*A)
            rows.append({'n':n,'priorRoute':v,'lowerIndex':m,'oldCardinalityCap':C,'productCap':len(used),
               'unionBoundAlsoWins':union,'firstCandidate':used[0] if used else None,
               'lastCandidate':used[-1] if used else None,'firstRejectedByProduct':rejected,
               'candidateSHA':h,'gapApproxForReadability':float(gap),'exactMarginBinarySHA':digest_nat(margin),
               'exactLowerNumeratorAndDenominatorBinarySHA':[digest_nat(N),digest_nat(D)]})
            break
print(json.dumps({'scope':'Exact integer replay of alternative rank-wheel Euler tail bound; no new Lean verification, stock, or official credit.',
     'wheelPrimeLimit':wheelLimit,'wheelFactorCount':len(wheelFactors),'wheelIntegerBinarySHA':digest_nat(wheel),'inputRouteSHA256':sha256(route).hexdigest(),'inputRows':sum(v>=66 for v in route),'successes':len(rows),
     'successTrueResidual255':sum(r['priorRoute']==255 for r in rows),'successWithUnionBound':sum(r['unionBoundAlsoWins'] for r in rows),
     'successByRoute':dict(Counter(r['priorRoute'] for r in rows)),'elapsedSec':round(time.monotonic()-started,6),'rows':rows},
     indent=2,sort_keys=True))
