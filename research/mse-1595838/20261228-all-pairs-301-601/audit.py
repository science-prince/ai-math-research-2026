"""Independent exact arithmetic replay for Fibonacci totient intervals, 301..600.

Algorithmic proof: Let P be the set of primes below the cutoff dividing x.
Peel every power of primes in P to obtain residual r. If B**k <= r < B**(k+1),
there are at most k distinct prime divisors of r and all are at least B.
Euler's product bounds phi(x) between
x*prod((p-1)/p for p in P)*((B-1)/B)**k and x*prod((p-1)/p for p in P).
Use arbitrary-precision integers and rational cross-products throughout.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from hashlib import sha256
from math import isqrt
from time import perf_counter

CUTS = (64, 100, 128, 200, 256, 384, 500, 1000, 2000, 5000)
EXPECTED = {64:125,100:63,128:26,200:36,256:16,384:18,500:5,1000:5,2000:4,5000:2}


@cache
def fibonacci_pair(n):
    if not n:
        return 0, 1
    a, b = fibonacci_pair(n // 2)
    c, d = a * (2 * b - a), a * a + b * b
    return (d, c + d) if n % 2 else (c, d)


def sieve_primes(cap):
    flags = [True] * cap
    flags[0], flags[1] = False, False
    for d in range(2, isqrt(cap - 1) + 1):
        if flags[d]:
            for j in range(d * d, cap, d):
                flags[j] = False
    return [i for i, is_prime in enumerate(flags) if is_prime]


PRIMES = sieve_primes(max(CUTS))


@cache
def interval(m, b):
    r, upper = m, Fraction(m)
    checked = []
    for p in PRIMES:
        if p >= b:
            break
        if m % p == 0:
            upper *= Fraction(p - 1, p)
            while r % p == 0:
                r //= p
        checked.append(p)
    assert r > 0 and m % r == 0 and all(r % p for p in checked)
    k = 0
    pow_ = b
    while pow_ <= r:
        k, pow_ = k + 1, pow_ * b
    assert b**k <= r < b**(k + 1)
    return upper * Fraction(b - 1, b)**k, upper


def main():
    started = perf_counter()
    records, hist, direction = [], Counter(), Counter()
    min_gap = None
    for n in range(301, 601):
        x, y = fibonacci_pair(n)
        assert y == fibonacci_pair(n + 1)[0]
        for b in CUTS:
            lo_x, hi_x = interval(x, b)
            lo_y, hi_y = interval(y, b)
            if hi_x < lo_y:
                sign, lo, hi = "lt", lo_y, hi_x
            elif hi_y < lo_x:
                sign, lo, hi = "gt", lo_x, hi_y
            else:
                continue
            relative_gap = (lo - hi) / hi
            assert relative_gap > 0
            if min_gap is None or relative_gap < min_gap[0]:
                min_gap = (relative_gap, n, b)
            records.append(f"{n},{b},{sign}")
            hist[b] += 1
            direction[sign] += 1
            break
        else:
            raise AssertionError(f"Uncovered index {n}")
    assert len(records) == 300 and dict(hist) == EXPECTED
    assert direction == {"lt":218, "gt":82}
    digest = sha256(("\n".join(records) + "\n").encode()).hexdigest()
    print("PASS all 300 adjacent indices 301…600")
    print("cutoffs", sorted(hist.items()))
    print("directions", dict(direction))
    print("certificate SHA-256 (n,cutoff,direction)", digest)
    print("minimum relative endpoint separation", min_gap)
    print("elapsed_s", round(perf_counter() - started, 6))



import json
from itertools import combinations

PRIMES=sieve_primes(15000)
CANDIDATES=(2,3,4,5,6,8,12,16,24,32,48,64,80,100,128,160,200,256,320,384,
            500,750,1000,1500,2000,3000,4000,5000,7500,10000,12000,15000)
nlist=list(range(301,602))
values={n:fibonacci_pair(n)[0] for n in nlist}
uniform={n:interval(values[n],15000) for n in nlist}
assert all(uniform[n][1]<uniform[m][0] or uniform[m][1]<uniform[n][0] for n,m in combinations(nlist,2))
order=sorted(nlist,key=lambda n:uniform[n][0])
check={n:[interval(values[n], b) for b in CANDIDATES] for n in nlist}
policy=[]
at_least_5k=[]
for i,(x,y) in enumerate(zip(order,order[1:])):
    total,bx,by=min((bx+by,bx,by)
        for bx,(_, ux) in zip(CANDIDATES,check[x]) for by,(ly,_) in zip(CANDIDATES,check[y])
        if ux<ly)
    policy.append((bx,by))
    if total>=5000:
        at_least_5k.append((i,x,y,bx,by))
assert sorted(order)==nlist and len(policy)==300
inversions=sum(x>y for x,y in combinations(order,2))
dist=max(abs(n-i-301) for i,n in enumerate(order))
print("full exact intervals: independently checked all 45150 unordered pairs; rank inversion count",inversions,"max index displacement",dist)
print("edge schedule full sum",sum(x+y for x,y in policy),"hard cases",at_least_5k)
print("rank order SHA", sha256(json.dumps([order,policy],separators=(",",":")).encode()).hexdigest())
print(json.dumps([order,policy],separators=(",",":")))
