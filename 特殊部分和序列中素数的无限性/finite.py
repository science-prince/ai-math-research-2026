"""Finite checks for the A174989 reduction, using only integer arithmetic."""
from math import isqrt
from bisect import bisect_left
from pathlib import Path
import json


def six_times(n):
    a = n * n + 3 * n
    while n:
        if n & 1:
            a += n + 1
        n >>= 1
    return a


def prime_list(N):
    keep = bytearray([1]) * N
    keep[:2] = b'\x00\x00'
    for i in range(2, isqrt(N) + 1):
        if keep[i]:
            keep[i*i:N:i] = bytes((N-1-i*i)//i + 1)
    return [p for p, v in enumerate(keep) if v]


def direct_pairs(k, primes):
    t = 1 << k
    X = t**3
    valid = []
    inspected = 0
    for i in range(bisect_left(primes, t*t), bisect_left(primes, X)):
        p = primes[i]
        # Skip only products outside the quadratic envelopes for this block.
        start = max(i, bisect_left(primes, ((X+1)*(X+2)+6*p-1)//(6*p)))
        stop = bisect_left(primes, ((2*X-1)*(2*X+4))//(6*p)+1)
        for q in primes[start:stop]:
            inspected += 1
            m = p*q
            n = (isqrt(24*m+1)-3)//2
            if X <= n < 2*X and six_times(n) == 6*m:
                valid.append((n,p,q))
    return sorted(valid), inspected


def measure(k):
    t = 1 << k
    X = t**3
    # Direct partial sums, using the exact odd part of each index.
    a = 0
    values = []
    for i in range(1, 2*X):
        a += (i//(i & -i)+1)//2
        if i >= X:
            assert 6*a == six_times(i) and (isqrt(24*a+1)-3)//2 == i
            values.append(a)
    primes = prime_list(t**4 if k <= 5 else X+1)
    prime_hits, paired = 0, []
    for n, a in enumerate(values, X):
        for p in primes:
            if p*p > a:
                prime_hits += 1
                break
            if a % p == 0:
                if p >= t*t:
                    paired.append((n,p,a//p))
                break
        else:
            assert primes[-1]**2 > a
    inspected = None
    if k <= 5:
        expected, inspected = direct_pairs(k,primes)
        assert expected == paired
    rough = prime_hits + len(paired)
    return dict(k=k,X=X,rough=rough,primes=prime_hits,pairs=len(paired),squares=sum(p==q for _,p,q in paired),
                independently_scanned_pairs=inspected,lower_margin=4*k*rough-X,upper_margin=X-5*k*len(paired))


if __name__ == '__main__':
    results=[]
    for k in range(1,7):
        results.append(measure(k))
        print(results[-1],flush=True)
    Path('counts.json').write_text(json.dumps(results,indent=2)+'\n',encoding='utf8', newline='
')
