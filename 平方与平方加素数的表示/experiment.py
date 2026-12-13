"""Finite consistency tests for OEIS A020495. No assertion about the limits."""
import json
from math import isqrt, log1p
import numpy as np


def prime_table(limit):
    a = np.ones(limit + 1, dtype=bool)
    a[:2] = False
    for p in range(2, isqrt(limit) + 1):
        if a[p]:
            a[p*p::p] = False
    return a


def count_all(limit, prime):
    # A direct exact convolution over the integers. k=0 is included.
    cnt = np.zeros(limit + 1, dtype=np.uint16)
    assert isqrt(limit) + 1 < 65536
    for k in range(isqrt(limit) + 1):
        cnt[k*k:] += prime[:limit + 1-k*k]
    missing = (cnt == 0)
    missing[np.arange(isqrt(limit) + 1)**2] = False
    return cnt, np.flatnonzero(missing).tolist()


def arcs(n, prime):
    length = 2*n + 1
    square = np.zeros(length)
    square[np.arange(isqrt(n) + 1)**2] = 1
    a = np.arange(length)
    bound = isqrt(isqrt(isqrt(n)))
    major = np.zeros(length, dtype=bool)
    for q in range(1, bound+1):
        r = (q*a) % length
        major |= np.minimum(r, (-r) % length) <= bound
    # fft conjugates the two characters. Real parts do not change.
    coeff = np.fft.fft(square) * np.fft.fft(prime[:n+1], length)
    phases = np.exp((2j*np.pi/length) * ((n*a) % length))
    terms = (coeff * phases).real / length
    return float(terms[major].sum()), float(terms[~major].sum()), int(major.sum())


def chi(n,p):
    a = pow(n, (p-1)//2, p)
    return -1 if a == p-1 else a


def demo():
    limit = 1_000_000
    prime = prime_table(limit)
    counts, missing = count_all(limit, prime)
    assert missing == [10,34,58,85,91,130,214,226,370,526,706,730,771,1255,1351,1414,1906,2986,3676,9634,21679]
    worst = 0.
    samples = []
    grid = list(range(2049)) + [9634,21679,65535,65536,65537,99999,262144,262145]
    for n in grid:
        m, r, k = arcs(n, prime)
        d = abs(m+r-int(counts[n]))
        worst = max(worst, d)
        assert d < 1e-7
        if n in [0,2,10,255,256,257,2048] or n > 2048:
            samples.append(dict(n=n,representations=int(counts[n]),major_frequencies=k,
                                major=round(m,8),minor=round(r,8)))
    primes = np.flatnonzero(prime[:8193])[1:].tolist()
    checks, ratio, at = 0, 0., None
    for n in range(2, 1025):
        err = 0.
        for p in primes:
            j = chi(n, p)
            assert j == chi(n * 4**7, p)
            if p <= n:
                continue
            err += log1p(-j/(p-1)) + j/p
            bound = 2/(n-1) - 2/(p-1)
            checks += 1
            assert abs(err) <= bound + 1e-14
            if abs(err) > ratio * bound:
                ratio, at = abs(err)/bound, [n,p]
    return dict(limit=limit, exceptions=missing,grid_cases=len(grid),
                max_grid_error=float(format(worst,'.4g')), arc_samples=samples,
                scaling_checks=len(primes)*1023, prefix_checks=checks,
                largest_error_fraction=round(ratio,9), at=at)


if __name__ == '__main__':
    print(json.dumps(demo(), indent=2))
