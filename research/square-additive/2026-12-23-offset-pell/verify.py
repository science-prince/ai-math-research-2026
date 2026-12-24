#!/usr/bin/env python3
"""Exact replay. No floats, thresholds on roots, or omitted odd T."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
from math import gcd, isqrt
import sys


def from_m(cap):
    for m in range(2, isqrt(cap - 1) + 1):
        q = (cap - 1) // (m*m)
        lo = max(m + 1, isqrt(max(0, 2*m*m-q-1))+1)
        hi = min(2*m-1, isqrt(2*m*m+q))
        for s in range(lo | 1, hi+1, 2):
            n = s-m
            if gcd(n, m) != 1:
                continue
            a, b, z = m*m-n*n, 2*m*n, m*m+n*n
            t = abs(b*b-a*a)
            if t <= cap:
                yield t, min(a,b), max(a,b), z


def from_sum(cap):
    # Independent interval, based on b > (m+n)^2 / 2, not b > m^2.
    for s in range(3, isqrt(2*cap-1)+1, 2):
        q = (2*cap-1)//(s*s)
        lo = max(s//2+1, isqrt(max(0, (s*s-q-1)//2))+1)
        hi = min(s-1, isqrt((s*s+q)//2))
        for m in range(lo, hi+1):
            if gcd(m, s) != 1:
                continue
            n = s-m
            d = abs(2*m*m-s*s)
            k = 4*m*s-s*s-2*m*m
            t = d*k
            if t <= cap:
                a, b, z = m*m-n*n, 2*m*n, m*m+n*n
                yield t, min(a,b), max(a,b), z


def analyze(cap, enum):
    rows = defaultdict(list)
    nprimitive = 0
    for d, a, b, z in enum(cap):
        assert d > 0 and d % 2 == 1 and b*b-a*a == d
        assert a*a+b*b == z*z
        nprimitive += 1
        for g in range(1, isqrt(cap//d)+1, 2):
            rows[d*g*g].append((g*a,g*b,g*z))

    hist = Counter()
    digest = sha256()
    comparisons = edges = 0
    triples = []
    for t, group in sorted(rows.items()):
        group.sort()
        k = len(group)
        assert len(set(group)) == k
        hist[k] += 1
        if k >= 3:
            triples.append((t, group))
        for a,b,z in group:
            digest.update(("%d,%d,%d,%d\n" % (t,a,b,z)).encode())
        for (_,_,z), (_,_,w) in combinations(group, 2):
            comparisons += 1
            ss = z*z+w*w
            if ss % 2 == 0 and 2*isqrt(ss//2)**2 == ss:
                edges += 1
    return nprimitive, sorted(hist.items()), comparisons, edges, digest.hexdigest(), triples


def direct(cap):
    # No use of the Euclidean parameterization. Verify every factor pair.
    rows = set()
    for d in range(1, isqrt(cap)+1, 2):
        for D in range(d+2, cap//d+1, 2):
            ss = (d*d+D*D)//2
            if isqrt(ss)**2 == ss:
                rows.add((d*D,(D-d)//2,(D+d)//2,isqrt(ss)))
    return rows


def small_direct(cap):
    rows = {(t*g*g,g*a,g*b,g*z)
            for t,a,b,z in from_m(cap) for g in range(1,isqrt(cap//t)+1,2)}
    assert rows == direct(cap)
    return len(rows)


def local_costs(p, t):
    Q = set(r*r % p for r in range(p))
    A = sorted(x for x in Q if (x+t)%p in Q and (2*x+t)%p in Q)
    costs = []
    for U in combinations_with_replacement(A,4):
        if t == 0 and not any(U):
            continue
        if any((x+y+t)%p not in Q for x in U for y in U):
            continue
        num = sum(
            1+(x == 0 or (x+t)%p == 0 or any((x+w+t)%p == 0 for w in U))
            for i,x in enumerate(U) for y in U[i+1:] if x==y
        )
        costs.append(num)
    return min(costs, default=99)


def main():
    cap = int(sys.argv[1]) if len(sys.argv)>1 else 10**12
    assert cap >= 7
    actual = analyze(cap, from_m)
    check = analyze(cap, from_sum)
    assert actual == check
    print('odd T <=',cap)
    print('primitive, histogram of group sizes, comparisons, edges, row SHA256:')
    print(actual[:-1])
    print('groups with at least three rows:')
    for group in actual[-1]:
        print(group)
    print('independent direct factor-pair matches:', small_direct(min(cap, 10**5)))
    expected = {
        (3,2):(99,12,12),(5,2):(99,4,12),(7,3):(3,12,12),
        (11,2):(99,3,3),(13,2):(99,4,4),(17,3):(1,2,4),
        (19,2):(99,3,3),(23,5):(1,3,3),(43,2):(99,1,1),(59,2):(99,1,1),
    }
    costs = {(p,n):tuple(local_costs(p,t) for t in (0,1,n)) for p,n in expected}
    assert costs == expected
    print('local valuation table:', costs)
    universal = 2**24*3**12*5**4*7**3*11**3*13**4*17*19**3*23*43*59
    print('universal discriminant divisor:', universal)
    if cap == 10**12:
        assert actual[3] == 0


if __name__ == '__main__':
    main()
