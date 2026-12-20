#!/usr/bin/env python3
"""Exact reproducibility checks for local-Q hit flags (Erdos 677 stage)."""
from fractions import Fraction
from math import isqrt, lcm, prod


def primes(k):
    return [p for p in range(2, k+1)
            if all(p % j for j in range(2, isqrt(p)+1))]


def powers(p, k):
    vals = []
    q = p
    while q <= k:
        vals.append(q)
        q *= p
    return vals


def vp(x, p):
    z = 0
    while x % p == 0:
        z += 1
        x //= p
    return z


def hit_counter(n, k, v):
    return (n+k)//v - n//v


def literal_tables(k, p):
    """Independent counting of all p-power multiplicities from scratch."""
    qs = powers(p, k)
    q = qs[-1]
    Q = p*q
    E = [sum(max(0, hit_counter(n, k, v)-1) for v in qs)
         for n in range(Q)]
    F = [hit_counter(n, k, Q) == 1 for n in range(Q)]
    return E, F


def classify(k, p):
    qs = powers(p, k)
    q = qs[-1]
    Q = p*q
    b, u = divmod(k, q)
    if u == 0:
        return set(range(Q))
    result = set(range(0, Q, q))
    if p == 2 or b != (p-1)//2:
        return result
    low = [sum(n % v >= v-(k % v) for v in qs[:-1])
           for n in range(q)]
    I = [n >= q-u for n in range(q)]
    for s in range(1, q):
        if all(I[r] != I[(r+s) % q] or low[r] == low[(r+s) % q]
               for r in range(q)):
            result.add(b*q+s)
    return result


def audit(k, p):
    E, F = literal_tables(k, p)
    Q = len(E)
    q = Q//p
    r = k % q
    truth = {d for d in range(Q)
             if all(F[n] != F[(n+d) % Q] or E[n] == E[(n+d) % Q]
                    for n in range(Q))}
    expected = classify(k, p)
    assert truth == expected, (k, p, truth ^ expected)
    jump = [E[i] - E[(i-1) % q] for i in range(q)]
    if r:
        assert max(jump) == sum(bool(k % v) for v in powers(p, k))
        assert [i for i in range(q) if jump[i] == max(jump)] == [q-r]
        assert vp(Q, p) >= 2
        if p % 2 and k//q == (p-1)//2:
            assert {k//q*q+j*(q//p) for j in range(1, p)} <= truth
        else:
            assert truth == set(range(0, Q, q))
    else:
        assert set(jump) == {0}
        assert len(truth) == Q
    return truth


def lcm_block(n, k):
    return lcm(*range(n+1, n+k+1))


def exact_defect(n, k, p):
    return vp(prod(range(n+1, n+k+1))//lcm_block(n, k), p)


def audit_concrete():
    a10 = {p: audit(10, p) for p in primes(10)}
    assert a10[3] == {0, 9, 12, 15, 18}
    d = 3360
    step = 7560
    assert d >= 10
    for p in primes(10):
        q = powers(p, 10)[-1]
        Q = p*q
        if p == 5:
            assert len(a10[p]) == Q
        else:
            assert d % Q in a10[p] and all((d+i*step) % Q in a10[p]
                                          for i in range(Q))
    assert (5+d) % 9 not in (5 % 9, (-5-10-1) % 9)
    assert exact_defect(5, 10, 3) == 3
    assert exact_defect(5+d, 10, 3) == 4
    print("k=10 verified d = 3360 + 7560t; n=5 p=3 defect exponents 3 and 4")

    a12 = {p: audit(12, p) for p in primes(12)}
    assert a12[3] == {0, 9, 18, *range(10, 18)}
    assert a12[5] == {0, 5, 10, 15, 20, *range(11, 15)}
    for p in (2, 7, 11):
        q = powers(p, 12)[-1]
        assert a12[p] == set(range(0, p*q, q))
    B = 8*7*11*27*25
    assert B == 415800
    crt = [d for d in range(0, B, 8*7*11)
           if d % 27 in a12[3] and d % 25 in a12[5]]
    assert len(crt) == 99 and Fraction(len(crt), B) == Fraction(1, 4200)
    both = [d for d in crt if d % 9 and d % 5]
    assert len(both) == 32 and min(both) == 17864 and 17864 in both
    assert 17864 % 27 == 17 and 17864 % 25 == 14
    assert Fraction(1, 4200) / Fraction(1, 27720) == Fraction(33, 5)
    print("k=12: 99 safe classes mod 415800; 32 nonperiod at p=3 AND p=5; first", min(both))

    checks = 0
    for k, d0, step in [(10, 3360, 7560), (12, 17864, 415800)]:
        tables = {p: literal_tables(k, p) for p in primes(k)}
        for t in [0, 1, 2, 13, 10**30]:
            d = d0+step*t
            assert d >= k
            for n in [*range(1000), 10**80+7]:
                assert lcm_block(n, k) != lcm_block(n+d, k)
                for p in primes(k):
                    E, F = tables[p]
                    assert E[n % len(E)] == exact_defect(n, k, p)
                    assert E[(n+d) % len(E)] == exact_defect(n+d, k, p)
                    if F[n % len(F)] == F[(n+d) % len(F)]:
                        assert E[n % len(E)] == E[(n+d) % len(E)]
                    checks += 1
    print("Independent literal-LCM valuation-pair checks:", checks)


def main():
    count = classes = enhanced = 0
    for k in range(2, 65):
        for p in primes(k):
            safe = audit(k, p)
            q = powers(p, k)[-1]
            count += 1
            classes += p*q
            enhanced += bool(k % q and len(safe) > p)
    print("Exhaustive literal flag/defect vs independent classification:",
          count, "(k,p) pairs;", classes, "candidate residues;",
          enhanced, "nonperiod extensions")
    audit_concrete()


if __name__ == "__main__":
    main()
