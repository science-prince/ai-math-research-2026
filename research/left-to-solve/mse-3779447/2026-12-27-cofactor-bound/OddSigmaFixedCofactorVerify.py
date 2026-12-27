#!/usr/bin/env python3
"""Exact finite verification for MSE 3779447, x=y*q with odd y<=31.

The paper justifies why the finite screens exhaust all odd prime q.
This script applies those screens and checks the complete original equality.
"""
import argparse
import bisect
import hashlib
import math
from pathlib import Path

LIMIT = 1_194_649
DIGEST = "7d0ff2ce948445c820703ab853105dc8209d334f22833bd0c0bb1fb47dec3852"


def sieve(limit):
    b = bytearray(b"\x01") * (limit + 1)
    b[0] = b[1] = 0
    for p in range(2, math.isqrt(limit) + 1):
        if b[p]:
            b[p*p::p] = bytes((limit - p*p) // p + 1)
    return b, [p for p in range(2, limit + 1) if b[p]]


FLAGS, PRIMES = sieve(LIMIT)
ODD = PRIMES[1:]


def factor(n):
    assert 0 < n < (LIMIT + 1)**2
    original = n
    out = []
    for p in PRIMES:
        if p*p > n:
            break
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            out.append((p, e))
    if n > 1:
        out.append((n, 1))
    assert math.prod(p**e for p, e in out) == original
    return out


def prime(n):
    if n <= LIMIT:
        return n >= 2 and bool(FLAGS[n])
    assert n < (LIMIT + 1)**2
    return all(n % p != 0 for p in PRIMES[:bisect.bisect_right(PRIMES, math.isqrt(n))])


def geom(q, e):
    return (q**(e + 1) - 1) // (q - 1)


def sigma_factors(factors):
    return math.prod(geom(p, e) for p, e in factors)


def encode(factors):
    return "*".join(f"{q}^{e}" for q, e in factors)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tsv", type=Path, help="write all surviving and repeated-input cases")
    args = ap.parse_args()
    rows = ["y\tq\troute\tx\tx_factorization\tN\tN_factorization\tlhs\trhs"]
    scanned = vieta_tests = repeated = large = 0
    unique = set()

    for y in range(3, 32, 2):
        A = sigma_factors(factor(y*y))
        assert A*A <= LIMIT
        AF = factor(A)
        sigma_A = sigma_factors(AF)
        candidates = {}

        for q in ODD[:bisect.bisect_right(ODD, A*A)]:
            if y % q == 0:
                repeated += 1
                candidates[q] = "shared-input"
                continue
            scanned += 1
            if sigma_A % q == 0:
                candidates[q] = "cofactor"
                continue
            C = q*q + q + 1
            for r, b in AF:
                e, u = 0, C
                while u % r == 0:
                    e += 1
                    u //= r
                if e and geom(r, b+e) % q == 0:
                    candidates[q] = "shared-output"
                    break

        for r, b in AF:
            s, c = r**b, r**(b+1)
            for e in range(1, 2*b+2):
                Q = r**e
                for k in range(1, s+1):
                    if k % r == 0:
                        continue
                    vieta_tests += 1
                    d = 2*k
                    t = d*Q - 1
                    Delta = t*t + 4*(c*Q - 1)
                    v = math.isqrt(Delta)
                    if v*v != Delta or v <= t or (v-t) % 2:
                        continue
                    u = (v-t)//2
                    q = d*Q+u-1
                    if d*u >= c or q <= A*A or y % q == 0 or not prime(q):
                        continue
                    C = q*q+q+1
                    assert (c-d*u)*Q == u*u-u+1
                    assert C == Q*(d*q+c) and (C//Q) % r and geom(r,b+e) % q == 0
                    large += 1
                    candidates[q] = "Vieta"

        for q, route in sorted(candidates.items()):
            x = y*q
            XF = factor(x)
            N = sigma_factors((p, 2*e) for p, e in XF)
            NF = factor(N)
            assert all(prime(p) for p, _ in XF+NF)
            lhs, rhs = sigma_factors(NF), 2*x*sigma_factors(XF)
            if route != "shared-input":
                assert lhs % q == 0
            assert lhs != rhs, (y,q,lhs,rhs)
            rows.append("\t".join(map(str, (y,q,route,x,encode(XF),N,encode(NF),lhs,rhs))))
            unique.add(x)

    b = ("\n".join(rows)+"\n").encode("ascii")
    assert (scanned, vieta_tests, repeated, large, len(rows)-1, len(unique)) == (
        397869, 7516, 17, 0, 42, 38)
    dg = hashlib.sha256(b).hexdigest()
    assert len(b) == 2631 and dg == DIGEST
    if args.tsv:
        args.tsv.write_bytes(b)
    print(f"scan={scanned} Vieta={vieta_tests} repeated={repeated} large_survivors={large}")
    print(f"full_evaluations={len(rows)-1} distinct_x={len(unique)} solutions=0")
    print(f"bytes={len(b)} sha256={dg}")


if __name__ == "__main__":
    main()
