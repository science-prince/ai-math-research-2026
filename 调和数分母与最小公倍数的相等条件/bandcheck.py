"""Check the two truncated sieves for A098464 using exact arithmetic.

Run with no arguments. Optionally pass a rows-65536.json from sweep.py
for a second check up to the last complete band below 65536.
The threshold uses the floor of log base 2. No asymptotic inference is made.
SPDX-License-Identifier: Apache-2.0
"""
from fractions import Fraction
from math import isqrt
from pathlib import Path
import json
import sys


def primes(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = bytes(2)
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((n-p*p)//p + 1)
    return sieve


def test(limit=20):
    sieve = primes(2**(limit+1) + 2**(limit//2))
    harm = [Fraction(0)]
    rows = json.loads(Path(sys.argv[1]).read_bytes()) if len(sys.argv) > 1 else None
    out = {}
    for k in range(2, limit+1):
        x = 2**k
        t = x // k**2
        near = isqrt(x // (36*k))
        strip = isqrt(x // (9*k))
        while len(harm) <= strip:
            harm.append(harm[-1] + Fraction(1, len(harm)))
        ps = [p for p in range(x, 2*x) if sieve[p]]
        extended = ps + [p for p in range(2*x, 2*x+near) if sieve[p]]
        diagonal = set()
        bad = set()
        for d in range(1, strip+1):
            for q in extended:
                if harm[d].numerator % q:
                    continue
                if q < 2*x:
                    diagonal.add((q, q-d))
                s = (d + 1) // 2
                if d % 2 and s <= near and x <= q-s < 2*x and sieve[q-s]:
                    p = q-s
                    assert (p*p)//q == p-s and s*s < p
                    bad.add((p, q))
        # Test the unreflected congruences at every reported hit.
        for q, a in diagonal:
            assert sum(pow(i, -1, q) for i in range(1, a)) % q == 0
        for p, q in bad:
            assert sum(pow(i, -1, q) for i in range(1, 1+p*p//q)) % q == 0
        if rows is not None and k <= 15:
            assert diagonal == {(p, a) for p, a, *_ in rows if x <= p < 2*x and 0 < p-a <= strip}
            assert len(ps) == sum(x <= p < 2*x and a == p for p, a, *_ in rows)
        lost = len({p for p, _ in bad})
        assert k * len(diagonal) <= 9 * strip**2
        assert lost <= t and len(diagonal) <= t
        assert len(ps) <= (2*x)//k**2 or len(ps)-lost > t
        out[x] = dict(T=t, D1=near, D2=strip, primes=len(ps), removed=lost,
                      near_hits=sorted(bad), off_diagonal=sorted(diagonal))
    return out


if __name__ == '__main__':
    result = test()
    Path('bands.json').write_bytes((json.dumps(result, indent=2)+chr(10)).encode())
    for x, d in result.items():
        print(x, d['T'], d['D1'], d['D2'], d['primes'], d['removed'],
              d['near_hits'][:3], len(d['off_diagonal']), d['off_diagonal'][:3])
