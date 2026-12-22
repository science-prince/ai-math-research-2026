#!/usr/bin/env python3
"""Exact-integer interval replay; no floating point or theorem oracle."""

from fractions import Fraction as Q
from itertools import accumulate
from math import isqrt
from random import Random

S = 1 << 150
ONE = (S, S)
TWO = (2 * S, 2 * S)
FOUR = (4 * S, 4 * S)
ZERO = (0, 0)


def ceildiv(a, b):
    return -((-a) // b)


def q(x):
    z = Q(x) * S
    return (z.numerator // z.denominator, ceildiv(z.numerator, z.denominator))


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def sub(a, b):
    return a[0] - b[1], a[1] - b[0]


def mul(a, b):
    assert min(a[0], b[0]) >= 0
    return a[0] * b[0] // S, ceildiv(a[1] * b[1], S)


def div(a, b):
    assert a[0] >= 0 and b[0] > 0
    return a[0] * S // b[1], ceildiv(a[1] * S, b[0])


def sqrt(a):
    lo, hi = isqrt(a[0] * S), isqrt(a[1] * S)
    return lo, hi + (hi * hi < a[1] * S)


def joint(a, b):
    return max(a[0], b[0]) <= min(a[1], b[1])


def verify_branches():
    depth = 4096
    branches = 0
    worst = 0
    endpoints = {}
    for i in range(17):
        # Route 1 evolves the magnitude and differentiates the explicit radical.
        x, jac_x, cumulative_x = q(Q(i, 16)), ONE, ZERO
        # Route 2 evolves the square and differentiates its implicit equation.
        square_b, jac_b, cumulative_b = mul(x, x), ONE, ZERO
        if i in (0, 16):
            endpoints[i] = [x]
        for n in range(1, depth + 1):
            radical = sqrt(add(mul(x, x), FOUR))
            jac_x = mul(jac_x, div(add(ONE, div(x, radical)), TWO))
            x = div(add(x, radical), TWO)
            square_x = mul(x, x)
            p_x = div(jac_x, square_x)
            cumulative_x = add(cumulative_x, p_x)
            b_rad = sqrt(mul(square_b, add(square_b, FOUR)))
            prev_b = square_b
            square_b = div(add(add(square_b, TWO), b_rad), TWO)
            denom_b = add(ONE, square_b)
            p_b = div(jac_b, denom_b)
            jac_b = mul(jac_b, div(square_b, denom_b))
            cumulative_b = add(cumulative_b, p_b)
            assert joint(square_x, square_b)
            assert joint(jac_x, jac_b) and joint(p_x, p_b)
            assert joint(cumulative_x, sub(ONE, jac_b))
            assert joint(cumulative_b, sub(ONE, jac_x))
            assert joint(sub(square_b, prev_b), sub(TWO, div(ONE, square_x)))
            assert 0 < p_x[0] and 0 < p_b[0] <= p_b[1] <= S // 2
            # Broad enclosure for p_n^2 n^3. The paper proves the asymptotic.
            assert 256 * n**3 * p_b[0]**2 >= S**2
            assert n**3 * p_b[1]**2 <= 4 * S**2
            for lo, hi in (x, square_b, jac_x, jac_b, p_x, p_b,
                           cumulative_x, cumulative_b):
                worst = max(worst, hi - lo)
            if i in endpoints:
                endpoints[i].append(x)
            branches += 1

    for m in range(depth):
        b_m, b_next = endpoints[0][m:m+2]
        assert joint(endpoints[16][m], b_next)
        assert joint(sub(b_next, b_m), div(ONE, b_next))

    assert worst < (1 << 90)
    print(f"Boole radical-vs-implicit derivative: {branches} probes; "
          f"{depth} exact interval endpoint checks; "
          f"max enclosure width numerator {worst} over 2^150")


def verify_finite_occupation():
    rng = Random(2689843)
    checks = 0
    for _ in range(24):
        d = [Q(rng.randrange(-200, 200), 17) for _ in range(129)]
        f = [Q(rng.randrange(-200, 200), 23) for _ in range(128)]
        losses = [d[n] - d[n + 1] for n in range(128)]
        left = list(accumulate((r * s for r, s in
                               zip(losses, accumulate(f))), initial=Q(0)))
        for m in range(129):
            right = sum(((d[k] - d[m]) * f[k] for k in range(m)), Q(0))
            assert left[m] == right
            checks += 1

    print(f"Rational finite row-vs-level occupation: {checks} exact comparisons")


def atan_enclosure(q, pairs):
    terms = [(-1)**j * q**(2*j + 1) / (2*j + 1) for j in range(2*pairs)]
    lo = sum(terms, Q(0))
    return lo, lo + q**(4*pairs + 1) / (4*pairs + 1)


def verify_entropy_integral():
    n = 32768
    lower = upper = 0
    for i in range(1, n + 1):
        lower += 4 * S * n * n // (n*n + i*i)
        upper += ceildiv(4 * S * n * n, n*n + (i-1)**2)
    lo, hi = Q(lower, n * S), Q(upper, n * S)
    a, b = atan_enclosure(Q(1, 5), 19)
    c, d = atan_enclosure(Q(1, 239), 11)
    ml, mu = 16*a - 4*d, 16*b - 4*c
    assert lo < ml < mu < hi and hi - lo < Q(1, 16000)
    print("Entropy integral cross-check: 32768 outward-rounded slices, "
          "enclosing an independent rational arctangent interval; width < 1/16000")


def verify_pressure_coefficient():
    rng = Random(307)
    for _ in range(256):
        p = Q(rng.randrange(1, 99), 37)
        K, half_moment, U0, BU, eps = (
            Q(rng.randrange(-255, 255), 79) for _ in range(5))
        c = K/p**2 - half_moment/p**3 + U0/p - BU/p**2
        assert p*(c+eps) - K/p + half_moment/p**2 - U0 + BU/p == p*eps
    print("Pressure constant: 256 exact rational residual evaluations")


if __name__ == "__main__":
    verify_branches()
    verify_finite_occupation()
    verify_entropy_integral()
    verify_pressure_coefficient()
