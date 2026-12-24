#!/usr/bin/env python3
"""Exact finite consistency checks for the #32 geometric gap obstruction.

No candidate cuboid is sought or claimed. The fixtures exercise the normalized
Pythagorean gaps, signs, and arithmetic of the conditional proof.
"""
from collections import Counter
from math import gcd, isqrt

counts = Counter()

# Check both possible edge parity normalizations with exact Pythagorean pairs.
for a in range(1, 151):
    alpha = gcd(2, a)
    X = a // alpha
    gap_to_leg = []
    for d in range(1, X):
        if X * X % d:
            continue
        D = X * X // d
        if (D-d) * alpha % 2:
            continue
        t = (D-d) * alpha // 2
        h = (D+d) * alpha // 2
        assert h * h == a * a + t * t and d == (h-t) // alpha
        assert d * D == X * X and 2 * t == alpha * (D-d)
        gap_to_leg.append((d,D,t))
        counts["normalized_pairs"] += 1
    for i, (f,F,v) in enumerate(gap_to_leg):
        for j, (e,E,w) in enumerate(gap_to_leg[i+1:], i+1):
            assert v > w and e*w < f*v
            counts["strict_geometry_ratios"] += 1
            for d,D,u in gap_to_leg[j+1:]:
                delta=d*d+e*e-f*f
                assert 0 < delta < 2 * X*X
                assert (D-d)**2 + (E-e)**2 - (F-f)**2 == D*D+E*E-F*F-2*X*X+delta
                counts["ordered_shell_expansions"] += 1

# The natural-parity/coprimality reductions for fixed small supplied primes.
for r in range(2, 281):
    for s in range(1, r):
        if gcd(r,s) != 1:
            continue
        if 8*r <= 13*s:
            assert 4*(r+s)**2 < 17*r*s
            counts["balanced_ratio_thresholds"] += 1
        if 4*r < 57*s:
            assert (r+s)**2 < 17*r*s
            counts["broad_ratio_thresholds"] += 1
        for p in (2,3,5,7,11,13):
            for j in (1,2,3):
                d = p**(2*j)
                if (r*r-s*s) % d:
                    continue
                assert d <= (2 if p == 2 else 1)*(r+s)
                if p == 2:
                    assert r%2 == s%2 == 1
                    big_side = (r-s) if (r-s)%4 == 0 else (r+s)
                    assert big_side % (d//2) == 0
                else:
                    assert (r+s)%d == 0 or (r-s)%d == 0
                counts["leg_prime_cancellations"] += 1

# Nonzero modular checks for the two signs, with fixed m and fixed signed lifts.
for m in range(2, 15):
    for a in range(0, m*m):
        for b in range(0, m*m):
            if (a*a-b*b) % (m*m) == 0:
                x,y = 2*m*m-a, 3*m*m-b
                assert (y*y-x*x) % (m*m) == 0
                counts["leg_congruence_sign"] += 1
            if (a*a+b*b) % (m*m) == 0:
                x,y = 2*m*m-a, 3*m*m-b
                assert (x*x+y*y) % (m*m) == 0
                counts["hypotenuse_congruence_sign"] += 1

# Validate the aspect constants, no real numbers or numerical error.
assert 2 * 8**2 < 13**2
assert (1+14**2)*4**2 < 57**2
assert 4**2*(4**2+5**2) < 4*13**2
assert 64*(16+25) < 16*13**2

for k,n in sorted(counts.items()):
    print(k,n)
