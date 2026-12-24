#!/usr/bin/env python3
"""Independent exact checks of named examples and the 27 local sign patterns.
No search for power-sum coincidences. Only the Python standard library.
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt, prod

def sep(s, a, b):
    return a == b or b < a <= s or s <= a < b

n_separable = n_alternating = 0
for pattern in product((-1, 0, 1), repeat=3):
    x = tuple(20*i + 1 + (s > 0) for i, s in enumerate(pattern))
    y = tuple(20*i + 1 + (s < 0) for i, s in enumerate(pattern))
    s0 = tuple((a > b) - (a < b) for a, b in zip(x, y))
    assert s0 == pattern
    hascut = any(all(sep(v, a, b) for a, b in zip(l, r))
                 for l, r in [(x, y), (y, x)] for v in l)
    is_alt = pattern in [(-1, 1, -1), (1, -1, 1)]
    assert hascut == (not is_alt)
    n_separable += hascut
    n_alternating += is_alt
print(f"rank patterns: {n_separable} one-cut, {n_alternating} genuinely alternating")

def enum_moment(x, y, k):
    assert k
    return (sum(Q(t)**k for t in x)-sum(Q(t)**k for t in y))/k

x, y = (2, 3, 7), (1, 5, 6)
assert enum_moment(x, y, 1) == enum_moment(x, y, 2) == 0
assert prod(x) == 42 and prod(y) == 30
tests = [-6, -5, -4, -3, -2, -1, 3, 4, 5, 6, 7, 8, 16, 32]
for k in tests:
    assert enum_moment(x, y, k) > 0

# Certified sign between the roots at exponent 3/2 by rational enclosures.
def bounds_sqrt(t, d=10**7):
    k = isqrt(t*d*d)
    assert k*k <= t*d*d < (k+1)*(k+1)
    return Q(k, d), Q(k+1, d)
upper = sum(t*bounds_sqrt(t)[1] for t in x)-sum(t*bounds_sqrt(t)[0] for t in y)
assert upper < 0
print(f"sharp 1-and-2 example: {len(tests)} outside signs, middle upper bound at 3/2 = {upper}")

# A shared rank and a repeated component do not create a second root.
a, b = (1, 1, 4), (1, 2, 3)
assert enum_moment(a, b, 1) == 0
for k in range(-5, 0):
    assert enum_moment(a, b, k) < 0
for k in range(2, 7):
    assert enum_moment(a, b, k) > 0
print("shared/repeated-component example: root 1 and 10 independently checked signs")

# For power-of-two bases the log moments are exact integer moments times log(2)^k.
A, B = (1, 5, 6), (2, 3, 7)
L, R = tuple(2**t for t in A), tuple(2**t for t in B)
assert prod(L) == prod(R) == 4096
d = [sum(t**j for t in A)-sum(t**j for t in B) for j in (1, 2, 3)]
assert d == [0, 0, -36]
for k in [-3, -2, -1, 1, 2, 3]:
    assert enum_moment(L, R, k) < 0
print("double normalized zero at 0: exact log moments 0, 0, -36 in units log(2)^j")
