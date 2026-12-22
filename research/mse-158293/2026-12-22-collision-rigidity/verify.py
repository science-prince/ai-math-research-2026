#!/usr/bin/env python3
"""Exact finite replay of the dyadic maps, explicit laws, and orbit counts.
Only standard library; all tests use integers or rational arithmetic.
The finite orbit sample is not an asymptotic proof.
"""

from fractions import Fraction
from hashlib import sha256
import json


def f(x):
    return 6 * (x // 4) + (1, 2, 3, 5)[x % 4]


def f_alt(x):
    # Algebraically equivalent but independently specified affine pieces.
    return (3 * x + (2, 1, 0, 1)[x % 4]) // 2


# The canonical measure has weights 1 and 2, with common denominator 3*2^(q-1).
lift_checks = 0
push_checks = 0
cycle_checks = 0
levels = 15
for q in range(1, levels + 1):
    m = 1 << q
    weights = [1 + (i & 1) for i in range(m)]
    assert sum(weights) == 3 * (m // 2)
    push = [0] * m
    for x in range(2 * m):
        u = f(x) % (2 * m)
        v = f(x + 2 * m) % (2 * m)
        assert v == (u + m if u < m else u - m)
        assert f(x + 2 * m) == f(x) + 3 * m
        assert f(x) == f_alt(x)
        lift_checks += 1
        push[f(x) % m] += 1 + (x & 1)
    assert push == [2 * w for w in weights]
    push_checks += m
    assert Fraction(m * sum(w*w for w in weights), sum(weights)**2) == Fraction(10, 9)

    # Positive-weight families on two 2-adic 3-cycles, both with odd mass 2/3.
    for ns in ((-10, -15, -13), (-28, -23, -25)):
        aa = [n * pow(19, -1, 2*m) % (2*m) for n in ns]
        bb = [a % m for a in aa]
        assert [f(a) % m for a in aa] == [bb[1], bb[2], bb[0]]
        assert sum(a & 1 for a in bb) == 2
        if q >= 2:
            assert len(set(bb)) == 3
            assert Fraction(m * len(bb), len(bb)**2) == Fraction(m, 3)
        cycle_checks += 3

# Literal u_0=2, with independent recurrence arithmetic each step, plus the
# exact one-boundary correction between an empirical law and its own pushforward.
N = 10000
R = 1 << 11
full = [0] * R
u = 2
for _ in range(N):
    full[u % R] += 1
    un = f(u)
    assert un == f_alt(u)
    u = un
assert sum(full) == N and sum(full[1::2]) == 6610
rows = []
for q in range(1, 11):
    m = 1 << q
    hist = [0] * m
    hist_next = [0] * m
    for r, hits in enumerate(full):
        hist[r % m] += hits
        hist_next[f(r) % m] += hits
    assert sum(hist) == N
    assert all(hist_next[i] - hist[i] == (i == u % m) - (i == 2 % m)
               for i in range(m))
    C = Fraction(m*sum(h*h for h in hist), N*N)
    rows.append([q, C.numerator, C.denominator])
digest = sha256(json.dumps(rows, separators=(",", ":")).encode("ascii")).hexdigest()
print("all lift pairs:", lift_checks, "exact canonical push bins:", push_checks)
print("2-adic three-cycle coordinates checked:", cycle_checks)
print("prefix K=", N, ", odd count=", sum(full[1::2]))
print("exact empirical collisions by q as numerator/denominator:", rows)
print("collision rows SHA256:", digest)
