"""Exact adjunct checks for the MO-134290 meromorphic-rigidity packet.

These test symbolic coefficients, finite pole words, and coefficient-order
conditions. They do not infer the complex-analytic conclusions from samples.
This script needs only Python's standard library.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt
from random import Random


def affine():
    vals = sorted({F(p, q) for p in range(-7, 8) for q in range(1, 7)})
    xs = (F(-3, 5), F(0), F(1), F(7, 3))
    checks = 0
    for a, b in product(vals, repeat=2):
        f = lambda x: a*x+b
        direct = []
        for x in xs:
            lhs = f(x-f(x-1)) + f(x-f(x-2))
            assert lhs == 2*a*(1-a)*x+3*a*a+2*(1-a)*b
            direct.append(lhs == f(x))
            checks += 1
        assert all(direct) == (a == b == 0)
    return checks


def chains():
    vals = range(-2, 3)
    counts = []
    for n in range(9):
        count = 0
        for w in product(vals, repeat=n):
            u = w+(0, 0)
            admissible = all(not u[i] or not u[i+1] or sum(u[i:i+3]) == 0
                             for i in range(n))
            dimers = not any(all(w[i:i+3]) for i in range(n-2)) and all(
                not a or not b or a == -b for a, b in zip(w, w[1:]))
            assert admissible == dimers
            count += admissible
        counts.append(count)
    assert counts[:3] == [1, 5, 13]
    assert all(counts[n] == counts[n-1]+4*counts[n-2]+4*counts[n-3]
               for n in range(3, len(counts)))
    return counts, sum(5**n for n in range(9))


def pmul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for j, x in enumerate(a):
        for k, y in enumerate(b):
            c[j+k] += x*y
    return tuple(c)


def psub(a, b):
    assert len(a) == len(b)
    return tuple(x-y for x, y in zip(a, b))


def quad_roots(co):
    c, b, a = co
    discrim = b*b - 4*a*c
    s = isqrt(discrim)
    assert s*s == discrim
    out = {F(-b + sign*s, 2*a) for sign in (-1, 1)}
    assert all(a*q*q+b*q+c == 0 for q in out)
    return out


def two_poles():
    # Compute, rather than assume, the cross-multiplied polynomials
    # for equality of the TWO forced nonzero values.
    coeff1 = psub(pmul((0, -1), (0, 1)), pmul((1, -2), (2, -1)))
    coeff2 = psub(pmul((3, -1), (3, -1)), pmul((5, -2), (-1, 1)))
    Q1 = (quad_roots(coeff1)-{F(1)}) | {F(1, 2)}
    Q2 = (quad_roots(coeff2)-{F(2)}) | {F(5, 2)}
    assert Q1 == {F(2, 3), F(1, 2)}
    assert Q2 == {F(7, 3), F(5, 2)}
    out = []
    for e, pool in ((1, Q1), (2, Q2)):
        for q in sorted(pool):
            g_unit = lambda x: 1/(F(x)-e)-2/(F(x)-q)
            force_at = 2 if e == 1 else 1
            force = e-q
            r = force/g_unit(force_at)
            g = lambda x: r/(F(x)-e)-2*r/(F(x)-q)
            assert g(force_at) == force
            if e == 1:
                secondary, witness, allowed = g(q+1), g(0), {F(1), 2-q}
            else:
                secondary, witness, allowed = g(q-1), g(3), {F(-1), 1-q}
            assert secondary in (0, force)
            assert witness not in allowed
            out.append(tuple(map(str, (e, q, r, witness))))
    return out


# Gaussian rationals represented by pairs.
ZERO = (F(0), F(0))
ONE = (F(1), F(0))

def cmul(a, b):
    return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])


def cpower(a, n):
    if n < 0:
        s = a[0]**2+a[1]**2
        return cpower((a[0]/s, -a[1]/s), -n)
    v = ONE
    for _ in range(n):
        v = cmul(v, a)
    return v


def groups():
    groupcases = 0
    collisions = 0
    exps = (-3, -2, -1, 1, 2, 3)
    shifts = ((1, 0), (-1, 0), (0, 1), (0, -1), (2, 0), (-2, 0),
              (1, 1), (F(1, 2), F(1, 2)), (1, -2), (F(2, 3), 0))
    for q in shifts:
        q = tuple(map(F, q))
        keys = {(j, k, m): tuple(v*k for v in cpower(q, j*m))
                for j, k, m in product((1, 2), exps, exps)}
        for vec in product((-1, 0, 1), repeat=len(exps)):
            if not any(vec):
                continue
            boxes = defaultdict(Counter)
            for j, k in product((1, 2), exps):
                c = vec[exps.index(k)]
                if c == 0:
                    continue
                # Exponent as a vector of all Laurent coefficients
                # other than the constant; every listed q is nonzero.
                box = tuple(tuple(c_m * x for x in keys[j, k, m])
                            for m, c_m in zip(exps, vec))
                assert any(z != ZERO for z in box)
                if box in boxes:
                    collisions += 1
                boxes[box][k] += c
            assert all(any(c != 0 for c in row.values()) for row in boxes.values())
            groupcases += 1
    return groupcases, collisions


def qbinom(x, l):
    a = F(1)
    for i in range(l):
        a *= (x-i)/(i+1)
    return a


def puiseux():
    rng = Random(134290)
    checks = 0
    for m in range(1, 9):
        for _ in range(300):
            # Integer k represents exponent k/m. Use all fractional
            # powers, both sides of the critical exponent one.
            phi = {k: F(rng.randrange(-4, 5)) for k in range(-2*m, 2*m+1)}
            diff = Counter()
            for k, c in phi.items():
                for j in range(1, 9):
                    diff[k-j*m] += c*qbinom(F(k, m), j)
            if all(not c for k, c in phi.items() if k > m):
                assert diff[0] == phi[m]
            diff[0] -= phi[m]
            other = [k for k, c in phi.items() if c and k not in (0, m)]
            nz = [k for k, c in diff.items() if c]
            if other:
                k = max(other)
                assert max(nz) == k-m
                assert diff[k-m] == F(k, m)*phi[k]
            else:
                assert not nz
            checks += 1
    return checks


def leading_polynomial_difference():
    rng = Random(20261222)
    checks = 0
    for n in range(1, 37):
        for _ in range(30):
            p = [rng.randrange(-4, 5) for _ in range(n)]+[rng.choice((-4, -2, 1, 3))]
            # P(z-1) - P(z-2) with every coefficient exact.
            delta = [
                sum(c*comb(j, k)*((-1)**(j-k)-(-2)**(j-k))
                    for j, c in enumerate(p) if j >= k)
                for k in range(n+1)]
            assert delta[n] == 0 and delta[n-1] == n*p[n]
            checks += 1
    return checks


if __name__ == "__main__":
    print("affine exact rational evaluations", affine())
    counts, total = chains()
    print("finite Laurent-word fixtures", total, "admissible", counts)
    print("two simple poles (normalized anchor, q, r, forbidden value)", two_poles())
    print("exponential groups (fixtures, same-exponent merges)", groups())
    print("formal Puiseux first-difference fixtures", puiseux())
    print("leading integer polynomial differences", leading_polynomial_difference())
