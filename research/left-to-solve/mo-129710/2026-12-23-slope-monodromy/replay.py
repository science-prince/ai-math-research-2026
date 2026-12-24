#!/usr/bin/env python3
"""Independent exact fixtures, not a proof of analytic continuation."""
from fractions import Fraction as Q
from itertools import product
from math import gcd
from random import Random

EXC = {1, 2, 3, 4, 6, 10}
checked = 0
for n in range(1, 4097):
    brute = [a for a in range(n // 3 + 1, (n + 1) // 2) if gcd(n, a) == 1]
    if n in EXC:
        assert not brute
    else:
        if n % 2:
            k = (n - 1) // 2
        elif n % 4 == 0:
            k = n // 2 - 1
        else:
            k = n // 2 - 2
        assert k in brute
    checked += 1
print(f"primitive conjugate index: {checked} exact orders checked, exception set {sorted(EXC)}")
count, exceptions = 0, []
for n in range(1, 2049):
    for a in range((n + 4) // 5, (3 * n) // 10 + 1):
        if gcd(n, a) != 1:
            continue
        count += 1
        if n in EXC:
            exceptions.append(Q(a, n))
assert sorted(exceptions) == [Q(1, 4), Q(3, 10)]
print(f"original closed window: {count} reduced rationals, exceptions 1/4 and 3/10 in root-of-unity coordinates")

rcheck = 0
for n in range(2, 129):
    for k in range(1, n):
        c = 1 + Q(k, n)
        assert c / (c - 1) > 2 and 0 < c / (c + 1) < 1
        s = Q(k - n, n) / 4
        assert ((1 + 2*s)**2 - s*s) == (1+s)*(1+3*s)
        raw_square = (1-s*s) / ((1+2*s)**2 * ((1+2*s)**2-s*s))
        reduced_square = (1-s) / ((1+2*s)**2 * (1+3*s))
        assert raw_square == reduced_square
        rcheck += 1
print(f"Möbius separation and exact derivative-square cancellation: {rcheck} rational fixtures")

# Represent x+y*c modulo 2, c = arcsin(1/3)/pi irrational.
def point(x, y=0):
    return (Q(x) % 2, y)

def plus(p, q):
    return point(p[0] + q[0], p[1] + q[1])

def minus(p, q):
    return point(p[0] - q[0], p[1] - q[1])

def times(k, p):
    return point(k * p[0], k * p[1])

B = (point(0, -1), point(1, 1))
P = (point(Q(-1,6)), point(Q(7,6)))
delta = minus(B[1], B[0])
def locations(base, shifts):
    return [tuple(minus(b, a) for b in base) for a in shifts]

# Each transformation of one pair is (sign, F-offset, derivative-offset).
def composed(g, h):
    return tuple((s*t, b+s*d, c+s*e) for (s,b,c),(t,d,e) in zip(g,h))

def inv(g):
    return tuple((s,-s*b,-s*c) for s,b,c in g)

def comm(g, h):
    return composed(composed(composed(g,h),inv(g)),inv(h))

def rank(A):
    rows = [list(row) for row in A]
    piv = 0
    for col in range(len(rows[0])):
        for j in range(piv, len(rows)):
            if rows[j][col]:
                rows[piv], rows[j] = rows[j], rows[piv]
                break
        else:
            continue
        d = rows[piv][col]
        rows[piv] = [x/d for x in rows[piv]]
        for j in range(piv+1, len(rows)):
            d = rows[j][col]
            rows[j] = [x-d*y for x,y in zip(rows[j], rows[piv])]
        piv += 1
    return piv

def case(shifts, rng, lift):
    branch, pole = locations(B,shifts), locations(P,shifts)
    m = len(shifts)
    I = ((1,Q(0),Q(0)),) * m
    count = 0
    F = Q(13,17)
    def numerical_point(p):
        return p[0] + Q(7,64) * p[1]
    def local_loop(p):
        row = []
        for j in range(m):
            if p in branch[j]:
                assert p not in pole[j]
                row.append((-1, Q(rng.randrange(-8,9), 5), 2*rng.randrange(-2,3)))
            elif p in pole[j]:
                d = 2*rng.choice((-1,1))
                row.append((1, d*(F-numerical_point(p)), d))
            else:
                row.append((1,Q(0),Q(0)))
        return tuple(row)
    # Keep loop actions fixed while multiplying them and their inverses.
    loops = {p:local_loop(p) for p in {p for row in branch+pole for p in row}}
    matrices = []
    for i in range(m):
        b = branch[i][0]
        # Over this fixture's finite range, explicitly find all other starts
        # in the same infinite orbit. Coefficient difference determines k.
        indices = []
        for q, _ in branch:
            if (q[1]-b[1]) % 2 == 0:
                k = (q[1]-b[1]) // 2
                if q == plus(b, times(k, delta)):
                    indices.append(k)
        assert len(indices) == len(set(indices)) and 0 in indices
        L = min(indices)
        assert L >= -lift
        g = I
        for k in range(L,1):
            p = plus(b,times(k,delta))
            # Isolated vertices in the cut affect no signs; if they are poles
            # they may contribute shifts, harmless in the commutator.
            g = composed(g,loops.get(p,I))
        assert [j for j,(s,_,_) in enumerate(g) if s == -1] == [i]
        for p in pole[i]:
            h = loops[p]
            assert all(s == 1 for s,_,_ in h) == (not any(p in row for row in branch))
            # At a shared pole/branch location h has some signs -1; the
            # analytic proof uses h^2, a pure translation for every i.
            h2 = composed(h,h)
            assert all(s == 1 for s,_,_ in h2)
            got = comm(g,h2)
            exp = list(I)
            d,e = h2[i][1:]
            exp[i] = (1,-2*d,-2*e)
            assert got == tuple(exp) and (d,e) != (0,0)
            matrices.append(tuple(x for _,d,e in got for x in (d,e)))
            count += 1
    assert rank(matrices) == 2*m
    overlaps = sum(p in br for ps in pole for p in ps for br in branch)
    return count, overlaps

rng = Random(129710)
# Include explicit simultaneous branch/pole fixture and several finite chains.
sets = [[point(0), minus(B[0], P[0]), times(-2,delta), times(1,delta)],
        [times(k,delta) for k in range(-4,5)]]
for _ in range(280):
    m = rng.randrange(2,8)
    # Two coset offsets and exact branch/pole alignment among them.
    offset = minus(B[0],P[0])
    pool = {plus(off,times(k,delta)) for off in (point(0),offset,point(Q(1,3),1)) for k in range(-4,5)}
    sets.append(rng.sample(sorted(pool),m))
actions = overlaps = 0
for shifts in sets:
    a,o = case(shifts,rng,20)
    actions += a
    overlaps += o
assert overlaps > 0
print(f"branch cut, squared pole loops, commutator isolation and full rank: {len(sets)} fixtures, {actions} exact translations, {overlaps} branch/pole overlaps")


# Verify the exponential-size denominator clearing factor for
# differentiation of an interpolant at an off-grid rational center.
from math import factorial, lcm, prod

def clearing(d, M):
    f = factorial(M)
    bad = 1
    for p in range(2,d+1):
        if d % p or any(p % u == 0 for u in range(2,int(p**.5)+1)):
            continue
        while f % p == 0:
            bad *= p
            f //= p
    return d**(M-1) * lcm(*range(1,M+1))**2 * bad

def weights(d, a, m):
    M = 2*m
    out = []
    for j in range(-m,m+1):
        factors = [a-d*i for i in range(-m,m+1) if i != j]
        pf, sf = [1]*(M+1), [1]*(M+1)
        for i in range(M):
            pf[i+1] = pf[i] * factors[i]
            sf[M-i-1] = sf[M-i] * factors[M-i-1]
        denom = (-1)**(m-j) * factorial(m+j)*factorial(m-j)
        out.append(Q(sum(pf[i]*sf[i+1] for i in range(M)), denom*d**(M-1)))
    return out

def h_eval(co, z):
    v = 0
    for a in reversed(co):
        v = v*z+a
    return v

wcount, pcount = 0, 0
for d in range(1,22):
    for a in list(range(min(d,3)))+([d-1] if d>3 else []):
        y = Q(a,d)
        for m in (1,2,3,4,8,12,16,24,32):
            w = weights(d,a,m)
            E = clearing(d,2*m)
            assert all(E%t.denominator==0 for t in w)
            assert E <= (16*d)**(4*m)
            assert sum(w) == 0 and sum(j*v for j,v in zip(range(-m,m+1),w)) == 1
            wcount += len(w)
            for _ in range(4):
                co = [rng.randrange(-5,6) for _ in range(2*m+1)]
                assert sum(h_eval(co,j)*v for j,v in zip(range(-m,m+1),w)) == h_eval([u*co[u] for u in range(1,len(co))],y)
                pcount += 1
print(f"off-grid rational differentiation: {wcount} denominator divisibility and {pcount} exact polynomial interpolation fixtures")
