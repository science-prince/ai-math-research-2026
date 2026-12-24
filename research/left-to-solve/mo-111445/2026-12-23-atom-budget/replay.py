#!/usr/bin/env python3
"""Finite, exact Gaussian-rational replay. No theorem is inferred from sampling."""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial, isqrt, prod


@dataclass(frozen=True)
class Q:
    r: F = F(0)
    i: F = F(0)

    def __post_init__(self):
        object.__setattr__(self, "r", F(self.r))
        object.__setattr__(self, "i", F(self.i))

    @staticmethod
    def of(x):
        return x if isinstance(x, Q) else Q(x)

    def __add__(self, other):
        other = Q.of(other)
        return Q(self.r + other.r, self.i + other.i)

    __radd__ = __add__

    def __neg__(self):
        return Q(-self.r, -self.i)

    def __sub__(self, other):
        return self + (-Q.of(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other = Q.of(other)
        return Q(self.r * other.r - self.i * other.i,
                 self.r * other.i + self.i * other.r)

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = Q.of(other)
        c = other.norm()
        u = self * other.conj()
        return Q(u.r / c, u.i / c)

    def __rtruediv__(self, other):
        return Q.of(other) / self

    def __pow__(self, n):
        assert n >= 0
        return prod((self for _ in range(n)), start=Q(1))

    def conj(self):
        return Q(self.r, -self.i)

    def norm(self):
        return self.r * self.r + self.i * self.i


def ker(x, y):
    return 1 / (1 + x + y.conj())


def linear_system(matrix, rhs):
    """Independent direct normal-equations route by real rational row reduction."""
    n = len(rhs)
    real = [[v.r for v in row] + [-v.i for v in row] + [v.r]
            for row, v in zip(matrix, rhs)]
    real += [[v.i for v in row] + [v.r for v in row] + [v.i]
             for row, v in zip(matrix, rhs)]
    for j in range(2*n):
        pivot = next(i for i in range(j, 2*n) if real[i][j])
        real[j], real[pivot] = real[pivot], real[j]
        p = real[j][j]
        real[j] = [v/p for v in real[j]]
        for i in range(2*n):
            if i != j and real[i][j]:
                a, row = real[i][j], real[i]
                real[i] = [x-a*y for x, y in zip(row, real[j])]
    return [Q(real[j][-1], real[j+n][-1]) for j in range(n)]


def projection(nodes, x):
    if not nodes:
        return []
    g = [[ker(si, sj) for si in nodes] for sj in nodes]
    rhs = [ker(x, sj) for sj in nodes]
    weights = linear_system(g, rhs)
    assert all(sum(w*gji for w, gji in zip(weights, row)) == v
               for row, v in zip(g, rhs))
    return weights


def direct_residual(nodes, weights, x, y):
    return ker(x, y) - sum(w*ker(s, y) for w, s in zip(weights, nodes))


def factored_residual(nodes, x, y):
    u = ker(x, y)
    for s in nodes:
        u *= (x-s)*(y-s).conj()/((1+x+s.conj())*(1+y+s.conj()).conj())
    return u


def bracket_abs_sq(x, precision=10**28):
    # Outward exact enclosure for sqrt of a nonnegative rational.
    low = isqrt(x.numerator*precision*precision//x.denominator)
    return F(low, precision), F(low+1, precision)


def bracket_l1(weights):
    bounds = [bracket_abs_sq(w.norm()) for w in weights]
    return sum((x[0] for x in bounds), F()), sum((x[1] for x in bounds), F())


def lcoef(j, k):
    return F((-1)**k * comb(j, k), factorial(k))


def laguerre_moment(j, sigma):
    """Integrate the actual polynomial termwise, no geometric projection formula."""
    return sum(lcoef(j,k)*factorial(k)/(1+sigma)**(k+1) for k in range(j+1))


def qf(x, w):
    return (x-Q(0,w)).norm()/(1+x-Q(0,w)).norm()


def gap_bounds(B, z, avail, fit):
    C = 1+2*z.r
    w = max(-B, min(B, z.i))
    d = abs(z.i-w)
    q, D0 = qf(z,w), z.r*z.r+d*d
    Dmax = z.r*z.r+(abs(z.i)+B)**2
    n = len(avail)
    assert fit == prod(qf(z, u) for u in avail)/C
    lower = q**n/C
    if not q:
        assert not lower and fit >= 0
        return
    if n == 1:
        assert fit >= lower
        assert (fit == lower) == (avail[0] == w)
        return
    tau = max(abs(x-w) for x in avail)
    eta = 1 if d else 2
    kmin = q**(n-1)*(2*d if d else 1)/((D0+C)*(Dmax+C))
    kmax = n*(2*d+2*B if d else 1)/(D0+C)**2
    assert kmin*tau**eta <= fit-lower <= kmax*tau**eta
    assert lower < fit


targets = [Q(F(-1,4), -2), Q(0,-1), Q(F(1,3), -1), Q(1,0),
           Q(F(1,2),1), Q(0,2), Q(2,3), Q(F(1,4), F(1,7))]
comparisons = [Q(F(-1,3), F(-1,2)), Q(F(1,2),F(4,3)), Q(1, -3)]
n_cross = n_gap = n_psd = n_lag = n_single = n_grid = n_unequal = 0

for B in (F(1), F(2)):
    sites = [B*F(j,3) for j in range(-3,4)]
    for n in range(1,6):
        for idx, avail in enumerate(combinations(sites,n)):
            nodes = [Q(0,x) for x in avail]
            z = targets[(idx+2*n+int(B))%len(targets)]
            weights = projection(nodes, z)
            for y in [z,*comparisons]:
                assert direct_residual(nodes,weights,z,y) == factored_residual(nodes,z,y)
                n_cross += 1
            fit = direct_residual(nodes,weights,z,z)
            assert not fit.i
            gap_bounds(B,z,avail,fit.r)
            n_gap += 1
            # Pythagorean residual from an arbitrary feasible choice; exact nonnegative.
            arbitrary = [Q(F(j+1,5),F(j-1,7)) for j in range(n)]
            norm_u = sum(w*k.conj()*ker(x,y) for w,x in zip(arbitrary,nodes)
                         for k,y in zip(arbitrary,nodes)).r
            norm_d = ker(z,z).r-2*sum(w.conj()*ker(z,s)
                                     for w,s in zip(arbitrary,nodes)).r+norm_u
            diff = [v-w for v,w in zip(arbitrary,weights)]
            corr_sq = sum(v*w.conj()*ker(x,y) for v,x in zip(diff,nodes)
                          for w,y in zip(diff,nodes))
            assert corr_sq == Q(norm_d-fit.r) and corr_sq.r >= 0
            n_psd += 1

for j in range(12):
    for k in range(12):
        assert sum(lcoef(j,s)*lcoef(k,t)*factorial(s+t)
                   for s in range(j+1) for t in range(k+1)) == (j == k)
        n_lag += 1
    for z in targets+comparisons:
        for w in (F(-4,3), F(0), F(2,5)):
            sig = z-Q(0,w)
            assert laguerre_moment(j, sig) == sig**j/(1+sig)**(j+1)
            n_lag += 1

for B in (F(1),F(2)):
    for z in targets:
        for M in (F(), F(1,5), F(3,4), F(2)):
            w = min(B,max(-B,z.i))
            k2 = ker(z,Q(0,w)).norm()
            for s in (w,-B,B,F(0)):
                # Maximize 2M*k-M^2 up to k^2; both branches monotone in k
                # and the crossover is certified by rational squares.
                j2 = ker(z,Q(0,s)).norm()
                assert j2 <= k2
                if k2 <= M*M:
                    assert j2 <= M*M
                elif j2 <= M*M:
                    assert j2 <= M*M < k2
                else:
                    assert M*M < j2 <= k2
                n_single += 1

B = F(1)
table = []
for z in [Q(1,0), Q(1,1), Q(1,-1), Q(1,2), Q(F(-1,4),-2), Q(0,3)]:
    w = max(-B,min(B,z.i))
    d = abs(z.i-w)
    direction = -1 if w == B else 1
    C, D = 1+2*z.r, z.r*z.r+d*d
    q = qf(z,w)
    assert q > 0
    for n in range(2,6):
        eta = 1 if d else 2
        exponent = n-1
        c = [laguerre_moment(j,z-Q(0,w)) for j in range(n)]
        confluent_norm = sum(v.norm() for v in c)
        assert confluent_norm == (1-q**n)/C
        L2 = (F(2**exponent,factorial(exponent)))**2*c[-1].norm()
        Llo,Lhi = bracket_abs_sq(L2)
        first_term = q**(n-1)/(D+C)**2*sum(
            (2*d*j if d else j*j) for j in range(n))
        for denominator in (100,200,400,10**6):
            h = F(direction,denominator)
            avail = [w+j*h for j in range(n)]
            nodes = [Q(0,x) for x in avail]
            weights = projection(nodes,z)
            fit = direct_residual(nodes,weights,z,z).r
            gap = fit-q**n/C
            gap_bounds(B,z,avail,fit)
            normlo,normhi = bracket_l1(weights)
            factor = abs(h)**exponent
            lo, hi = normlo*factor, normhi*factor
            if denominator >= 10**6:
                assert F(99,100)*Lhi < lo <= hi < F(101,100)*Llo
                assert F(99,100)*first_term < gap/abs(h)**eta < F(101,100)*first_term
            if z in (Q(1,0),Q(1,1),Q(1,2)) and n == 3 and denominator < 10**6:
                table.append((int(z.i),denominator,float(gap),float((normlo+normhi)/2)))
            n_grid += 1
        for h in [F(1,100),F(1,10**6)]:
            # Geometrically unequally spaced, with min gap as small as |h|^(n-1).
            avail = [w]+[w+direction*h**j for j in range(1,n)]
            nodes = [Q(0,x) for x in avail]
            weights = projection(nodes,z)
            fit = direct_residual(nodes,weights,z,z).r
            pcross = sum(weight*v.conj()*laguerre_moment(j,s-Q(0,w))
                         for s,weight in zip(nodes,weights)
                         for j,v in enumerate(c))
            norm_diff_sq = (1/C-fit)+confluent_norm-2*pcross.r
            assert norm_diff_sq >= 0
            if h < F(1,999):
                assert norm_diff_sq < F(1,10**8)
            n_unequal += 1

for label,n in [("complex cross-residual (row reduction vs product)",n_cross),
                ("exact node-gap bounds",n_gap),("Pythagorean checks",n_psd),
                ("Laguerre orthogonality and transforms",n_lag),
                ("single-node branch checks",n_single),
                ("equal-spacing projection tests",n_grid),
                ("uneven-spacing projection tests",n_unequal)]:
    print(f"{label}: {n} exact checks")
print("Worked witnesses: B=1, a=1, N=3; rounded values after exact checks")
print("  b    |h|     projection excess squared error    required l1 of projection")
for b,m,g,l in table:
    print(f"{b:3d}  1/{m:<6d} {g:>12.7g} {l:>37.8g}")
print("PASS; actual constrained optimum not computed. Witnesses upper-bound it.")
