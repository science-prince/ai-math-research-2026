#!/usr/bin/env python3
"""Exact coefficient replay and rational enclosures, standard library only."""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction

M, J, K = 144, 64, 90
S = 10**180
ZERO = (0, 0, 0)
ONE = (1, 0, 0)

def jadd(a, b):
    return tuple(x + y for x, y in zip(a, b))

def jscale(a, b):
    return tuple(x * b for x in a)

def jmul(a, b):
    return (a[0] * b[0],
            a[0] * b[1] + a[1] * b[0],
            a[0] * b[2] + 2 * a[1] * b[1] + a[2] * b[0])

def cost_jets(limit):
    c, e, h = [ZERO], [ZERO], [ONE]
    for n in range(1, limit + 1):
        ng = [0, 0, 0]
        for d in range(2, n + 1):
            if n % d == 0:
                for i in range(3):
                    ng[i] += (n // d) * d**i * c[n // d][i]
        p = tuple(ng)
        for j in range(1, n):
            p = jadd(p, jmul(e[j], h[n - j]))
        assert all(v % n == 0 for v in p), (n, p)
        q = tuple(v // n for v in p)
        c.append(jmul((1, 1, 1), jadd(jadd(c[-1], q), (int(n == 1), 0, 0))))
        h.append(jadd(c[-1], q))
        e.append(jadd(jscale(c[-1], n), ng))
        count, moment, square = c[-1]
        assert 0 < count < 16**n
        assert n * count <= moment <= (2 * n - 1) * count
        assert n**2 * count <= square <= (2 * n - 1)**2 * count
    return c

def canonical_trees(limit):
    """One ID per rooted tree shape; a node is uniquely its child ID multiset."""
    pool_sizes, pool_costs = [], []

    def layer(remaining, start, used, cost):
        if remaining == 0:
            yield cost + int(used <= 1)
            return
        for index in range(start, len(pool_sizes)):
            n = pool_sizes[index]
            if n > remaining:
                break
            yield from layer(remaining - n, index, used + 1, cost + pool_costs[index])

    output = {}
    for n in range(1, limit + 1):
        batch = list(layer(n - 1, 0, 0, 0))
        output[n] = Counter(batch)
        pool_sizes.extend([n] * len(batch))
        pool_costs.extend(batch)
    return output

def bivar_from_size_cycle_index(limit):
    """Independent size-first polynomial computation, with coefficients in Q[x]."""
    c, h, e = [Counter()], [Counter({0: 1})], [Counter()]
    def product(a, b):
        out = Counter()
        for i, x in a.items():
            for j, y in b.items():
                out[i + j] += x * y
        return out
    for n in range(1, limit + 1):
        # Total size n - 1 of the forest is already available.
        forest = h[n - 1].copy()
        if n == 1:
            c.append(Counter({1: 1}))
        else:
            forest.subtract(c[n - 1])
            assert all(v >= 0 for v in forest.values())
            forest.update({m + 1: a for m, a in c[n - 1].items()})
            c.append(+forest)
        ep = Counter({m: n * a for m, a in c[n].items()})
        for d in range(2, n + 1):
            if n % d == 0:
                for m, a in c[n // d].items():
                    ep[d * m] += (n // d) * a
        e.append(ep)
        hp = Counter()
        for j in range(1, n + 1):
            hp.update(product(e[j], h[n - j]))
        assert all(v % n == 0 for v in hp.values())
        h.append(Counter({m: a // n for m, a in hp.items()}))
    return dict(enumerate(c[1:], 1))

def check_counts(c):
    bysize = canonical_trees(15)
    t_n = [sum(row.values()) for row in bysize.values()]
    assert t_n == [1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766, 12486, 32973, 87811]
    assert bysize == bivar_from_size_cycle_index(15)
    for m in range(1, 9):
        row = tuple(sum(n**j * bysize[n][m] for n in range(m, 2 * m)) for j in range(3))
        assert row == c[m], (m, row, c[m])
        assert all(bysize[n][m] > 0 for n in range(m, 2 * m))
    previous = 0
    cumulants = []
    for k in range(1, 9):
        dist = Counter({(n, k - m): a for n, row in bysize.items()
                        for m, a in row.items() if m <= k <= n})
        b = sum(dist.values())
        assert b == sum(c[m][0] for m in range(1, k + 1)) - sum(t_n[:k - 1])
        assert b == previous + c[k][0] - (t_n[k-2] if k > 1 else 0)
        assert all(2 * d + 1 <= k for n, d in dist)
        cumulants.append(b)
        previous = b
    print("canonical unordered shapes through size 15:", sum(t_n))
    print("positive size/cost cells checked through size 15:", sum(map(len, bysize.values())))
    print("complete moment triples matched across three routes:", 8)
    print("feasible exact counts k=1..8:", *cumulants)

def div_up(a, b):
    return -((-a) // b)

@dataclass(frozen=True)
class I:
    """An interval [lo/S, hi/S]; excludes division by intervals through zero."""
    lo: int
    hi: int
    def __post_init__(self):
        assert self.lo <= self.hi
    @staticmethod
    def wrap(x):
        if isinstance(x, I):
            return x
        f = Fraction(x)
        l = f.numerator * S
        return I(l // f.denominator, div_up(l, f.denominator))
    def __add__(a, b):
        b = I.wrap(b)
        return I(a.lo + b.lo, a.hi + b.hi)
    __radd__ = __add__
    def __neg__(a):
        return I(-a.hi, -a.lo)
    def __sub__(a, b):
        return a + (-I.wrap(b))
    def __rsub__(a, b):
        return I.wrap(b) + (-a)
    def __mul__(a, b):
        b = I.wrap(b)
        q = [x * y for x in (a.lo, a.hi) for y in (b.lo, b.hi)]
        return I(min(q) // S, div_up(max(q), S))
    __rmul__ = __mul__
    def __truediv__(a, b):
        b = I.wrap(b)
        assert b.lo > 0 or b.hi < 0
        f = [(x * S, y) for x in (a.lo, a.hi) for y in (b.lo, b.hi)]
        return I(min(x // y for x, y in f), max(div_up(x, y) for x, y in f))
    def __rtruediv__(a, b):
        return I.wrap(b) / a
    def __pow__(a, p):
        assert isinstance(p, int) and p >= 0
        t = I.wrap(1)
        while p:
            if p % 2:
                t = t * a
            a = a * a
            p //= 2
        return t
    def display(a, n=15):
        def f(v):
            sign = "-" if v < 0 else ""
            x = abs(v) // (10**n)
            return f"{sign}{x}.{abs(v) % (10**n):0{n}d}"
        d = S // (10**n)
        return "[" + f(a.lo // d) + ", " + f(div_up(a.hi, d)) + "]"

def log_one_to_two(a):
    t = (a - 1) / (a + 1)
    assert 0 <= t.lo <= t.hi < S
    tt = t * t
    sum_, p = I.wrap(0), t
    for j in range(K):
        sum_ += p / (2 * j + 1)
        p *= tt
    rem = p / ((2 * K + 1) * (1 - tt))
    return 2 * (sum_ + I(0, rem.hi))

def G_jet(x, c):
    assert 0 < x.lo <= x.hi <= I.wrap("0.207").lo
    G = [I.wrap(0) for _ in range(6)]
    z = I.wrap(1)
    for m, (count, mom1, mom2) in enumerate(c[1:], 1):
        z *= x
        zz = z * z
        ss, p = I.wrap(0), I.wrap(1)
        for j in range(J):
            ss += p / (j + 2)
            p *= z
        rem = p / ((J + 2) * (1 - z))
        g0 = count * zz * (ss + I(0, rem.hi))
        t = zz / (1 - z)
        tt = t * (2 - z) / (1 - z)
        for i, a in enumerate((g0, count * m * t, mom1 * t,
                               count * m**2 * tt, mom1 * m * tt, mom2 * tt)):
            G[i] += a
    R = I.wrap("0.207")
    q = 16 * R**2
    a = len(c)
    tail = (4 * (2-R)/(1-R)**2 * q**a *
            (a*a/(1-q) + 2*a*q/(1-q)**2 + q*(1+q)/(1-q)**3))
    assert tail.hi < I.wrap('0.00000000000000000134').lo
    return tuple(a + I(0, tail.hi) for a in G)

def check_parameters(c):
    lo, hi = I.wrap("0.20624455034055"), I.wrap("0.20624455034056")
    def f(x):
        a = 2 - x
        return log_one_to_two(a) - 1/a - G_jet(x, c)[0]
    fl, fh = f(lo), f(hi)
    assert fl.lo > 0 and fh.hi < 0
    x = I(lo.lo, hi.hi)
    a, b = 2 - x, I.wrap(1)
    G = G_jet(x, c)
    d_a, d_b = [-x, -b], [I.wrap(0), -b]
    dd_a, dd_b = [[-x, I.wrap(0)], [I.wrap(0), b]], [[I.wrap(0), I.wrap(0)], [I.wrap(0), b]]
    def l1(i):
        return (d_a[i]-d_b[i])/a + b*d_a[i]/a**2
    def l2(i, j):
        p, q, r, s, t, u = d_a[i], d_a[j], d_b[i], d_b[j], dd_a[i][j], dd_b[i][j]
        return (t-u)/a + (-p*q+r*q+s*p+b*t)/a**2 - 2*b*p*q/a**3
    fu, fv = l1(0)-G[1], l1(1)-G[2]
    fuu, fuv, fvv = l2(0,0)-G[3], l2(0,1)-G[4], l2(1,1)-G[5]
    assert fu.hi < 0
    mu = fv/fu
    variance = (fuu*mu**2-2*fuv*mu+fvv)/fu
    cov = -mu*x/(1-x)**2
    assert S < mu.lo <= mu.hi < 2*S
    assert variance.lo > 0 and cov.hi < 0
    print("M, J, K:", M, J, K)
    print("uniform omitted cost-layer contribution to each jet entry: < 1.34e-18")
    print("F(log lo, 0):", fl.display(24), "F(log hi, 0):", fh.display(24))
    print("rho:", x.display(14))
    print("mu:", mu.display(11))
    print("sigma^2:", variance.display(11))
    print("limiting covariance:", cov.display(11))

if __name__ == "__main__":
    coeffs = cost_jets(M)
    check_counts(coeffs)
    check_parameters(coeffs)
