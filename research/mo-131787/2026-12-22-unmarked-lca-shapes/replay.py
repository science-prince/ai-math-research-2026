"""Independent replay for unmarked LCA-attainable rooted tree shapes.

Python 3.10+ standard library only. Exact integer/rational operations used
for every assertion. Displayed decimal endpoints are formatting only.
"""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import comb
import random


def euler_product_coeff(n, counts):
    # Direct multiset multiplication, independent of the Lean
    # logarithmic-derivative recurrence.
    series = [1] + [0] * n
    for i, c in enumerate(counts[1:], 1):
        if i > n:
            break
        if c:
            factor = [comb(c + j - 1, j) for j in range(n // i + 1)]
            series = [
                sum(series[k - i * j] * factor[j] for j in range(k // i + 1))
                for k in range(n + 1)
            ]
    return series[n]


def counting_sequences(M):
    b, r = [0], [0]
    for k in range(1, M + 1):
        b.append(int(k == 1) + b[-1] + euler_product_coeff(k, b))
        r.append(euler_product_coeff(k - 1, r))
    a = [sum(b[1:k + 1]) - sum(r[1:k]) for k in range(M + 1)]
    return b, r, a


def catalogue(N):
    # Each isomorphism class is one sorted multiset of child codes.
    # Child code order is increasing by vertex count, then creation index.
    sizes, mandatory, codes, index = [], [], [], {}
    layers = [[] for n in range(N + 1)]

    def multisets(remaining, first):
        if remaining == 0:
            yield ()
            return
        last = bisect_right(sizes, remaining)
        for i in range(first, last):
            for other in multisets(remaining - sizes[i], i):
                yield (i,) + other

    for n in range(1, N + 1):
        # Freeze child availability: all children have fewer vertices than n.
        for cs in list(multisets(n - 1, 0)):
            assert cs not in index
            assert sum(sizes[i] for i in cs) == n - 1
            m = sum(mandatory[i] for i in cs) + int(len(cs) < 2)
            assert m <= n <= 2 * m - 1
            idx = len(codes)
            index[cs] = idx
            sizes.append(n)
            mandatory.append(m)
            codes.append(cs)
            layers[n].append(idx)
    return codes, sizes, mandatory, layers


def graph_replay(codes, sizes, layers):
    # Independent LCA closure by iterated explicit parent walks. The closure
    # computation never consults the tree DP or the mandatory count.
    rng = random.Random(131787)
    checked_marks = checked_pairs = 0
    to_test = [i for i, n in enumerate(sizes) if n <= 8]
    to_test += [rng.choice(layers[n]) for n in range(9, len(layers)) for _ in range(32)]
    for c in to_test:
        parent, deg = [], []

        def develop(i, p):
            t = len(parent)
            parent.append(p)
            deg.append(len(codes[i]))
            for j in codes[i]:
                develop(j, t)
        develop(c, -1)
        n = len(parent)
        assert n == sizes[c]
        ancestors = []
        for i in range(n):
            l = []
            while i >= 0:
                l.append(i)
                i = parent[i]
            ancestors.append(l)
        meet = [[next(v for v in ancestors[i] if v in ancestors[j])
                 for j in range(n)] for i in range(n)]
        required = sum(1 << i for i, d in enumerate(deg) if d <= 1)
        sets = range(1 << n) if n <= 8 else [
            rng.randrange(1 << n) for _ in range(48)
        ] + [0, required, (1 << n) - 1]
        for mask in sets:
            closure = {i for i in range(n) if (mask >> i) & 1}
            while True:
                nxt = set(closure)
                for i, j in combinations_with_replacement(closure, 2):
                    nxt.add(meet[i][j])
                    checked_pairs += 1
                if nxt == closure:
                    break
                closure = nxt
            assert (len(closure) == n) == ((mask & required) == required)
            checked_marks += 1
    return checked_marks, checked_pairs


def log_bounds(a, L=24):
    # log(a) = 2 atanh((a-1)/(a+1)), with a > 1.
    z = (a - 1) / (a + 1)
    assert 0 < z < 1
    p = sum((2 * z ** (2 * r + 1) / (2 * r + 1) for r in range(L)), Q(0))
    return p, p + 2 * z ** (2 * L + 1) / ((2 * L + 1) * (1 - z * z))


def arctan_bounds(x, L=30):
    assert L % 2 == 0 and 0 < x < 1
    p = sum(((-1) ** r * x ** (2 * r + 1) / (2 * r + 1) for r in range(L)), Q(0))
    return p, p + x ** (2 * L + 1) / (2 * L + 1)


def pi_bounds():
    alo, ahi = arctan_bounds(Q(1, 5))
    blo, bhi = arctan_bounds(Q(1, 239))
    return 16 * alo - 4 * bhi, 16 * ahi - 4 * blo


def pol(seq, x):
    p = Q(0)
    for a in reversed(seq):
        p = x * p + a
    return p


def correction_bounds(b, x, J=24):
    # Plane majorant B(1/8)<=1/5. Its powers also bound coefficient tails.
    M = len(b) - 1
    P = Q(0)
    D = Q(0)
    for j in range(2, J + 1):
        w = x ** j
        P += pol(b, w) / j
        D += x ** (j - 1) * pol([n * b[n] for n in range(1, M + 1)], w)
    assert 8 * x * x < Q(1, 2)
    # Uniform term bound for each of the J-1 finite summands.
    t = 8 * x * x
    epsP = Q(J, 10) * t ** (M + 1) + Q(8, 5) * x ** (J + 1) / ((J + 1) * (1 - x))
    epsD = Q(8, 5) * (M + 1) * t ** M * x / (1 - x) + Q(8, 5) * x ** J / (1 - x)
    return (P, P + epsP), (D, D + epsD)


def enclosures(b):
    xlo, xhi = Q(206244550340, 10 ** 12), Q(206244550341, 10 ** 12)
    (Rlo1, Rhi1), (Dlo, _) = correction_bounds(b, xlo)
    (Rlo2, Rhi2), (_, Dhi) = correction_bounds(b, xhi)
    g_lo = log_bounds(2 - xlo)[0] - 1 / (2 - xlo) - Rhi1
    g_hi = log_bounds(2 - xhi)[1] - 1 / (2 - xhi) - Rlo2
    assert g_lo > 0 > g_hi
    a_lo, a_hi = Q(48486129613, 10 ** 10), Q(48486129615, 10 ** 10)
    assert a_lo < 1 / xhi < 1 / xlo < a_hi
    plo, phi = pi_bounds()
    def c2(x, D, p):
        tau = 1 / (2 - x)
        return x * (tau + tau * tau + D) / (2 * p * (1 - x) ** 2)
    c_lo, c_hi = Q(24706675108, 10 ** 11), Q(24706675109, 10 ** 11)
    assert c_lo ** 2 < c2(xlo, Dlo, phi) < c2(xhi, Dhi, plo) < c_hi ** 2
    print(f"rho in ({float(xlo):.12f},{float(xhi):.12f}); "
          f"1/rho in ({float(a_lo):.10f},{float(a_hi):.10f}); "
          f"C in ({float(c_lo):.11f},{float(c_hi):.11f})")
    print(f"exact bracket sign margins: {float(g_lo):+.8e}, {float(g_hi):+.8e}")
    for x in (xlo, xhi):
        # Arithmetic underpinning the earlier coarse range 1/8 <= rho < 2/9:
        assert Q(1, 8) <= x < Q(2, 9)
    h = Q(761, 1296)
    assert h == 1 / (2 - Q(2, 9)) + Q(2, 9) ** 2 / 2
    assert 1 + h + h * h / 2 + h ** 3 / 6 > Q(16, 9)


def main():
    b, r, a = counting_sequences(38)
    assert b[1:19] == [1,2,5,16,53,194,730,2868,11526,47370,197786,837467,
                     3585696,15501423,67563442,296579626,1309973823,5817855174]
    assert a[1:19] == [1,2,6,20,69,254,964,3784,15195,62279,259346,1094971,
                     4675901,20164838,87695307,384187122,1693925564,7511145891]
    codes, sizes, mandatory, layers = catalogue(15)
    assert [len(x) for x in layers] == r[:16]
    h = Counter(mandatory)
    for k in range(1, 9):
        # All shapes with minimal seed count <= 8 have size <= 15.
        assert h[k] == b[k]
        assert sum(w <= k <= n for n, w in zip(sizes, mandatory)) == a[k]
    marks, pairs = graph_replay(codes, sizes, layers)
    print(f"{len(codes)} unique unlabeled shapes (size<=15); 8 complete count rows; "
          f"{marks} explicit seed sets; {pairs} LCA calls")
    print("A[1:18] =", ",".join(map(str, a[1:19])))
    enclosures(b)
    print("PASS")


if __name__ == "__main__":
    main()
