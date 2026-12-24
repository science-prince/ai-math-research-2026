"""Independent exact replay: root-label/label-set partitions versus EGFs."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, factorial, prod

MAX = 24
N_LITERAL = 6
KNOWN = (1, 3, 22, 262, 4336, 91984)

@lru_cache(None)
def partitions(mask):
    if not mask:
        return ((),)
    low = mask & -mask
    out = []
    for tail in partitions(mask ^ low):
        out.append((low,) + tail)
        for j, block in enumerate(tail):
            out.append((low | block,) + tail[:j] + tail[j + 1:])
    return tuple(out)

@lru_cache(None)
def trees(mask):
    """Literal canonical rooted trees on exactly the label bits in mask."""
    assert mask
    out = []
    rest = mask
    while rest:
        bit = rest & -rest
        for blocks in partitions(mask ^ bit):
            for ch in product(*(trees(block) for block in blocks)):
                out.append((bit.bit_length() - 1, ch))
        rest ^= bit
    for blocks in partitions(mask):
        if len(blocks) >= 2:
            for ch in product(*(trees(block) for block in blocks)):
                out.append((-1, ch))
    return tuple(out)

@lru_cache(None)
def stats(tree):
    tag, ch = tree
    subs = tuple(stats(c) for c in ch)
    return (
        (tag < 0) + sum(x[0] for x in subs),
        (len(ch) if tag >= 0 else 0) + sum(x[1] for x in subs),
        (len(ch) - 2 if tag < 0 else 0) + sum(x[2] for x in subs),
    )

def extract(tree, r):
    """Literal pruning/compression; lengths start with the root stem."""
    tag, ch = tree
    children = [
        result for child in ch if (result := extract(child, r)) is not None
    ]
    marked = 0 <= tag < r
    if not marked:
        if not children:
            return None
        if len(children) == 1:
            sh, lens, color = children[0]
            return sh, (lens[0] + 1,) + lens[1:], color
    children.sort(key=lambda item: item[0])
    branches = () if marked else (int(tag >= r),)
    return (
        (tag if marked else -1, tuple(x[0] for x in children)),
        (0,) + tuple(k for _, ls, _ in children for k in ls),
        branches + tuple(c for _, _, cs in children for c in cs),
    )

def normal(tree):
    tag, ch = tree
    return tag, tuple(sorted(map(normal, ch)))

def doublefact_odd(k):
    return prod(range(k, 0, -2))

def mul(a, b, N=MAX):
    return tuple(
        sum((a[j] * b[i - j] for j in range(i + 1)), Q(0))
        for i in range(N + 1)
    )

def ep_from_T(N=MAX):
    # If E=exp(T), E_n=T_n+(1/n)sum_{j<n} j T_j E_{n-j}.
    # The species equation gives 2T_n=E_n+E_(n-1) for n>=1.
    t, e = [Q(0)], [Q(1)]
    for n in range(1, N + 1):
        lower = sum((j * t[j] * e[n - j] for j in range(1, n)), Q(0)) / n
        t.append(lower + e[n - 1])
        e.append(lower + t[n])
    return tuple(t), tuple(e)

@lru_cache(None)
def powser(which, k):
    if k == 0:
        return (Q(1),) + (Q(0),) * MAX
    if k == 1:
        return series[which]
    return mul(powser(which, k - 1), series[which])

@lru_cache(None)
def exact_marked(r, b, k, labelled_branches, m):
    # C^r e^(b T) z^labelled_branches A^k, for one fixed mask/profile.
    degree = m - labelled_branches
    if degree < 0 or k > degree:
        return 0
    a, c = powser("A", k), powser("C", r + b)
    count = factorial(m) * sum(
        (a[i] * c[degree - i] for i in range(k, degree + 1)), Q(0)
    )
    assert count.denominator == 1
    return count.numerator

def shape_count_by_defect(r):
    raw = trees((1 << r) - 1)
    out = Counter(map(stats, raw))
    for (b, marked_children, branch_extra) in out:
        assert b + 1 + marked_children + branch_extra == r
    binary = doublefact_odd(2 * r - 3)
    assert out[(r - 1, 0, 0)] == binary
    if r >= 2:
        assert out[(r - 2, 1, 0)] == r * binary
        assert 3 * out[(r - 2, 0, 1)] == (r - 2) * binary
    return out

T, C = ep_from_T()
A = tuple(2 * t for t in T)
B = (Q(1),) + A[1:]
D = [Q(1)]
for j in range(1, MAX + 1):
    D.append(sum((A[k] * D[j - k] for k in range(1, j + 1)), Q(0)))
series = dict(A=A, B=B, C=C, D=tuple(D))

def coefficient_cross_checks():
    coeffs = 0
    for r in range(1, N_LITERAL + 1):
        dist = shape_count_by_defect(r)
        by_b = Counter()
        for (b, _, _), count in dist.items():
            by_b[b] += count
        decomposed = [Q(0)] * (MAX + 1)
        for b, count in by_b.items():
            f = mul(mul(powser("B", b), powser("C", r)), powser("D", r + b))
            for m in range(MAX + 1):
                decomposed[m] += count * f[m]
        for m in range(MAX - r + 1):
            exact = T[m + r] * (factorial(m + r) // factorial(m))
            assert exact == decomposed[m], (r, m, exact, decomposed[m])
            coeffs += 1
        print("skeleton_r", r, "total", sum(dist.values()), "binary",
              dist[(r - 1, 0, 0)], "sampled_unary",
              dist[(r - 2, 1, 0)], "neutral_ternary", dist[(r - 2, 0, 1)])
    return coeffs

def literal_cross_checks():
    shapes = {r: set(map(normal, trees((1 << r) - 1)))
              for r in range(1, N_LITERAL + 1)}
    profiles = pruned = 0
    for n in range(1, N_LITERAL + 1):
        forest = trees((1 << n) - 1)
        assert len(forest) == len(set(forest)) == KNOWN[n - 1]
        assert len(forest) == factorial(n) * T[n]
        profiles_n = 0
        for r in range(1, n + 1):
            obs = Counter(extract(t, r) for t in forest)
            m = n - r
            assert None not in obs and sum(obs.values()) == len(forest)
            for (shape, lens, colors), exact in obs.items():
                b, sample_kids, branch_extra = stats(shape)
                assert shape in shapes[r]
                assert r == b + 1 + sample_kids + branch_extra
                assert len(lens) == r + b and len(colors) == b
                assert exact == exact_marked(
                    r, b, sum(lens), sum(colors), m
                ), (n, r, shape, lens, colors, exact)
            # Total already checked by the separate summed EGF identity above:
            # matching every observed positive individual profile excludes
            # additional positive-mass profiles missed by the literal census.
            profiles_n += len(obs)
            pruned += len(forest)
        profiles += profiles_n
        print("literal_n", n, "trees", len(forest), "positive_profiles", profiles_n)
    return pruned, profiles

def gamma_half(twice):
    """Return rational multiplier and power of sqrt(pi) in Gamma(twice/2)."""
    assert twice >= 1
    if twice % 2 == 0:
        return Q(factorial(twice // 2 - 1)), 0
    k = twice // 2
    return Q(factorial(2 * k), 4**k * factorial(k)), 1

def gamma_moment_cross_checks():
    checked = 0
    for r in range(1, 15):
        s = 2 * r - 1
        for L in range(25):
            g1, p1 = gamma_half(s)
            g2, p2 = gamma_half(s + L)
            g3, p3 = gamma_half(2 * r + L)
            g4, p4 = gamma_half(2 * r)
            left = g1 / g2, p1 - p2
            right = ((2**L * g3 * factorial(s - 1)) /
                     (g4 * factorial(s + L - 1)), p3 - p4)
            assert left == right, (r, L, left, right)
            if r == 2:
                # Sum the two branch coordinates' moments by binomial expansion.
                num = sum(comb(L, j) * factorial(j) * factorial(L - j)
                          for j in range(L + 1))
                expect, expow = gamma_half(2 + L)
                assert (num * left[0], left[1]) == (2**L * expect, expow)
            checked += 1
    return checked

def main():
    coeffs = coefficient_cross_checks()
    pruned, profiles = literal_cross_checks()
    print("EGF identities:", coeffs)
    print("literal marked projections:", pruned)
    print("exact positive decorated profiles:", profiles)
    print("gamma/Dirichlet rational identities:", gamma_moment_cross_checks())
    print("PASS: exact arithmetic; no floating-point, randomized or SAT checks.")

if __name__ == "__main__":
    main()
