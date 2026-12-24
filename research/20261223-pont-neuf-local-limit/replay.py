"""Exact, independent coefficient/threshold replays. No floating-point test."""
from collections import Counter
from functools import lru_cache
from math import comb

N = 160
EXPLICIT = 24


def primitive_counts(limit):
    # Part-size coin recurrence, with an explicit split at the maximum r.
    max_without_r = [0] * (limit + 3)
    max_without_r[0] = 1
    rank = [0] * (limit + 1)
    rank[2] = rank[3] = 1
    for r in range(2, limit + 3):
        new = max_without_r[:]
        for total in range(r, len(new)):
            new[total] += new[total - r]
        if r >= 4:
            for d in range(r, limit + 1):
                if (d - r) % 2 == 0:
                    rank[d] += new[d + 2 - r]
        max_without_r = new
    return rank


def exhaustive_primitive(d):
    # Direct descending-part enumeration, using no part-size coefficient table.
    def count(rest, hi):
        if rest == 0:
            return 1
        return sum(count(rest - x, x) for x in range(2, min(hi, rest) + 1))
    return sum(count(d + 2 - r, r) for r in range(4, d + 1)
               if (d - r) % 2 == 0)


def euler_via_derivative(a):
    # From q*B'(q)= B(q)*sum_{m,j>=1} m*a[m]*q^(j*m).
    divisor = [0] * len(a)
    for m, am in enumerate(a):
        if am:
            for j in range(m, len(a), m):
                divisor[j] += m * am
    c = [1]
    for n in range(1, len(a)):
        q, r = divmod(sum(divisor[j] * c[n - j] for j in range(1, n + 1)), n)
        assert r == 0
        c.append(q)
    return c


def euler_via_blocks(a):
    # Binomial coefficients count the distributions among a[m] independent colors.
    c = [1] + [0] * (len(a) - 1)
    for m, am in enumerate(a):
        if am:
            coeff = [comb(am + k - 1, k) for k in range((len(a) - 1) // m + 1)]
            c = [sum(c[n - m * k] * coeff[k] for k in range(n // m + 1))
                 for n in range(len(a))]
    return c


def direct_colored_monomials(w, n):
    # Unique nondecreasing color-index words; a repeated index is a power.
    def walk(rest, idx, parts):
        if rest == 0:
            yield tuple(parts)
        for i in range(idx, len(w)):
            if w[i] > rest:
                break
            parts.append(i)
            yield from walk(rest - w[i], i, parts)
            parts.pop()
    yield from walk(n, 0, [])


def above_max_numerator(c, a, n, d):
    # Direct signed factor (1-q^((d+1)*m)) per color, using block binomial.
    answer = c[: n + 1]
    for m, am in enumerate(a[:n + 1]):
        step = (d + 1) * m
        if am and step <= n:
            answer = [
                sum(((-1) ** j) * comb(am, j) * answer[k - step * j]
                    for j in range(min(am, k // step) + 1))
                for k in range(n + 1)
            ]
    return answer[n]


def main():
    a = primitive_counts(N)
    for d in range(4, 32):
        assert a[d] == exhaustive_primitive(d)
    c = euler_via_derivative(a)
    assert c == euler_via_blocks(a)
    w = [m for m in range(2, EXPLICIT + 1) for _ in range(a[m])]

    def coeff(n):
        return c[n] if n >= 0 else 0

    sample_count = edge_count = cap_count = shift_count = 0
    for n in range(EXPLICIT + 1):
        moments = [[0, 0] for _ in range(7)]
        hist = Counter()
        joint = Counter()
        sample_n = 0
        for mon in direct_colored_monomials(w, n):
            sample_n += 1
            e = Counter(mon)
            hist[max(e.values(), default=0)] += 1
            # Slots 0 and 1 are reserved weights 2 and 3.
            for u, v in ((1, 1), (3, 1), (2, 3), (0, 5), (4, 0), (0, 0)):
                joint[(u, v)] += e[0] >= u and e[1] >= v
            for r, z in enumerate(moments, 1):
                R = sum(k >= r for k in e.values())
                z[0] += R
                z[1] += R * (R - 1)
        assert sample_n == c[n]
        sample_count += sample_n
        for r, (first, second) in enumerate(moments, 1):
            assert first == sum(a[m] * coeff(n - r*m) for m in range(2, n + 1))
            assert second == sum(
                a[m] * (a[d] - int(m == d)) * coeff(n - r*(m + d))
                for m in range(2, n + 1) for d in range(2, n + 1))
            edge_count += 2
        for d in range(8):
            assert sum(v for k, v in hist.items() if k <= d) == above_max_numerator(c, a, n, d)
            cap_count += 1
        for u, v in ((1, 1), (3, 1), (2, 3), (0, 5), (4, 0), (0, 0)):
            assert joint[(u, v)] == coeff(n - 2*u - 3*v)
            shift_count += 1
    print(f"Primitive color ranks: 28 direct partition checks (degrees 4..31).")
    print(f"Euler coefficients: {N + 1} exact derivative-vs-binomial matches.")
    print(f"Explicit colored monomials: {sample_count} across degrees 0..{EXPLICIT}.")
    print(f"Integer checks: {edge_count} repeat factorial moments, {cap_count} maximum caps, "
          f"{shift_count} two-generator shifts.")
    print("Sample (degree, primitive colors, monomials):",
          [(m, a[m], c[m]) for m in (4, 8, 12, 16, 24, 40, 80, 160)])


if __name__ == "__main__":
    main()
