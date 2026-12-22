"""Exact independent counts. This does not attempt numerical asymptotics."""
from math import comb

NMAX = 2048

def by_largest(nmax):
    """Unrestricted multiplicity coin DP, then peel off one largest part."""
    coeff = [1] + [0] * nmax
    buckets = [[0] * (nmax + 1) for _ in range(2)]
    tied = [0] * (nmax + 1)
    small = [[0] * (nmax + 1) for _ in range(2)]
    for largest in range(2, nmax + 1):
        for w in range(largest, nmax + 1):
            coeff[w] += coeff[w - largest]
        for w in range(largest, nmax + 1):
            count = coeff[w - largest]
            buckets[largest & 1][w] += count
            if largest <= 3:
                small[largest & 1][w] += count
        for w in range(2 * largest, nmax + 1):
            tied[w] += coeff[w - 2 * largest]
    return buckets, coeff, tied, small

def by_conjugate(nmax):
    """Independent count: peel two equal largest rows, track length parity."""
    coeff = [[1] + [0] * nmax, [0] * (nmax + 1)]
    buckets = [[0] * (nmax + 1) for _ in range(2)]
    restricted = [[0] * (nmax + 1) for _ in range(2)]
    for row in range(1, nmax + 1):
        for w in range(row, nmax + 1):
            for p in range(2):
                coeff[p][w] += coeff[1-p][w - row]
        for w in range(2 * row, nmax + 1):
            for p in range(2):
                residual = w - 2 * row
                count = coeff[p][residual]
                buckets[p][w] += count
                if row >= 2:  # At least two legs for the final selected parity.
                    # Remove residual lists of length zero or one.
                    count -= int(p == 0 and residual == 0)
                    count -= int(p == 1 and 1 <= residual <= row)
                    restricted[p][w] += count
    return buckets, restricted

def avoid(nmax, forbidden):
    coeff = [1] + [0] * nmax
    for j in range(2, nmax + 1):
        if j != forbidden:
            for w in range(j, nmax + 1):
                coeff[w] += coeff[w - j]
    return coeff

def descending(w, hi):
    if w == 0:
        yield ()
    else:
        for j in range(min(hi, w), 1, -1):
            for p in descending(w-j, j):
                yield (j,) + p

def conjugate(p):
    return tuple(sum(k >= j for k in p) for j in range(1, p[0]+1))

def bump(p):
    y = list(p[1:])
    y.remove(3)
    y.append(2)
    return (p[0]+1,) + tuple(sorted(y, reverse=True))

def unbump(p):
    y = list(p[1:])
    y.remove(2)
    y.append(3)
    return (p[0]-1,) + tuple(sorted(y, reverse=True))

def factors(coeff, top):
    """Convolution with generalized binomial coefficients."""
    h = [1] + [0] * top
    for d, colors in enumerate(coeff[1:top+1], start=1):
        if not colors:
            continue
        old = h
        h = old.copy()
        for j in range(1, top // d + 1):
            c = comb(colors+j-1, j)
            for n in range(j*d, top+1):
                h[n] += c * old[n-j*d]
    return h

def via_log_derivative(coeff, top):
    """Independent formal differential recurrence."""
    divisor_sum = [0] * (top+1)
    for d, colors in enumerate(coeff[1:top+1], start=1):
        for k in range(d, top+1, d):
            divisor_sum[k] += d * colors
    result = [1]
    for n in range(1, top+1):
        value = sum(divisor_sum[k]*result[n-k] for k in range(1, n+1))
        assert value % n == 0
        result.append(value // n)
    return result

def main():
    largest, p2, ties, small = by_largest(NMAX)
    transposed, restricted = by_conjugate(NMAX)
    no_two, no_three = avoid(NMAX, 2), avoid(NMAX, 3)
    assert all(largest[p][n] == transposed[p][n]
               for n in range(2, NMAX+1) for p in range(2))
    for n in range(2, NMAX+1):
        assert largest[0][n] + largest[1][n] == p2[n]
        assert abs(largest[0][n]-largest[1][n]) <= (
            ties[n] + small[0][n] + small[1][n] + no_two[n] + no_three[n])
        assert no_two[n] == p2[n] - p2[n-2]
        if n >= 3:
            assert no_three[n] == p2[n] - p2[n-3]
    partitions_checked = pairs_checked = 0
    for n in range(2, 47):
        vals = list(descending(n, n))
        partitions_checked += len(vals)
        assert len(vals) == len(set(vals)) == p2[n]
        assert sum(p[0] % 2 == 0 for p in vals) == largest[0][n]
        assert sum(len(p)>1 and p[0] == p[1] for p in vals) == ties[n]
        even = {p for p in vals if p[0] >= 4 and p[0]%2 == 0 and 3 in p}
        odd = {p for p in vals if p[0] >= 5 and p[0]%2 == 1 and 2 in p
               and (len(p) == 1 or p[0] > p[1])}
        images = {bump(p) for p in even}
        assert len(images) == len(even) and images == odd
        assert all(unbump(bump(p)) == p for p in even)
        assert all(bump(unbump(p)) == p for p in odd)
        pairs_checked += len(even)
        for p in vals:
            q = conjugate(p)
            assert sum(q) == n and q[0] == len(p) and len(q) == p[0]
            assert conjugate(q) == p
            assert len(q) >= 2 and q[0] == q[1]
    # Largest part = k+2; 4 <= max <= d iff k>=2 and u=d-k>=2.
    # In particular remove the single one-part partition, which has u=0.
    colors = [0, 0, 1, 1] + [largest[d%2][d+2]-small[d%2][d+2]-1
                              for d in range(4, NMAX-1)]
    assert all(colors[d] == restricted[d%2][d+2]
               for d in range(4, NMAX-1))
    assert largest[0][6] == 3 and colors[4] == 1
    a = factors(colors, 220)
    assert a == via_log_derivative(colors, 220)
    known = [1, 0, 1, 1, 3, 4, 9, 14, 27, 44, 80, 132, 232]
    assert all(a[d] <= k for d,k in enumerate(known))
    for r in range(2, 10002):
        fill_b = r % 2
        fill_a = (r-3*fill_b)//2
        assert 0 <= fill_a and 2*fill_a+3*fill_b == r
    print(f"two exact parity DPs agree: {2*(NMAX-1)} (total, parity) cells; "
          f"total <= {NMAX}")
    print(f"explicit Young transpose: {partitions_checked} no-one partitions; "
          f"matching and inverse on {pairs_checked} matched pairs, total <= 46")
    print("finite unmatched-count/parity inequalities: all totals 2..2048")
    print("restricted non-vacuum counts matched: 2043 degrees 4..2046")
    print("degree-4 warning: raw parity count=3 vs known primitive dim=2; "
          "selected non-vacuum family count=1")
    print("Euler product and logarithmic-derivative coefficient replay: degrees 0..220")
    print("non-unit degree filler: first 10000 gaps")
    print("known degree-0..12 dimensions respected; NOT a recomputation of knot dimensions")
    print("d:     b_d (restricted construction count)          exact subalgebra coeff")
    for d in (4, 6, 12, 13, 20, 50, 100, 200):
        print(f"{d:3}:   {colors[d]:>16}          {a[d]}")
    print("No asymptotic claim is inferred from finite checks.")

if __name__ == "__main__":
    main()
