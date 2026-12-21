#!/usr/bin/env python3
"""Independent finite replay. Does not certify the symbolic theorem."""
from fractions import Fraction
from itertools import combinations
from math import comb
from random import Random


def perfect(cols, allowed):
    """Exact saturating matching by repeated augmenting paths."""
    cols = tuple(sorted((c & allowed for c in cols), key=int.bit_count))
    owner = [-1] * allowed.bit_length()
    seen = 0

    def aug(ix):
        nonlocal seen
        pending = cols[ix] & ~seen
        while pending:
            b = pending & -pending
            row = b.bit_length() - 1
            seen |= b
            if owner[row] < 0 or aug(owner[row]):
                owner[row] = ix
                return True
            pending &= ~seen
        return False

    for ix in range(len(cols)):
        seen = 0
        if not aug(ix):
            return False
    return True


def loads(cols, mask):
    """Exact count of pair witnesses, by trying each possible exception pair."""
    out = []
    pairs = [(1 << a) | (1 << b) for a, b in combinations(range(len(cols) + 1), 2)]
    for j in range(len(cols)):
        others = cols[:j] + cols[j + 1:]
        out.append(sum(perfect(others, mask ^ pair) for pair in pairs))
    return out


def record(cols, counts):
    m = len(cols)
    r = m + 1
    mask = (1 << r) - 1
    d = sum(r - x.bit_count() for x in cols)
    assert not perfect(cols, mask)
    assert m + 1 <= d <= 2 * m
    w = loads(cols, mask)
    if d < 2 * m:
        assert any(x == 0 and k == comb(r, 2) for x, k in zip(cols, w))
        counts[0] += 1
    else:
        assert sum(w) >= m
        counts[1] += 1
        # Independently check the pointwise accounting when no
        # sampled shadow stem is excluded. For 1+ exclusions, the
        # baseline term is at most D, regardless of the witnesses.
        theta = Fraction(1, m + 1)
        assert d + theta * sum(w) >= 2*m + m*theta


def check_matrix():
    # Up to row/column placement of empty slot, all q=1 boards with
    # M=5 and at most 2M zeros. Covers all concentrated/mixed zero shapes.
    counts = [0, 0]
    m = 5
    mask = (1 << (m + 1)) - 1
    for k in range(m):
        for cells in combinations(range((m + 1) * (m - 1)), k):
            c = [0] + [mask] * (m - 1)
            for cell in cells:
                j, i = divmod(cell, m + 1)
                c[j + 1] ^= 1 << i
            record(c, counts)
    print("exhaustive M=5 empty-column boards modulo column placement:",
          f"low={counts[0]}, tight={counts[1]}")
    # Larger graphs and all tight Hall mechanisms. Use fixed seed.
    rng = Random(10200241)
    counts = [0, 0]
    for m in range(5, 15):
        r = m + 1
        mask = (1 << r) - 1
        for _ in range(80):
            board = [0] + [mask] * (m - 1)
            k = rng.randrange(m)
            for cell in rng.sample(range(r * (m - 1)), k):
                j, i = divmod(cell, r)
                board[j + 1] ^= 1 << i
            rng.shuffle(board)
            record(board, counts)
        for a, b in combinations(range(r), 2):
            inactive = (1 << a) | (1 << b)
            record([mask ^ inactive] * m, counts)
        for a in range(r):
            row = 1 << a
            record([row, row]+[mask]*(m-2), counts)
            record([0]+[mask ^ row]*(m-1), counts)
        for a, b in combinations(range(r), 2):
            record([0, (1 << a) | (1 << b)]+[mask]*(m-2), counts)
    print("seeded and adversarial M=5..14 boards:", f"low={counts[0]}, tight={counts[1]}")


def check_shadow():
    rng = Random(10200024)
    checked = 0
    for n in range(5, 13):
        for p in range(2, min(n, 6)):
            ground = tuple(combinations(range(n), p))
            for _ in range(10):
                subset = rng.sample(ground, rng.randrange(len(ground) + 1))
                shadow = {x[:j] + x[j + 1:] for x in subset for j in range(p)}
                delta, h = (Fraction(len(subset), len(ground)),
                            Fraction(len(shadow), comb(n, p - 1)))
                assert h**p >= delta**(p - 1)
                for m in (5, 41, 300):
                    assert m**(p - 1) * h**p >= min(1, m*delta)**p
                checked += 1
    print(f"normalized shadow/low-hole charge exact fraction checks: {checked} families")


def gate(r, m, n):
    p = r - 1
    outside = n - m - 1
    if outside < m * p:
        return False
    t = Fraction(p, outside - p + 1)
    return m * t <= 1 and m * ((m - 1) * t / 2)**p >= ((m - 1) * Fraction(1, m) + t)**p


def check_benchmark():
    m, r, n = 41, 5, 224
    p = r - 1
    outside = n - m - 1
    theta = Fraction(p, outside - p + 1)
    assert r*m < n and 2*n < (3*r - 1)*(m - 1)
    assert outside > m*p
    assert m*theta == Fraction(164, 179) < 1
    assert gate(r, m, n)
    assert 820**4 * 41 > 1831**4
    clique = comb(r*m-1, r)
    star = lambda v: comb(v, r) - comb(v-m+1, r)
    assert star(n-1) < clique < star(n)
    assert 2*comb(outside, p) + comb(outside, p-1) == comb(n-m+1, r) - comb(outside, r)
    admitted = [x for x in range(r*m+1, ((3*r-1)*(m-1)-1)//2+1) if gate(r,m,x)]
    assert admitted == list(range(admitted[0], admitted[-1]+1))
    print(f"strict r={r}, M={m}, n={n} gate: M theta={m*theta}, {820**4*41} > {1831**4}")
    print(f"clique={clique}; star at n=223: {star(223)}; star at n=224: {star(224)}")
    print(f"cover <= {m+1} gate at r={r}, M={m} within H2: n={admitted[0]}..{admitted[-1]}")
    crosses = 0
    for m in range(41, 301):
        n = r*m+1
        while comb(n, r)-comb(n-m+1, r) < comb(r*m-1, r):
            n += 1
        assert 2*n < (3*r-1)*(m-1) and gate(r,m,n)
        crosses += 1
    print(f"rank-five crossover points satisfying the conditional gate: {crosses}/260")


if __name__ == "__main__":
    check_benchmark()
    check_matrix()
    check_shadow()
