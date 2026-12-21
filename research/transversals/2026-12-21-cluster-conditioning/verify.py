#!/usr/bin/env python3
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod


def pair_edges(d, h):
    return {((s, t), (1 - s, (t + r) % d))
            for s in range(2) for t in range(d) for r in range(h)}


def clique_template_fixture():
    d, h, m = 256, 63, 5
    edges = pair_edges(d, h)
    assert len(edges) == 2 * d * h
    for pos in range(2):
        assert set(Counter(e[pos] for e in edges).values()) == {h}
    tau = lambda v: (v[0], (v[1] + 1) % d)
    flip = lambda v: (1 - v[0], v[1])
    assert {(tau(u), tau(v)) for u, v in edges} == edges
    assert {(flip(u), flip(v)) for u, v in edges} == edges
    assert (m - 1) * h + 4 == d
    possible = list(combinations(range(m), 2))
    matching_numbers = Counter()
    for size in range(m // 2 + 1):
        for selected in combinations(possible, size):
            if len({u for edge in selected for u in edge}) == 2 * size:
                matching_numbers[size] += 1
    a = Q(len(edges), (2 * d)**2)
    matching_sum = sum(c * (-a)**r for r, c in matching_numbers.items())
    assert dict(matching_numbers) == {0: 1, 1: 10, 2: 15}
    assert a == Q(63, 512) and a > Q(1, 12)
    assert matching_sum == -Q(881, 262144)
    assert Q(4 * m, 2 * d) == Q(5, 128) <= Q(23, 24) * Q(1, 24)
    for k in (5, 6, 17):
        H = [set((i + r) % k for r in (-2, -1, 1, 2)) for i in range(k)]
        assert all(len(H[i]) == 4 and i not in H[i] and (i+1) % k in H[i]
                   for i in range(k))
        assert 1 in H[0] and 2 in H[0] and 2 in H[1]
    print("Large fixture: exact interface", a, "with degree", d,
          "and negative singleton matching sum", matching_sum)


def check_scaled_uniform_marginals():
    d, h, m = 4, 1, 5
    s = 2*d
    labels = list(product(range(2), range(d)))
    pair = pair_edges(d, h)
    counts = [Counter() for _ in range(m)]
    pairs = list(combinations(range(m), 2))
    valid = 0
    for picks in product(labels, repeat=m):
        if any((picks[i], picks[j]) in pair for i, j in pairs):
            continue
        valid += 1
        for i, v in enumerate(picks):
            counts[i][v] += 1
    assert valid >= 2*d**m
    assert all(len(c) == s and set(c.values()) == {valid // s} for c in counts)
    print("Scaled K5: enumerated", s**m, "choices;", valid,
          "valid; exact per-label marginal", Q(1, s))


def check_small(brutal_asymmetry):
    d, m, k = 2, 3, 3
    s = 2*d
    n = m*k
    clusters = [tuple(range(c*m, (c+1)*m)) for c in range(k)]
    E = set()
    def key(i, u, j, v):
        return (i, u, j, v) if i < j else (j, v, i, u)
    def edge(i, u, j, v):
        E.add(key(i, u, j, v))
    def conflict(i, u, j, v):
        return key(i, u, j, v) in E
    for c, (i, j, l) in enumerate(clusters):
        for u in range(s):
            if not brutal_asymmetry or (c,u) not in {(0,0),(1,0)}:
                edge(i, u, j, u ^ 2)
            edge(j, u, l, u ^ 2)
    for c in range(k):
        edge(clusters[c][-1], 0, clusters[(c+1)%k][0], 0)
    deg = Counter(t for i,u,j,v in E for t in ((i,u),(j,v)))
    assert max(deg.values()) == d

    def valid(*, parts):
        for t in product(range(s), repeat=len(parts)):
            if all(not conflict(parts[i], t[i], parts[j], t[j])
                   for i,j in combinations(range(len(parts)),2)):
                yield t
    options = [list(valid(parts=C)) for C in clusters]
    N_C = [len(L) for L in options]
    assert all(a >= 2*d**m for a in N_C)
    theta_exact = {}
    for C,L in zip(clusters, options):
        for r,i in enumerate(C):
            t = Q(s * max(Counter(w[r] for w in L).values()), len(L))
            short = tuple(j for j in C if j != i)
            n_short = sum(1 for _ in valid(parts=short))
            assert 1 <= t <= Q(s * n_short, len(L))
            theta_exact[i] = t
    assert (any(t > 1 for t in theta_exact.values()) == brutal_asymmetry)

    def cross_bad(c, a, b, y):
        return any(conflict(i,u,j,v) for i,u in zip(clusters[c],a)
                   for j,v in zip(clusters[b],y))
    exact_q = [[Q(0) for _ in clusters] for _ in clusters]
    q_upper = [[Q(0) for _ in clusters] for _ in clusters]
    for c,b in combinations(range(k), 2):
        num = sum(cross_bad(c,a,b,y) for a in options[c] for y in options[b])
        q = Q(num, N_C[c]*N_C[b])
        upper = sum(theta_exact[i]*theta_exact[j] / s**2
                    for i,u,j,v in E if i in clusters[c] and j in clusters[b])
        assert 0 < q <= upper
        exact_q[c][b] = exact_q[b][c] = q
        q_upper[c][b] = q_upper[b][c] = upper

    x = Q(4,5)
    assert all(sum(row) <= x*(1-x) for row in q_upper)
    cluster_total = sum(all(not cross_bad(c, tt[c], b, tt[b])
                            for c,b in combinations(range(k), 2))
                        for tt in product(*options))
    direct_total = sum(1 for _ in valid(parts=tuple(range(n))))
    assert cluster_total == direct_total >= x**(k-1) * prod(N_C)
    print("Small fixture asymmetric =", brutal_asymmetry, "; internally valid", N_C,
          "; exact maximum outward probability sum", max(map(sum, exact_q)),
          "; full count", direct_total)


if __name__ == "__main__":
    a = Q(55, 224)
    assert (Q(3, 2) - 6*a)*(4*(1-a))**2 == Q(85683, 351232) < Q(1, 4)
    clique_template_fixture()
    check_scaled_uniform_marginals()
    check_small(False)
    check_small(True)
