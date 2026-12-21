#!/usr/bin/env python3
"""Independent literal graph audit; no precomputed Lean bit masks are used."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb

V = tuple(range(5))
pairs = tuple(combinations(V, 2))


def motifs(E):
    def edge(i, j):
        return (min(i, j), max(i, j)) in E

    h = len(E)
    d = [sum(edge(i, j) for j in V if i != j) for i in V]
    M = sum(len(set(e + f)) == 4 for e, f in combinations(sorted(E), 2))
    Wset = tuple((i, j, k) for i in V for j, k in pairs
                 if i not in (j, k) and edge(i, j) and edge(i, k))
    W = len(Wset)
    L = sum(edge(i, j) and edge(j, k) and edge(k, t)
            for i, j, k, t in permutations(V, 4)) // 2
    S = sum(comb(x, 3) for x in d if x >= 3)
    J = sum(tuple(t for t in V if t not in (i, j, k)) in E for i, j, k in Wset)
    T = sum(edge(i, j) and edge(i, k) and edge(j, k)
            for i, j, k in combinations(V, 3))
    I4 = sum(all(i in e for e in E) for i in V)
    I5 = int(h == 0)
    Q = 25 * I5 - I4
    R3 = 60 - 66*h + 72*M - 36*L + 50*W - 56*J - 28*S
    return h, W, T, R3 - 3*Q, tuple(sorted(d, reverse=True))


def audit():
    positive = Counter()
    tested = Counter()
    for mask in range(1 << len(pairs)):
        E = {e for k, e in enumerate(pairs) if (mask >> k) & 1}
        h, W, T, diff, degrees = motifs(E)
        tested[T > 0] += 1
        assert diff <= 18 * T, (E, T, diff)
        if T > 0 and diff == 18*T:
            assert (h, W, T, degrees) == (4, 5, 1, (3, 2, 2, 1, 0)), E
        if diff > 0:
            positive[diff, degrees] += 1
    assert tested == Counter({False: 388, True: 636})
    assert positive == Counter({
        (12, (2, 2, 2, 0, 0)): 10,
        (18, (3, 2, 2, 1, 0)): 60,
        (2, (3, 3, 2, 2, 0)): 30,
    })
    print('Pointwise: 1024 masks, 388 triangle-free; sharp repaired bound.')
    print('Positive defect x 3 (motif, masks): triangle+2 isolates: 12, 10; '
          'paw+isolate: 18, 60; diamond+isolate: 2, 30.')


def fixture(d):
    m = 2*d
    # One triangle among labels 0,1,2 using the zero vertex of each.
    # All other edges form K_{d,d} between the first d vertices of labels 3,4.
    def edge(i,j,u,v):
        return (j < 3 and u == v == 0) or (i == 3 and j == 4 and u < d and v < d)
    A5 = A4 = 0
    for x in product(range(m), repeat=5):
        E = {e for e in pairs if edge(*e, x[e[0]], x[e[1]])}
        A5 += not E
        A4 += sum(all(i in e for e in E) for i in V)
    assert A4 % m == 0
    A4 //= m
    b2, b3 = 3*(m*m-1), m**3-3*m+2
    c1, c2 = 2*m, m*m-d*d
    assert (A4,A5) == (b2*c2+b3*c1, b3*c2)
    # Three terms A_ij r_ik r_jk: p_ij=1/m^2 and both r=1/d on the single tri edge.
    CL = 3 * Fraction(1, m*m*d*d)
    ET = Fraction(1, m**3)
    assert CL / ET == Fraction(6,d)
    assert 25*A5 > 2*d*A4
    print(f'd={d}: A4={A4}, A5={A5}, C_L/E[T]={CL/ET}, ratio strict.')


if __name__ == '__main__':
    audit()
    fixture(3)
    fixture(4)
