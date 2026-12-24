#!/usr/bin/env python3
"""Exact finite replay of the reverse STS(19) / Johnson local stage."""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb


def cyc_edges(cycle):
    return frozenset(tuple(sorted((a, b)))
                     for a, b in zip(cycle, cycle[1:] + cycle[:1]))


pts5 = tuple(range(5))
edges5 = frozenset(combinations(pts5, 2))
cycles5 = [cyc_edges((0,) + t) for t in permutations(range(1, 5))
           if t[0] < t[-1]]
assert len(cycles5) == len(set(cycles5)) == 12
complement_pairs = {frozenset((c, edges5 - c)) for c in cycles5}
assert len(complement_pairs) == 6
pair_types = {frozenset(s) for s in combinations(complement_pairs, 2)}
assert len(pair_types) == 15
type_representative = frozenset(
    frozenset((c, edges5 - c))
    for c in (cyc_edges((0, 1, 2, 3, 4)), cyc_edges((0, 1, 3, 4, 2)))
)


def perm_edges(c, p):
    return frozenset(tuple(sorted((p[a], p[b]))) for a, b in c)


images = {
    frozenset(frozenset(perm_edges(c, p) for c in d)
              for d in type_representative)
    for p in permutations(pts5)
}
assert images == pair_types
print("K5_CYCLES=12 COMPLEMENTARY_DECOMPOSITIONS=6 TYPE_ORBIT=15")

fan_counts = Counter()
for fans in product(cycles5, repeat=4):
    if Counter(e for c in fans for e in c) != Counter({e: 2 for e in edges5}):
        continue
    seen = {0}
    for _ in range(4):
        seen |= {j for j, c in enumerate(fans) if any(c & fans[i] for i in seen)}
    for c in fans:
        assert edges5 - c in fans
    fan_counts[len(seen), len(set(fans))] += 1
assert fan_counts == Counter({(4, 4): 360, (2, 2): 36})
assert comb(9, 4) * fan_counts[4, 4] == 45360
print("FAN_TUPLES_CHECKED=20736 COVERING_TUPLES=396 CONNECTED_FANS=360")
print("LABELLED_TWO_COMPONENT_SKELETONS=45360")

V = tuple(range(9))
ES = tuple(combinations(V, 2))
EI = {e: i for i, e in enumerate(ES)}


def tri_edges(t):
    return tuple(EI[e] for e in combinations(t, 2))


def incidence(T):
    return [tuple(i for i, t in enumerate(T) if e in tri_edges(t))
            for e in range(36)]


def dual_components(col, n):
    universe = set(range(n))
    out = []
    while universe:
        seen = {min(universe)}
        for _ in range(n):
            seen |= {j for a, b in col for i, j in ((a, b), (b, a)) if i in seen}
        universe -= seen
        out.append(len(seen))
    return sorted(out)


def normalized_solutions(T, col):
    rows = [(sum(1 << e for e in tri_edges(t)),
             sum(col[e][1] == i for e in tri_edges(t)) % 2)
            for i, t in enumerate(T)]
    L = {}
    for a, b in rows + [(1 << e, 0) for e in range(8)]:
        while a:
            k = a.bit_length() - 1
            if k not in L:
                L[k] = (a, b)
                break
            u, v = L[k]
            a ^= u
            b ^= v
        else:
            assert b == 0
    free = [i for i in range(36) if i not in L]
    for q in range(1 << len(free)):
        x = sum((q >> j & 1) << e for j, e in enumerate(free))
        for k in sorted(L):
            a, b = L[k]
            if (a & x).bit_count() % 2 != b:
                x ^= 1 << k
        assert x & 255 == 0
        assert all((a & x).bit_count() % 2 == b for a, b in rows)
        yield x


def check_lift(T, col, x):
    def rel(e, t):
        return ((x >> e) & 1) ^ (t != col[e][0])

    blocks = {(2 * i, 2 * i + 1, 18) for i in V}
    for t, (a, b, c) in enumerate(T):
        ab, ac, bc = tri_edges((a, b, c))
        u, v = rel(ab, t), rel(ac, t)
        assert u ^ v == rel(bc, t)
        for q in (0, 1):
            blocks.add((2 * a + q, 2 * b + (q ^ u), 2 * c + (q ^ v)))
    assert len(blocks) == 57
    assert Counter(e for t in blocks for e in combinations(t, 2)) == Counter(
        {e: 1 for e in combinations(range(19), 2)}
    )
    tau = lambda i: i ^ 1 if i < 18 else i
    assert blocks == {tuple(sorted(tau(i) for i in t)) for t in blocks}


K5 = frozenset(combinations(range(4, 9), 2))
c0, c1 = cyc_edges((4, 5, 6, 7, 8)), cyc_edges((4, 5, 7, 8, 6))
fans = (c0, K5 - c0, c1, K5 - c1)
T = tuple(sorted(list(combinations(range(4), 3)) +
                 [(a, i, j) for a, c in enumerate(fans) for i, j in c]))
TI = {t: i for i, t in enumerate(T)}
col = incidence(T)
assert len(TI) == len(T) == 24 and all(len(z) == 2 for z in col)
assert dual_components(col, len(T)) == [4, 20]
states = set(normalized_solutions(T, col))
assert len(states) == 64
for x in states:
    check_lift(T, col, x)
print("NORMALIZED_TWO_COMPONENT_LIFTS=64 EXPLICIT_STS_PAIR_CHECKS=10944")

auto = []
for p in permutations(range(4)):
    for q in permutations(range(4, 9)):
        z = p + q
        if {tuple(sorted(z[i] for i in t)) for t in T} == set(T):
            auto.append(z)
assert len(auto) == 8
switch = [sum(1 << j for j, e in enumerate(ES) if i in e) for i in V[1:]]


def canonical_action(x, p):
    y = 0
    for i, (a, b) in enumerate(ES):
        j = EI[tuple(sorted((p[a], p[b])))]
        t = TI[tuple(sorted(p[v] for v in T[col[i][0]]))]
        y |= (((x >> i) & 1) ^ (t != col[j][0])) << j
    for i, m in enumerate(switch):
        if y >> i & 1:
            y ^= m
    return y


orbits = {frozenset(canonical_action(x, p) for p in auto) for x in states}
assert len(orbits) == 8 and all(len(o) == 8 and o <= states for o in orbits)
assert orbits and set().union(*orbits) == states
representatives = sorted(map(min, orbits))
assert representatives == [10501097984, 10501125632, 10501818880, 10501846528,
                           10503195136, 10503222784, 10503916032, 10503943680]
print("UNSIGNED_AUTOMORPHISMS=8 MARKED_ISOMORPHISM_CLASSES=8 EACH_ORBIT_SIZE=8")
print("NORMALIZED_ORBIT_REPRESENTATIVES=" + ",".join(map(str, representatives)))

# Connected quotient witness: two disjoint copies of the affine-plane STS(9).
def pt(a, b):
    return 3 * (a % 3) + b % 3


AA = {tuple(sorted(pt(a + i*x, b + i*y) for i in range(3)))
      for a, b in product(range(3), repeat=2)
      for x, y in ((1, 0), (0, 1), (1, 1), (1, 2))}
p = (0, 1, 3, 2, 4, 7, 6, 8, 5)
BB = {tuple(sorted(p[v] for v in t)) for t in AA}
assert len(AA) == len(BB) == 12 and not (AA & BB)
T1 = tuple(sorted(AA | BB))
col1 = incidence(T1)
assert len(T1) == 24 and all(len(e) == 2 for e in col1)
assert dual_components(col1, len(T1)) == [24]
states1 = set(normalized_solutions(T1, col1))
assert len(states1) == 32
for x in states1:
    check_lift(T1, col1, x)
print("CONNECTED_WITNESS_COMPONENTS=1 NORMALIZED_LIFTS=32 STS_PAIR_CHECKS=5472")
