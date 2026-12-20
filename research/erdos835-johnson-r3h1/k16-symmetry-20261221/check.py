from itertools import combinations
from math import isqrt

K, N, COLORS = 16, 32, 17

def primes(n):
    return [q for q in range(2, n + 1)
            if all(q % d for d in range(2, isqrt(q) + 1))]

def fixed_subsets(q, r, f, s):
    return [j for j in range(r + 1) if 0 <= s - q*j <= f]

def residual_types():
    for q in primes(N):
        for r in range(1, N//q + 1):
            f = N - q*r
            J = fixed_subsets(q, r, f, K - 1)
            if len(J) > 1:
                continue  # Invariant stars demand incompatible color cycle types.
            if q > COLORS:
                assert r == 1 and 0 < K - f < q
                continue  # A contiguous segment and all fixed points give adjacent translates.
            if not J:
                assert (q, r, f) == (2, 16, 0)
                yield (q, r, f, tuple(range(8)))  # Complement argument caps moved pairs at 7.
                continue
            color_cycles = r - J[0]
            fixed_colors = COLORS - q*color_cycles
            residual = fixed_subsets(q, r, f, K - 2)
            if q % 2 and fixed_colors and any((r - j) % 2 for j in residual):
                continue  # A fixed color gives an invariant matching; odd q-orbits pair.
            yield (q, r, f, (color_cycles,))

expected = [(2, 15, 2, (8,)), (2, 16, 0, tuple(range(8))),
            (3, 10, 2, (5,)), (5, 6, 2, (3,)),
            (7, 4, 4, (2,)), (17, 1, 15, (1,))]
assert list(residual_types()) == expected
print("Prime-order point types: (prime, point cycles, fixed points, possible color cycle counts)")
for row in residual_types():
    print(row)

# Local certificate for the not-excluded order-17 case. No claim beyond 1 and 2 moving points.
raw = [[[1,2],[3,5],[4,9],[6,12],[7,14],[8,16],[10,13],[11,15]],[[1,3],[2,6],[4,12],[5,10],[7,13],[8,11],[9,16],[14,15]],[[1,4],[2,7],[3,9],[5,14],[6,16],[8,12],[10,11],[13,15]],[[1,6],[2,9],[3,11],[4,8],[5,7],[10,16],[12,15],[13,14]],[[1,8],[2,4],[3,14],[5,9],[6,15],[7,10],[11,16],[12,13]],[[1,13],[2,5],[3,10],[4,15],[6,14],[7,8],[9,11],[12,16]],[[1,14],[2,11],[3,6],[4,10],[5,12],[7,9],[8,13],[15,16]],[[1,12],[2,16],[3,15],[4,14],[5,13],[6,8],[7,11],[9,10]],[[1,5],[2,12],[3,4],[6,9],[7,16],[8,14],[10,15],[11,13]],[[1,7],[2,15],[3,12],[4,11],[5,6],[8,10],[9,14],[13,16]],[[1,9],[2,13],[3,8],[4,7],[5,15],[6,10],[11,12],[14,16]],[[1,10],[2,3],[4,6],[5,16],[7,12],[8,15],[9,13],[11,14]],[[1,11],[2,14],[3,16],[4,13],[5,8],[6,7],[9,15],[10,12]],[[1,15],[2,10],[3,7],[4,16],[5,11],[6,13],[8,9],[12,14]],[[1,16],[2,8],[3,13],[4,5],[6,11],[7,15],[9,12],[10,14]]]
P = 17
V = set(range(1, P))
M = [set(tuple(e) for e in row) for row in raw]
assert len(M) == 15
assert set.union(*M) == set(combinations(sorted(V), 2))
for row in M:
    assert len(row) == 8 and set(a for e in row for a in e) == V
    assert {min(b-a, P-b+a) for a,b in row} == set(range(1, 9))
L = {}
for a,b in combinations(range(P), 2):
    vals = []
    for row in M:
        C = [t for t in range(P)
             if tuple(sorted(((a-t)%P, (b-t)%P))) in row]
        assert len(C) == 1 and C[0] not in {a,b}
        vals.append(C[0])
    assert len(set(vals)) == 15
    L[a,b] = vals
rainbow = 1  # When base star is the full fixed point set, the colors are all moving labels.
for i in range(15):
    for a in range(P):
        assert {a} | {L[tuple(sorted((a,b)))][i] for b in range(P) if b != a} == set(range(P))
        rainbow += 1
partial = 0
for u,v in combinations(range(15), 2):
    for labels in L.values():
        assert labels[u] != labels[v]
        partial += 1
assert 256 == rainbow and 14280 == partial
print("Local construction:", P+len(M)*len(L), "blocks,", rainbow,
      "rainbow stars,", partial, "two-completion checks")
