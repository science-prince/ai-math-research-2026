#!/usr/bin/env python3
"""Independent exact finite replay for the Steiner-45 symmetry obstructions."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb

N = 11
POINTS = tuple(range(2 * N))
SHIFTS = tuple((k, e) for k in range(N) for e in (1, -1))
W = {
    (0,1,16),(0,2,16),(0,3,12),(0,3,16),(0,4,12),
    (0,4,16),(0,4,18),(0,5,12),(0,5,13),(0,5,18),
    (0,12,13),(0,12,14),(0,12,15),(0,12,17),(0,13,14),
    (0,13,15),(0,13,17),(0,14,15),(0,14,17),(0,15,17),
    (11,12,14),(11,12,15),(11,12,16),(11,13,16),(11,13,17),
}
W_NUMERIC = {2096, 2088, 2562, 2084, 2306, 2082, 2184, 2178, 2308,
    2180, 6148, 10248, 18448, 67648, 6152, 10256, 34880, 6160,
    18496, 10304, 22528, 38912, 71680, 75776, 141312}
DIC_BASE = (
    (0,1,2,17),(0,1,3,9),(0,1,4,18),(0,1,5,7),(0,1,6,15),
    (0,1,8,19),(0,1,11,12),(0,1,13,14),(0,1,20,21),(0,2,4,20),
    (0,2,11,15),(0,2,12,14),(0,2,13,16),(0,2,19,21),(0,3,6,18),
    (0,3,7,19),(0,3,12,20),(0,3,13,21),(0,4,14,19),(0,4,17,21),
    (0,5,11,17),(0,5,13,18),(0,5,16,21),
)

CYCLIC_BASE = (
    (0,1,2,7),(0,1,3,18),(0,1,4,20),(0,1,5,19),(0,1,8,21),
    (0,1,9,13),(0,1,11,15),(0,1,12,17),(0,1,14,16),(0,2,4,16),
    (0,2,5,12),(0,2,6,21),(0,2,8,13),(0,2,11,18),(0,3,6,12),
    (0,3,7,17),(0,3,11,14),(0,5,13,18),
)

def move(pt, k, e, swap=False):
    row, j = divmod(pt, N)
    return N * (row ^ swap) + (k + e*j) % N

def image(xs, k, e, swap=False):
    return tuple(sorted(move(x, k, e, swap) for x in xs))

@lru_cache(None)
def orbit(xs):
    return {image(xs, k, e) for k, e in SHIFTS}

def key(xs):
    return min(orbit(xs))

def bitkey(xs):
    return min(sum(1 << x for x in ys) for ys in orbit(xs))

def blocked(t):
    (s,a),(r,b),(q,c) = map(lambda v: divmod(v, N), t)
    def mid(x,y,z):
        return (x+y-2*z) % N == 0
    if s == q:
        return mid(a,b,c) or mid(a,c,b) or mid(b,c,a)
    if s == r:
        return a == c or b == c or mid(a,b,c)
    return a == b or a == c or mid(b,c,a)

# All four-variable bit relations by brute force, independent of Lean's implementation.
profiles = Counter()
for bits in product(range(2), repeat=4):
    hits = sum(bits[i] == bits[k] != bits[j] for i,j,k in combinations(range(4),3))
    assert not hits % 2
    profiles[hits] += 1
assert comb(11,3) == 165
print(f'Klein: 16 quartet bit patterns checked; alternating hits {dict(sorted(profiles.items()))}; 165 target triple orbits')

# Direct development of forced blocks and per-triple uniqueness.
forced = {
    tuple(sorted((N*side+(j-d)%N, N*side+j, N*side+(j+d)%N, N*(1-side)+j)))
    for side,j,d in product(range(2),range(N),range(1,6))
}
forced_count = Counter(t for b in forced for t in combinations(b,3))
assert len(forced) == 110 and len(forced_count) == 440 and set(forced_count.values()) == {1}
all_t = set(combinations(POINTS, 3))
assert all(blocked(t) == (t in forced_count) for t in all_t)
assert all(orbit(b) <= forced for b in forced)
print('Shores: 110 forced blocks, 440 distinct forced triples, analytic exclusion checked against every one of 1540 triples')

# Verify all 7315 quadruples, not only the Lean normalized shards.
available = all_t - set(forced_count)
rows = sorted({key(t) for t in available})
assert len(rows) == 50 and W <= set(rows) and len(W) == 25
assert {bitkey(t) for t in W} == W_NUMERIC
idx = {t:i for i,t in enumerate(rows)}
hit_mask = sum(1 << idx[t] for t in W)
assert hit_mask == 0x3f2962f76a840
q_orbits = set()
opts = []
hist = Counter()
for b in combinations(POINTS,4):
    ff = list(combinations(b,3))
    if any(t in forced_count for t in ff):
        continue
    hit = len(W & {key(t) for t in ff})
    assert not hit % 2, b
    rep = key(b)
    if rep in q_orbits:
        continue
    q_orbits.add(rep)
    development = Counter(t for bb in orbit(b) for t in combinations(bb,3))
    if set(development.values()) != {1}:
        continue
    col = {key(t) for t in development}
    assert col == {key(t) for t in ff}
    opts.append(sum(1 << idx[t] for t in col))
    hist[hit] += 1
assert len(opts) == 125 and hist == {0:26, 2:88, 4:11}
print(f'Shores: {len(rows)} residual triple orbits, {len(q_orbits)} candidate quartet orbits, {len(opts)} internally exact quartet orbits')
print(f'Parity: W={hit_mask:#x}, |W|={len(W)}, intersection distribution {dict(sorted(hist.items()))}; impossibility by odd XOR')

# Independent exact-cover computation, unused by the parity argument.
ops_per_row = [tuple(sorted({m for m in opts if m & (1 << j)})) for j in range(len(rows))]
@lru_cache(None)
def solve(res):
    if not res:
        return True
    covers = [
        [m for m in ops_per_row[i] if m & res == m]
        for i in range(len(rows)) if res & 1 << i
    ]
    return any(solve(res ^ m) for m in min(covers, key=len))
assert not solve((1 << len(rows))-1)
print(f'Independent exact cover: infeasible, {solve.cache_info().misses} residual masks visited')

# Affirmative weaker quotient results must not be read as designs on 45 points.
def verify_regular_quotient(base, flip_sign, count, name):
    development = {
        image(b, k, flip_sign if swap else 1, swap)
        for b in base for k, swap in product(range(N), (False, True))
    }
    tris = Counter(t for b in development for t in combinations(b,3))
    assert len(base) == count and len(development) == 385
    assert set(tris) == all_t and set(tris.values()) == {1}
    print(f'{name} branch: verified {count} base quadruples for a 385-block SQS(22); no lift asserted')

verify_regular_quotient(DIC_BASE, -1, 23, 'Dic11')
verify_regular_quotient(CYCLIC_BASE, 1, 18, 'C44')
