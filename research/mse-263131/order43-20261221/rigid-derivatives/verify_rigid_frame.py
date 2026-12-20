#!/usr/bin/env python3
"""Exact audit of the two rigid point links in the published S(3,6,42).

No package, isomorphism solver, or external design data is required. The two
permutations and seven seeds are those in Kiermaier--Krcadinac--Wassermann,
"Steiner 3-designs as extensions", Theorem 2.3 (points relabeled to 0..41).
"""
from collections import Counter, deque
from itertools import combinations, permutations
from math import comb

N = 42


def permutation(cycles):
    perm = list(range(N))
    seen = set()
    for cyc in cycles:
        assert len(cyc) == len(set(cyc)) and not (seen & set(cyc))
        seen.update(cyc)
        for x, y in zip(cyc, cyc[1:] + cyc[:1]):
            perm[x - 1] = y - 1
    assert set(perm) == set(range(N))
    return tuple(perm)


ALPHA = permutation([
    (1, 2, 4), (3, 9, 7), (5, 6, 8), (10, 11, 13), (12, 18, 16),
    (14, 15, 17), (19, 38, 34), (20, 39, 36), (21, 37, 35),
    (22, 42, 32), (23, 40, 31), (24, 41, 33), (28, 30, 29),
])
BETA = permutation([
    (1, 10), (2, 11), (3, 12), (4, 16), (5, 17), (6, 18),
    (7, 13), (8, 14), (9, 15), (19, 23), (20, 24), (21, 22),
    (25, 35), (26, 36), (27, 34), (28, 33), (29, 31), (30, 32),
    (38, 39), (41, 42),
])
SEEDS = [
    (1, 2, 3, 10, 11, 12), (1, 2, 4, 20, 36, 39), (1, 2, 13, 17, 31, 34),
    (1, 10, 19, 22, 25, 30), (1, 11, 20, 21, 29, 34),
    (19, 20, 21, 22, 23, 24), (19, 22, 31, 36, 38, 42),
]


def generated_group():
    identity = tuple(range(N))
    todo = deque([identity])
    visited = {identity}
    while todo:
        g = todo.popleft()
        for s in (ALPHA, BETA):
            t = tuple(s[v] for v in g)
            if t not in visited:
                visited.add(t)
                todo.append(t)
    return visited


def full_design(group):
    out = {
        tuple(sorted(g[x - 1] for x in b))
        for b in SEEDS for g in group
    }
    trip = Counter(t for b in out for t in combinations(b, 3))
    assert len(out) == 574
    assert len(trip) == comb(N, 3) == 11480 and set(trip.values()) == {1}
    return out


def derive(blocks, x):
    pts = {p: i for i, p in enumerate(p for p in range(N) if p != x)}
    out = sorted(tuple(pts[y] for y in b if y != x) for b in blocks if x in b)
    c = Counter(a for b in out for a in combinations(b, 2))
    assert len(out) == 82 and len(set(out)) == 82
    assert len(c) == comb(N-1, 2) == 820 and set(c.values()) == {1}
    return out


def exact_automorphisms(blocks, n):
    """Enumerate all point automorphisms using a four-point generating frame.

    Every distinct pair determines a block. Two distinct intersecting blocks
    determine their unique point of intersection. Recording such intersections
    starting from four points produces all 41 points of each link. Thus all
    automorphisms are tested by the images of those four points; no group
    hypothesis or isomorphism library restricts the candidate images.
    """
    lines = [[-1] * n for _ in range(n)]
    sets = list(map(set, blocks))
    for i, block in enumerate(blocks):
        for x, y in combinations(block, 2):
            assert lines[x][y] < 0
            lines[x][y] = lines[y][x] = i
    assert all(lines[x][y] >= 0 for x, y in combinations(range(n), 2))
    meet = [[-1] * len(blocks) for _ in blocks]
    for i, j in combinations(range(len(blocks)), 2):
        inter = sets[i] & sets[j]
        assert len(inter) <= 1
        if inter:
            meet[i][j] = meet[j][i] = next(iter(inter))

    def closure(frame):
        known = list(frame)
        visited = set(frame)
        instructions = []
        while len(known) < n:
            determined = {lines[a][b]: (a, b) for a, b in combinations(known, 2)}
            newpoints = []
            for i, j in combinations(determined, 2):
                z = meet[i][j]
                if z >= 0 and z not in visited:
                    a, b = determined[i]
                    c, d = determined[j]
                    instructions.append((z, a, b, c, d))
                    visited.add(z)
                    newpoints.append(z)
            if not newpoints:
                return None
            known.extend(newpoints)
        return instructions

    for frame in combinations(range(n), 4):
        plan = closure(frame)
        if plan is not None:
            break
    else:
        raise AssertionError("no four-point frame found")
    assert len(plan) == n - len(frame)
    known = set(frame)
    for z, a, b, c, d in plan:
        assert z not in known and {a, b, c, d} <= known
        assert meet[lines[a][b]][lines[c][d]] == z
        known.add(z)
    assert len(known) == n

    block_set = set(blocks)
    visited = 0
    fully_propagated = 0
    answer = 0
    x1, x2, x3, x4 = frame
    for a0, b0, c0, d0 in permutations(range(n), 4):
        visited += 1
        perm = [-1] * n
        perm[x1], perm[x2], perm[x3], perm[x4] = a0, b0, c0, d0
        taken = (1 << a0) | (1 << b0) | (1 << c0) | (1 << d0)
        for z, a, b, c, d in plan:
            i, j = lines[perm[a]][perm[b]], lines[perm[c]][perm[d]]
            image = meet[i][j]
            if image < 0 or ((taken >> image) & 1):
                break
            perm[z] = image
            taken |= 1 << image
        else:
            fully_propagated += 1
            assert set(perm) == set(range(n))
            if {tuple(sorted(perm[x] for x in b)) for b in blocks} == block_set:
                answer += 1
    assert visited == n * (n-1) * (n-2) * (n-3)
    return answer, frame, (visited, fully_propagated)


def main():
    group = generated_group()
    assert len(group) == 432
    blocks = full_design(group)
    o1 = {g[0] for g in group}
    o19 = {g[18] for g in group}
    assert o1 == set(range(18)) and o19 == set(range(18, 42))
    # Fixed-point group restrictions are injective: all other points are kept.
    print(f"generated group={len(group)}; point-orbits={len(o1)},{len(o19)}; "
          f"blocks={len(blocks)}; exact triples={comb(N, 3)}")
    for x, expected in ((0, 24), (18, 18)):
        derived = derive(blocks, x)
        stab = len({g for g in group if g[x] == x})
        full, frame, stats = exact_automorphisms(derived, N-1)
        assert stab == full == expected
        print(f"point={x+1}; derived blocks={len(derived)}; exact pairs={comb(N-1,2)}; "
              f"subgroup stabilizer={stab}; full derived automorphism count={full}; "
              f"frame={frame}; candidate images={stats[0]}, fully propagated={stats[1]}")
    print("PASS: distinct two derived types, both rigid under lifting.")


if __name__ == "__main__":
    main()

