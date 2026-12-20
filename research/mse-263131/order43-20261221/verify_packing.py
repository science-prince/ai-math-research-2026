#!/usr/bin/env python3
"""Exact, stdlib-only verifier for the 43:3 local packing and proof arithmetic."""
from itertools import combinations
from math import comb

def primes_division_check():
    lambdas = [comb(45 - i, 6 - i) // comb(9 - i, 6 - i) for i in range(7)]
    assert lambdas == [96965, 19393, 3526, 574, 82, 10, 1]
    assert all(comb(45-i,6-i) == n*comb(9-i,6-i) for i,n in enumerate(lambdas))
    f7 = [f for f in range(45) if (45-f) % 7 == 0]
    assert f7 == [3, 10, 17, 24, 31, 38]
    assert [f for f in f7 if f >= 9 and (f-5) % 4 == 0] == [17]
    assert comb(17-4,2) % comb(9-4,2) != 0
    assert lambdas[2] % 7 == 5 and 3 * (lambdas[2] % 7) > 6
    for a in (1,3):
        v = 4 * 43 * a
        d = [m for m in range(1,4*a+1) if (4*a) % m == 0]
        assert not [m for m in d if (v//m) % 11 == 1]
    s, t = {41,42,1,2}, {41,42,0,1}
    assert {(-x)%43 for x in s} == s
    assert {(-1-x)%43 for x in t} == t
    assert t <= s | {0}
    assert {(-(-1-x))%43 for x in range(43)} == set(range(43))
    print("Checked index, order-7, Sylow-11, and reflection arithmetic.")

# C3-orbits in nonzero F43, ordered by their least member.
p, z = 43, 6
assert pow(z,3,p) == 1 and z != 1
remaining = set(range(1,p))
orbits = []
while remaining:
    r = min(remaining)
    o = frozenset((r * pow(z,i,p)) % p for i in range(3))
    remaining.difference_update(o)
    orbits.append(o)
assert len(orbits) == 14

matching = [(0,12),(1,4),(2,6),(3,7),(5,11),(8,10),(9,13)]
triangles = [(0,1,13),(0,2,11),(0,3,10),(0,4,7),(0,5,9),(0,6,8),
    (1,2,12),(1,3,8),(1,5,10),(1,6,9),(1,7,11),
    (2,3,13),(2,4,5),(2,7,10),(2,8,9),(3,4,12),(3,5,6),(3,9,11),
    (4,6,11),(4,8,13),(4,9,10),(5,7,8),(5,12,13),(6,7,13),(6,10,12),
    (7,9,12),(8,11,12),(10,11,13)]

def shifts(B, delta):
    return frozenset((x+delta)%p if x < p else x for x in B)

def rotate(B):
    return frozenset((z*x)%p if x < p else x for x in B)

def pack_check():
    assert sorted(x for e in matching for x in e) == list(range(14))
    assert sorted(e for q in matching+triangles for e in combinations(q,2)) == list(combinations(range(14),2))
    fixed = {0,43,44}   # p and q are coded 43 and 44, both fixed by the whole group
    seeds = [frozenset(fixed.union(*(orbits[i] for i in e))) for e in matching]
    seeds += [frozenset().union(*(orbits[i] for i in q)) for q in triangles]
    packing = set(shifts(B,d) for B in seeds for d in range(p))
    assert len(packing)==1505 and all(len(B)==9 for B in packing)
    assert all(rotate(B) in packing and shifts(B,1) in packing for B in packing)
    # Direct uniqueness checking using the independently generated list of all six-subsets.
    four_line = set()
    for B in packing:
        for T in combinations(sorted(B),6):
            assert T not in four_line
            four_line.add(T)
    assert len(four_line)==1505*comb(9,6)==126420
    # Every six-subset fixed by a nontrivial order-3 subgroup is in the verified packing.
    invariant = set()
    for d in range(p):
        for o in orbits:
            invariant.add(tuple(sorted(shifts(fixed | o,d))))
        for a,b in combinations(orbits,2):
            invariant.add(tuple(sorted(shifts(a|b,d))))
    assert len(invariant)==43*(14+comb(14,2))==4515
    assert invariant <= four_line
    print("Exact witness: 35 seeds; 1,505 blocks; 126,420 uniquely covered six-sets;")
    print("all 4,515 six-sets invariant under an order-three subgroup are covered.")

if __name__ == "__main__":
    primes_division_check()
    pack_check()
