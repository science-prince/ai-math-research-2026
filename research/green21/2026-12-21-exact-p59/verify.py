#!/usr/bin/env python3
"""Exact finite Green21 H1 witness. Python standard library only."""
from pathlib import Path
from itertools import product
from collections import Counter
from math import isqrt
from sys import argv

p = 59
co = (1, 16, 55)
assert p > 9 and all(p % d for d in range(2, isqrt(p)+1))
assert co[0] == 1 and all(0 < a < p for a in co)
sub = [sum(a for i,a in enumerate(co) if mask >> i & 1) % p
       for mask in range(1, 8)]
assert sub == [1,16,17,55,56,12,13]
heights = {t: sum(a*t%p for a in co) for t in range(1,p)}
assert min(heights.values()) == heights[12] == 38

# Use the original congruence directly; repetitions are included.
solutions = [(x,y,z) for x,y,z in product(range(1,p), repeat=3)
             if (x + 16*y + 55*z) % p == 0]
assert len(solutions) == 3306
supports = {tuple(sorted(set(xyz))) for xyz in solutions}
assert all(2 <= len(e) <= 3 for e in supports)
assert Counter(map(len,supports)) == {2:174, 3:3132}
assert all((15*x + 4*y)%p == z for x,y,z in solutions)

def census(edges):
    # All nonempty edge-free sets can be dilated to contain 1:
    # multiplication by a nonzero scalar is a permutation of the
    # field and carries every forbidden support to a forbidden support.
    banned = [[] for _ in range(p)]
    for e in edges:
        banned[max(e)].append(sum(1 << v for v in e[:-1]))
    states = [(1 << 1, 1)]
    layers = [1]
    witness = (1,)
    while states:
        state1 = []
        for mask, head in states:
            for v in range(head+1,p):
                if not any(mask & e == e for e in banned[v]):
                    state1.append((mask | 1 << v, v))
        layers.append(len(state1))
        if not state1:
            break
        witness = tuple(v for v in range(1,p) if state1[0][0] >> v & 1)
        states = state1
    return layers, witness

all_counts, all_witness = census(supports)
assert all_counts == [1,51,996,8416,28205,30912,8421,436,0]
assert len(all_witness) == 8
assert not any(set(e) <= set(all_witness) for e in supports)
print(f"p={p}, coefficients={co}, minimum positive height={min(heights.values())}")
print("Exact all-distinct-or-repeated independence number 8; anchored layers:",all_counts)
print("First anchored 8-set:",all_witness)
print("The all-coordinate coloring number is at least 58/8 rounded up = 8.")
colors = Path(__file__).with_name("color-eight.txt")
if colors.exists():
    classes = [list(map(int,line.split())) for line in colors.read_text().splitlines()]
    assert len(classes) == 8 and sorted(x for c in classes for x in c) == list(range(1,p))
    assert all(not any(set(e) <= set(c) for e in supports) for c in classes)
    print("Exact all-coordinate coloring number 8: explicit eight-class witness verified.")

if "--distinct" in argv:
    d_counts, d_witness = census({e for e in supports if len(e) == 3})
    assert d_counts == [1,57,1434,18878,129130,430407,640857,386200,82656,4955,55,0]
    assert len(d_witness) == 11
    print("Exact distinct-coordinates-only independence number 11; anchored layers:",d_counts)
