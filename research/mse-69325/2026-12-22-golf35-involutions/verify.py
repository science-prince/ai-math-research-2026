#!/usr/bin/env python3
"""Exact finite replay for necessary arithmetic profiles, not a schedule search."""
from itertools import combinations, combinations_with_replacement, product, permutations
from math import comb
import json

def profiles(f):
    return [(a, b, c) for a, b, c in product(range(8), repeat=3)
            if a+3*b+5*c == f and a+b+c <= 7 and (a+b+c) % 2]

out = {}
for k in range(1, 5):
    r = 8 - 2*k
    ps = []
    for m in range(14, 18):
        f = 35 - 2*m
        if 4*k > m:
            continue
        for rows in combinations_with_replacement(profiles(f), r):
            A = sum(a for a, _, _ in rows)
            B = sum(b for _, b, _ in rows)
            C = sum(c for _, _, c in rows)
            T = 2*A+B
            M = f*(m-4*k)-2*A-3*B
            if not (0 <= M <= f and T <= m and f-M not in (1, 2)):
                continue
            if 3*B+10*C != comb(f,2)-(f-M):
                continue
            ps.append((f, rows, T, M))
    out[k] = ps
assert [[p[0] for p in out[k]] for k in range(1,5)] == [
    [1], [1], [7,5,5,3,3,1], [3,1]]
assert [p for p in out[3] if p[0] == 7] == [(7, ((1,2,0), (2,0,1)), 8, 2)]
print("all retained necessary arithmetic profiles:", json.dumps(out, sort_keys=True))

U = set(range(7))
fives = [set(x) for x in combinations(U, 5)]
triples = [set(x) for x in combinations(U, 3)]
count = 0
for F in fives:
    assert all(len(F & G) >= 3 for G in fives)
    for A in triples:
        for B in triples:
            if A.isdisjoint(B):
                assert len(A & F) >= 2 or len(B & F) >= 2
                count += 1
print("five-set and ordered disjoint triple fixtures:", count)

def compose(a,b):
    return tuple(a[b[i]] for i in range(len(a)))

p=(1,0,3,2); q=(3,2,1,0)
assert compose(p,q) == compose(q,p) == (2,3,0,1)
I=tuple(range(8))
ord4=0
for s in permutations(I):
    s2=compose(s,s)
    if s2 == I or compose(s2,s2) != I:
        continue
    ord4+=1
    assert sum(v==s2[v] for v in I) in (0,4)
print("order-four round permutations checked:", ord4)
for a in range(12):
    if 336 % (2**a) == 0:
        assert 2**a <= 16
    if 6 % (2**a) == 0:
        assert 2**a <= 2

# Check all subgroups reached by the standard dihedral generators on four pairs.
I=tuple(range(4)); a=(1,2,3,0); b=(0,3,2,1); Q={I}
while True:
    Y=Q | {compose(s,t) for s in Q for t in (a,b)}
    if Y==Q:
        break
    Q=Y
assert len(Q)==8
assert sum(v==b[v] for v in I)==2
assert all(v!=compose(a,b)[v] for v in I)
print("quotient D8 generators:",a,b,"size:",len(Q))
