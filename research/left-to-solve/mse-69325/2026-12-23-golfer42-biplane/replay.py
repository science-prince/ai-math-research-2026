#!/usr/bin/env python3
"""Exact replay of finite consequences of the paper reduction. Python >=3.9; standard library only."""
from collections import Counter
from itertools import combinations, permutations
from math import comb, isqrt

def inverse(p):
    return tuple(p.index(i) for i in range(len(p)))

def shape(p):
    rem = set(range(len(p)))
    out = []
    while rem:
        i, n = min(rem), 0
        while i in rem:
            rem.remove(i)
            i = p[i]
            n += 1
        out.append(n)
    return tuple(sorted(out))

def factor(p):
    return frozenset(tuple(sorted((a, b))) for a,b in enumerate(p))

def arc(p):
    return frozenset(enumerate(p))

def compatible(x,y):
    # Separately count the two orientations of common edges.
    # x = (signed-forward arc set, signed-backward arc set).
    return len(x[0] & y[0]) == 1 and len(x[0] & y[1]) == 1

def visit_root(root, tab):
    nbr = [id for id in tab if compatible(tab[root], tab[id])]
    n = len(nbr)
    rows = [sum(1 << j for j in range(i+1,n) if compatible(tab[p],tab[nbr[j]]))
            for i,p in enumerate(nbr)]
    count = [0] * (n+1)
    best = []
    def go(rem,path):
        nonlocal best
        count[len(path)] += 1
        if len(path) > len(best):
            best = path
        while rem:
            bit = rem & -rem
            rem ^= bit
            i = bit.bit_length()-1
            go(rem & rows[i], path+[i])
    go((1 << n)-1,[])
    witness = [root] + [nbr[i] for i in best]
    assert all(compatible(tab[p],tab[q]) for p,q in combinations(witness,2))
    return count[:len(best)+1], witness

EXPECTED = {
    7: (570, {(7,): [1,70,266,98,14], (3,4): [1,72,264,72,12]}),
    8: (4494, {(8,): [1,616,24400,77232,20672,320],
              (3,5): [1,615,24630,79680,21690,384],
              (4,4): [1,624,25392,84096,23296,320]})
}
def census(m):
    roots = {}
    tab = {}
    facs = set()
    for p in permutations(range(m)):
        s = shape(p)
        if s[0] < 3:
            continue
        inv = inverse(p)
        if p > inv:
            continue
        tab[p] = (arc(p),arc(inv))
        fac = factor(p)
        assert len(fac) == m
        # Arc orientation is a genuine well-defined representative, but if a
        # 2-factor has multiple cycles, other orientation-pairs can share fac.
        facs.add(fac)
        roots.setdefault(s,p)
    exp_n, exp_counts = EXPECTED[m]
    assert len(tab) == exp_n and set(roots) == set(exp_counts)
    peak = 0
    for s,root in sorted(roots.items()):
        count,witness = visit_root(root,tab)
        assert count == exp_counts[s]
        peak = max(peak,len(witness))
        print("m", m, "root", ''.join(map(str,root)), "cycle type", s,
              "neighbors", count[1], "rooted clique profile", count,
              "max witness", [''.join(map(str,p)) for p in witness])
    assert peak < comb(m-1,2)
    print("m",m,"inverse pairs",len(tab),"distinct underlying 2-factors",
          len(facs),"maximum clique",peak,"needed",comb(m-1,2))

def schedule(q):
    players = range((q-1)*q)
    seen = Counter()
    for t in range(q):
        groups = [[] for a in range(q)]
        for p in players:
            a,b = divmod(p,q)
            groups[(b+t*a)%q].append(p)
        assert all(len(g)==q-1 for g in groups)
        assert sorted(p for g in groups for p in g) == list(players)
        for g in groups:
            seen.update(combinations(g,2))
    assert all(seen[p,q0] == int(p//q != q0//q) for p,q0 in combinations(players,2))
    assert len(seen) == q*q*comb(q-1,2)
    print("field schedule", (q-1)*q, "players /",q,"rounds /",
          q,"groups of",q-1,"/ distinct encountered pairs",len(seen))

def det_bareiss(matrix):
    a = [row[:] for row in matrix]
    n = len(a)
    prev = 1
    for k in range(n-1):
        pivot = a[k][k]
        assert pivot != 0 # Leading principal minors here are positive.
        for i in range(k+1,n):
            for j in range(k+1,n):
                z = pivot*a[i][j] - a[i][k]*a[k][j]
                q, r = divmod(z,prev)
                assert r == 0
                a[i][j] = q
            a[i][k] = 0
        prev = pivot
    return a[-1][-1]

def determinant_check(m):
    edges = list(combinations(range(1,m),2))
    cols = [tuple(int(a==v)-int(b==v) for v in range(1,m)) for a,b in edges]
    gram = [[int(i==j) + sum(a*b for a,b in zip(x,y)) for j,y in enumerate(cols)]
            for i,x in enumerate(cols)]
    det = det_bareiss(gram)
    assert det == m**(m-2)
    d = len(edges)
    square_needed,rem = divmod(m**d,det)
    assert rem == 0 and square_needed == m**((m-2)*(m-3)//2)
    if m == 8:
        h = isqrt(square_needed)
        assert h*h < square_needed < (h+1)**2
        print("m=8 triangle Gram determinant",det,"square needed",square_needed,
              "bounded between squares of",h,"and",h+1)

def mod9_check():
    roots = [(x,y,z) for x in range(9) for y in range(9) for z in range(9)
             if (z*z - 6*x*x - 2*y*y)%9 == 0]
    assert len(roots) == 27 and all(x%3==y%3==z%3==0 for x,y,z in roots)
    print("mod 9 descent: 729 triples tested, all 27 solutions divisible by 3")

if __name__ == "__main__":
    census(7)
    census(8)
    schedule(7)
    for m in (5,6,7,8,9,10):
        determinant_check(m)
    mod9_check()
    print("ALL EXACT CHECKS PASSED")
