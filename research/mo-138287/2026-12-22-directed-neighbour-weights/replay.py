#!/usr/bin/env python3
"""Exact exhaustive regression for the graph-word count theorem (standard Python)."""

from fractions import Fraction
from itertools import combinations, product

def observed(vertices, adj, maxlen):
    """Enumerate literal legal words; do not use the proposed count rule."""
    profiles = [set() for _ in range(maxlen + 1)]
    nwords = 0
    h = [0] * len(vertices)
    w = []
    last = [-1] * len(vertices)
    def visit():
        nonlocal nwords
        nwords += 1
        profiles[len(w)].add(tuple(h))
        if len(w) == maxlen:
            return
        for v in vertices:
            L = last[v]
            if L >= 0 and not any(x in adj[v] for x in w[L+1:]):
                continue
            last[v] = len(w); h[v] += 1; w.append(v)
            visit()
            w.pop(); h[v] -= 1; last[v] = L
    visit()
    return profiles, nwords

def histograms(k, n):
    if n == 0:
        if k == 0:
            yield ()
    else:
        for v in range(k + 1):
            for rest in histograms(k - v, n - 1):
                yield (v,) + rest

def feasible(c, adj):
    return all(cv <= 1 + sum(c[u] for u in adj[v]) for v, cv in enumerate(c))

def insert_realize(c, adj):
    assert feasible(c, adj)
    w = []
    have = [0] * len(c)
    for _ in range(sum(c)):
        v = next(v for v, a in enumerate(have)
                 if a < c[v] and a <= sum(have[u] for u in adj[v]))
        used = False
        for i, x in enumerate(w):
            if x == v:
                used = True
            if x in adj[v]:
                if not used:
                    break
                used = False
        else:
            assert not used
            i = len(w)
        w.insert(i, v)
        have[v] += 1
    for i, v in enumerate(w):
        # independently test the literal last-occurrence definition
        previous = [j for j in range(i) if w[j] == v]
        assert not previous or any(w[j] in adj[v] for j in range(previous[-1]+1, i))
    assert tuple(w.count(v) for v in range(len(c))) == c
    return tuple(w)

def graphs(n, directed):
    V = list(range(n))
    edges = [(a,b) for a,b in product(V, repeat=2) if a != b] if directed else list(combinations(V,2))
    for mask in range(1 << len(edges)):
        adj = [set() for _ in V]
        for j, (a,b) in enumerate(edges):
            if mask >> j & 1:
                adj[a].add(b)
                if not directed:
                    adj[b].add(a)
        yield adj

def audit(nlist, directed, maxlen):
    ng = nw = np = nc = 0
    for n in nlist:
        allcounts = [tuple(histograms(k, n)) for k in range(maxlen+1)]
        for adj in graphs(n, directed):
            profiles, nwords = observed(range(n), adj, maxlen)
            ng += 1
            nw += nwords
            for counts, actual in zip(allcounts, profiles):
                expected = {c for c in counts if feasible(c, adj)}
                assert expected == actual, (adj, expected.symmetric_difference(actual))
                for c in expected:
                    insert_realize(c, adj)
                np += len(expected)
                nc += len(counts)
    print(f"directed={directed}: {ng} graphs, {nw} literal legal words, {nc} tested count vectors, {np} constructed profiles")

audit(range(5), False, 8)
audit(range(4), True, 8)

star = [{1,2,3}, {0}, {0}, {0}]
wts = (0,3,5,7)
k = 10
best = max((sum(a*b for a,b in zip(wts, c)), c)
           for c in histograms(k, len(star)) if feasible(c, star))
s = insert_realize(best[1], star)
assert best == (43, (3,0,3,4))
print("star example: optimum", Fraction(best[0], k), "profile", best[1], "word", s)
