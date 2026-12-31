#!/usr/bin/env python3
"""Independent exact dart and load-count audit. Python 3, standard library."""
from collections import Counter
from itertools import combinations_with_replacement, permutations
from math import comb, gcd

def divs(n):
    return [d for d in range(1, n+1) if n % d == 0]

def mu(n):
    r = 1
    for p in range(2, n+1):
        if n % p == 0:
            n //= p
            r = -r
            if n % p == 0:
                return 0
    return r

def closed(M, residue):
    z = 0
    for d in divs(M):
        k = M // d
        c = sum(t * mu(d // t) for t in divs(gcd(d, residue)))
        z += c * comb((3*k-1)//2, k)
    assert z % M == 0
    return z // M

def count_dp(M):
    dp = [[0]*M for _ in range(M+1)]
    dp[0][0] = 1
    for v in range(M//2+1):
        for i in range(1, M+1):  # Ascending allows any multiplicity.
            for r in range(M):
                dp[i][(r+v) % M] += dp[i-1][r]
    return dp[M]

for M in (1,3,5,7,9):
    m = M//2
    admissible = {z for z in combinations_with_replacement(range(m+1),M) if sum(z) % M == 0}
    recovered = set()
    mults = Counter()
    for pi in permutations(range(M)):
        ds = tuple((j-pi[j]) % M for j in range(M))
        if max(ds) <= m:
            z = tuple(sorted(ds))
            recovered.add(z)
            mults[z] += 1
    assert recovered == admissible
    assert len(recovered) == closed(M,0)
    print(f"Hall finite audit M={M} all_permutations={sum(1 for _ in permutations(range(M)))} admissible={len(recovered)} supported_permutations={sum(mults.values())}")

for M in range(1,42,2):
    counts = count_dp(M)
    assert counts == [closed(M,r) for r in range(M)]
    assert sum(counts) == comb(M+M//2, M)
    assert all(counts[0] > k for k in counts[1:])
    if M in (1,3,5,7,9,15,25,41):
        print(f"load-count M={M} zero={counts[0]} all={sum(counts)} min={min(counts)} max_nonzero={max(counts[1:], default=0)}")
print("load-count all residue classes audited for 21 odd M in 1..41")

def dart_counts(M, edges, label):
    return Counter((label[y]-label[x])%M for a,b in edges for x,y in ((a,b),(b,a)))

def path(n):
    return tuple((i,i+1) for i in range(n))

def lift(M, U, b, modules, q):
    n = len(modules[0][0])
    N = 2*n+1
    L = N*M
    m = M//2
    assert len(modules) == M and len(U) == m and len(b) == m+1
    for T,x in modules:
        assert len(T) == n and len(set(x)) == n+1 and x[0] == 0
        assert dart_counts(N, T, x) == Counter(range(1,N))
    assert dart_counts(M, U, b) == Counter(range(1,M))
    def root_permutation(j):
        step = j*pow(m,-1,M)%M
        if step >= 3*q:
            return j
        return (m*(3*(step//3)+(step+2)%3))%M
    p = [root_permutation(j) for j in range(M)]
    assert len(set(p)) == M
    loc = [b.index((j-p[j])%M) for j in range(M)]
    assert Counter(b[v] for v in loc) == Counter({0:M-3*q, 1:q, m:2*q})
    edges = list(U)
    labels = [N*v for v in b]
    graph = [[] for _ in range(m+1+M*n)]
    exhaustive_fibre = [set() for _ in range(N)]
    for j,(E,x) in enumerate(modules):
        X = [loc[j]] + list(range(len(labels),len(labels)+n))
        inc = [[] for _ in range(n+1)]
        for a,h in E:
            inc[a].append(h)
            inc[h].append(a)
        depth = {0:0}
        seen = [0]
        for u in seen:
            for v in inc[u]:
                if v not in depth:
                    depth[v] = depth[u]+1
                    seen.append(v)
        assert len(seen) == n+1
        labels += [(x[w]+N*(1 if depth[w]%2 else 2)*j)%L for w in range(1,n+1)]
        local_edges = [(X[a], X[h]) for a,h in E]
        edges.extend(local_edges)
        for a,b in local_edges:
            for u,v in ((a,b),(b,a)):
                s = (labels[v]-labels[u])%L
                assert s//N not in exhaustive_fibre[s%N]
                exhaustive_fibre[s%N].add(s//N)
    assert all(z == set(range(M)) for z in exhaustive_fibre[1:])
    assert not exhaustive_fibre[0]
    assert len(set(labels)) == len(labels) and all(0 <= z < L for z in labels)
    assert len(labels) == 1+len(edges) == (L+1)//2
    for a,b in edges:
        graph[a].append(b)
        graph[b].append(a)
    reached = {0}
    order = [0]
    for u in order:
        for v in graph[u]:
            if v not in reached:
                reached.add(v)
                order.append(v)
    assert len(reached) == len(labels)
    assert dart_counts(L, edges, labels) == Counter(range(1,L))
    print(f"rho audit N={N} M={M} gcd={gcd(N,M)} q={q} modules={len(set(modules))} output_v={len(labels)} darts={L-1} max_degree={max(map(len,graph))} root_loaded_locations={len(set(loc))}")
    print(f"routing N={N} M={M} pi={p}")
    print(f"edge-list label check N={N} M={M}: " + ",".join(f"{labels[a]}-{labels[b]}" for a,b in edges))

P = ((2,3),(1,3),(1,4),(0,4))
Q = ((2,3),(2,4),(1,4),(0,4))
assert sorted(Counter(v for edge in P for v in edge).values()) != sorted(Counter(v for edge in Q for v in edge).values())
for F in (P,Q):
    assert all(a<=2<b for a,b in F) and {b-a for a,b in F}==set(range(1,5))
    assert {(a,b) for a,b in F if a==0} == {(0,4)}
lift(9,path(4),(0,4,1,3,2),tuple((P if j%2==0 else Q, tuple(range(5))) for j in range(9)),2)
T=((0,1),(0,2),(0,3),(1,4),(2,5),(2,6),(6,7))
x=(0,2,14,12,8,4,6,10)
lift(15,path(7),(0,7,1,6,2,5,3,4),((T,x),)*15,4)

R=((0,1),(0,2),(2,3),(0,4),(4,5),(1,6),(6,7))
z=(0,2,5,4,7,1,6,3)
assert (2*0+1*1)%3 == 1
assert dart_counts(15,R,z)==Counter(range(1,15))
print("out-of-zero-sum class: skeleton edge 01, loads 2,1, length-two modules, direct graceful output",z)

E=((0,1),(1,2),(0,3),(3,4),(0,5),(5,6),(0,7))
z=(0,1,5,2,14,10,4,7)
assert dart_counts(15,E,z)==Counter(range(1,15))
projected = [tuple(z[i]%5 for i in I) for I in ((0,1,2),(0,3,4),(0,5,6))]
edgeP=path(2)
assert all(len(set(v)) < 3 or dart_counts(5,edgeP,v) != Counter(range(1,5)) for v in projected)
print("nonreverse certificate: all projections fail",projected)
