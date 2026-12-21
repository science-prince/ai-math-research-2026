from collections import Counter, deque
from itertools import combinations, product

V = set(range(9))
A, B = range(3, 6), range(6, 9)
totals = Counter()
for k in (1, 2, 3):
    unmatched = tuple(A)[k:] + tuple(B)[k:]
    for ends in product((1, 2), repeat=len(unmatched)):
        F = {v: set() for v in V}
        def edge(a, b):
            F[a].add(b)
            F[b].add(a)
        edge(0, 1)
        edge(0, 2)
        for s in (A, B):
            for a,b in combinations(s, 2):
                edge(a,b)
        for i in range(k):
            edge(3+i,6+i)
        for a,b in zip(unmatched,ends):
            edge(a,b)
        H = {v: V - {v} - F[v] for v in V}
        totals[k,'all'] += 1
        if not all(5 <= len(H[v]) <= 6 for v in V):
            continue
        totals[k,'degree'] += 1
        if any(H[v] <= H[w] or H[w] <= H[v] for v,w in combinations(V,2)):
            continue
        totals[k,'incomparability'] += 1
        if any(all(b in H[a] for a,b in combinations(s,2)) for s in combinations(V,4)):
            continue
        totals[k,'clique'] += 1
        def bip(S):
            col = {}
            for s in S:
                if s in col: continue
                col[s] = 0
                q = deque([s])
                while q:
                    u = q.popleft()
                    for w in H[u] & S:
                        if w not in col:
                            col[w] = 1-col[u]
                            q.append(w)
                        elif col[w] == col[u]:
                            return False
            return True
        if all(bip(H[v]) for v in V):
            totals[k,'bipartite'] += 1
expected = {
    (1,'all'):16, (2,'all'):4, (3,'all'):1,
    (1,'degree'):6, (2,'degree'):2,
    (1,'incomparability'):4, (2,'incomparability'):2,
    (1,'clique'):4,
}
assert dict(totals) == expected, totals
for k in (1,2,3):
    print(k, *(totals[k,field] for field in ('all','degree','incomparability','clique','bipartite')))
print('OK: no normalized completion of a 9-vertex edge link.')
