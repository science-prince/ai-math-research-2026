from collections import deque
from itertools import combinations

V = tuple(range(12))
Fedges = (
    (0,1),(0,2),(0,3),(0,4),(1,2),(1,4),(2,4),(1,8),(2,9),
    (3,5),(3,6),(3,7),(4,7),(5,6),(5,7),(5,10),(6,7),(6,11),
    (8,9),(8,10),(8,11),(9,10),(9,11),(10,11),
)
F = {v:set() for v in V}
for a,b in Fedges:
    F[a].add(b)
    F[b].add(a)
H = {v:set(V)-{v}-F[v] for v in V}
assert all(len(H[v]) == 7 for v in V)
assert not any(all(b in H[a] for a,b in combinations(Q,2))
               for Q in combinations(V,4))
assert all(not (H[a] <= H[b] or H[b] <= H[a]) for a,b in combinations(V,2))

def bip(S):
    col = {}
    for u in sorted(S):
        if u in col:
            continue
        col[u]=0
        todo=deque([u])
        while todo:
            v=todo.popleft()
            for w in H[v] & S:
                if w not in col:
                    col[w]=1-col[v]
                    todo.append(w)
                elif col[w]==col[v]:
                    return False
    return True

def rainbow(v):
    """Exactly seven representatives, one from each color at N_H(v)."""
    groups = [{w} for w in sorted(H[v])]
    pending = tuple(sorted(F[v]))
    def assign(j):
        if j == len(pending):
            return tuple(tuple(sorted(g)) for g in groups)
        u = pending[j]
        for g in groups:
            if g <= F[u]:  # g∪{u} is independent in H
                g.add(u)
                out = assign(j+1)
                if out is not None:
                    return out
                g.remove(u)
        return None
    return assign(0)

for v in V:
    assert bip(H[v])
    cs=rainbow(v)
    assert cs and len(cs)==7
    assert sorted(w for s in cs for w in s)==[w for w in V if w!=v]
    assert all(len(set(s) & H[v])==1 and
               all(b not in H[a] for a,b in combinations(s,2)) for s in cs)
print('OK: 12 vertices, degree 7, K4-free, 12 bipartite neighborhoods,')
print('    no open-neighborhood containment, and 12 rainbow deletion colorings.')
