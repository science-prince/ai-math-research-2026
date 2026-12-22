#!/usr/bin/env python3
"""Independent constructive replay for the Erdős 556 planted-block extension."""
from itertools import combinations, permutations, product
from random import Random

PAIR = list(combinations(range(4), 2))
GREEN = 2
R = Random(55620261222)


def graph(k, colors):
    m = 2*k
    groups = [tuple(range(g*m, (g+1)*m)) for g in range(4)]
    apex = 4*m
    color = [[GREEN] * (apex+1) for _ in range(apex+1)]
    t = [[-1]*4 for _ in range(4)]
    for j, (a,b) in enumerate(PAIR):
        c = colors[j]
        t[a][b] = t[b][a] = c
        A, B = list(groups[a]), list(groups[b])
        R.shuffle(A); R.shuffle(B)
        for i, x in enumerate(A):
            for u, y in enumerate(B):
                bad = (u-i) % m < k-1
                color[x][y] = color[y][x] = (c + R.randint(1,2)) % 3 if bad else c
    for a,b in PAIR:
        c = t[a][b]
        for h,j in ((a,b),(b,a)):
            for x in groups[h]:
                assert sum(color[x][y] != c for y in groups[j]) == k-1
    return color, t, groups, apex


def alternate(C, c, G, A, B, x, y, ell):
    # Complete exact DFS, with target reserved. Parity determines the side each step.
    assert x in G[A]
    assert y in G[A if ell % 2 == 0 else B]
    assert x != y
    pool = (G[A],G[B])
    used = {x,y}
    def walk(u, i):
        if i == ell:
            return [y] if C[u][y] == c else None
        for v in pool[i % 2]:
            if v not in used and C[u][v] == c and (i != ell-1 or C[v][y] == c):
                used.add(v)
                rest = walk(v, i+1)
                used.remove(v)
                if rest is not None:
                    return [v]+rest
        return None
    tail = walk(x, 1)
    assert tail is not None, (A,B,x,y,ell)
    return [x]+tail


def route(C,t,G,p,k):
    m = 2*k
    # Check internal edges first, then a template triangle; order is independent of Lean.
    for a,b in permutations(range(4),2):
        c = t[a][b]
        for x,y in combinations(G[a],2):
            if C[x][y] == c:
                return c, alternate(C,c,G,a,b,x,y,m), 'inner'
    for a,b,h in combinations(range(4),3):
        c = t[a][b]
        if c == t[a][h] == t[b][h]:
            x,y = G[a][0], G[b][-1]
            z = next(z for z in G[h] if C[x][z] == C[y][z] == c)
            return c, alternate(C,c,G,a,b,x,y,m-1)+[z], 'triangle'
    seen = [{t[a][b] for b in range(4) if a != b} for a in range(4)]
    assert all(len(e) == 2 for e in seen)
    missing = [next(iter({0,1,2}-e)) for e in seen]
    assert all(C[x][y] == missing[a] for a,Q in enumerate(G) for x,y in combinations(Q,2))
    for a,Q in enumerate(G):
        if all(C[p][v] == missing[a] for v in Q):
            return missing[a], [p]+list(Q), 'missing_hue'
    ends = [next(x for x in Q if C[p][x] != missing[a]) for a,Q in enumerate(G)]
    for a,b in PAIR:
        x,y = ends[a],ends[b]
        c = t[a][b]
        if c == C[p][x] == C[p][y]:
            return c, [p]+alternate(C,c,G,a,b,x,y,m-1), 'direct'
    for a,b,h,j in permutations(range(4)):
        x,z = ends[a], ends[j]
        c = t[a][b]
        if c == C[p][x] == t[b][h] == t[h][j] == C[p][z]:
            v = next(v for v in G[h] if C[z][v] == c)
            if k == 2:
                u = next(u for u in G[b] if C[v][u] == C[x][u] == c)
                return c,[p,x,u,v,z],'indirect_small'
            u = next(u for u in G[b] if C[v][u] == c)
            return c,[p]+alternate(C,c,G,a,b,x,u,m-3)+[v,z],'indirect'
    raise AssertionError("template trichotomy failed")


def main():
    hits = {x:0 for x in ("inner","triangle","missing_hue","direct","indirect_small","indirect")}
    rows = fixtures = edges = 0
    stronger = 0

    def verify(C, t, G, p, k):
        nonlocal fixtures, edges, stronger
        c,cy,which = route(C,t,G,p,k)
        assert len(cy) == len(set(cy)) == 2*k+1
        assert all(0 <= x <= p for x in cy)
        assert all(C[x][y] == C[y][x] == c for x,y in zip(cy,cy[1:]+cy[:1]))
        hits[which] += 1
        fixtures += 1
        edges += len(cy)
        if 2*(k-1) > k:
            stronger += 1

    admissible = genuine3 = 0
    profile_counts = {"direct":0,"indirect":0}
    for k in (2,3,4,5,9,12):
        for colors in product(range(3),repeat=6):
            C,t,G,p = graph(k,colors)
            rows += 24*k
            seen = [{t[a][b] for b in range(4) if a != b} for a in range(4)]
            tri = any(t[a][b] == t[a][c] == t[b][c] for a,b,c in combinations(range(4),3))
            if not tri and max(map(len,seen)) < 3:
                assert all(len(e)==2 for e in seen)
                missing = [next(iter({0,1,2}-e)) for e in seen]
                if k==2:
                    admissible += 1
                    genuine3 += len(set(colors))==3
                    if len(set(colors))==3:
                        assert sorted(colors.count(c) for c in range(3)) == [1,1,4]
                for a,Q in enumerate(G):
                    for x,y in combinations(Q,2):
                        C[x][y] = C[y][x] = missing[a]
                for labs in product(*map(sorted,seen)):
                    for a,Q in enumerate(G):
                        for v in Q:
                            C[p][v] = C[v][p] = labs[a]
                        C[p][Q[0]] = C[Q[0]][p] = missing[a]
                    verify(C,t,G,p,k)
                    if k==2:
                        kind=route(C,t,G,p,k)[2]
                        assert kind in ('direct','indirect_small')
                        profile_counts['direct' if kind=='direct' else 'indirect']+=1
                for a,Q in enumerate(G):
                    for v in Q:
                        C[p][v] = C[v][p] = missing[a]
                verify(C,t,G,p,k)
            else:
                # No palette-compatible restriction on any within-block or apex colour.
                for Q in G:
                    for v in Q:
                        C[p][v] = C[v][p] = R.randrange(3)
                verify(C,t,G,p,k)
            for Q in G:
                for x,y in combinations(Q,2):
                    C[x][y] = C[y][x] = R.randrange(3)
            verify(C,t,G,p,k)
            for Q in G:
                for x,y in combinations(Q,2):
                    C[x][y] = C[y][x] = 0
            verify(C,t,G,p,k)
    assert (admissible,genuine3)==(72,18)
    print(f"template profiles={admissible}, genuinely_three_color={genuine3}; marks: {profile_counts}")
    assert all(hits.values())
    # Local half-defect obstruction, NOT a counterexample to the four-block theorem at d=k.
    for k in range(2,101):
        p = [i//k for i in range(2*k)]
        E = [(i,j) for i in range(2*k) for j in range(2*k) if p[i] == p[j]]
        assert all(sum(i==u for u,v in E) == k for i in (0,k))
        assert all(p[i] == p[j] for i,j in E) and p[0] != p[k]
    print(f"fixtures={fixtures}, stricter-than-previous-uniform-defects={stronger}, "
          f"cross_rows={rows}, monochromatic_cycle_edges={edges}")
    print("routes:", hits)
    print("local half-defect obstruction verified for each k=2..100")


if __name__ == "__main__":
    main()
