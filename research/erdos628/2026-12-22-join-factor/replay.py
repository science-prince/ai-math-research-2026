#!/usr/bin/env python3
"""Exact, dependency-free cross-checks for the Erdős 628 join-factor stage."""
from functools import lru_cache
from itertools import combinations


def pairs(n):
    return tuple(combinations(range(n), 2))


def graph_list(n):
    ed = pairs(n)
    return [frozenset(e for i, e in enumerate(ed) if mask >> i & 1)
            for mask in range(1 << len(ed))]


def joined(n, e, m, f):
    return frozenset((*e, *((x+n, y+n) for x, y in f),
                      *((x, y+n) for x in range(n) for y in range(m))))


def all_chi(n, edges):
    """Literal independent-set partition DP, with no use of join additivity."""
    masks = [0]*n
    for x, y in edges:
        masks[x] |= 1 << y
        masks[y] |= 1 << x
    independent = [True]*(1 << n)
    ans = [0]*(1 << n)
    for mask in range(1, 1 << n):
        bit = mask & -mask
        v = bit.bit_length()-1
        tail = mask ^ bit
        independent[mask] = independent[tail] and not (masks[v] & tail)
        if independent[mask]:
            ans[mask] = 1
            continue
        best = n+1
        sub = tail
        while True:
            if independent[sub | bit]:
                best = min(best, 1+ans[tail ^ sub])
            if sub == 0:
                break
            sub = (sub-1) & tail
        ans[mask] = best
    return ans


def split_profile(colors):
    full = len(colors)-1
    return { (a,b) for mask,x in enumerate(colors) for a in range(x+1)
            for b in range(colors[mask ^ full]+1) }


def replay_joins():
    fixtures = [(n,e,all_chi(n,e)) for n in range(5) for e in graph_list(n)]
    jf = ic = tc = 0
    for n,e,ce in fixtures:
        old = split_profile(ce)
        for m,f,cf in fixtures:
            cj = all_chi(n+m, joined(n,e,m,f))
            new = split_profile(cj)
            left = (1 << n)-1
            for mask,chi in enumerate(cj):
                assert chi == ce[mask & left]+cf[mask >> n]
                ic += 1
            for a,b in old:
                for r in range(cf[-1]+1):
                    assert (a+r,b+cf[-1]-r) in new
                    tc += 1
            jf += 1
    print(f'join_pairs={jf} induced_palettes={ic} transported_pairs={tc}')


def replay_arithmetic():
    checked = steps = wide = 0
    for a in range(3,41):
        for b in range(a,74):
            k = a+b-1
            for d in range(k-2):
                h = k-d
                lo = max(2,a-d)
                assert 2 <= lo <= a and lo < h
                for p in range(lo,min(a,h-1)+1):
                    t = h-p+1
                    assert p <= a and 2 <= t <= b
                    assert (a-p)+(b-t) == d
                    steps += 1
                if h >= 2*a+2:
                    t = h-a+1
                    assert a+3 <= t <= b and t < h <= 2*t+1
                    assert (a-a)+(b-t) == d
                    wide += 1
                checked += 1
    print(f'arithmetic_profiles={checked} bootstrap_steps={steps} wide_swapped_ranges={wide}')


def get_small_coloring(n, edges, q, omit=()):
    allowed = set(range(n))-set(omit)
    adj = {i: set() for i in allowed}
    for x,y in edges:
        if x in allowed and y in allowed:
            adj[x].add(y); adj[y].add(x)
    c = {}
    def dfs(avail):
        if not avail:
            return c.copy()
        x = max(avail, key=lambda z: (len({c[y] for y in adj[z] if y in c}),
                                     len(adj[z]), -z))
        forbidden = {c[y] for y in adj[x] if y in c}
        hi = min(q-1, 1+max(c.values(), default=-1))
        for color in range(hi+1):
            if color not in forbidden:
                c[x] = color
                out = dfs(avail-{x})
                if out is not None:
                    return out
                del c[x]
        return None
    return dfs(allowed)


def check_coloring(n, edges, q, c, omit=()):
    assert c.keys() == (set(range(n))-set(omit))
    assert all(0 <= v < q for v in c.values())
    assert all(c[x] != c[y] for x,y in edges if x in c and y in c)


def replay_hajos_fixture():
    cycle = frozenset({(0,1),(1,2),(2,3),(3,4),(0,4)})
    H = frozenset((*cycle, *(tuple(sorted((x,y+5))) for a,b in cycle
                               for x,y in ((a,b),(b,a))),
                    *((5+i,10) for i in range(5))))
    assert all_chi(11,H)[-1] == 4
    assert all_chi(5,cycle)[-1] == 3
    edge = (0,1)
    base = joined(16,joined(11,H,5,cycle),5,cycle)
    base_minus = base-{edge}
    def bcolor(mode):
        c, shift = {}, 0
        for pos, n, E, h in ((0,11,H,4),(11,5,cycle,3),(16,5,cycle,3)):
            drop = (mode-pos,) if isinstance(mode,int) and pos <= mode < pos+n else ()
            drop_edge = mode == 'edge' and pos == 0
            local_k = h - bool(drop or drop_edge)
            local = get_small_coloring(n, E-{edge} if drop_edge else E, local_k, drop)
            assert local is not None
            c.update({pos+x: shift+val for x,val in local.items()})
            shift += local_k
        return c, shift
    bc, bk = bcolor('edge')
    assert bk == 9
    check_coloring(21,base_minus,9,bc)
    assert bc[0] == bc[1]
    for u in range(21):
        c,k = bcolor(u)
        assert k == 9
        check_coloring(21,base,9,c,(u,))
    def vertex(side,x):
        return 0 if x == 0 else 20*side+x
    N = 41
    E = frozenset({tuple(sorted((vertex(s,x),vertex(s,y)))) for s in (0,1)
                   for x,y in base_minus} | {(1,21)})
    def two_colors(delete):
        if delete is None:
            types = (None,'edge')
        elif delete == 0:
            types = (0,0)
        elif delete <= 20:
            types = (delete,'edge')
        else:
            types = ('edge',delete-20)
        L,kL = bcolor(types[0]); R,kR = bcolor(types[1])
        old,new = (R[1],(L[1]+1)%9) if delete == 0 else (R[0],L[0])
        R = {x: new if c == old else old if c == new else c for x,c in R.items()}
        c = {vertex(s,x): c for s,coloring in enumerate((L,R)) for x,c in coloring.items()}
        check_coloring(N,E,max(kL,kR),c,() if delete is None else (delete,))
    two_colors(None)
    for v in range(N):
        two_colors(v)
    adj = [set() for _ in range(N)]
    for x,y in E:
        adj[x].add(y)
        adj[y].add(x)
    triangles = [(x,y,z) for x,y in E for z in adj[x]&adj[y] if y<z]
    min_link = min(len(adj[x]&adj[y]&adj[z]) for x,y,z in triangles)
    assert len(triangles) > 0 and min_link >= 7
    target_b = 8
    assert not any(all((x,y) in E for x,y in combinations(S,2))
                   for S in combinations(range(1,21),target_b))
    assert not any(all((0,i) in E for i in S) and
                   all((x,y) in E for x,y in combinations(S,2))
                   for S in combinations(range(1,21),target_b-1))
    # The other side is an isomorphic copy; across copies, only (1,21) is an edge,
    # and 0 is adjacent to neither endpoint of this edge.
    assert {(x,y) for x,y in E if 0<x<=20<y} == {(1,21)}
    assert (0,1) not in E and (0,21) not in E
    seen, todo = {0}, [0]
    while todo:
        x = todo.pop()
        nxt = set(range(N))-adj[x]-seen
        seen.update(nxt)
        todo.extend(sorted(nxt))
    assert len(seen) == N
    print(f'fixture_vertices={N} edges={len(E)} triangles={len(triangles)} '
          f'minimum_triangle_link={min_link} vertex_deletion_colorings={N} '
          'complement_connected=yes verified_10_coloring=yes')
    print('9-color exclusion: each side has exact chromatic number 9 and restoring its '
          'deleted edge would require 10, so both deleted edges must be monochromatic; '
          'the cross edge forbids the two nonshared endpoints having the same color.')


if __name__ == '__main__':
    replay_joins()
    replay_arithmetic()
    replay_hajos_fixture()
