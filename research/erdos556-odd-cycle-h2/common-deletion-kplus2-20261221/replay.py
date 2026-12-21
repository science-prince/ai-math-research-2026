#!/usr/bin/env python3
"""Audits arithmetic, path constructions and strictness, not a full graph proof."""
from itertools import product, combinations

A, B, C, D = range(4)
BLUE, GREEN, RED = 1, 2, 0
pairs = ((A, B, BLUE), (C, D, BLUE), (A, C, GREEN), (B, D, GREEN))


def splits(s):
    for a in range(s + 1):
        for b in range(s - a + 1):
            for c in range(s - a - b + 1):
                yield a, b, c, s - a - b - c


def audit_profiles():
    total, center_total = 0, 0
    k4_profiles = set()
    for k in range(4, 29):
        m = 2*k
        for defects in splits(k+1):
            # Fix A a smallest cell when it matters; permutation of B,C,D retained.
            if defects[A] != max(defects):
                continue
            n = [m-d for d in defects]
            if k == 4:
                k4_profiles.add(tuple(sorted(n)))
            assert min(n) >= k-1
            for i, j in combinations(range(4), 2):
                assert n[i] + n[j] >= 2*k+1
            wide = [i for i in range(4) if n[i] >= k+2]
            for i in wide:
                r = m+1-n[i]
                assert n[i]-2 >= r+1
            opts = []
            for i, j, c in pairs:
                if n[i] == m and n[j] != m:
                    opts.append((None, i))
                elif n[j] == m and n[i] != m:
                    opts.append((None, j))
                else:
                    opts.append((None, i, j))
            for centers in product(*opts):
                center_total += 1
                # Use distinct internal vertices for centers: best for lower-bound audits.
                # Coincidences only enlarge the clean sets.
                b = [0]*4
                goods = [[n[i]]*3 for i in range(4)]
                for center, (_, _, c) in zip(centers, pairs):
                    if center is not None:
                        b[center] += 1
                        goods[center][c] -= 1
                if n[A] >= k+2:
                    assert min(min(g[1:]) for g in goods) >= k
                    assert min(n[i]-b[i]-1 for i in range(4)) >= 2
                    continue
                assert len(wide) == 3
                if n[A] == k+1 and not b[A]:
                    assert n[A] >= m+2-n[A]
                    continue
                # In the one-short cases the two cells on the opposite diagonal are clean enough.
                assert n[B]-b[B] >= 6 and n[C]-b[C] >= 6
                assert min(min(g[1:]) for g in goods) >= k-1
                if n[A] == k-1:
                    assert b[A] == 0 and n[1:] == [m,m,m]
                    assert m-4 >= k and m-3 >= k
                    continue
                assert min(n[i]-b[i]-1 for i in range(4)) >= 2
                assert min(n[i]-3 for i in range(1,4)) >= 2
                if n[A] == k:
                    if b[A]:
                        assert b[A] == 1
                        assert sorted(n[1:]) == [m-1,m,m]
                        adj = B if n[B] == m-1 else C
                        assert n[adj] == m-1
                        c = BLUE if adj == B else GREEN
                        assert goods[A][c] == k-1
                        assert goods[A][3-c] == k
                        assert goods[adj][3-c] == n[adj]
                        assert len([i for i in range(1,4) if n[i]==m]) == 2
                    else:
                        assert m+1-n[A]-3 >= 2
                else:
                    assert n[A] == k+1 and b[A] in (1,2)
                    assert m+1-n[A]-(3-b[A]) >= (2 if b[A] == 1 else 3)
            total += 1
    print("size profiles:",total,"A-min ordered, center scenarios:",center_total)
    print("k=4 sorted sizes:",sorted(k4_profiles))


def audit_activity():
    masks = [set(i for i in range(4) if x>>i&1) for x in range(16)]
    all_covered = 0
    for blue, green in product(masks, repeat=2):
        bc = all(not {i,j} <= blue for i,j,c in pairs if c==BLUE)
        gc = all(not {i,j} <= green for i,j,c in pairs if c==GREEN)
        br = all((i^j)!=3 for i,j in combinations(blue,2))
        gr = all((i^j)!=3 for i,j in combinations(green,2))
        if bc and gc and len(blue|green)==4:
            assert {frozenset(blue),frozenset(green)} == {frozenset((A,D)),frozenset((B,C))}
            all_covered += 1
        if gc and not {C,D} <= blue and br and {B,C,D} <= blue|green:
            assert C not in blue
        if not {C,D} <= blue and gc and gr and {C,D} <= blue|green:
            assert not (green & {A,B})
    print("activity masks:",16*16,"exact all-covered diagonals:",all_covered)


def alt(groups,x,y,L,mask):
    """Explicit alternating path. Vertices are (cell, slot)."""
    xpart,ypart=x[0],y[0]
    assert x!=y and (xpart^(mask if L%2 else 0)) == ypart
    parts=[xpart^(mask if i%2 else 0) for i in range(L+1)]
    counts={j:parts.count(j) for j in {xpart,xpart^mask}}
    assert all(len(groups[j]) >= r for j,r in counts.items())
    rem={j:iter([a for a in groups[j] if a not in (x,y)]) for j in counts}
    return [x]+[next(rem[j]) for j in parts[1:-1]]+[y]


def audit_paths():
    count=0
    for k in range(4,81):
        m=2*k
        # Conservative core sizes for each connector. All diagonal clean endpoints
        # and selected neighbor endpoints are taken in different slots.
        lim=[k-1,k,k,k]
        g=[[(j,z) for z in range(lim[j])] for j in range(4)]
        x,y=(4,0),(4,1)
        for c in (BLUE,GREEN):
            for b_src in (B,B^c):
                for c_src in (C,C^c):
                    # c determines bipartition bit. Two opposite-bit active
                    # sources admit a same-parity two-component connector.
                    sign_b = b_src!=B
                    sign_c = c_src!=C
                    if sign_b==sign_c:
                        l,r=(1,m-3) if sign_b else (2,m-4)
                        b=alt(g,(b_src,1),(B,0),l,c)
                        q=alt(g,(C,0),(c_src,1),r,c)
                        walk=[x]+b+q
                    else:
                        l,r=(m-5,2) if sign_b else (2,m-5)
                        b=alt(g,(b_src,1),(B,0),l,c)
                        q=alt(g,(C,0),(c_src,1),r,c)
                        walk=[x]+b+q+[y]
                    assert len(walk)==len(set(walk))==m+1
                    assert all((a[0]^b[0]) in (c,3)
                               for a,b in zip(walk,walk[1:])
                               if a[0]<4 and b[0]<4)
                    count += 1
        # Minimal A side: each named endpoint different and exactly the six-edge
        # short detour at k=4 (the entire core path has seven edges).
        prefix=[(A,0),(B,0)]
        mid=alt(g,(C,0),(C,1),m-6,BLUE)
        walk=[x]+prefix+mid+[(B,1),(A,1),(B,2)]
        assert len(walk)==len(set(walk))==m+1
        count += 1
        # Same-cell green path works from the full cell even with only k-1 in A.
        path=alt(g,(C,0),(C,1),m-2,GREEN)
        assert len([x]+path+[y])==m+1
        count += 1
    print("exact-length distinct-vertex path templates:",count)


def blue_green_graph():
    cells=(list(range(3)),list(range(3,11)),list(range(11,19)),list(range(19,27)))
    S=list(range(27,33))
    aa,b,c,d=cells
    mat=[[None]*33 for _ in range(33)]
    def write(u,v,col):
        assert u!=v and mat[u][v] is None
        mat[u][v]=mat[v][u]=col
    for cell in cells:
        for u,v in combinations(cell,2):
            write(u,v,RED)
    for i,j,col in pairs:
        for u,v in product(cells[i],cells[j]):
            write(u,v,col)
    for u,v in product(aa,d):
        write(u,v,BLUE)
    for i,j in product(range(8),repeat=2):
        write(b[i],c[j],BLUE if (j-i)%8<4 else GREEN)
    match=list(zip(aa,b[:3]))+list(zip(c[:7],d[:7]))
    endpoints={u for e in match for u in e}
    assert len(match)==10 and len(endpoints)==20
    assert all(mat[u][v]==BLUE for u,v in match)
    for x in S:
        for u in range(27):
            write(x,u,BLUE if u in endpoints else GREEN if u in (b[3],d[7]) else RED)
    for x,y in combinations(S,2):
        write(x,y,RED)
    return cells,S,mat


def reachable(mat,mask,color):
    remain=set(mask)
    seed=next(iter(remain))
    cols={seed:0}
    stack=[seed]
    while stack:
        u=stack.pop()
        for v in remain:
            if mat[u][v]!=color: continue
            if v not in cols:
                cols[v]=1-cols[u]
                stack.append(v)
            else:
                assert cols[u]^cols[v]
    return cols


def audit_separation():
    cells,S,mat=blue_green_graph()
    aa,b,c,d=cells
    def cycle(vs,col):
        assert len(set(vs))==len(vs)
        assert all(mat[u][v]==col for u,v in zip(vs,vs[1:]+vs[:1]))
    rainbow=[b[0],b[4],c[0]]
    assert len({mat[u][v] for u,v in combinations(rainbow,2)})==3
    cycle(b[:3],RED)
    cycle([S[0],aa[0],b[0]],BLUE)
    cycle([S[0],b[3],d[7]],GREEN)
    cycle([S[0]]+[v for i in range(4) for v in (c[i],d[i])],BLUE)
    check_count=0
    original=(set(range(27)),)
    for i in range(4):
        for removed in combinations(range(27),i):
            core=original[0]-set(removed)
            Bc=reachable(mat,core,BLUE)
            Gc=reachable(mat,core,GREEN)
            assert set(Bc)==set(Gc)==core
            grid={}
            for u in core:
                grid.setdefault((Bc[u],Gc[u]),set()).add(u)
            assert set(map(frozenset,grid.values()))=={frozenset(set(a)&core) for a in cells if set(a)&core}
            assert min(len(grid.get((bbit,gbit),())) for bbit,gbit in product(range(2),repeat=2))<=3
            check_count+=1
    print("explicit non-Gallai strictness examples: 1; deletion subsets checked:",check_count)


if __name__=="__main__":
    audit_profiles()
    audit_activity()
    audit_paths()
    audit_separation()
