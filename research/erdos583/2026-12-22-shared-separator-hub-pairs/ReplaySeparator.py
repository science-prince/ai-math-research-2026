#!/usr/bin/env python3
"""Exact deterministic replay for the separate-port path-number result."""
from collections import Counter
from itertools import product, pairwise, combinations
from random import Random


def edge(x, y):
    assert x != y
    return (x, y) if x < y else (y, x)


def incidence_connected(rows, nc):
    nbrs = [set() for _ in range(len(rows) + nc)]
    for i, row in enumerate(rows):
        for j in row:
            nbrs[i].add(len(rows) + j)
            nbrs[len(rows) + j].add(i)
    reached, stack = {0}, [0]
    while stack:
        v = stack.pop()
        for w in nbrs[v] - reached:
            reached.add(w)
            stack.append(w)
    return len(reached) == len(nbrs)


def make_fixture(rows, nc, leaves, prm):
    r = len(rows)
    next_label = nc + 2*r
    blocks = []
    expected = set()
    incidence = Counter()
    owner = {}
    for i, row in enumerate(rows):
        h = len(row)
        li = leaves[i]
        assert h > 0 and li + 1 >= 3*h
        incidence.update(row)
        hub0, hub1 = nc + 2*i, nc + 2*i + 1
        private_leaves = list(range(next_label, next_label + li))
        next_label += li
        right_labels = list(row) + private_leaves
        for hub in (hub0, hub1):
            owner[hub] = i
            for v in right_labels:
                expected.add(edge(hub, v))
        blocks.append((hub0, hub1, h, right_labels))
    assert all(incidence[c] >= 2 for c in range(nc))

    local = []
    starts, ends = {}, {}
    for i, (u0, u1, h, right_labels) in enumerate(blocks):
        L = len(right_labels)
        odd = L % 2
        m = (L + 1)//2
        assert m >= 2*h
        ctr = right_labels[:h]
        other = right_labels[h:]
        prm.shuffle(ctr)
        prm.shuffle(other)
        if odd:
            other.insert(m-h-1, -1)
        labels = ctr + other
        assert len(labels) == 2*m
        for j in range(m):
            k = (j+h) % m
            path = [labels[j], u0, labels[m+j], u1, labels[k]]
            path = tuple(v for v in path if v != -1)
            p = len(local)
            local.append(path)
            touches = [v for v in path if v < nc]
            assert len(touches) <= 1
            if path[0] < nc:
                key = (path[0], i)
                assert key not in starts
                starts[key] = p
            if path[-1] < nc:
                key = (path[-1], i)
                assert key not in ends
                ends[key] = p
    assert set(starts) == set(ends) == {(c, i) for i, row in enumerate(rows) for c in row}
    parked = set()
    paths = []
    for c in range(nc):
        neighbors = [i for i, row in enumerate(rows) if c in row]
        prm.shuffle(neighbors)
        for i, j in pairwise(neighbors + neighbors[:1]):
            ai, bj = ends[c,i], starts[c,j]
            assert i != j and ai != bj and ai not in parked and bj not in parked
            a, b = local[ai], local[bj]
            assert a[-1] == b[0] == c and (set(a) & set(b)) == {c}
            parked.update((ai, bj))
            paths.append(a + b[1:])
    paths.extend(p for j,p in enumerate(local) if j not in parked)
    assert all(2 <= len(p) <= 9 and len(p) == len(set(p)) for p in paths)
    actual = Counter(edge(u,v) for p in paths for u,v in pairwise(p))
    assert actual == Counter(expected)

    # Independent audit: cut written vertex paths at connectors, then recount
    # hubs and separator loads from the edge lists, not from construction keys.
    cuts = Counter()
    pieces = Counter()
    counts = [Counter() for _ in rows]
    for p in paths:
        breaks = [0, *(i for i,v in enumerate(p) if 0 < i < len(p)-1 and v < nc), len(p)-1]
        cuts.update(p[k] for k in breaks[1:-1])
        for a,b in pairwise(breaks):
            e = list(pairwise(p[a:b+1]))
            assert e
            hubs = {w for ee in e for w in ee if w in owner}
            ii, = {owner[w] for w in hubs}
            pieces[ii] += 1
            for w in hubs:
                counts[ii][w] += sum(w in ee for ee in e)
    assert cuts == incidence
    from_degree = sum((len(bb[3])+1)//2 for bb in blocks) - sum(incidence.values())
    from_parity = sum((li-len(row)+1)//2 for li, row in zip(leaves, rows))
    assert len(paths) == from_degree == from_parity
    for i, (u0,u1,hi,right) in enumerate(blocks):
        assert pieces[i] == (len(right)+1)//2 and counts[i][u0] == counts[i][u1] == len(right)
    assert next_label - 2*len(paths) >= nc + r + sum(incidence.values())

    # Apply literal H3's cyclic-complement guard as a degree >=3 witness.
    first_leaf = nc + 2*r
    adj_first = {w for e in expected if first_leaf in e for w in e if w != first_leaf}
    assert next_label - 1 - len(adj_first) >= 3
    return (len(paths), len(actual), next_label % 2 == 0,
            sum(len(blocks[i][3]) % 2 for i in range(r)), sum(cuts.values()))


def cases():
    for r in range(2,5):
        for c in range(1,4):
            for seq in product(range(1,1<<c), repeat=r):
                rows = [tuple(j for j in range(c) if k>>j&1) for k in seq]
                if (all(sum(j in row for row in rows) >= 2 for j in range(c))
                    and incidence_connected(rows,c)):
                    for delta in product(range(3),repeat=r):
                        yield rows,c,tuple(3*len(row)-1+x for row,x in zip(rows,delta)), "exhaustive"
    rng = Random(0x25A7)
    for _ in range(300):
        r,c = rng.randrange(2,26),rng.randrange(1,17)
        sr = [set([0]) for _ in range(r)]
        for j in range(1,c):
            for i in rng.sample(range(r), rng.randrange(2,r+1)):
                sr[i].add(j)
        rows = [tuple(sorted(row)) for row in sr]
        yield rows,c,tuple(3*len(row)-1+rng.randrange(25) for row in rows), "seeded"
    for r in range(3,32):
        yield [(0,1)]*r,2,(2*r,)*r,"quadratic"


def main():
    rng = Random(12345678)
    tally = Counter()
    for rows,c,leaves,tag in cases():
        p,e,even,oddtrims,cuts = make_fixture(rows,c,leaves,rng)
        tally[tag] += 1
        tally["even_h3"] += even
        tally["paths"] += p
        tally["edges"] += e
        tally["odd_padding_branches"] += oddtrims
        tally["connector_splices"] += cuts
        if tag == "quadratic":
            r = len(rows)
            assert p == r*(r-1)
            assert e == 4*r*(r+1)
            assert c + 2*r + sum(leaves) == 2*r*r+2*r+2
    for k,v in sorted(tally.items()):
        print(f"{k}={v}")
    print("All consecutive-edge, vertex-simplicity, actual cut-count and exact-cost audits matched.")


if __name__ == "__main__":
    main()
