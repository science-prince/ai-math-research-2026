#!/usr/bin/env python3
"""Exact, standalone fixed-three-coordinate certificate checks. Python stdlib only."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import isqrt

def check_h1(p, a, expected_height):
    assert p >= 17 and all(p % d for d in range(2, isqrt(p)+1))
    assert a[0] == 1 and len(a) == 3 and all(1 <= ai < p for ai in a)
    assert all(sum(subset) % p for k in (1, 2, 3) for subset in combinations(a, k))
    assert min(sum(m * ai % p for ai in a) for m in range(1, p)) == expected_height > 9

def edges(p, a, distinct_only):
    return {frozenset((x, y, z)) for x,y,z in product(range(1,p), repeat=3)
            if (not distinct_only or len({x,y,z}) == 3)
            and (a[0]*x + a[1]*y + a[2]*z) % p == 0}

def good(xs, p, a, distinct_only):
    return all((a[0]*x + a[1]*y + a[2]*z) % p
               for x,y,z in product(xs, repeat=3)
               if not distinct_only or len({x,y,z}) == 3)

def anchored_frontier(p, a, distinct_only):
    """All independent sets containing vertex 1, in increasing order."""
    ed = edges(p, a, distinct_only)
    layer = [(1,)]
    counts = []
    all_sets = []
    while layer:
        counts.append(len(layer))
        all_sets.extend(layer)
        def extend(prefix, v):
            if not distinct_only and any(frozenset((v,x)) in ed for x in prefix):
                return False
            return all(frozenset((v,x,y)) not in ed for x,y in combinations(prefix, 2))
        layer = [s+(v,) for s in layer for v in range(s[-1]+1,p) if extend(s,v)]
    assert all(good(s, p, a, distinct_only) for s in all_sets)
    return ed, counts, all_sets

def search_partition(p, fixed_one, colors):
    """Find a witness partition; only explicit validity is used in conclusions."""
    independence = {sum(1 << (m*v%p-1) for v in s)
                    for m in range(1,p) for s in fixed_one}
    best = max(m.bit_count() for m in independence)
    classes = [[m for m in independence if m >> i & 1] for i in range(p-1)]
    for lst in classes:
        lst.sort(key=lambda m:(-m.bit_count(),m))
    @lru_cache(None)
    def cover(left, c):
        k=left.bit_count()
        if not k:
            return ()
        if c==0 or k>c*best:
            return None
        i=(left&-left).bit_length()-1
        minlen=k-(c-1)*best
        for m in classes[i]:
            if m.bit_count() < minlen:
                break
            if m&left==m:
                ans=cover(left^m,c-1)
                if ans is not None:
                    return (m,)+ans
    witness=cover((1<<(p-1))-1,colors)
    if witness is None: return None
    return [[i+1 for i in range(p-1) if mask>>i&1] for mask in witness]

def verify_partition(p, a, distinct_only, partition):
    assert sorted(v for s in partition for v in s) == list(range(1,p))
    assert all(good(s,p,a,distinct_only) for s in partition)

def main():
    selected = ((23,(1,2,7),10), (37,(1,2,23),None))
    witnesses = {
        (23,True): [[1,2,3,5,11],[4,6,7,9,18],[8,10,15,20,21],[12,13,14,17,22],[16,19]],
        (23,False): [[1,2,8,22],[3,6,17,20],[4,5,9,13],[7,10,21],[11,12,19],[14,15,16,18]],
    }
    for p,a,height in selected:
        height = height or min(sum(m*ai%p for ai in a) for m in range(1,p))
        check_h1(p,a,height)
        print('H1:',p,a,'min positive dilate sum',height,flush=True)
        for distinct in (True,False):
            ed, counts, fixed = anchored_frontier(p,a,distinct)
            alpha=len(counts)
            # Any independent set can be made to contain 1 by scalar multiplication.
            lower=(p-2+alpha)//alpha
            print('distinct',distinct,'edges',len(ed),'anchored layer counts',counts,
                  'alpha',alpha,'lower',lower,flush=True)
            part=witnesses.get((p,distinct))
            if part is None:
                part=search_partition(p,fixed,lower)
            if part is not None:
                verify_partition(p,a,distinct,part)
                print('explicit partition; exact chi',len(part),part,flush=True)
            if p==23:
                # Second enumeration, no symmetry or prefix pruning.
                assert all(any(e<=set(s) for e in ed) for s in combinations(range(1,p),alpha+1))
                print('direct combination check passed',p,distinct,flush=True)

if __name__ == '__main__':
    main()
