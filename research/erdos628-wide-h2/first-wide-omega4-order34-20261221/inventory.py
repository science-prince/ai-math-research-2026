#!/usr/bin/env python3
"""Independent integer relaxation check; standard library only, no graph census."""

from functools import lru_cache
from itertools import combinations, combinations_with_replacement
import json

PAIRS = list(combinations(range(4), 2))


@lru_cache(None)
def best_pair(s, t, u):
    q, r = 4 + s, 4 + t
    lo, hi = max(q, r), min(q*r, q*(t+u), r*(s+u))
    choices = []
    for missing in range(lo, hi+1):
        # Independent replay enumerates BOTH degree coordinates, not floor division.
        degrees = ((x, y) for x in range(q+1) for y in range(r+1)
                   if x*y <= missing and
                   (not x*y or (x <= s+u and y <= t+u)))
        cap = max(x+y for x,y in degrees)
        choices.append((u*cap - 2*missing, missing, cap))
    return (max(score for score, _, _ in choices), choices) if choices else None


def lower(s, t):
    return 0 if min(s, t) else (2 if max(s, t) <= 1 else 1)


def scan(n):
    survivors = []
    for d in range(max(0,n-23)):
        U = n - 20 - d
        for s in combinations_with_replacement(range(d+1), 4):
            if sum(s) != d:
                continue
            options = []
            for i, j in PAIRS:
                bucket = []
                for u in range(lower(s[i], s[j]), U+1):
                    res = best_pair(s[i], s[j], u)
                    if res is not None:
                        bucket.append((u, res[0]))
                options.append(bucket)

            def recurse(position, remaining, score, counts):
                if position == 6:
                    if score >= 0:
                        survivors.append(dict(s=s, U=U, counts=counts,
                                              upper_score=score, high_defect=remaining))
                    return
                for u, score0 in options[position]:
                    if u <= remaining:
                        recurse(position+1,remaining-u,score+score0,counts+(u,))

            recurse(0, U, 0, ())
    return survivors


if __name__ == '__main__':
    results = {n: scan(n) for n in range(24, 34)}
    assert all(not results[n] for n in range(24, 32))
    assert results[32] == [dict(s=(0,0,0,0), U=12, counts=(2,)*6,
                                upper_score=0, high_defect=0)]
    score, options = best_pair(0, 0, 2)
    assert score == 0 and [m for sc,m,_ in options if sc == score] == [4]
    expected33 = [dict(s=(0,0,0,0), U=13, counts=(2,)*6,
                       upper_score=0, high_defect=1)]
    for exceptional in reversed(range(6)):
        t = tuple(3 if i == exceptional else 2 for i in range(6))
        expected33.append(dict(s=(0,0,0,0), U=13, counts=t,
                               upper_score=4, high_defect=0))
    expected33.append(dict(s=(0,0,0,1), U=12, counts=(2,)*6,
                           upper_score=0, high_defect=0))
    assert results[33] == expected33
    score_tl, options_tl = best_pair(0, 1, 2)
    assert score_tl == 0 and [m for sc,m,_ in options_tl if sc == score_tl] == [5]
    print(json.dumps({"survivor_counts":{n:len(rs) for n,rs in results.items()},
                      "n32":results[32], "n33":results[33],
                      "tight_tight_pair_with_two":options,
                      "tight_loose_pair_with_two":options_tl}, indent=2))
