#!/usr/bin/env python3
"""Finite audit of the written L-type case split, not graph enumeration."""
from collections import Counter
from itertools import product

for r in (1,2,3):
    full=(1<<r)-1
    for two in range(-1,r):
        e=[1+(i==two) for i in range(r)]
        base=14-2*r
        em=lambda a: sum(e[i] for i in range(r) if a&(1<<i))
        hits=Counter()
        for F in range(1,1<<full):
            family=[j+1 for j in range(full) if F&(1<<j)]
            union=0
            for L in family: union|=L
            if union!=full: continue
            if full in family:
                hits["covers all active isolated labels"]+=1
                continue
            if any(L.bit_count()==1 and em(L)==1 for L in family):
                assert 2+max(map(em,family))<base
                hits["unit-deficit singleton partner"]+=1
                continue
            reason=None
            for L in family:
                candidates=[Z for Z in family if (L&Z).bit_count()<=1]
                if not candidates:
                    reason="no possible P-neighbor"
                    break
                outside=full^L
                if outside.bit_count()==1 and all(L&Z for Z in candidates):
                    a=outside.bit_length()-1
                    assert 2*e[a]+em(L)<base
                    reason="intersection and singleton complement"
                    break
                if any(all(Z==(1<<a) for Z in candidates) and 2*e[a]+em(L)<base for a in range(r)):
                    reason="all possible P-neighbors have the same singleton label"
                    break
            assert reason is not None,(r,two,family)
            hits[reason]+=1
        print(r,two,sum(hits.values()),dict(hits))
print("Every active-label family with |I*| <= 3 excluded by the stated rules.")
