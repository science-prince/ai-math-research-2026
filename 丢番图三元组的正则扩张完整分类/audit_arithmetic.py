"""Finite, independent integer sanity checks; not a replacement for Lean proof."""
from itertools import combinations, product
from math import isqrt
from pathlib import Path
from datetime import datetime, timezone
import json
import sys

assert Path(sys.executable).resolve() == Path('D:/Anaconda3/envs/selfcontrol/python.exe').resolve()
root = Path(__file__).resolve().parent

def check(a, b, c, r, s, t):
    D = a + b + c + 2*a*b*c
    dp, dm = D + 2*r*s*t, D - 2*r*s*t
    for sign, d in [(1, dp), (-1, dm)]:
        assert (a+b-c-d)**2 == 4*(a*b+1)*(c*d+1)
        assert a*d+1 == (a*t+sign*r*s)**2
        assert b*d+1 == (b*s+sign*r*t)**2
        assert c*d+1 == (c*r+sign*s*t)**2
    for d in {dp, dm, dp+1, dp-1, dm+1, dm-1, 0}:
        assert ((a+b-c-d)**2 == 4*(a*b+1)*(c*d+1)) == (d == dp or d == dm)
    return dp, dm

triples = []
for a, b, c in combinations(range(1, 251), 3):
    vals = (a*b+1, a*c+1, b*c+1)
    roots = tuple(map(isqrt, vals))
    if all(x*x == y for x, y in zip(roots, vals)):
        dp, dm = check(a, b, c, *roots)
        assert dp > c and len({a,b,c,dp}) == 4
        triples.append([a,b,c,dp,dm])

signed = 0
coincident = 0
for a, b, c in product(range(-8, 9), repeat=3):
    vals = (a*b+1, a*c+1, b*c+1)
    if min(vals) < 0:
        continue
    roots = tuple(map(isqrt, vals))
    if all(x*x == y for x, y in zip(roots, vals)):
        for signs in product((-1,1), repeat=3):
            dp, dm = check(a,b,c,*(x*y for x,y in zip(roots,signs)))
            signed += 1
            coincident += dp == dm

record = dict(kind='finite independent arithmetic sanity check, not a universal proof',
              positive_bound=250, positive_triple_count=len(triples),
              signed_coordinate_bound=8, signed_root_cases=signed,
              coincident_root_cases=coincident, examples=triples[:12],
              all_checks_passed=True, checked_at=datetime.now(timezone.utc).isoformat())
(root / 'verification/arithmetic-sanity.json').write_text(json.dumps(record, indent=2)+'\n', encoding='utf-8')
print(json.dumps(record, indent=2))
