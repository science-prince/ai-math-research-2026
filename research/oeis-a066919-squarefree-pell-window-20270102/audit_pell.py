#!/usr/bin/env python3
"""Independent exact scan of Pell solutions and cyclotomic control examples."""
from math import isqrt
from collections import Counter
import json
LIMIT=2_000_000
solutions=[]
for x in range(LIMIT+1):
    Y2=13*x*x+4
    y=isqrt(Y2)
    if y*y==Y2:
        solutions.append((x,y))
        assert y%4 in (2,3)
successors=[(0,2)]
while True:
    x,y=successors[-1]
    u,v=(11*x+3*y)//2,(39*x+11*y)//2
    if u>LIMIT: break
    successors.append((u,v))
assert successors==solutions
ratios=[]
for p in range(1,500_001,3):
    b=52*(p*p+p+1)-3
    d=isqrt(b)
    if d*d==b and d%2==1:
        q=(d-1)//2
        assert q%3==1 and q%2==0
        assert q*q+q+1==13*(p*p+p+1)
        ratios.append((p,q))
assert ratios and ratios[0]==(4,16)
print(json.dumps(dict(pell_x_checked=LIMIT+1,pell_solutions=solutions,
    cyclotomic_rows=500_001//3,even_q_controls=ratios),sort_keys=True))
