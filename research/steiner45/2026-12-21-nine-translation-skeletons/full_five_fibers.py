#!/usr/bin/env python3
"""Refine the forced short skeleton by covering the nine order-five cosets."""
from itertools import combinations, product
from pathlib import Path
import sys
import runpy
from contextlib import redirect_stdout, redirect_stderr
from io import StringIO
# Load only the standard mathematical census data. Run without arguments
# so dependency never reads/writes an unrelated path.
old=sys.argv[:]
sys.argv=sys.argv[:1]
with redirect_stdout(StringIO()), redirect_stderr(StringIO()):
    V=runpy.run_path(str(Path(__file__).with_name('verify_skeleton.py')))
sys.argv=old

def rows_of(a,b,e):
    return (a+b)%9 if not e else (a%3+b%3)%3+3*((a//3+b//3)%3)
def go(m,g,e):
    out=0
    while m:
        u=(m&-m).bit_length()-1
        j=rows_of(u//5,g//5,e)
        p=(u%5+g%5)%5
        out|=1<<(p+5*j)
        m&=m-1
    return out

BASE=(1<<5)-1
allR=set(range(1,9))
for kind,b,sk in V['data']:
    e=kind=='elementary'
    options={}
    for Y in combinations(range(1,9),4):
        masks=[]
        for p in product(range(5),repeat=3):
            S=BASE|sum(1<<(5*y+c) for y,c in zip(Y,(0,*p)))
            if any((S&N).bit_count()>5 for N in sk):
                continue
            # Self compatibility is in fact guaranteed for any such S.
            assert all((S&go(S,g,e)).bit_count()<=5 for g in range(1,45))
            masks.append(S)
        options[Y]=masks
    sizes=[(Y,tuple(sorted(allR-set(Y)))) for Y in options if Y[0]==1]
    # Pairwise compatibility in different orbits follows formally because only
    # one row is full in each block. If full rows differ, intersection <=5;
    # if they agree, the extra-row sets are disjoint.
    paired=sum(len(options[Y])*len(options[Z]) for Y,Z in sizes)
    uncond=[(Y,Z) for Y,Z in sizes if len(options[Y])==len(options[Z])==125]
    expected = (546875 - sum((4000 if i in (1,2) else 3992) for i in b)
                if e else (542883,542875)[b])
    assert paired==expected
    print(kind,b,'compatible paired S through full C5 row',paired,
          'full-phase splits',len(uncond),
          'single min/max',min(map(len,options.values())),max(map(len,options.values())))
