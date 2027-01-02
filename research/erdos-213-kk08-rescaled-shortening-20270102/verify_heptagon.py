#!/usr/bin/env python3
"""Independent integer audit of the literal heptagon in the attached Lean file."""
from itertools import combinations, permutations
from pathlib import Path
import json
import re
import sys

f=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("Erdos213.erdos_213.variants.KK08.lean")
text=f.read_text()
def parse_vec(name):
    row=re.search(r"private def "+name+r" : [^=]*:= !\[(.*)\]",text)
    assert row
    return tuple(map(int,row[1].split(",")))
xy=list(zip(parse_vec("X"),parse_vec("Y"),strict=True))
lengths=re.search(r"private def lengths .*? := !\[(.*?)\nprivate def N",text,re.S)
m=[tuple(map(int,a.split(","))) for a in re.findall(r"!\[([0-9, ]+)\]",lengths[1])]
s=int(re.search(r"private def N .*? := (\d+) \* lengths",text)[1])
assert len(xy)==len(set(xy))==len(m)==7
assert all(len(row)==7 for row in m)
def det(rows):
    n=len(rows)
    out=0
    for p in permutations(range(n)):
        term=(-1)**sum(p[i]>p[j] for i,j in combinations(range(n),2))
        for i,j in enumerate(p): term*=rows[i][j]
        out+=term
    return out
def q(x,y):return x*x+2002*y*y
D3=[]
D4=[]
ds=[]
for i,j in combinations(range(7),2):
    a,b=xy[i]; c,d=xy[j]
    assert m[i][j]==m[j][i]>0
    n=s*m[i][j]
    assert q(a-c,b-d)==n*n
    ds.append(n)
for rows in combinations(xy,3):
    D3.append(det([(1,x,y) for x,y in rows]))
for rows in combinations(xy,4):
    D4.append(det([(1,x,y,q(x,y)) for x,y in rows]))
assert all(D3) and all(D4) and not any(m[i][i] for i in range(7))
print(json.dumps(dict(distances=len(ds),nonzero_collinear_determinants=len(D3),
 nonzero_cocircular_determinants=len(D4),scale=s,diameter=max(ds),
 minimum_abs_3det=min(map(abs,D3)),minimum_abs_4det=min(map(abs,D4))),sort_keys=True))
