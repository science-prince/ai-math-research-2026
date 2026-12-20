#!/usr/bin/env python3
"""Exact short-block classification for a regular C45 or C5 x C3^2 action."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys

# Use quotient Z15 with ordinary addition.
q=15
def shift(a,t): return tuple(sorted((x+t)%q for x in a))
def canonical(a): return min(shift(a,t) for t in range(q))
def dist(a,b):
    u=(a-b)%15
    return min(u,15-u)
def development(A):
    return tuple(sorted({shift(a,t) for a in A for t in range(q)}))

short=(0,5,10)
a=set()
for T in combinations(range(q),3):
    orb={shift(T,t) for t in range(q)}
    if len(orb)==15:
        a.add(min(orb))
    else:
        assert len(orb)==5 and min(orb)==short
assert len(a)==30
# The short orbit already covers distance 5. Other full-orbit
# triples cover a pair orbit once for each occurrence among the three lengths.
valid=[]
for T in sorted(a):
    ds={dist(x,y) for x,y in combinations(T,2)}
    if len(ds)==3 and 5 not in ds:
        valid.append((T,ds))
B=[]
for (X,xd),(Y,yd) in combinations(valid,2):
    if not(xd&yd):
        B.append((X,Y))
assert len(valid)==12 and B==[
    ((0,1,4),(0,2,8)), ((0,1,4),(0,2,9)),
    ((0,1,12),(0,2,8)), ((0,1,12),(0,2,9))]
for X,Y in B:
    tri=development([short,X,Y])
    assert len(tri)==35
    assert Counter(tuple(p) for t in tri for p in combinations(t,2))=={
        p:1 for p in combinations(range(q),2)}
def mult(m,b): return B.index(tuple(sorted(canonical(tuple(m*x for x in T)) for T in B[b])))
units=[1,2,4,7,8,11,13,14]
c_orbits=sorted({tuple(sorted({mult(m,b) for m in units})) for b in range(4)})
assert c_orbits==[(0,3),(1,2)]

# Linear quotients of F3^2; rows denote kernels.
def dot(x,y): return sum(a*b for a,b in zip(x,y))%3
def mul(A,x): return tuple(dot(a,x) for a in A)
F=list(product(range(3),repeat=2))
forms=[(1,0),(0,1),(1,1),(1,2)]
lines=[[x for x in F if dot(a,x)==0] for a in forms]
def crt(g,h): return next(m for m in range(15) if m%5==g and m%3==h)
assert sorted(crt(g,h) for g,h in product(range(5),range(3)))==list(range(15))
maps=[]
for A in product(F,repeat=2):
    if (A[0][0]*A[1][1]-A[0][1]*A[1][0])%3==0: continue
    idx=[]
    for H,a in zip(lines,forms):
        j=lines.index(sorted(mul(A,x) for x in H))
        a2=forms[j]
        x=next(x for x in F if dot(a,x)==1)
        s=dot(a2,mul(A,x))
        assert s and all(dot(a2,mul(A,y))==s*dot(a,y)%3 for y in F)
        idx.append((j,s))
    for g in range(1,5):
        maps.append([(j,crt(g,s)) for j,s in idx])
assert len(maps)==192
def move(X,M):
    Y=[None]*4
    for j,(k,m) in enumerate(M):
        Y[k]=mult(m,X[j])
    return tuple(Y)
univ=set(product(range(4),repeat=4))
out=[]
while univ:
    b=min(univ); O={move(b,M) for M in maps}
    assert O<=univ and 192%len(O)==0
    univ-=O; out.append((b,len(O)))
assert out==[
 ((0,0,0,0),16), ((0,0,0,1),48), ((0,0,1,1),96),
 ((0,0,3,1),16), ((0,1,1,1),48), ((0,1,1,2),16),
 ((1,1,1,1),16)]

def point(p,u,v): return p+5*u+15*v
def mask(T): return sum(1<<i for i in T)
def blocks(case,b):
    if case=='cyclic':
        pi=[[p+5*y for p,y in product(range(5),range(9)) if crt(p,y%3)==i]
            for i in range(15)]
        return {mask({x for j in T for x in pi[j]}) for T in development([short,*B[b]])}
    assert case=='elementary'
    all_blocks=set()
    for a,k in zip(forms,b):
        pi=[[point(p,u,v) for p,u,v in product(range(5),range(3),range(3))
             if crt(p,dot(a,(u,v)))==i] for i in range(15)]
        orbit={mask({x for j in T for x in pi[j]}) for T in development([short,*B[k]])}
        assert len(orbit)==35
        all_blocks.update(orbit)
    return all_blocks

data=[]
for j,(c,b) in enumerate([('cyclic',0),('cyclic',1)]
                        +[('elementary',x[0]) for x in out]):
    masks=blocks(c,b)
    assert len(masks)==(35 if c=='cyclic' else 125)
    assert all(M.bit_count()==9 for M in masks)
    assert all((x&y).bit_count()<=5 for x,y in combinations(masks,2))
    data.append((c,b,sorted(masks)))
print('C15 full triple orbits:',30,'admissible:',len(valid))
print('cyclic quotient systems:',B,'two multiplier classes:',c_orbits)
print('elementary simultaneous quotient skeletons:',out)
print('short-block witnesses checked:',[(c,b,len(m)) for c,b,m in data])
if len(sys.argv)>1:
    with Path(sys.argv[1]).open("w") as f:
        print(len(data),file=f)
        for c,b,vals in data:
            print(c,c!='cyclic' and ''.join(map(str,b)) or str(b),len(vals),file=f)
            print(*vals,file=f)
