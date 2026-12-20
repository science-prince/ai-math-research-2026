"""Exact Fraction cross-check of the two replay logs and five classified spaces."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import re

ROWS = list(range(5))
CELLS = [(i,j) for i in ROWS for j in ROWS]
FORMS = [tuple(int(k<i) for k in range(4)) + tuple(int(k<j) for k in range(4))
         for i,j in CELLS]

def delta(a, b):
    return tuple(x-y for x,y in zip(a,b))

def plus(a, b):
    return tuple(x+y for x,y in zip(a,b))

def canon(rows):
    c = [[Fraction(x) for x in w] for w in rows]
    k=0
    for j in range(8):
        i=next((i for i in range(k,len(c)) if c[i][j]),None)
        if i is None: continue
        c[k],c[i]=c[i],c[k]
        d=c[k][j]
        c[k]=[a/d for a in c[k]]
        for i in range(len(c)):
            if i!=k:
                d=c[i][j]
                c[i]=[a-d*b for a,b in zip(c[i],c[k])]
        k+=1
    return tuple(tuple(v) for v in c[:k])

def quotient(w, S):
    w=list(w)
    for r in S:
        j = next(i for i,a in enumerate(r) if a)
        w = [x-w[j]*a for x,a in zip(w,r)]
    return tuple(w)

def comp_id(i,j): return 5*i+j

def reconstruct_spaces():
    shared = [delta(FORMS[comp_id(i,0)],FORMS[comp_id(0,i)]) for i in range(1,5)]
    expected = {}
    for p,q,r,s in combinations(range(5),4):
        left = plus(FORMS[comp_id(p,0)],FORMS[comp_id(s,0)])
        right = plus(FORMS[comp_id(q,0)],FORMS[comp_id(r,0)])
        E=canon(shared+[delta(left,right)])
        assert len(E)==5 and E not in expected
        expected[E]=(p,q,r,s)
    return expected

def ap4_free(values):
    assert values
    return all((u+2*(v-u) not in values) or (u+3*(v-u) not in values)
               for u,v in combinations(sorted(values),2))

def minmax_pat():
    A=(0,1,4,13,14)
    vals={i+j for i,j in product(A,repeat=2)}
    assert len(vals)==14 and ap4_free(vals)
    return sorted(vals)

def classify(frontiers, rankmaps):
    exp=reconstruct_spaces()
    front_cl=Counter()
    front=set()
    for line in Path(frontiers).read_text().splitlines():
        if not line.startswith('LEAF '): continue
        l,r=line.split('|')
        reps = tuple(map(int,l.split(':')[1].split()))
        E=canon([list(map(int,w.split())) for w in r.split(';') if w.strip()])
        assert E in exp
        q=[quotient(f,E) for f in FORMS]
        # Each equivalence class has exactly one representative and covers all 25 cells.
        keys={q[z]:k for k,z in enumerate(reps)}
        assert len(keys)==len(reps)==14 and set(keys)==set(q)
        R=tuple(keys[x] for x in q)
        front_cl[exp[E]]+=1
        assert R not in front
        front.add(R)
    ranks=set()
    rank_cl=Counter()
    for line in Path(rankmaps).read_text().splitlines():
        if not line.startswith('surviving rank assignment:'): continue
        R=tuple(map(int,line.split(':')[1].split()))
        assert len(R)==25 and sorted(set(R))==list(range(14))
        reps={}
        equalities=[]
        for i,r in enumerate(R):
            if r in reps:
                equalities.append(delta(FORMS[i],FORMS[reps[r]]))
            else:
                reps[r]=i
        E=canon(equalities)
        assert E in exp
        rank_cl[exp[E]]+=1
        assert R not in ranks
        ranks.add(R)
    assert ranks==front and rank_cl==front_cl
    assert set(rank_cl)==set(exp.values())
    assert len(ranks)==310
    # Magic-square grid solved symbolically, as affine coefficient pairs about its center.
    M=((1,0),(-1,-1),(0,1),(-1,1),(0,0),(1,-1),(0,-1),(1,1),(-1,0))
    lines=((0,1,2),(3,4,5),(6,7,8),(0,3,6),(1,4,7),(2,5,8),(0,4,8),(2,4,6))
    assert len(set(M))==9
    assert all(tuple(map(sum,zip(*(M[i] for i in line)))) == (0,0) for line in lines)
    print("Both independent 14-level enumerators give the same 310 rank maps.")
    print("Exact row spaces by rectangle's 0-based index quadruple:",sorted(rank_cl.items()))
    print("The AP4-free example has these 14 values:",minmax_pat())
    print("All 8 magic-line coefficient sums are zero.")
if __name__ == '__main__':
    classify("frontier14.log","rankmap14.log")
