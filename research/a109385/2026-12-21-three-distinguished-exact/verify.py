#!/usr/bin/env python3
"""Finite independent coefficient replay for three distinguished bits.

No old full-mask traversal. At endpoint b only special corners of
rank <= B-b can matter, even in maximality tests. Retain *all* ties
after every endpoint. At B=4,5 no structural assumption on masks.
"""
from itertools import product
from math import comb
from collections import defaultdict

def landscapes(d):
    n = 1 << d
    faces = tuple((u,v) for v in range(n) for u in range(n) if u & ~v == 0)
    fi = {f:i for i,f in enumerate(faces)}
    inside = tuple([e for e in range(n) if u & ~e == 0 and e & ~v == 0]
                   for u,v in faces)
    up = []
    for u,v in faces:
        choices = [(u ^ (1 << j),v) for j in range(d) if u & (1 << j)]
        choices += [(u,v | (1 << j)) for j in range(d) if not(v & (1 << j))]
        up.append(tuple(fi[x] for x in choices))
    top_rank = tuple(v.bit_count() for u,v in faces)
    return faces,inside,up,top_rank

def test(d,B):
    n = 1 << d
    _,inside,up,top_rank=landscapes(d)
    ranks = tuple(x.bit_count() for x in range(n))
    def bins(b):
        table=[]
        for mask in range(1 << (B+1)):
            if mask & (1<<b) == 0 or mask & (1<<(b+1)):
                table.append(None)
                continue
            a=b
            while a and mask & (1<<(a-1)): a-=1
            table.append((((1<<(b-a+1))-1)<<a,comb(b,a)))
        return table
    def make_score(b):
        table=bins(b)
        active=[i for i,r in enumerate(top_rank) if r <= B-b]
        def score(rows):
            masks=[0]*len(inside)
            for i in active:
                f=inside[i]; x=rows[f[0]]
                for v in f[1:]: x &= rows[v]
                masks[i]=x
            s=0
            for i in active:
                run=table[masks[i]]
                if run is None: continue
                cover,w = run
                if all(masks[j]&cover != cover for j in up[i]): s+=w
            return s
        return score
    retained=[(0,)*n]
    trace=[]
    for b in range(B,-1,-1):
        r=B-b
        new=[i for i,h in enumerate(ranks) if h==r]
        checked=0; best=-1; opt=[]
        score=make_score(b)
        for start in retained:
            row=list(start)
            for vs in product(range(1<<(b+1)), repeat=len(new)):
                for i,v in zip(new,vs): row[i]=v
                count=score(row)
                checked+=1
                if count>best: opt=[]; best=count
                if count==best: opt.append(tuple(row))
        retained=opt
        trace.append((best,checked,len(opt)))
    assert all(all(row[e] == row[0]>>ranks[e] for e in range(n)) for row in retained)
    sym=[tuple(j for j in range(B+1) if s[0] & (1<<j)) for s in sorted(set(retained))]
    return trace,sym

def main():
    answer={
      # B0..3 use the previous exact values, now verify tie shapes only
      0:([1],[(0,)]),
      1:([1,3],[(1,),(0,1)]),
      2:([2,6,6],[(1,2)]),
      3:([3,9,9,4],[(0,2,3)]),
      4:([6,18,18,6,1],[(0,2,3,4)]),
      5:([10,30,30,10,1,3],[(1,3,4,5),(0,1,3,4,5)])
    }
    for B,(cs,sets) in answer.items():
        trace,actual=test(3,B)
        assert [k[0] for k in trace]==cs
        assert set(actual)==set(sets)
        print(B,trace,actual,flush=True)

if __name__=="__main__": main()
