#!/usr/bin/env python3
"""Exact finite replay of the cross-coordinate classification and Dyck-path bijection."""
from itertools import product, groupby, combinations_with_replacement
from collections import Counter
from math import comb
from random import Random

def sat(P, E):
    n = len(P)
    return frozenset((i,j) for i,j in product(range(n), repeat=2)
                     if any(P[i][a] and P[b][j] for a,b in E))

def factor(f):
    return all(any(a==i and (b,j) in f for a,b in f) for i,j in f)

def direct(P, E, m):
    n = len(P)
    ps = [(i,j) for i,j in product(range(n), repeat=2) if P[i][j]]
    words = [x for x in product(range(m), repeat=n)
             if all(x[i] <= x[j] for i,j in ps)]
    rows = [tuple(k for k,y in enumerate(words)
             if all(x[i] < y[j] for i,j in E)) for x in words]
    as_bits = [sum(1 << k for k in row) for row in rows]
    trans = all(not(as_bits[k] & ~as_bits[j]) for j, row in enumerate(rows) for k in row)
    irrefl = all(not (s >> j) & 1 for j,s in enumerate(as_bits))
    return trans,irrefl,tuple(as_bits)

def matrix_rel(n, mask):
    return frozenset((i,j) for i,j in product(range(n), repeat=2)
                     if (mask >> (n*i+j)) & 1)

def direct_test():
    tested = 0
    for n in range(1,4):
        for name, pre in [('discrete', lambda i,j:i==j), ('sorted', lambda i,j:i<=j)]:
            P = [[pre(i,j) for j in range(n)] for i in range(n)]
            signatures = {}
            count_strict = set()
            for mask in range(2**(n*n)):
                E = matrix_rel(n,mask)
                F = sat(P,E)
                t,i,rows = direct(P,E,5)
                assert t == factor(F)
                assert (t and i) == (factor(F) and bool(F))
                assert signatures.setdefault(rows,F) == F
                if t and i: count_strict.add(rows)
                tested += 1
            assert len(set(signatures.values())) == len(signatures)
            if name=='sorted':
                assert len(count_strict) == comb(2*n+2,n+1)//(n+2)-1
            print('direct',name,n,'distinct',len(signatures),'strict',len(count_strict))
    P = [[i==j or i==0 or j==3 for j in range(4)] for i in range(4)]
    rng = Random(106892)
    for mask in rng.sample(range(2**16), 128):
        E=matrix_rel(4,mask)
        F=sat(P,E)
        t,i,_=direct(P,E,5)
        assert t == factor(F)
        assert (t and i) == (factor(F) and bool(F))
        tested+=1

    P = [[i==j for j in range(4)] for i in range(4)]
    sharp=frozenset({(0,1),(1,1),(2,3),(2,2),(0,3)})
    assert direct(P,sharp,4)[0]
    assert not direct(P,sharp,5)[0]
    x=(2,0,0,0); y=(1,3,1,3); z=(4,4,4,2)
    assert all(x[i]<y[j] and y[i]<z[j] for i,j in sharp)
    assert not all(x[i]<z[j] for i,j in sharp)
    print('direct relation fixtures',tested,'including diamond preorder; four/five sharpness passed')

def from_f(f):
    B=T=0
    path=[]
    for v, group in groupby(f):
        b = sum(1 for _ in group)
        B += b
        assert B >= v
        path.extend([1]*b)
        path.extend([-1]*(v-T))
        T=v
    return tuple(path)

def from_path(path):
    f=[]; down=up=0
    for s,group in groupby(path):
        length=sum(1 for _ in group)
        if s==1:
            assert up==0
            up=length
        else:
            down+=length
            f.extend([down]*up)
            up=0
    assert up==0
    return tuple(f)

def dyck(n):
    def walk(u,d,p):
        if u==d==n:
            yield p
        else:
            if u<n: yield from walk(u+1,d,p+(1,))
            if d<u: yield from walk(u,d+1,p+(-1,))
    return walk(0,0,())

def counts():
    overall=examined=0
    for N in range(1,12):
        seen=set()
        peaks=Counter()
        for prefix in combinations_with_replacement(range(1,N+1),N-1):
            f=prefix+(N,)
            examined+=1
            if any(f[v-1]>v for v in set(f)): continue
            p=from_f(f)
            assert len(p)==2*N and sum(p)==0
            assert p not in seen and f==from_path(p)
            seen.add(p); peaks[len(set(f))]+=1
        assert len(seen)==comb(2*N,N)//(N+1)
        if N<=8:
            assert seen==set(dyck(N))
        for k in range(1,N+1):
            assert peaks[k]==comb(N,k)*comb(N,k-1)//N
        print('sorted n',N-1,'maps incl empty',len(seen),'strict',len(seen)-1,'by peaks',tuple(peaks[k] for k in range(1,N+1)))
        overall+=len(seen)
    print('threshold candidates',examined,'valid maps bijectively checked',overall)
if __name__=='__main__':
    direct_test()
    counts()
