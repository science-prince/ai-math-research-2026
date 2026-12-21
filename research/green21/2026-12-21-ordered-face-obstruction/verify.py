#!/usr/bin/env python3
"""Exact certificates for the three-face Ramsey pullback, no dependencies."""
import json
import random
from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path

FACES = ((0, 1, 2, 3), (1, 2, 3, 4), (0, 1, 3, 4))
DATA = json.loads(Path(__file__).with_name('certificate.json').read_text())

def face_apply(x, e):
    return tuple(x[i] for i in e)

def verify_polynomial():
    rhs = Counter()
    for t, weight in DATA['row_weights']:
        assert len(t)==5 and list(t)==sorted(set(t)) and 0 <= t[0] and t[-1]<9
        for ei,ej,scalar in weight:
            assert ei>=0 and ej>=0 and scalar!=0
            for e, db, dc in zip(FACES,(0,1,0),(0,0,1)):
                rhs[face_apply(t,e),ei+db,ej+dc] += scalar
    lhs=Counter()
    for k,factor in enumerate((1,2,1)):
        for db,dc in ((0,0),(1,0),(0,1)):
            lhs[(0,1,2,3),db,dc+k] += factor
    assert {k:v for k,v in rhs.items() if v}==dict(lhs)
    return len(DATA['row_weights']),len(rhs),len(lhs)

def verify_controls():
    p=79; coeff=(1,1,p-3)
    nonempty_subsums={sum(coeff[i] for i in range(3) if (t>>i)&1)%p for t in range(1,8)}
    assert 0 not in nonempty_subsums
    minheight=min(sum(x*c%p for c in coeff) for x in range(1,p))
    assert minheight==53 and p>9  # H1's height parameter
    keys=list(combinations(range(8),4))
    assert len(DATA['n8_mod79'])==len(keys)
    table=dict(zip(keys,DATA['n8_mod79']))
    assert all(0<x<p for x in table.values())
    count8=0
    for t in combinations(range(8),5):
        assert sum(c0 * table[face_apply(t,e)] for c0,e in zip(coeff,FACES))%p==0
        count8 += 1
    q=17; ring=q*q; count9=0
    sq=(1,1,-1-q)
    assert all(sum(sq[i] for i in range(3) if (mask>>i)&1)%ring for mask in range(1,8))
    assert ((1+sq[2])**2)%ring==0
    for t in combinations(range(9),5):
        f=lambda x:x[2]-x[1]+q*(x[3]-x[0])
        outputs=[f(face_apply(t,e)) for e in FACES]
        assert all(x%q for x in outputs)
        assert sum(c0*x for c0,x in zip(sq,outputs)) == -ring*(t[4]-t[0])
        count9 += 1
    assert (1+5-3*2)%p==0  # single equation is not an obstruction
    return minheight,len(keys),count8,count9

def colex(s):
    return sum(1<<i for i in s)

def verify_image():
    checks=0
    for m in range(1,8):
        for d in range(1,min(4,m)+1):
            edges=list(combinations(range(m),d))
            for Slen in range(d+1):
                for S in combinations(range(d),Slen):
                    x=colex(S)
                    E=[frozenset(e) for e in edges]
                    all_im=[frozenset(face_apply(e,S)) for e in edges]
                    for ims in combinations_with_replacement(range(len(edges)),3):
                        T=min((all_im[j] for j in ims),key=colex)
                        eq=0
                        for j in ims:
                            if T<=E[j]:
                                pull=tuple(i for i,v in enumerate(edges[j]) if v in T)
                                assert colex(pull)<=x
                                if pull==S: eq+=1
                        assert eq>0
                        checks+=1
    return checks

def valid(bundle,gap,N):
    left=0
    for lo,hi in bundle:
        assert hi>=lo and lo-left>=gap
        left=hi
    assert N+1-left>=gap

def verify_spacing():
    rng=random.Random(211)
    checks=0
    for _ in range(1500):
        m=rng.randint(1,10); d=rng.randint(1,m); ell=rng.randint(1,8)
        L=(m+1)*ell
        S=sorted(rng.sample(range(d), rng.randint(0,d)))
        es=[tuple(sorted(rng.sample(range(m),d))) for j in range(3)]
        T=min((face_apply(e,S) for e in es),key=colex)
        source=[]; right=0
        for i in range(d):
            lo=right+L+rng.randrange(40)
            hi=lo+(rng.randrange(40) if i in S else 0)
            source.append((lo,hi));right=hi
        N=right+L-1+rng.randrange(100)
        valid(source,L,N)
        ambient=[];right=0
        siter=iter([source[i] for i in S])
        for i in range(m):
            if i in T: new=next(siter)
            else: new=(right+ell,right+ell)
            ambient.append(new);right=new[1]
        valid(ambient,ell,N)
        for e in es:
            if face_apply(e,S)!=T: continue
            target=[ambient[k] for k in e]
            valid(target,ell,N)
            assert [source[k] for k in S]==[target[k] for k in S]
            minjoint=[min(a,b) for a,b in zip(source,target)]
            valid(minjoint,ell,N)
            for end in (source,target):
                cur=list(minjoint)
                for i in reversed(range(d)):
                    if i in S: continue
                    assert cur[i][0]<=end[i][0]
                    pair=cur.copy(); pair[i]=(cur[i][0],end[i][0])
                    valid(pair,ell,N)
                    cur[i]=end[i]
                    valid(cur,ell,N)
                assert cur==end
            checks+=1
    return checks

def main():
    print('polynomial: rows, accumulated entries, nonzero terms',*verify_polynomial())
    print('controls: min height, N8 faces, N8 equations, prime-square N9 equations',*verify_controls())
    print('colex pivot checks',verify_image())
    print('spacing and coordinatewise swaps',verify_spacing())

if __name__=='__main__': main()
