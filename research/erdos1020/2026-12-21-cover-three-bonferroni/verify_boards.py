#!/usr/bin/env python3
"""Independent augmenting-path replay of the third-cover Hall shell."""
from itertools import combinations
from math import comb
from random import Random

def bits(n):
    while n:
        b=n & -n
        yield b
        n-=b

def all_masks(r,k):
    return tuple(sum(1<<i for i in c) for c in combinations(range(r),k))

def has_sdr(columns, remove=0):
    C=[x & ~remove for x in columns]
    C.sort(key=int.bit_count)
    owner={}
    current_seen=0
    def augment(i):
        nonlocal current_seen
        for v in bits(C[i] & ~current_seen):
            # An earlier recursive walk may have seen this row meanwhile.
            if v & current_seen:
                continue
            current_seen|=v
            if v not in owner or augment(owner[v]):
                owner[v]=i
                return True
        return False
    for i in range(len(C)):
        current_seen=0
        if not augment(i):
            return False
    return True

def drop(C,j):
    return C[:j]+C[j+1:]

def erase(C,k,rng):
    C=list(C)
    where=[(i,b) for i,x in enumerate(C) for b in bits(x)]
    for (i,b) in rng.sample(where,k):
        C[i]^=b
    return C

def zeros(C,R):
    return len(C)*R-sum(x.bit_count() for x in C)

def exhaustive_sdr_small():
    r=4
    from itertools import permutations,product
    for c in range(1,5):
        pairs=tuple(permutations([1<<i for i in range(r)],c))
        for C in product(range(1<<r),repeat=c):
            exact=any(all(C[i]&R[i] for i in range(c)) for R in pairs)
            assert has_sdr(C)==exact
    return sum((1<<r)**c for c in range(1,5))

def run(m,nrep,rng):
    R=m+2; allv=(1<<R)-1; K0=comb(m,2); K=K0-1
    P=all_masks(R,2)
    counts=[0]*8
    for k in range(nrep):
        v,w,z=rng.sample(tuple(bits(allv)),3)
        # Outermost q=m: three globally dead rows and ≤2 further zeroes.
        C=erase([allv^(v|w|z)]*m,k%3,rng)
        assert not has_sdr(C)
        for j in (range(m) if m==7 else rng.sample(range(m),4)):
            assert all(has_sdr(drop(C,j),D) for D in (v|w,v|z,w|z,v|w|z))
        counts[0]+=1
        # q=3: three special columns on a two-row set.
        C=erase([v|w]*3+[allv]*(m-3),k%3,rng)
        assert not has_sdr(C)
        j=next(j for j in range(3) if has_sdr([C[i] for i in range(3) if i!=j]))
        witness=[D for D in P if not D&(v|w)]
        assert len(witness)==K0
        for D in witness if m==7 else rng.sample(witness,8):
            assert has_sdr(drop(C,j),D)
        counts[1]+=1
        # q=2, nonzero distinguished pair: allow the tight one-small-column obstruction.
        initial=[v,v]+[allv]*(m-2)
        if k%4==0:
            initial[2]=v|w  # m zeros
            C=initial
        else:
            C=initial[:2] + erase(initial[2:], k%(m+1),rng)
        assert not has_sdr(C) and zeros(C,R)<=3*m+2
        assert sum(has_sdr(drop(C,0),D) for D in P if D&v==0)>=K0
        counts[2]+=1
        # q=1 without two globally dead rows: multiple failure modes, including
        # all pairs that meet a shared two-row support, and all pairs inside a triple.
        rem=k%5
        if rem==0:
            C=[0,v|w,v|w]+[allv]*(m-3)
        elif rem==1:
            C=[0,v,v|w|z]+[allv]*(m-3)
        elif rem==2:
            C=[0,v|w,v|w|z]+[allv]*(m-3)
        elif rem==3:
            C=[0,v]+[allv]*(m-2)
        else:
            C=[0]+erase([allv]*(m-1),k%(2*m+1),rng)
        assert zeros(C,R)<=3*m+2 and not has_sdr(C)
        assert allv ^ (allv & __import__('functools').reduce(int.__or__, C[1:])) == 0
        assert sum(has_sdr(C[1:],D) for D in P)>=K0
        counts[3]+=1
        # q=1, mixed in two globally dead rows: single and double replacement.
        C=[0]+erase([allv^(v|w)]*(m-1),k%3,rng)
        for D in P if m==7 else rng.sample(P,16):
            assert has_sdr(C[1:],D)==bool(D&(v|w))
        for u in bits(allv^(v|w)):
            assert has_sdr(C[1:],v|w|u)
        for l in (range(1,m) if m==7 else rng.sample(range(1,m),4)):
            free=[D for D in P if not D&(v|w)]
            for D in free if m==7 else rng.sample(free,4):
                assert has_sdr(drop(C,l)[1:],(v|w)|D)
        counts[4]+=1
        # Low-hole second layer: every pair and triple is omittable.
        C=[0]+erase([allv]*(m-1),k%(m-1),rng)
        assert zeros(C,R)<=2*m
        for D in (P if m==7 else rng.sample(P,12)):
            assert has_sdr(C[1:],D)
        triple=all_masks(R,3)
        for D in (triple if m==7 else rng.sample(triple,12)):
            assert has_sdr(C[1:],D)
        counts[5]+=1
        # Two empties: matroid square after removing four rows.
        four=all_masks(R,4)
        mode=k%3
        active=[allv]*(m-2)
        if mode==0:
            active=erase(active,k%(m-2),rng)
            expected=lambda X: True
        elif mode==1:
            active=[allv^v]*(m-2)
            expected=lambda X: bool(X&v)
        else:
            S=rng.choice(four)
            active[0]=S
            expected=lambda X: X!=S
        cases=four if m==7 else rng.sample(four,40)
        for X in cases:
            assert has_sdr(active,X)==expected(X)
        # Sharp support fixtures for the cross-part of the two-empty classification.
        if mode==0:
            left=[v|w];right=[D for D in P if D&(v|w)]
            assert len(P)-len(right)==K0
        elif mode==1:
            left=right=[D for D in P if D&v==0]
            assert len(P)-len(right)==R-1
        else:
            F,G=tuple(bits(S))[:2],tuple(bits(S))[2:]
            left=[sum(F)];right=[D for D in P if D&sum(F) or D==sum(G)]
            assert len(P)-len(right)==K
        for L in left:
            for D in right:
                if not L&D:
                    assert not expected(L|D)
        counts[6]+=1
        # At q=2 with one empty, the other singleton and the q=2 dispatch
        # are tested without relying on the q=1 branch.
        C=[0,v]+erase([allv]*(m-2),k%m,rng)
        assert zeros(C,R)<=3*m+2 and not has_sdr(C)
        assert sum(has_sdr(drop(C,0),D) for D in P if not D&v)>=K0
        counts[7]+=1
    return counts

if __name__=='__main__':
    print('independent injection comparison:',exhaustive_sdr_small(),'boards')
    rng=Random(102043)
    for m,nrep in [(7,60),(41,36)]:
        c=run(m,nrep,rng)
        print('m=',m,'8 category counts',c,'total',sum(c))
