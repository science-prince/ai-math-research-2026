#!/usr/bin/env python3
"""Exact independent verifier of Cover 49. No search for cutoffs or dependencies."""
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
import json, sys

R, M, L, N = 49, 40, 43, 175
Q = M + 1
def C(n, k):
    return comb(n, k) if n >= k >= 0 else 0
weight = {i: F(C(N, 5-i), C(N, 4)) for i in range(2, 6)}
packet = {i: F(43, 44)*weight[i] for i in weight}
target = (R-M)*L + L*sum(C(R-M,i)*weight[i] for i in weight)
head = target.numerator // target.denominator

def all_hall(rows, columns, holes, deleted, thin_bound):
    return rows >= columns >= 0 and all(
        u*(rows-u+1) > holes or deleted+u-1 <= thin_bound
        for u in range(1,columns+1))

def split_charge(row_count):
    """Combined two/one-exterior and two/two-exterior complementary tests."""
    return (F(C(row_count,3),2)*packet[3] +
            min(C(row_count,2)*packet[2], C(row_count,4)*packet[4]))

def must_miss(r0, c, holes, pre, protected, b, e, q, z, j):
    v = r0-pre-protected-2*j
    need = q-j
    es = e-j
    special = {2:es*C(v,2)*packet[2]}
    if j <= 1: # If j=1, cross intersection across all eligible stems.
        special[2] = max(special[2], min((e-1)*C(v+2*j,2),
                                          e*C(v+2*j-2,2))*packet[2])
    for i in (3,4,5):
        special[i] = F(0)
        if i*need <= min(v, z-2*j):
            sample=min(es,v//i)
            mu = F(es*(sample-need+1),sample)*C(v,i)
            if need == 2:
                mu = max(mu, min((es-1)*C(v,i),es*C(v-i,i)))
            special[i] = mu*packet[i]
            if i == 5:
                pop = v//5
                special[i] = max(special[i], L*weight[i]*C(v,i)*F(pop-need+1,pop))

    # A Hall test may omit the columns that are to be split.
    def deletion_ok(zadd, drop, ignore_last=False):
        cols = c-drop
        rows = r0-pre-2*j-zadd
        return zadd <= v and rows >= cols >= int(ignore_last) and all_hall(
            rows, cols-int(ignore_last), holes, pre+2*j+zadd, b)

    normal = F(0)
    if deletion_ok(6*need, need):
        normal = (c-need+1)*split_charge(v-6*(need-1))

    # A protected row retains a neighbor when only nonthin columns split.
    # A possible remaining isolated row must have at least c-2 original holes.
    d, cn = c-2, c-protected
    if need==2 and cn>=2 and d>=1 and holes<2*d and deletion_ok(12,2,True):
        fixed = (cn-1)*split_charge(v-6)
        u = v-1
        no_anchor = cn*(C(u,2)*packet[3] +
            min(C(u,1)*packet[2], C(u,4)*packet[4]) +
            min(C(u,2)*packet[2], C(u,3)*packet[4]))
        normal = max(normal, min(fixed, no_anchor))

    if need==2:
        absence = F(0)
        alternatives = []
        for i in (3,4,5):
            if deletion_ok(i+6,1):
                alternatives.append(absence + max(normal, c*split_charge(v-i)))
                a = (es*packet[i] if i<5 else L*weight[i])*C(v,i)
                absence += max(F(0),a-special[i])
        alternatives.append(absence+normal)
        normal = min(alternatives)
    return sum(special.values()) + normal

def replay(table):
    least = None; worst = None; pure_hall = []
    nprofile = nm = ncase = badcase = skip = 0
    target_bands = [(t,h) for t in range(M)
                      for h in range(L-M+t, min(L,head//(R-t))+1)]
    assert [(t,h) for t,h,_ in table] == target_bands
    assert target == F(53240643,125425) and 424 < target < 425
    assert min(u*(43-u) for u in range(1,41)) == 42 > head-9*43
    for t,h,runs in table:
        E = 0
        for span,b in runs:
            assert span >= 1
            for _ in range(span):
                nprofile += 1
                r0,c0=R-t,L-h
                if t==39:
                    assert b == -1 and (h,c0,r0)==(42,1,10) and E <= 4
                    assert min(u*(42-u) for u in range(1,t+1)) >= 41 > 4
                    margin=r0*h+E+h*C(r0-1,2)*packet[2]-target
                    assert margin>=F(1,25)
                    least=margin if least is None else min(least,margin)
                    E += 1
                    continue
                assert 0<=b<r0
                kmax=min(c0,E//(r0-b))
                pairs=[(0,0)]+[(k,p) for k in range(1,kmax+1) for p in range(1,k+1)]
                for k,p in pairs:
                    nm += 1
                    if p==k:
                        pre,protected,c,holes=0,k,c0,E
                    else:
                        spent=min((k-p+i)*(r0-min(i,b))+(p-i)*(r0-b) for i in range(1,p+1))
                        if spent>E:
                            skip += 1
                            continue
                        pre,protected,c,holes=p,0,c0-k,E-spent
                    e=h-t+1+k-p
                    q=Q-(t+pre+c)
                    assert 1<=q<=e
                    V=r0-pre-protected
                    legal=[z for z in range(2*q,V+1) if all_hall(r0-pre-z,c,holes,pre+z,b)]
                    assert legal,(t,h,E,b,k,p,'Hall')
                    z=max(legal)
                    for j in range(q):
                        ncase += 1
                        margin=r0*h+E+must_miss(r0,c,holes,pre,protected,b,e,q,z,j)-target
                        if margin < F(1,25):
                            assert (t,h,b,k,p,j)==(0,5,0,0,0,1) and E<=9 and margin > -10
                            badcase += 1
                            worst=margin if worst is None else min(margin,worst)
                        else:
                            least=margin if least is None else min(least,margin)
                E+=1
        assert E==head-(R-t)*h+1
    assert nprofile==2763 and badcase==10
    assert C(223,5)-C(183,5)==2774119998 < C(204,5)==2802350040
    assert C(224,5)-C(184,5)==2829198008 > C(204,5)
    # Every reverse mixed-pattern partition has at most five mixed regular packets.
    reverse_per_rank=max(2*C(a,2)*C(b,2) for a,b in product(range(6), repeat=2) if a+b<=5)
    assert reverse_per_rank==6
    forward=C(4,2)*C(38,2)*2*4**4
    reverse=4*reverse_per_rank
    assert (forward,reverse)==(2159616,24) and F(forward,25)>10*reverse
    # If five empties survive two exchanges, both modified empty packets
    # carry low points and both modified nonempty packets carry a high point.
    assert all((sum(b)==2 and sum(not x for x in b)==2) for b in product((0,1),repeat=4)
               if 3+sum(b)==5)
    # The one-5-packet splice uses exactly 13 rows, leaving a square 36x36 Hall board.
    assert 5+6+2==13 and R-13==38-2==36>9
    print("target",target,"non-pure board profiles",nprofile,"bands",len(table),
          "cutoff runs",sum(len(x[2]) for x in table))
    print("thin-rank states",nm,"impossible",skip,"matching-size cases",ncase)
    print("least strict rational margin",least,"exceptional states",badcase,"worst",worst)
    print("forward/reverse multiplicity",forward,reverse,
          "guaranteed score-pay multiple",F(forward,25*reverse))
    print("exact crossover extrema",C(204,5),C(224,5)-C(184,5))
    print("geometry/matching/charging deductions are paper proofs, not OMA Lean.")

if __name__ == '__main__':
    table = (json.loads(sys.argv[1]) if len(sys.argv)>1 else
             json.loads(Path(__file__).with_name('Table.json').read_text()))
    replay(table)
