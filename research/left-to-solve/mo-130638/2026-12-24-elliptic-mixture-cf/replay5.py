#!/usr/bin/env python3
"""Exact independent finite phase and mixture identities."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
from random import Random

def main():
    rng=Random(130638)
    phi=0
    moment_count=diff_count=0
    records=[]
    for i in range(192):
        k=2+(i%13)
        t=sorted(Q(rng.randint(-40,40),rng.randint(1,15)) for _ in range(k))
        slopes=sorted(Q(rng.randint(0,40),rng.randint(1,15)) for _ in range(k))
        p=[Q(rng.randrange(1,11),rng.randrange(1,19)) for _ in range(k)]
        q=[a*b for a,b in zip(p,slopes)]
        d = sum(a*b for a,b in zip(t,q))*sum(p)-sum(a*b for a,b in zip(t,p))*sum(q)
        terms=[(t[b]-t[a])*(p[a]*q[b]-p[b]*q[a]) for a,b in combinations(range(k),2)]
        assert min(terms)>=0 and d==sum(terms)
        assert (d>0)==any(x>0 for x in terms)
        phi+=len(terms)
        records.append(str(d))
    for i in range(128):
        k=2+(i%7)
        x=[Q(rng.randrange(1,61),61) for _ in range(k)]
        w=[Q(rng.randrange(1,111),113) for _ in range(k)]
        seq=[sum(b*a**n for a,b in zip(x,w)) for n in range(18)]
        for n in range(16):
            det = seq[n]*seq[n+2]-seq[n+1]**2
            expect=sum(w[a]*w[b]*(x[a]*x[b])**n*(x[a]-x[b])**2 for a,b in combinations(range(k),2))
            assert det==expect and (det>0)==(len(set(x))>1)
            moment_count+=1
        for j in range(9):
            assert all(v==sum(b*(1-a)**j*a**n for a,b in zip(x,w)) and v>0 for n,v in enumerate(seq))
            diff_count+=len(seq)
            seq=[a-b for a,b in zip(seq,seq[1:])]
        records.append(str(seq[0]))
    print("Sorted-phase exact determinants:",192,"; nonnegative pair terms:",phi)
    print("Exact log-convex moment determinants:",moment_count,"; finite differences:",diff_count)
    print("Replay SHA256:",sha256("|".join(records).encode()).hexdigest())
    print("PASS")

if __name__=="__main__":
    main()
