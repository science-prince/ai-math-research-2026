#!/usr/bin/env python3
"""Independent exact reader for witness table. No search/optimizer used here."""
from fractions import Fraction
from pathlib import Path
from itertools import product
from math import comb
import json,sys

R,L,N,M,m=48,44,176,40,41
weights={i:Fraction(comb(N,5-i),comb(N,4)) for i in range(2,6)}
goal=(R-M)*L+L*sum(comb(R-M,i)*weights[i] for i in weights)

def check(tab):
    expected=[(t,h) for t in range(5) for h in range(4+t,382//(R-t)+1)]
    assert [(t,h) for t,h,_ in tab["rows"]]==expected
    assert 381<goal<382 and goal-352==Fraction(3697768,125425)
    min_gap=None; profiles=modes=impossible=0
    split_coverage=short_coverage=0
    margins={}
    for t,h,runs in tab["rows"]:
        start=0
        for span,b,zs in runs:
            assert span>=1 and 0<=b<R-t
            for E in range(start,start+span):
                profiles+=1
                K=E//(R-t-b)
                kps=[(0,0)]+[(k,p) for k in range(1,K+1) for p in range(1,k+1)]
                assert len(kps)==len(zs)
                for (k,p),z in zip(kps,zs):
                    modes+=1
                    e=h-t
                    if p==k:
                        # Reserve an injection of all thin supports, without
                        # pre-assigning those columns to actual matching edges.
                        V=R-t-k; C=L-h; q=m-(t+C); nominal_rows=R-t-z
                        after=E; eff_deleted=z
                    else:
                        prior=min((k-p+j)*(R-t-min(j,b))+(p-j)*(R-t-b)
                                  for j in range(1,p+1))
                        if prior>E:
                            assert z==0
                            impossible+=1
                            continue
                        # Previously matched p thin columns are fixed;
                        # the k-p others are discarded.
                        V=R-t-p; C=L-h-k; q=m-(t+p+C); nominal_rows=V-z
                        after=E-prior; eff_deleted=p+z
                        short_coverage+=1
                    assert q>=1 and q<=e and 2*q<=z<=V and nominal_rows>=C
                    for hh in range(1,C+1):
                        assert hh*(nominal_rows+1-hh)>after or eff_deleted+hh-1<=b
                    for j in range(q):
                        v=V-2*j
                        witness_pairs=e-j
                        total=max(witness_pairs*comb(v,2),
                                  min((e-1)*comb(V,2),e*comb(V-2,2)) if q==2 else 0)*weights[2]
                        for i in (3,4,5):
                            if 2*j+i*(q-j)<=z and i*(q-j)<=v:
                                total+=Fraction(e-j,q-j)*comb(v,i)*weights[i]
                        if j==q-1 and z>=2*j+6 and v>=6:
                            total+=Fraction(C,2)*comb(v,3)*weights[3]
                            split_coverage+=1
                        margin=total+E+(R-t)*h-goal
                        assert margin>0,(t,h,E,b,k,p,z,j,margin)
                        if min_gap is None or margin<min_gap[0]:
                            min_gap=margin, (t,h,E,b,k,p,z,j)
                margins[(t,h,E)]=modes
            start+=span
        assert start==382-(R-t)*h
    assert profiles==tab["profiles"] and modes==tab["modes"]
    print("checked",len(expected),"bands",profiles,"normal-zero profiles",modes,"modes")
    print("impossible thin-rank modes",impossible,"certified short modes",short_coverage,
          "normal-split branch charges",split_coverage)
    print("minimum exact positive margin",min_gap)
    print("target",goal,"star",comb(224,5)-comb(184,5))

if __name__=='__main__':
    if len(sys.argv)>1:
        check(json.loads(sys.argv[1]))
    else:
        check(json.loads(Path(__file__).with_name('table.json').read_text()))
