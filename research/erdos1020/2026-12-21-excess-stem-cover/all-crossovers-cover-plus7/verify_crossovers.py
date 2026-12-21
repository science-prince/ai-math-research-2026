#!/usr/bin/env python3
"""Independent rational checker for the finite outside-stem certificate.
The cutoff table is a witness; no optimizer, original archive, or network needed."""
from collections import Counter
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import json, sys

def verify(data):
    xx = data["first_crossovers"]
    tables = data["exceptional_cutoffs"]
    assert len(xx) == 260
    expected_exceptions = []
    counts=Counter()
    min_margin=None
    for m,n in enumerate(xx,41):
        star=lambda v:comb(v,5)-comb(v-m+1,5)
        cl=comb(5*m-1,5)
        assert 5*m<n and 2*n<14*(m-1) and star(n-1)<cl<=star(n)
        R=m+7; N=n-R; L=N//4
        assert L>=m
        M=m-1; a=8
        ws={i:Q(comb(N,5-i),comb(N,4)) for i in range(2,6)}
        Delta=L*sum(comb(a,i)*ws[i] for i in ws)
        assert 0<Delta<L-1
        d=L-R; W0=a*L+Delta
        if d>=1 and Delta<L-a-1: 
            counts["positive-gap"]+=1
            continue
        if d==0 and Delta<m-2 and a*comb(R,2)*ws[2]>Delta:
            counts["square"]+=1
            continue
        if d==-1 and Delta<m-3 and (a-1)*comb(R-1,2)*ws[2]>M+Delta and a+min((a-1)*comb(R,2),a*comb(R-2,2))*ws[2]>Delta:
            counts["one-short"]+=1
            continue
        expected_exceptions.append(m)
        assert tables[len(expected_exceptions)-1][0]==m
        rows=tables[len(expected_exceptions)-1][1]
        D0=int(W0)
        domain=[(t,h) for t in range(M) for h in range(L-M+t,L+1) if (R-t)*h<=D0]
        assert [(t,h) for t,h,_ in rows]==domain
        assert 2<=-d<=4 and all(t<=-d for t,h in domain)
        for t,h,runs in rows:
            counts["bands"]+=1
            R0=R-t; C0=L-h; e=h-t
            assert 1<=e<=8
            pos=0
            for span,b in runs:
                assert span>=1 and 0<=b<R0
                counts["cutoff-runs"]+=1
                for E in range(pos,pos+span):
                    counts["zero-profiles"]+=1
                    for k in range(E//(R0-b)+1):
                        for p in (range(1,k+1) if k else [0]):
                            counts["thin-rank-modes"]+=1
                            if p==k:
                                reserve_for_reason=0
                                unavailable=k
                                C=C0; owed=m-(t+C)
                                remain=E
                            else:
                                forced=min((k-p+i)*(R0-min(i,b))+(p-i)*(R0-b) for i in range(1,p+1))
                                if forced>E:
                                    counts["impossible-rank-modes"]+=1
                                    continue
                                counts["short-rank-modes"]+=1
                                reserve_for_reason=p
                                unavailable=p
                                C=C0-k; owed=m-(t+p+C)
                                remain=E-forced
                            start=R0-reserve_for_reason
                            avail=R0-unavailable
                            assert 1<=owed<=e
                            # Directly enumerate deletion budgets and literally check every Hall set size:
                            feasible=[]
                            for z in range(2*owed, min(avail,start-C)+1):
                                B=start-z; effective=reserve_for_reason+z
                                if all(u*(B-u+1)>remain or effective+u-1<=b for u in range(1,C+1)):
                                    feasible.append(z)
                            assert feasible,(m,t,h,E,b,k,p)
                            z=max(feasible)
                            for j in range(owed):
                                v=avail-2*j; left=e-j
                                pairs=left*comb(v,2)
                                if owed==2:
                                    pairs=max(pairs,min((e-1)*comb(avail,2), e*comb(avail-2,2)))
                                S=pairs*ws[2]
                                for i in (3,4,5):
                                    demand=i*(owed-j)
                                    if demand<=v and 2*j+demand<=z:
                                        S+=Q(left,owed-j)*comb(v,i)*ws[i]
                                if j+1==owed and 6<=v and 2*j+6<=z:
                                    S+=Q(C,2)*comb(v,3)*ws[3]
                                    counts["split-payments"]+=1
                                margin=(R0*h+E)+S-W0
                                assert margin>0,(m,t,h,E,b,k,p,j,margin)
                                row=(margin,(m,t,h,E,b,k,p,j,z))
                                if min_margin is None or row<min_margin:min_margin=row
                pos+=span
            assert pos==D0-R0*h+1
    assert [m for m,_ in tables]==expected_exceptions==list(range(41,66))
    assert sum(counts[k] for k in ("positive-gap","square","one-short"))==235
    print("260 exact first crossovers; exceptional:",len(expected_exceptions))
    print(dict(counts))
    print("minimum exceptional strict margin:",min_margin)
if __name__=="__main__":
    verify(json.loads(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name("table.json").read_text()))
