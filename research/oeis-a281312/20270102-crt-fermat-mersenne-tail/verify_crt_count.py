#!/usr/bin/env python3
"""Independent standard-library CRT model count; set-based states, exact integers."""
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from math import lcm, prod
import json
import sys
from pathlib import Path

def factor_powers(n):
    a={}
    p=2
    while p*p<=n:
        if n%p==0:
            k=1
            while n%p==0:
                n//=p;k*=p
            a[p]=k
        p+=1 if p==2 else 2
    if n>1:a[n]=n
    return a

def count(rows):
    mods=[factor_powers(m) for p,m,a in rows]
    by=defaultdict(list)
    for i,fs in enumerate(mods):
        for q,d in fs.items():
            by[q].append((i,d,rows[i][2]%d))
    order=sorted(by,key=lambda q:(-len(by[q]),max(t[1] for t in by[q]),q))
    places={q:i for i,q in enumerate(order)}
    end=[set() for q in order]
    for j,fs in enumerate(mods):
        end[max(places[q] for q in fs)].add(j)
    allid=frozenset(range(len(rows)))
    groups=[]; widths=[]
    for q in order:
        qm=max(t[1] for t in by[q]);widths.append(qm)
        tab=Counter()
        for r in range(qm):
            denied=frozenset(j for j,d,a in by[q] if r%d!=a)
            tab[allid-denied]+=1
        groups.append(tuple(tab.items()))
    total=prod(widths)
    assert total==lcm(*(m for p,m,a in rows))
    suffix=[1]*(len(order)+1)
    for j in range(len(order)-1,-1,-1):
        suffix[j]=suffix[j+1]*widths[j]
    @cache
    def solve(i,active):
        if not active:return suffix[i]
        ans=0
        for keep,weight in groups[i]:
            after=active&keep
            if not after&end[i]:
                ans+=weight*solve(i+1,after)
        return ans
    remain=solve(0,allid)
    return total,remain,solve.cache_info().currsize

def main():
    source=json.loads(Path(sys.argv[1]).read_text())
    labels=sys.argv[2:] or list(source)
    for name in labels:
        row=source[name]; clauses=row["cert"]
        for p,m,a in clauses:
            assert 1<p<2**20 and 0<=a<m and pow(2,m,p)==1 and pow(2,a,p)==(-3)%p
        for p,m,a in source["baseline"]["cert"]:
            assert any(m%d==0 and a%d==r for q,d,r in clauses)
        total,left,nodes=count(clauses)
        assert total==int(row["total"]) and left==int(row["remaining"])
        f=Fraction(left,total)
        assert list(map(str,(f.numerator,f.denominator)))==row["ratio"]
        print(json.dumps({"case":name,"conditions":len(clauses),"period":str(total),
            "survivors":str(left),"ratio":[str(f.numerator),str(f.denominator)],
            "fractionRounded":round(float(f),13),"independentSetStates":nodes}),flush=True)

if __name__=="__main__":main()
