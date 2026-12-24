#!/usr/bin/env python3
"""Balanced unit triples: exact corrected p-th-power residue census."""
from collections import defaultdict
from itertools import combinations_with_replacement
from math import comb, isqrt
from hashlib import sha256
import json

def census(p):
    mod=p**3
    tab=[(pow(r,p,mod)-p*r)%mod for r in range(p)]
    assert all((tab[r]+tab[p-r])%mod==0 for r in range(1,p))
    groups=defaultdict(list)
    for tr in combinations_with_replacement(range(1,p),3):
        groups[sum(tab[v] for v in tr)%mod].append(tr)
    total=pairs=disjoint=unexpected=0
    ex=None
    for t in groups.values():
        total+=len(t)
        pairs+=comb(len(t),2)
        for i,uu in enumerate(t):
            for vv in t[:i]:
                ss=set(uu)&set(vv)
                if not ss:
                    disjoint+=1
                    ex=ex or (vv,uu)
                ok=False
                for h in ss:
                    x=list(uu);y=list(vv)
                    x.remove(h);y.remove(h)
                    ok|=sum(x)==sum(y)==p
                unexpected+=not ok
    return p,total,len(groups),pairs,disjoint,unexpected,ex

def independent(p):
    # No corrected-residue table: enumerate pairs, imposing exact balance
    # through a separately chosen last lift that can be negative.
    mod=p**3
    T=list(combinations_with_replacement(range(1,p),3))
    comparisons=matches=0
    bad=[]
    for i,L in enumerate(T):
        lval=sum(x**p for x in L)%mod
        for R in T[:i]:
            comparisons+=1
            d=sum(L)-sum(R)
            if d%p:continue
            x,y,z=R
            if (x**p+y**p+(z+d)**p-lval)%mod:continue
            matches+=1
            for c in set(L)&set(R):
                if sum(L)-c==sum(R)-c==p:break
            else:bad.append((R,L))
    return {'p':p,'pairs_tested':comparisons,'collisions':matches,'not_obvious':len(bad)}

if __name__=='__main__':
    ps=[p for p in range(7,98,2) if all(p%d for d in range(2,isqrt(p)+1))]
    results=[census(p) for p in ps]
    assert [r[0] for r in results if r[5]==0]==[11,17]
    for p in (11,17):
        B=independent(p)
        assert B['not_obvious']==0 and B['collisions']==(p-1)*comb((p-1)//2,2)
        print(json.dumps(B,sort_keys=True),flush=True)
    packet=json.dumps(results,separators=(',',':'))
    print(packet)
    print('SHA256',sha256(packet.encode()).hexdigest())
