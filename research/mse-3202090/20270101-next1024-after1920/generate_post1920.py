#!/usr/bin/env python3
"""Generate verified-format period data for the next 1,024 q-grid indices."""
from collections import defaultdict
from functools import cache
from math import gcd,isqrt
from pathlib import Path
import json

J=1920
W=1024
qs=[25+24*(J+i) for i in range(W)]
primes=[]
for i in range(2,5001):
    if all(i%d for d in primes if d*d<=i): primes.append(i)
factors=[p for p in primes if 5<=p<=isqrt(qs[-1])]
ps=[p for p in primes if p>=5]
priority={
120:[5,61,17,41,7,31,11,13,241,73,37,181],
360:[5,73,181,37,61,17,41,7,19,31,11,13],
2520:[5,7,13,17,19,31,37,41,61,71,73,127,181,211,241,421,631,2521]}
mods={D:top+[p for p in ps if p not in top] for D,top in priority.items()}
assert all(p in ps for w in mods.values() for p in w)
img={p:{(x*x*x-x)%p for x in range(p)} for p in ps}
@cache
def period(p,a,D):
    if a==0:return None
    d=gcd(p-1,D)
    s=pow(a,d,p)
    h=1 if s==1 else 2 if s*s%p==1 else 3 if pow(s,3,p)==1 else 0
    return (d,h) if h else None

P={D:defaultdict(lambda:[defaultdict(set),set()]) for D in mods}
counts=defaultdict(int)
def filter_level(D,j,q,phases):
    out=[]
    for e in phases:
        counts[D,'tests']+=1
        for l in mods[D]:
            a=q%l
            v=period(l,a,D)
            if v is None: continue
            d,h=v; rr=e%d
            lifts=[(pow(a,rr+d*u,l)-a)%l for u in range(h)]
            if any(x in img[l] for x in lifts):continue
            groups,marks=P[D][l]
            groups[j%l,d,h].add(rr)
            marks.update(lifts)
            break
        else:out.append(e)
    counts[D,'survive']+=len(out)
    return out

res=[]
prime_qs=[]
base_lanes=set()
for i,q in enumerate(qs):
    j=J+i
    if any(q%d==0 for d in factors if d*d<=q):continue
    prime_qs.append(q)
    a=filter_level(120,j,q,[e for e in range(120) if e%6 in (2,4)])
    if a:base_lanes.add(q)
    b=filter_level(360,j,q,[e+120*k for e in a for k in range(3)])
    c=filter_level(2520,j,q,[e+360*k for e in b for k in range(7)])
    res.extend((j,q,e) for e in c)
assert sorted(res)==[(2169,52081,1928)]

summary={}
for D in mods:
    summary[D]=dict(tested=counts[D,'tests'],surviving=counts[D,'survive'],
        mods=len(P[D]),groups=sum(len(v[0]) for v in P[D].values()),
        claims=sum(len(g) for v in P[D].values() for g in v[0].values()))
allp=defaultdict(lambda:[defaultdict(set),set()])
for D,p in P.items():
    for ell,(groups,marks) in p.items():
        for key,s in groups.items():allp[ell][0][key].update(s)
        allp[ell][1].update(marks)
entries=[]
for l,(groups,marks) in sorted(allp.items()):
    assert marks.isdisjoint(img[l])
    a=[]
    for (j,d,h),ss in sorted(groups.items()):
        q=25+24*j
        assert pow(q,d*h,l)==1
        assert all((pow(q,e+d*k,l)-q)%l in marks for e in ss for k in range(h))
        a.append([j,d,h,sorted(ss)])
    entries.append(dict(ell=l,groups=a,marks=sorted(marks)))
factor_seeds=[(d,next(x for x in range(d) if (25+24*x)%d==0)) for d in factors]
result=dict(J=J,width=W,prime=len(prime_qs),prime_base_survivor_lanes=len(base_lanes),
    statistics=summary,union_moduli=len(entries),
    union_groups=sum(len(x['groups']) for x in entries),remaining=sorted(res),
    seed_factors=factor_seeds,pack=entries)
Path('post1920-1024.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
summary={k:v for k,v in result.items() if k not in ('seed_factors','pack')}
print(json.dumps(summary))

