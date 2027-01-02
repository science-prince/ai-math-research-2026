#!/usr/bin/env python3
"""Independently check the literal order-eleven exceptions and the Burnside class counts."""
import json
import math
from itertools import combinations
from pathlib import Path
import sys

PAIRS=list(combinations(range(9),2))
INDEX={p:i for i,p in enumerate(PAIRS)}
EXPECTED=[1,1,1,2,4,12,56,456,6880,191536]

def partitions(n,m=1):
    if n==0:
        yield []
    for k in range(m,n+1):
        for r in partitions(n-k,k):
            yield [k,*r]

def burnside(n):
    factorial=math.factorial(n)
    total=0
    for S in partitions(n):
        if any(k%2==0 for k in S):
            continue
        M={k:S.count(k) for k in set(S)}
        divisor=math.prod(k**count*math.factorial(count) for k,count in M.items())
        assert factorial%divisor==0
        orbits=sum((k-1)//2 for k in S)+sum(math.gcd(a,b) for a,b in combinations(S,2))
        total+=(factorial//divisor)*(1<<orbits)
    assert total%factorial==0
    return total//factorial

assert [burnside(n) for n in range(10)]==EXPECTED
expected_json=[[127959556,127959556,[[464,464],[464,472],[472,472]]],[127959813,43077632516,[[464,464],[464,472],[472,472]]],[1008829450,36570169860,[[480,480],[480,496],[496,496]]],[1008829704,9726624260,[[480,480],[480,496],[496,496]]],[8969573381,25958617636,[[336,336],[336,338],[336,344],[336,346],[338,338],[338,344],[338,346],[344,344],[344,346],[346,346]]],[9726624517,43958502664,[[480,480],[480,488],[488,488]]],[36570170117,43958502410,[[480,480],[480,488],[488,488]]],[43077632773,43077632773,[[464,464],[464,472],[472,472]]],[11477812656,50591762964,[[352,352],[352,353],[352,368],[352,369],[353,353],[353,368],[353,369],[368,368],[368,369],[369,369]]],[26642552105,65527658501,[[424,424],[424,440],[424,488],[424,504],[440,440],[440,488],[440,504],[488,488],[488,504],[504,504]]],[10672505866,37516051720,[[480,480],[480,496],[496,496]]],[37516051466,37516051466,[[480,480],[480,496],[496,496]]],[1327532744,60284375330,[[400,400],[400,401],[400,408],[400,409],[401,401],[401,408],[401,409],[408,408],[408,409],[409,409]]],[10672506120,10672506120,[[480,480],[480,496],[496,496]]],[1157161475,35518882114,[[392,392],[392,394],[392,396],[392,398],[394,394],[394,396],[394,398],[396,396],[396,398],[398,398]]],[35549389637,43020742659,[[368,368],[368,376],[368,496],[368,504],[376,376],[376,496],[376,504],[496,496],[496,504],[504,504]]],[51405589785,65970210160,[[456,456],[456,472],[456,488],[456,504],[472,472],[472,488],[472,504],[488,488],[488,504],[504,504]]],[43075536608,60454900517,[[448,448],[448,449],[448,456],[448,457],[449,449],[449,456],[449,457],[456,456],[456,457],[457,457]]]]
bycode={t:(rev,[tuple(q) for q in pairs]) for t,rev,pairs in expected_json}
filename=Path(__file__).with_name("order11_exception_certificates.json")
data=json.loads(filename.read_text()) if "--stdin" not in sys.argv else json.load(sys.stdin)

def verify(row,c,xy):
    code=row["code"]
    x,y=c["mx"],c["my"]
    def beats(a,b):
        if a>b:
            return not beats(b,a)
        if b==10:
            return bool(xy) if a==9 else not bool(y>>a&1)
        if b==9:
            return not bool(x>>a&1)
        return bool(code>>INDEX[a,b]&1)
    T=[tuple(sorted(t)) for t in c["T"]]
    assert len(T)==15 and all(len(set(t))==3 and 0<=min(t)<max(t)<=10 for t in T)
    edge_sets=[set(combinations(t,2)) for t in T]
    assert len(set().union(*edge_sets))==45
    assert all(sorted(sum(beats(a,b) for b in t if b!=a) for a in t)==[0,1,2] for t in T)
    V=c["V"]
    assert sorted(V)==list(range(9))
    old=[t for t in T if t[-1]<9]
    used=set().union(*(set(combinations(t,2)) for t in old))
    leftover=set(PAIRS)-used
    assert len(old)==9 and leftover=={tuple(sorted((V[j-1],v))) for j,v in enumerate(V)}
    touch=[t for t in T if 9 in t and 10 in t]
    assert touch==[(c["pivot"],9,10)]
    assert ((x^y)>>c["pivot"]&1)==0
    return len(T)

total=checks=original_cases=0
assert len(data["cases"])==18
assert {d["code"] for d in data["cases"]}==set(bycode)
for d in data["cases"]:
    rev,values=bycode[d["code"]]
    assert rev==d["twin"]
    assert [(c["mx"],c["my"]) for c in d["certificates"]]==values
    original_cases+=(1+(d["code"]!=d["twin"]))*len(values)
    for c in d["certificates"]:
        total+=sum(verify(d,c,xy) for xy in (0,1))
        checks+=2
assert (original_cases,checks,total)==(208,220,3300)
print(json.dumps(dict(burnside=EXPECTED,representative_certificates=checks//2,full_class_pairs=original_cases,arc_direction_checks=checks,literal_tt3=total)))
