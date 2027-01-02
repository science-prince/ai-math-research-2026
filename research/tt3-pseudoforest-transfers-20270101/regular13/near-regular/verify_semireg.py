"""Exact pointed Burnside count plus independent semi-regular witness replay."""
from ast import literal_eval
from fractions import Fraction
from itertools import combinations
from math import factorial
from pathlib import Path
import re

V=tuple(range(13))
E=tuple(combinations(V,2)); EIdx={e:i for i,e in enumerate(E)}
T=tuple(combinations(V,3))
duals={}
for l in Path('../exact-duals.tsv').read_text().splitlines():
    i,row,n,d,*w=l.split()
    duals[int(i)]=(row,int(n),int(d),list(map(int,w[0].split(','))))
centers={int(i):(int(x),int(cap)) for i,x,cap in
         (l.split() for l in Path('center-caps.dat').read_text().splitlines())}
bases={int(i):(z,int(n)) for i,n,z,*w in
       (l.split() for l in Path('exceptional-bases.dat').read_text().splitlines())}
assert len(centers)==10 and len(bases)==11
Z=0;U=0;terms=0
for l in Path('../burnside.actual.log').read_text().splitlines():
    f=re.match(r'^cycle-type (\(.*\)) fix (\d+) class (\d+)$',l)
    if not f:continue
    lam=literal_eval(f[1]);assert sum(lam)==13 and all(x%2 for x in lam);terms+=1
    a=int(f[2])*int(f[3]); Z+=a*lam.count(1);U+=a
assert terms==18
pointed=Fraction(Z,factorial(13))
assert pointed==19434757 and Fraction(U,factorial(13))==1495297
print('rooted Burnside count',pointed,'unrooted control',U//factorial(13),flush=True)
raw=Path('semireg-exceptions.actual.log').read_text()
assert raw.strip().endswith('ACTUAL_EXIT=0')
checked=set(); counts={18:0,19:0,20:0};nodes=0;triangles=0
for l in raw.splitlines():
    a=l.split()
    if not a or a[0] not in {'CENTER','OK20'}:continue
    tag,i,x,num,*ts=a;i=int(i);x=int(x);num=int(num)
    assert (i,x) not in checked and 0<=x<13 and i in bases
    checked.add((i,x))
    row,base=bases[i]
    E0=set(e for e in E if x not in e)
    def arc(u,v):
        return row[EIdx[tuple(sorted((u,v)))]]==('1' if u<v else '0')
    assert sorted(sum(arc(a,b) for b in V if b!=x and a!=b) for a in V if a!=x)==[5]*6+[6]*6
    def tt(t):
        return sorted(sum(arc(a,b) for b in t if a!=b) for a in t)==[0,1,2]
    def edges(t):
        assert x not in t and len(set(t))==3 and tt(t)
        return set(combinations(t,2))
    used=set();leave=set()
    if tag=='CENTER':
        center,cap=centers[i]
        assert x==center and cap==num and len(ts)==cap
        for j in map(int,ts):
            e=edges(T[j]);assert not used&e;used|=e
        s,opt,d,W=duals[i];assert s==row and opt-base==0 and d==2
        assert sum(W[EIdx[e]] for e in E0)==d*cap
        for t in T:
            if x not in t and tt(t):assert sum(W[EIdx[e]] for e in combinations(t,2))>=d
        counts[cap]+=1
        triangles+=cap
    else:
        assert i not in centers or x!=centers[i][0]
        nodes+=num
        for j in map(int,ts):
            if j<286:
                e=edges(T[j]);assert not used&e;used|=e
            else:
                e=E[j-286];assert e in E0 and e not in leave
                leave.add(e)
        assert used|leave==E0 and not used&leave and len(used)==60
        assert sorted(v for e in leave for v in e)==[v for v in V if v!=x]
        triangles+=20;counts[20]+=1
assert checked==set(product for i in bases for product in ((i,x) for x in V))
assert counts=={18:1,19:9,20:133}
print('literal exceptional outcomes',counts,'pointed cases',len(checked),'literal TT3',triangles,
      'matching-check nodes',nodes)
print('EXIT0 semi-regular 12 spectrum: 18 -> 1, 19 -> 9, 20 ->',int(pointed)-10)
