#!/usr/bin/env python3
from pathlib import Path
from math import isqrt
from collections import defaultdict
from functools import cache
import json,time,sys
J,W,D,G=2944,8554514,360,7
t0=time.monotonic()
all_ps=[]
for i in range(2,5001):
    if all(i%p for p in all_ps if p*p<=i):all_ps.append(i)
ps=[l for l in all_ps if l>=5]
initial=[5,73,181,37,61,17,41,7,19,31,11,13,97,109,241,271,331,421,541,601,631,661,1129,2161]
assert all(l in ps for l in initial)
@cache
def image(l):return {(x*x*x-x)%l for x in range(l)}
@cache
def witness(d,e,l,q):
  a=q%l;s=pow(a,d,l)
  h=1 if s==1 else 2 if s*s%l==1 else 3 if pow(s,3,l)==1 else 0
  if not h:return (0,[])
  zs=[(pow(a,e+d*i,l)-a)%l for i in range(h)]
  return (h,zs) if all(y not in image(l) for y in zs) else (0,[])
def spread(l,w):
  n=l
  while n<W+J%l:w|=w<<n;n*=2
  return (w>>(J%l))&cap
def mask(l,e):
  z=0
  for r in range(l):
    q=(25+24*r)%l
    if witness(D,e,l,q)[0]>0:z|=1<<r
  return spread(l,z)
def extract(w):
  out=[]
  for j,b in enumerate(w.to_bytes((W+7)//8,'little')):
   while b:
    z=b&-b;out.append(j*8+z.bit_length()-1);b^=z
  return out
cap=(1<<W)-1
Bs=524288
blkdir=Path('../prime-screen/full')
raw=b''.join((blkdir/f'block{k}.bits').read_bytes() for k in range((W+Bs-1)//Bs))
primary=int.from_bytes(raw,'little')&cap
assert primary.bit_count()==1418179
F=cap^primary
seeds=[]
candidates=[]
for e in [int(sys.argv[1])]:
  b=F
  for l in initial:b|=mask(l,e)
  cnt=(cap^b).bit_count();candidates.append((cnt,e))
  print(json.dumps(dict(e360=e,lane_candidates=cnt)),flush=True)
cnt,E=min(candidates)
b=F
for l in initial:b|=mask(l,E)
ks=extract(cap^b)
assert len(ks)==cnt and max(ks)<W
extras=[]
pool=[(i,25+24*(J+i)) for i in ks]
modtab={l:bytes(witness(D,E,l,q)[0]>0 for q in range(l))
        for l in ps if l<=1103 and l not in initial}
for advance in range(25):
  if len(pool)<850:break
  best=max(modtab,key=lambda l:sum(modtab[l][q%l] for i,q in pool)/(1+.001*l))
  tab=modtab.pop(best)
  nxt=[(i,q) for i,q in pool if not tab[q%best]]
  if len(nxt)==len(pool):break
  extras.append(best)
  pool=nxt
ks=[i for i,_ in pool]
base_count=cnt
cnt=len(ks)
print(json.dumps(dict(phase=E,original_full_prime_prefilter=base_count,after_greedy=cnt,add_moduli=extras)),flush=True)
known={(int(q),int(e)) for j,q,e in (l.split() for l in Path('../residual-independent.tsv').read_text().splitlines()[1:]) if int(j)>=J and int(e)%D==E}
rules=[]; marks=defaultdict(set); checked=set(); direct=0; refined=0; factors=0
for i in ks:
 j=J+i;q=25+24*j
 fac=next((d for d in range(607,isqrt(q)+1,2) if q%d==0),0)
 assert not fac,(i,q,fac)
 for l in ps:
  if l in initial:continue
  h,data=witness(D,E,l,q)
  if h:
   rules.append([i,'direct',l,h]);marks[l].update(data);direct+=1
   break
 else:
  rs=[]
  for b in range(G):
   e=E+D*b
   if (q,e) in known:
    checked.add((q,e));rs.append(['tail']);continue
   for l in ps:
    h,data=witness(D*G,e,l,q)
    if h:rs.append(['witness',l,h]);marks[l].update(data);break
   else:raise ValueError((q,e))
  rules.append([i,'refined',rs]);refined+=1
assert len(rules)==len(ks) and checked==known
out=dict(J=J,W=W,D=D,refinement=G,phase=E,initial_moduli=initial,extra_moduli=extras,small_factor_seeds=seeds,
 candidates=ks,rules=rules,marks=[(l,sorted(v)) for l,v in sorted(marks.items())])
Path(f'data{E}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
print(json.dumps(dict(selected_phase360=E,whole_grid_candidates=len(ks),factors=factors,direct=direct,refined=refined,
 prime_tail_classes=len(checked),moduli=len(marks),marks=sum(map(len,marks.values())),elapsed=time.monotonic()-t0)))

