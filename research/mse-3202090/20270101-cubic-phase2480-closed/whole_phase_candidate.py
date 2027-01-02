#!/usr/bin/env python3
from pathlib import Path
from math import isqrt
from collections import defaultdict
import json,time
J,W,D=2944,8554514,2520
start=time.monotonic()
all_ps=[]
for i in range(2,5001):
    if all(i%p for p in all_ps if p*p<=i): all_ps.append(i)
ps=[p for p in all_ps if p>=5]
small_ps=[p for p in ps if p<=151]
ls=[5,7,13,17,19,31,37,41,61,71,73,127,181,211,241,421,631,2521]
def baseSeed(e,l):
 I={(a*a*a-a)%l for a in range(l)}
 z=0
 for r in range(l):
  q=(25+24*r)%l
  h=next((h for h in range(1,4) if pow(q,D*h,l)==1),0)
  if h and all((pow(q,e+D*k,l)-q)%l not in I for k in range(h)):
   z|=1<<r
 return z
def stretch(ell,seed):
 n=ell
 while n<W+J%ell: seed|=seed<<n; n*=2
 return (seed>>(J%ell))&cap
def indices(w):
 out=[]
 for i,b in enumerate(w.to_bytes((W+7)//8,'little')):
  while b:
   z=b&-b; out.append(i*8+z.bit_length()-1); b^=z
 return out
cap=(1<<W)-1
scomp=0; small_factors=[]
for p in small_ps:
 r=(-25*pow(24,-1,p))%p; small_factors.append((p,r))
 scomp|=stretch(p,1<<r)
assert len(small_factors)==34
out=[]
for e in (2,4,8,34,106,448,526,736,1222,1576,1928,2122,2290,2480):
 b=scomp
 for l in ls:
  b|=stretch(l,baseSeed(e,l))
 cnt=(cap^b).bit_count()
 out.append((cnt,e)); print(json.dumps(dict(e=e,candidates=cnt)),flush=True)
cnt,e=min(out)
phase_mask=scomp
for l in ls: phase_mask|=stretch(l,baseSeed(e,l))
C=indices(cap^phase_mask)
assert len(C)==cnt and all(i<W for i in C)
print(f'SELECTED={e} CANDIDATES={cnt}',flush=True)
ref={int(q) for j,q,k in (r.split() for r in Path('residual-independent.tsv').read_text().splitlines()[1:]) if int(j)>=J and int(k)==e}
prime_extra=[]
aux={}
claims=[]
certs=[]
marks=defaultdict(set)
extra=[]
for i in C:
 j=J+i; q=25+24*j
 f=next((d for d in range(157,isqrt(q)+1,2) if q%d==0),0)
 if f:
  certs.append([i,'factor',f,0]); extra.append(q); continue
 if q in ref:
  certs.append([i,'tail',0,0]); continue
 for l in ps:
  if l in ls: continue
  q0=q%l
  h=next((h for h in range(1,4) if pow(q0,D*h,l)==1),0)
  if h:
   if l not in aux:aux[l]={(x*x*x-x)%l for x in range(l)}
   z=[(pow(q0,e+D*k,l)-q0)%l for k in range(h)]
   if all(t not in aux[l] for t in z):
    certs.append([i,'period',l,h]); marks[l].update(z); break
 else:prime_extra.append(q)
assert not prime_extra and len(certs)==len(C)
assert {25+24*(J+i) for i,t,_,_ in certs if t=='tail'}==ref
O=dict(J=J,W=W,phase=e,D=D,initial_moduli=ls,small_factor_seeds=small_factors,candidates=C,
        certs=certs,marks=[(l,sorted(z)) for l,z in sorted(marks.items())])
Path('whole_phase_candidate.json').write_text(json.dumps(O,separators=(',',':'))+'\n')
print(dict(actual_e=e,candidates=len(C),explicit_composites=len(extra),terminal_primes=len(ref),
       aux_moduli=len(marks),distinct_marks=sum(map(len,marks.values())),local_witnesses=sum(t=='period' for _,t,_,_ in certs),
       runner_s=time.monotonic()-start))

