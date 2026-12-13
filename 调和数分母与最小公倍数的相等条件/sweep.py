"""Check the endpoint counts for OEIS A098464 by integer arithmetic.

Use sweep.py 65536 to reproduce the table. All tested integers are positive.
Output intervals use an excluded upper endpoint. Each row contains p, a, ap,
number of wider blocks, narrow crossings with multiplicity, crossings with
an extra overlap, extra overlap on the farthest crossing (0/1), existence
of any chain (0/1), direct membership and the recovered start (0 if absent).
The last two flags and the recovered start cannot be added to count distinct
starts. The starting and finishing index of a block determine its prime.
"""
# SPDX-License-Identifier: Apache-2.0
from pathlib import Path as P
from math import lcm
from fractions import Fraction
import json, sys
import numpy as np
from numba import njit
L=int(sys.argv[1]); B=L**2
assert 8192<=L<=65536 and L & (L-1) == 0
h=Fraction();top=0
for d in range(1,14): h+=Fraction(1,d); top=max(top,h.numerator)
# For p > B/14, a possible leading digit is at most 13. Discard
# such primes only after certifying that every numerator is smaller.
cut=13 if top<B//14 else 0
@njit(cache=False)
def blocks(B,cut):
    M=B//(cut+1); sieve=np.ones(M//2+1,dtype=np.uint8)
    events=[(6,1,3,3,2)]; events.pop()
    for p in range(3,M+1,2):
        if not sieve[p//2]:continue
        if p*p<=M:sieve[p*p//2::p]=0
        c=0; f=1
        # j! H_j, j! modulo p. Here j < p.
        for j in range(1,min(p-1,B//p)+1):
            c=(c*j+f)%p; f=f*j%p
            if not c:
                w=p
                while j*w<=B:
                    events.append((j*w,1,p,w,j)); events.append(((j+1)*w,0,p,w,j)); w*=p
    return events
ev=sorted(blocks(B,cut));print('blocks',len(ev)//2,'limit',B,'cut',cut,flush=True)
active={};pair={};obs={};starts={};prev=1;good=[]; nterm=0
for t,start,p,w,d in ev:
 if t>B:break
 assert t>prev and d<p and t<=p*w
 if not active:good.append((prev,t));nterm+=t-prev
 if start:assert p not in active; active[p]=(d*w,(d+1)*w,p,w,d)
 else:
  assert active.pop(p)==(d*w,(d+1)*w,p,w,d)
  obs[t]=tuple(active.values())
  if not active:starts[t]=p
  a=d+1
  if t+w<=B and w==p and p<=2*a: pair[(a,p)]=obs[t]
 prev=t
if not active and prev<=B:good.append((prev,B+1));nterm+=B+1-prev
h=Fraction(); D=1;hits=[]
for i in range(1,10001):
 h+=Fraction(1,i);D=lcm(D,i)
 if h.denominator==D:hits.append(i)
assert hits==[t for a,b in good if a<=10000 for t in range(a,min(10001,b))] and len(hits)==2641
rows=[];examples=[];escapes=[]
for (a,p),act in pair.items():
 n=a*p; w=[x for x in act if x[3]>p]; c=[x for x in act if x[3]<p]
 assert all(q==width and a<=b<q and lo<n<y<n+p for lo,y,q,width,b in c)
 assert (n in starts)==(not w and not c)
 # A new block must start strictly inside the last part of a crossing.
 traps=[(x,s) for x in c for s in obs[x[1]] if s[0]>n];ct={x for x,s in traps}
 for (_,y,q,_,b),(left,right,r,width,k) in traps:
  assert r!=q and 2<=k<r and k<q and n<left<y<right and width>=r
 last=max(c,key=lambda x:x[1]) if c else None
 if not w and c:
  if last[1] not in starts:
   assert last in ct
   examples.append([a,p,c,obs[last[1]]])
  else:escapes.append([a,p,last[1]])
 if not w:assert (last is not None and last in ct)==(n not in starts and last[1] not in starts)
 rows.append((p,a,n,len(w),len(c),len(ct),int(last in ct),int(bool(ct)),n in starts,last[1] if c and not w and last[1] in starts else 0))
print('nterms',nterm,'runs',len(good),'failed after wide',len(examples),'escapes',len(escapes),examples[:2],flush=True)
bands={}
for i in range(2,L.bit_length()-1):
 X=2**i;D=[z for z in rows if X<=z[0]<2*X];S=[z for z in D if z[3]==0];F=[z for z in S if z[4]]
 dest={z[2] if z[8] else z[9] for z in S}-{0}; assert dest<=set(starts)
 bands[X]=dict(unsieved=len(D),wide_clear=len(S),squares=sum(z[0]==z[1] for z in S),old_loss=sum(z[4] for z in D),secondary_loss=sum(z[5] for z in D),last_loss=sum(z[6] for z in D),any_loss=sum(z[7] for z in D),threshold=X//(i*i),direct=len(S)-len(F),recoverable=sum(bool(z[9]) for z in S),failures=sum(z[6] for z in S),unique_destinations=len(dest))
 print(X,bands[X])
P(f'sweep-{L}.json').write_text(json.dumps(dict(B=B,terms=nterm,runs=len(good),direct_checks=len(hits),bands=bands,failed=examples,recovered=escapes),indent=1),'utf8')
P(f'rows-{L}.json').write_text(json.dumps(rows),'utf8')
P(f'intervals-{L}.json').write_text(json.dumps(good),'utf8')
