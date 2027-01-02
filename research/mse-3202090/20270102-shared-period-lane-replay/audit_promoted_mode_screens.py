#!/usr/bin/env python3
"""Numerical candidate-screen design from already audited witness residue groups."""
from pathlib import Path
from collections import Counter
import gzip,json,time,math
0 # data are exact integers only
start=time.monotonic()
M=json.loads(Path('witness-mode-reuse.modes.json').read_text())
Q=json.loads(gzip.decompress(Path('all-flag-rows.json.gz').read_bytes()))
K=json.loads(Path('all-flag-ranks.json').read_text());WIDTH={x:(4 if i<8 else 9 if i<205 else 14) for i,x in enumerate(K)}
cuts=(32,64,96,128,160,192,256,384,512,768,1024)
CAP=cuts[-1];mode=[]
for i,rec in enumerate(M[:CAP],1):
 l,d,f=rec['l'],rec['d'],rec['e'];word=int(rec['word'],16)
 assert l>1 and math.gcd(l,24)==1 and 2520%d==0
 mode.append((i,l,d,f,word))

def th(q,ls):
 for i,l,w in ls:
  if (w>>(q%l))&1:return i
 return CAP+1

allc={x:Counter() for x in cuts}
ph={};sources=Counter()
for es,rs in Q.items():
 e=int(es)
 coarse=[(i,l,w) for i,l,d,z,w in mode if 360%d==0 and e%d==z]
 fine=[[(i,l,w) for i,l,d,z,w in mode if 360%d!=0 and (e+360*b)%d==z] for b in range(7)]
 sources['coarse_refs']+=len(coarse);sources['fine_refs']+=sum(map(len,fine))
 X={u:Counter() for u in cuts}
 for j,t in rs:
  q=25+24*j
  c=th(q,coarse);f=0
  for b in range(7):
   if f>=c:break
   f=max(f,th(q,fine[b]))
  removal=min(c,f)
  kind='refined' if t[0]==0 else 'factor' if t[0]>=65536 else 'direct'
  for u in cuts:
   if removal<=u:
    row=dict(removed=1,removed_bits=sum(WIDTH[x] for x in t))
    row[kind]=1;row['coarse' if c<=u else 'fine_intersection']=1
    X[u].update(row)
   else:X[u]['retained']+=1
 for u in cuts:allc[u].update(X[u])
 ph[e]=X
stop=time.monotonic();res={'cuts':allc,'focus':{e:ph[e] for e in [104,136,200,250]},'checked_original_rows':sum(map(len,Q.values())),
 'source_counts_at_cap':sources,'max_modes':CAP,'elapsed_s':round(stop-start,3),
 'scope':'Exact numerical comparison of seed-screen alternatives on old candidate lanes; original Lean remains separate.'}
Path('promoted-mode-screens.audit.json').write_text(json.dumps(res,sort_keys=True)+'\n')
print(json.dumps(res,sort_keys=True))
