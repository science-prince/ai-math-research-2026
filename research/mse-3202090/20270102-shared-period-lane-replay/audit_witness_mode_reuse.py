#!/usr/bin/env python3
"""Independent numerical accounting for sharing literal checked cubic witnesses.
No commitment to a kernel runtime or source layout is made by this script."""
from pathlib import Path
from collections import Counter,defaultdict
import gzip,math,json,time
start=time.monotonic()
S=json.loads(gzip.decompress(Path('all-flag-rows.json.gz').read_bytes()))
groups=defaultdict(Counter);orig=Counter(); residual=[]; seen=Counter(); ms={}
uniqueLanes=set()
def get(D,e,q,t):
 if t==1:seen['exceptional_tail_calls']+=1;return
 if t>=65536:seen['composite_calls']+=1;return
 assert t>=2
 l=(t-2)//3;h=1+(t-2)%3;d=math.gcd(D,l-1)
 if l not in ms:ms[l]={((a**3-a)%l) for a in range(l)}
 r=q%l;e0=e%d
 ok=(pow(r,d*h,l)==1) and all((pow(r,e0+d*k,l)-r)%l not in ms[l] for k in range(h))
 if not ok:residual.append((D,e,r,l,h));return
 groups[(l,d,e0)][r]+=1; orig[(D,l,e,h)]+=1;seen['arithmetic_calls']+=1;seen['coarse_calls' if D==360 else 'fine_calls']+=1
for se,rows in S.items():
 e=int(se)
 for j,steps in rows:
  q=25+24*j;uniqueLanes.add(j)
  if steps[0]==0:
   assert len(steps)==8
   for b,t in enumerate(steps[1:]):get(2520,e+360*b,q,t)
  else:
   assert len(steps)==1
   get(360,e,q,steps[0])
out=[];est=Counter()
for (l,d,e),cs in groups.items():
 w=sum(1<<r for r in cs)
 n=sum(cs.values()); u=len(cs); chars=len(hex(w))
 out.append({'l':l,'d':d,'e':e,'calls':n,'unique':u,'word':hex(w),'chars':chars})
 est.update(calls=n,unique_slots=u,mask_chars=chars)
out.sort(key=lambda x:(-(x['calls']-x['unique'])/(85+x['chars']),x['l'],x['d'],x['e']))
c=Counter();prefix={}
for i,x in enumerate(out,1):
 c.update(calls=x['calls'],unique=x['unique'],mask_chars=x['chars'],estimated_decl_bytes=x['chars']+85)
 if i in [16,32,64,96,128,160,192,256,384,512,768,1024,1536,2048,4096,8192]:prefix[i]=dict(c)
res={'scope':'Offline arithmetic mode equivalence and reuse count; no Lean verdict or timing extrapolation.',
 'calls':dict(seen),'unique_modes':len(groups),'total':dict(est),'atlas_moduli':len(ms),
 'unique_grid_lanes':len(uniqueLanes),'residual_nonreduced':len(residual),'unreduced_example':residual[:6],
 'selected_prefixes':prefix,'old_mode_count':len(orig),'elapsed_s':round(time.monotonic()-start,3)}
Path('witness-mode-reuse.audit.json').write_text(json.dumps(res,sort_keys=True)+'\n')
Path('witness-mode-reuse.modes.json').write_text(json.dumps(out,sort_keys=True)+'\n')
print(json.dumps(res,sort_keys=True))
