
from collections import Counter
from pathlib import Path
import hashlib,json,re
D=Path(__file__).resolve().parent
sha=lambda b:hashlib.sha256(b).hexdigest()
m=json.loads((D/'MANIFEST.json').read_bytes())
for group,base in [('artifacts',D),('dependencies',D.parent)]:
 for p,v in m[group].items():
  b=(base/p).read_bytes(); assert len(b)==v['bytes'] and sha(b)==v['sha256'],p
x=json.loads((D/'literal-coarse-cases.json').read_bytes())
assert set(x)=={'meta','cases','radial'} and len(x['cases'])==228 and len(x['radial'])==1
counts=Counter(); arcs=0; gates=set(); mins=[]; regs=set()
for i,w in enumerate(x['cases']):
 assert w['idx']==i and w['compilerModule']=='V802Coarse'+chr(65+i//38)
 k=(w['stage'],tuple(w['key']),w['shape'],w['seam'])
 assert k not in regs;regs.add(k);counts[k[0]]+=1
 L=w['lo']+[5013]*7;U=w['hi']+[5013]*7; e=w['edges'];s=0
 for r,v in zip(e,e[1:]+e[:1]):
  a,b,q,n,l,h,j=r;assert a!=b and b==v[0] and 0<=a<14 and 0<=b<14
  d,t=sorted((a,b));assert (l,h,j)==(L[d],min(U[d],U[t]),U[t]) and 0<l<=h<=j
  charts=[c for c in (w['chartInner'],w['chartOuter']) if a in c and b in c]
  assert charts and all(q==(c.index(b)<c.index(a)) for c in charts)
  assert 0<=n<=500000
  if n:gates.add((l,h,j,n))
  s+=n-q*10**6
 assert s==w['ticks']>0 and w['oldTicks']>=s
 mins.append(s);arcs+=len(e)
assert counts=={'V656':128,'V660':59,'V662':41} and arcs==1473 and len(gates)==67 and min(mins)==159
for n in ['V800CoarseFlat','V801CoarseCycles',*['V802Coarse'+chr(65+i) for i in range(6)]]:
 text=(D/(n+'.lean')).read_bytes()
 r=json.loads((D/(n+'-strict.json')).read_bytes())
 assert r['module']==n and r['sha']==sha(text) and r['bytes']==len(text) and r['exit']==0 and not r['stderr']
 audits=[x for x in r['stdout'].splitlines() if 'depends on axioms' in x]
 assert len(audits) in {2,3} and all(x.endswith('[propext, Classical.choice, Quot.sound]') for x in audits)
 print(n,r['elapsed'],r['peakKiB'],len(audits))
print(dict(weights=len(regs),arcOccurrences=arcs,distinctNonzeroGates=len(gates),minTicks=min(mins),radialRows=1))
