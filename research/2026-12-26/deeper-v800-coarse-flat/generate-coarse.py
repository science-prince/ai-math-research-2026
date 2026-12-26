
from pathlib import Path
import json,hashlib,runpy,sys
from collections import Counter
from fractions import Fraction as F
P=Path('lts-research-recovery')
B=P/'20261225-deeper-v656-paper'
W=runpy.run_path(str(P/'20261226-deeper-v760-first-band-closure/first-band-exact-replay.py'))
R=runpy.run_path(str(P/'20261226-deeper-v781-uniform-sixty-two-earlier-pieces/replay-uniform-cases.py'))
def verify_file(name,sha):
 b=(B/name).read_bytes();assert hashlib.sha256(b).hexdigest()==sha
 return json.loads(b)
V656=verify_file('v656-two-row-first-middle-signed-graph-full-certificate.json','45e409b14fc198f8280aa692791bcb874749595e75c3ce7db906e59ca157ca47')
V660=verify_file('v660-targeted-first-middle-one-cut-full-certificate.json','70f6328bf54a273a05e5011e995e7154c968b752716bffe815af1b5d182da2f2')
V662=verify_file('v662-fixed-nine-box-second-cut-certificate.json','41af098214586e7de84fa821600b59c27ee72d5d7115f488b966d790aa2a4ae0')
Q=R['Q'];T=10**6;O=5013
counts=Counter(); cases=[]; bad=[]; radial=[]; allAngles=set()
def add(k,row,stage):
 l,u=row['lo'],row['hi']; assert len(l)==len(u)==7
 if 'radial' in row or 'closedRadial' in row:
  assert u[0]**2+u[1]**2<4_000_000
  assert not row['witnesses'] and not row['survivors']
  radial.append([stage,k,l,u])
 for s,seam,cyc,ticks,margin in row['witnesses']:
  assert len(cyc)==len(ticks) and len(cyc)==len(set(cyc)) and sum(ticks)==margin>0
  chart=W['charts'](s,seam)
  L,U=l+[O]*7,u+[O]*7
  t=0; edges=[]
  for i,j,z in zip(cyc,cyc[1:]+cyc[:1],ticks):
   a,b=sorted((i,j));lo=L[a];hi=min(U[a],U[b]);H=U[b]
   assert 0<lo<=hi<=H
   wrap=chart[i,j];assert wrap in (0,1)
   q=max(Q(lo,H),Q(hi,H));knew=min(z+wrap*T,R['angle'](q))
   assert 0<=knew<=500000
   t+=knew-wrap*T
   edges.append([i,j,wrap,knew,lo,hi,H])
   if knew:allAngles.add((lo,hi,H,knew))
  if not t>0: bad.append([stage,k,s,seam,margin,t])
  else:
   counts[stage]+=1
   cases.append(dict(stage=stage,key=k,lo=l,hi=u,shape=s,seam=seam,oldTicks=margin,ticks=t,edges=edges))
for i,row in enumerate(V656['finiteData']):
 if row['band']==0:add([i],row,'V656')
for j,root in enumerate(V660['newProofRows']):
 if root['band']==0:
  add([j,0],root['baselineNormalization'],'V660')
  if root['best']:
   for j0,leg in enumerate(('left','right'),1):add([j,j0],root['best'][leg],'V660')
for j,root in enumerate(V662['proofRows']):
 if root['band']==0:
  add([j,0],root['baselineNormalization'],'V662')
  if root['best']:
   for j0,leg in enumerate(('left','right'),1):add([j,j0],root['best'][leg],'V662')
meta=dict(cycles=len(cases),counts=dict(counts),radial=len(radial),angularTableSize=len(allAngles),
 minTicks=min(c['ticks'] for c in cases),bad=bad,arcOccurrences=sum(len(c['edges'])for c in cases))
if '--json' in sys.argv:
 print(json.dumps(dict(meta=meta,cases=cases,radial=radial),separators=(',',':'),sort_keys=True))
else: print(json.dumps(meta,sort_keys=True))

if '--write-lean' in sys.argv:
 D=P/'20261226-deeper-v800-coarse-flat'
 assert not bad and len(cases)==228 and len(radial)==1 and len(allAngles)==67
 assert len({(r['stage'],tuple(r['key']),r['shape'],r['seam'])for r in cases})==228
 fields=[]
 for a in range(6):
  letter=chr(65+a); name='V802Coarse'+letter
  s=['import V801CoarseCycles','namespace A023393CoarseTable','open A023393CoarseCycles A023393LiteralCover','']
  for n,r in enumerate(cases[a*38:(a+1)*38],a*38):
   m,slots=W['atlas'][r['shape']]
   I=[6,1,*m[:2],0,*m[2:]] if r['seam']==0 else [6,*m[:2],0,*m[2:],1]
   O=[6]
   for j in range(7):
    O.append(j+7); O.extend(x for x,jj in zip(m,slots) if j==jj)
   assert all((j in l and i in l and (l.index(j)<l.index(i))==bool(b)) for i,j,b,*_ in r['edges'] for l in [I if i in I and j in I else O])
   rec=r['edges']; vec=', '.join(f"⟨⟨{i},{j},{str(bool(w)).lower()}⟩,⟨{lo},{hi},{out},{tic}⟩⟩" for i,j,w,tic,lo,hi,out in rec)
   s.append(f"def witness{n} : Witness := ⟨fromArrays #{r['lo']} #{r['hi']}, ⟨{I},{O}⟩, {rec[0][0]}, [{vec}]⟩")
   s.append('set_option maxRecDepth 10000 in')
   s.append('set_option maxHeartbeats 1200000 in')
   s.append(f"private theorem ok{n} : witnessOK witness{n}=true := by decide +kernel")
   s.append(f"theorem infeasible{n} {{m θ : Nat→ℝ}} (h : Pose witness{n}.box witness{n}.chart m θ) : False := literal_witness_infeasible ok{n} h")
   s.append('')
   fields.append(dict(r,idx=n,compilerModule=name,chartInner=I,chartOuter=O))
  s.extend(['end A023393CoarseTable',f'#print axioms A023393CoarseTable.infeasible{38*a}',f'#print axioms A023393CoarseTable.infeasible{38*a+37}',''])
  (D/(name+'.lean')).write_text('\n'.join(s))
 (D/'literal-coarse-cases.json').write_text(json.dumps(dict(meta=meta,cases=fields,radial=radial),sort_keys=True,separators=(',',':'))+'\n')
