
from pathlib import Path
import json,runpy,hashlib
P=Path("lts-research-recovery")
D=P/"20261225-deeper-v656-paper"
S=P/"20261226-deeper-v800-coarse-flat"
G=runpy.run_path(str(S/"generate-coarse.py"))
H=runpy.run_path(str(D/"v714r1-middle-end-to-end-incidence-cover-ledger.py"))
def read(n):
 b=(D/n).read_bytes()
 want={
  "v665-eight-box-correlated-cycle-certificate.json":"eebd4ff3186fd42f9a897ca48036c4499c5c850a7d1f66cc85c9abc208474e25",
  "v716-first-band-wrap-endpoint-fence-certificate.json":"da6ac821d8eb5c9efa93bcaa4c6f90e3d6b2ead59cef2f225d8eb0f92e7f1a14",
  "v720r1-first-band-ordered-acute-fixed-cycle-certificate.json":"06ef5f20b649f8bfd60fb14914a567547d9b94117ed9991e05520d8ec711b175"}[n]
 assert hashlib.sha256(b).hexdigest()==want
 return json.loads(b)
score=G["R"]["angle"]; Q=G["Q"]; charts=G["W"]["charts"]
shrink,split=H["shrink"],H["split"]
from functools import lru_cache
from collections import Counter
@lru_cache(None)
def gt(l,h,y):
 return score(max(Q(l,y),Q(h,y)))
def cycle_data(C,L,U,walks,weights,orders=None):
 a=L+[5013]*7;b=U+[5013]*7
 vals=[]; total=0
 for cyc,w in zip(walks,weights):
  walk=[];ss=0
  for t,z in zip(cyc,cyc[1:]+cyc[:1]):
   i,j=sorted((t,z)); 
   if not 0<a[i]<=min(b[i],b[j])<=b[j]:return -1,[]
   wrap=C[t,z];assert wrap in [0,1]
   l,h,y=a[i],min(b[i],b[j]),b[j]
   k=gt(l,h,y)
   ss+=k-wrap*1_000_000
   walk.append([t,z,wrap,k,l,h,y])
  vals.append([w,walk,ss]);total+=w*ss
 return total,vals
def cert(L,U,cyc,w,C,cutoff=1200):
 n=0
 def go(l,u):
  nonlocal n
  if n>=cutoff:return {'status':'unresolved','input':[l,u]}
  n+=1
  a,b=shrink(l,u)
  prev=dict(input=[l,u],lo=a,hi=b)
  if (bad:=[i for i in range(7) if a[i]>b[i]]):return dict(prev,status='orderedEmpty',axis=bad[0])
  if b[0]**2+b[1]**2<4000000:return dict(prev,status='radialEmpty')
  k,v=cycle_data(C,a,b,cyc,w)
  best=max(v,key=lambda r:r[2]) if v else None
  if best and best[2]>0:return dict(prev,status='walk',ticks=best[2],witnesses=[best])
  def val(L,U):
   A,B=shrink(L,U)
   if any(i>j for i,j in zip(A,B)) or B[0]**2+B[1]**2<4000000:return 10**7
   return cycle_data(C,A,B,cyc,w)[0]
  best=None
  for j in range(7):
   if b[j]-a[j]<2:continue
   x=(a[j]+b[j])//2;L,R=split(a,b,j,x); k1,k2=val(*L),val(*R)
   cand=((sum(x>0 for x in (k1,k2)),min(k1,k2),max(k1,k2)),j,x,L,R)
   if best is None or cand[0]>best[0]:best=cand
  if best is None:return dict(prev,status='unresolved',worst=k)
  _,j,c,L,R=best
  return dict(prev,status='split',axis=j,cut=c,left=go(*L),right=go(*R))
 r=go(L,U)
 kinds=Counter()
 def count(q):
  kinds[q['status']]+=1
  if q['status']=='split':count(q['left']);count(q['right'])
 count(r)
 return r,dict(kinds)
X=read("v665-eight-box-correlated-cycle-certificate.json")
Y=read("v716-first-band-wrap-endpoint-fence-certificate.json")
Z=read("v720r1-first-band-ordered-acute-fixed-cycle-certificate.json")
fences={(1,4,2750),(4,4,2750),(14,0,3050),(17,0,3050)}
R=[]
for b,row in enumerate(x for x in X['proof'] if not x['band']):
 for s,g,cyc,w,_,__ in row['certified']:
  R.append(['V665',[b,s,g],row['lo'],row['hi'],cyc,w])
for row in Y['positive']:
 s,g=row['mode'];f=row['rule'][2]
 if (s,g,f) in fences:
  R.append(['V719',[s,g,f],row['lo'],row['hi'],[row['cycle']],[1]])
for row in Z['rows']:
 if row['closure']:
  I=row['closure'];s,g=row['mode'];cyc=I['cycles'];m=I.get('weights',[1]*len(cyc))
  R.append(['V721',[row['box'],s,g],row['lo'],row['hi'],cyc,m])
assert len(R)==16
import sys
out=[]
for source,key,L,U,c,w in R:
 t,k=cert(L,U,c,w,charts(*key[:2] if source=='V719' else key[1:]),int(sys.argv[1]) if len(sys.argv)>1 else 1200)
 out.append(dict(source=source,key=key,L=L,U=U,walks=c,weights=w,result=k,tree=t))
 print(source,key,k,flush=True)
if '--keep' in sys.argv:
 F=S.parent/'20261226-deeper-v805-refit'
 F.mkdir(exist_ok=True)
 (F/'flat-refits.json').write_text(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n')

if '--keep' in sys.argv:
 def box(l,u):return f"(fromArrays #{l} #{u})"
 def route(n,chart,L,U):
  assert n['input']==[L,U]
  state=n['status'];l,u=n['lo'],n['hi'];assert shrink(L,U)==(l,u)
  if state=='split':
   i,c=n['axis'],n['cut'];a,b=split(l,u,i,c)
   st=f"(.split {i} {c} {box(*a)} {box(*b)} {route(n['left'],chart,*a)} {route(n['right'],chart,*b)})"
  elif state=='walk':
   [v]=n['witnesses'];_,edges,count=v
   assert count==n['ticks']>0
   e=', '.join(f"⟨⟨{i},{j},{str(bool(w)).lower()}⟩,⟨{lo},{hi},{out},{k}⟩⟩" for i,j,w,k,lo,hi,out in edges)
   st=f"(.fixed ⟨{box(l,u)}, {chart}, {edges[0][0]}, [{e}]⟩)"
  elif state=='orderedEmpty':st=f"(.impossibleOrder {n['axis']})"
  elif state=='radialEmpty':st='.impossibleRadius'
  else:raise ValueError(n)
  if (l,u)==(L,U):return st
  return f"(.narrow {box(l,u)} {st})"
 assert len(out)==16 and sum(v['result'].get('walk',0)for v in out)==333
 assert sum(v['result'].get('split',0)for v in out)==317 and all('unresolved' not in v['result']for v in out)
 for k,r in enumerate(out):
  s,q=r['key'][:2] if r['source']=='V719' else r['key'][1:]
  assert 0<=s<18 and q in (0,4)
  c=f"(phaseAt {2*s+int(q==4)})"
  op='import V804CoarseInventory\nnamespace A023393CoarseRefits\nopen A023393CoarseInventory A023393LiteralCover A023393CoarseRefinement A023393CoarseCycles\n\n'
  op+=f"def cell{k} : Cell := ⟨{box(r['L'],r['U'])}, {c}⟩\n"
  op+=f"def proofTree{k} : Route := {route(r['tree'],c,r['L'],r['U'])}\n"
  op+='set_option maxRecDepth 25000 in\nset_option maxHeartbeats 17000000 in\n'
  op+=f"private theorem check{k} : verified #[] cell{k}.chart cell{k}.box proofTree{k}=true := by decide +kernel\n"
  op+=f"theorem close{k} {{m θ : Nat→ℝ}} (h : Pose cell{k}.box cell{k}.chart m θ) : False := by\n"
  op+=f"  apply verified_exhausts_or_routes (t:=proofTree{k}) ?_ h check{k}\n  intro i e z _\n  simp at z\n"
  op+=f"\nend A023393CoarseRefits\n#print axioms A023393CoarseRefits.close{k}\n"
  (F/f"V805Refit{k:02}.lean").write_text(op)
 print('new-flat-leaves',sum(r['result']['walk']for r in out),'exact bisections',sum(r['result'].get('split',0)for r in out),flush=True)
