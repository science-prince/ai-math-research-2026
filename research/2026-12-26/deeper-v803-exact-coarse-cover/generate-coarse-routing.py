
from pathlib import Path
import hashlib,json,runpy
from collections import Counter
P=Path('lts-research-recovery'); RAW=P/'20261225-deeper-v656-paper'
D=P/'20261226-deeper-v803-exact-coarse-cover';W=P/'20261226-deeper-v800-coarse-flat'
def read(p,sha=None):
 b=p.read_bytes()
 if sha:assert hashlib.sha256(b).hexdigest()==sha,p
 return json.loads(b)
prior=read(W/'MANIFEST.json','2681f00893944dbf0b4cc4ce55ad5dd237de1932e9defff2a9a03fff2138680f')
tables=read(W/'literal-coarse-cases.json',prior['artifacts']['literal-coarse-cases.json']['sha256'])
g=runpy.run_path(str(W/'generate-coarse.py'))
ledger=runpy.run_path(str(RAW/'v714r1-middle-end-to-end-incidence-cover-ledger.py'))
mset,disj,flat,shrink,split=[ledger[k] for k in ('mset','disj','flat','shrink','split')]
allm=ledger['UNIV']
def chart(s,gap):
 m,slots=g['W']['atlas'][s]
 inn=[6,1,*m[:2],0,*m[2:]] if gap==0 else [6,*m[:2],0,*m[2:],1]
 out=[6]
 for j in range(7):
  out.append(j+7);out.extend(i for i,k in zip(m,slots) if k==j)
 return (inn,out)
ids={(q['stage'],tuple(q['key']),q['shape'],q['seam']):q for q in tables['cases']}
C=g['V656'];A=g['V660'];R=g['V662']
V=read(RAW/'v665-eight-box-correlated-cycle-certificate.json','eebd4ff3186fd42f9a897ca48036c4499c5c850a7d1f66cc85c9abc208474e25')
B=[(i,r) for i,r in enumerate(C['finiteData']) if not r['band']]
baseA={(tuple(row['inputLo']),tuple(row['inputHi'])):(j,row)for j,row in enumerate(A['newProofRows']) if not row['band']}
baseR={(tuple(row['ancestorLo']),tuple(row['ancestorHi']),row['priorLeg']):(j,row)for j,row in enumerate(R['proofRows']) if not row['band']}
held={}; states=[]
for k,r in enumerate(row for row in V['proof'] if not row['band']):
 a=(tuple(r['ancestorLo']),tuple(r['ancestorHi']),r['firstLeg'],r['secondLeg'])
 for s,q in sorted(mset(r['certified'])|mset(r['residual'])):
  i=len(states)
  states.append(dict(idx=i,key=[k,s,q],lo=r['lo'],hi=r['hi'],chart=chart(s,q),routeAncestor=a))
  v=(*a,s,q);assert v not in held;held[v]=i
assert len(B)==6 and len(baseA)==4 and len(baseR)==5 and len(held)==31
r_lo={(a,c) for a in (1000,1200) for c in (1414,1550,1700)}
raw_expected={(tuple([a,c,2193,2635,2828,3113,3740]),tuple([b,d,3034,3107,3195,3195,3785])) for a,b in ((1000,1200),(1200,1420)) for c,d in ((1414,1550),(1550,1700),(1700,1850))}
assert {(tuple(r['lo']),tuple(r['hi'])) for j,r in B}==raw_expected
seen=Counter(); usedA=set();usedR=set(); useV656=set(); positions=Counter()
def keeper(key,L,U,s,q):
 h=held[(*key,s,q)]; rec=states[h];assert (rec['lo'],rec['hi'])==(L,U)
 seen['held',h]+=1
 return ('held',h)
def check(row,stage,key,s,q):
 if 'radial' in row or 'closedRadial' in row:
  assert row['hi'][0]**2+row['hi'][1]**2<4000000
  return ('impossibleRadius',)
 if 'closedOrdered' in row:
  i=row['closedOrdered'][0];assert row['lo'][i]>row['hi'][i]
  return ('impossibleOrder',i)
 k=stage,tuple(key),s,q
 if (s,q) in mset(row['witnesses']):
  w=ids[k];assert (w['lo'],w['hi'],(w['chartInner'],w['chartOuter']))==(row['lo'],row['hi'],chart(s,q))
  seen['fixed',w['idx']]+=1
  return ('fixed',w['idx'])
 assert (s,q) in mset(row['survivors']) and k not in ids,(stage,key,s,q)
def hierarchy(root,L,U,stage,j,s,q,after):
 b=root['baselineNormalization'];x,y=shrink(L,U);C=root['best']
 assert (b['lo'],b['hi'])==(x,y)
 tip=check(b,stage,[j,0],s,q)
 if tip is not None:return ('narrow',x,y,tip)
 if C is None:return ('narrow',x,y,after('base',x,y))
 i,c=C['axis'],C['cut'];assert x[i]<c<y[i] and c==(x[i]+y[i])//2
 l,r=split(x,y,i,c)
 def leg(pos,side,LR):
  d=C[side];M,N=shrink(*LR);assert (d['lo'],d['hi'])==(M,N)
  t=check(d,stage,[j,pos],s,q)
  if t is None:t=after(side,M,N)
  return ('narrow',M,N,t)
 return ('narrow',x,y,('split',i,c,l,r,leg(1,'left',l),leg(2,'right',r)))
def higherR(k,side,L,U,s,q):
 z=(*k,side);j,r=baseR[z];usedR.add(z)
 assert (r['inputLo'],r['inputHi'])==(L,U)
 return hierarchy(r,L,U,'V662',j,s,q,lambda cp,lo,hi:keeper((*z,cp),lo,hi,s,q))
def higherA(k,L,U,s,q):
 j,r=baseA[k];usedA.add(k)
 return hierarchy(r,L,U,'V660',j,s,q,lambda side,lo,hi:higherR(k,side,lo,hi,s,q))
tops=[]
for b,(j,r) in enumerate(B):
 L=r['lo']; U=r['hi'];k=(tuple(L),tuple(U))
 if 'radial' not in r:disj(allm,mset(r['witnesses']),mset(r['survivors']))
 for f,(s,q) in enumerate(sorted(allm)):
  tip=check(r,'V656',[j],s,q)
  if tip is None:tip=higherA(k,L,U,s,q)
  if tip==('impossibleRadius',):positions['radialSeed']+=1
  tops.append(dict(seed=b,rawIdx=j,lo=L,hi=U,chartIndex=f,shape=s,seam=q,route=tip))
assert len(tops)==216 and set(baseA)==usedA and set(baseR)==usedR
assert positions=={'radialSeed':36},positions
assert seen==Counter([('fixed',i) for i in range(228)]+[('held',i) for i in range(31)]),seen
(D/'exact-coarse-routes.json').write_text(json.dumps(dict(tops=tops,terminal=states),separators=(',',':'),sort_keys=True)+'\n')
def lean_box(L,U):return f"(fromArrays #{L} #{U})"
def lean_chart(C):return f"⟨{C[0]},{C[1]}⟩"
def lean_route(t):
 n=t[0]
 if n=='fixed':return f"(.fixed witness{t[1]})"
 if n=='held':return f"(.held {t[1]})"
 if n=='impossibleRadius':return ".impossibleRadius"
 if n=='impossibleOrder':return f"(.impossibleOrder {t[1]})"
 if n=='narrow':
  _,lo,hi,T=t
  return f"(.narrow {lean_box(lo,hi)} {lean_route(T)})"
 if n=='split':
  _,i,c,L,U,l,r=t
  return f"(.split {i} {c} {lean_box(*L)} {lean_box(*U)} {lean_route(l)} {lean_route(r)})"
 raise RuntimeError(n)
ss=['import V803CoarseRefinement','import Mathlib.Tactic.FinCases','namespace A023393CoarseInventory','open A023393LiteralCover A023393CoarseCycles A023393CoarseRefinement A023393LiteralChartOrders','']
rr=[lean_box(r['lo'],r['hi']) for _,r in B]
ss+=['def rawBoxes : Array RadiusBox := #['+',\n  '.join(rr)+']',
     'def rawAt (i : Fin 6) : RadiusBox := rawBoxes[i.val]?.getD (fromArrays #[] #[])']
ss+=['def phaseCharts : Array ChartPair := #['+',\n  '.join(lean_chart(chart(s,j)) for s,j in sorted(allm))+']',
     'def phaseAt (i : Fin 36) : ChartPair := phaseCharts[i.val]?.getD ⟨[],[]⟩']
ss+=['def residuals : Array Cell := #['+',\n  '.join('⟨'+lean_box(r['lo'],r['hi'])+','+lean_chart(r['chart'])+'⟩' for r in states)+']',
     'def Handler (m θ : Nat→ℝ) : Prop := ∀ (i : Nat) (e : Cell), residuals[i]?=some e → Pose e.box e.chart m θ → False',
     'theorem inventory_sizes : rawBoxes.size=6 ∧ phaseCharts.size=36 ∧ residuals.size=31 := by decide +kernel',
     'end A023393CoarseInventory','#print axioms A023393CoarseInventory.inventory_sizes','']
(D/'V804CoarseInventory.lean').write_text('\n'.join(ss))
for a in range(6):
 n='V804Coarse'+chr(65+a)
 out=['import V804CoarseInventory',*['import V802Coarse'+chr(65+i) for i in range(6)],'namespace A023393CoarseInventory',
 'open A023393LiteralCover A023393CoarseCycles A023393CoarseRefinement A023393CoarseTable','']
 for C in tops[36*a:36*(a+1)]:
  i=C['chartIndex'];u=36*a+i
  out.extend([f"def route{u} : Route := {lean_route(C['route'])}",
   'set_option maxRecDepth 20000 in','set_option maxHeartbeats 2500000 in',
   f"private theorem routeOK{u} : verified residuals (phaseAt {i}) (rawAt {a}) route{u}=true := by decide +kernel",''])
 out.extend([f"theorem cover{a} {{m θ : Nat→ℝ}} (H : Handler m θ) (q : Fin 36)",
   f"    (P : Pose (rawAt {a}) (phaseAt q) m θ) : False := by",'  fin_cases q'])
 for u in range(36*a,36*(a+1)):out.append(f'  · exact verified_exhausts_or_routes H P routeOK{u}')
 out.extend(['end A023393CoarseInventory',f'#print axioms A023393CoarseInventory.cover{a}',''])
 (D/(n+'.lean')).write_text('\n'.join(out))
z=['import V804Coarse'+chr(65+i) for i in range(6)]
z+=['namespace A023393CoarseInventory','open A023393CoarseCycles','theorem initial_216_cover {m θ : Nat→ℝ} (h : Handler m θ) (b : Fin 6) (q : Fin 36)','    (p : Pose (rawAt b) (phaseAt q) m θ) : False := by','  fin_cases b']
z+=[f'  · exact cover{i} h q p' for i in range(6)]
z+=['end A023393CoarseInventory','#print axioms A023393CoarseInventory.initial_216_cover','']
(D/'V804CoarseAll.lean').write_text('\n'.join(z))
print('coarse exact cover generated',len(tops),len(seen),len(states),positions,flush=True)
