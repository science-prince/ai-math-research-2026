
from pathlib import Path
import json,runpy,sys,hashlib
P=Path('lts-research-recovery')
A=P/'20261226-deeper-v795-exact-kink-boundary/exact-kink-cover-data.json'
B=P/'20261226-deeper-v790-early-corpus-transport/early-corpus-exact.json'
C=P/'20261226-deeper-v778-exact-fourteen-real-covers/exact-cover-tree.json'
F=P/'20261226-deeper-v760-first-band-closure/first-band-exact-replay.py'
atlas=runpy.run_path(str(F))['atlas']
roots=json.loads(A.read_bytes()); early=json.loads(B.read_bytes())['boxes']; late=json.loads(C.read_bytes())['roots']
index0={(a['box'],*a['seed']):i for i,a in enumerate(early)}
index1={(0,*a['key']):i for i,a in enumerate(late)}
assert not set(index0)&set(index1) and len(index0)==62 and len(index1)==14 and len(roots)==19
uses0,uses1=set(),set()
S=[]
for ri,r in enumerate(roots):
 m,slots=atlas[r['shape']]
 inner=[6,1,*m[:2],0,*m[2:]] if r['seam']==0 else [6,*m[:2],0,*m[2:],1]
 outer=[6]
 for i in range(7):outer.extend([i+7]+[x for x,k in zip(m,slots)if k==i])
 refs=[]
 for k,B0 in enumerate(r['parts']):
  ky=(r['index'],r['shape'],r['seam'],k); l,h=B0
  if ky in index0:
   i=index0[ky]; e=early[i]
   assert i not in uses0 and [e['lower'],e['upper']]==B0
   uses0.add(i); refs.append(['early',i])
  else:
   i=index1[ky]; e=late[i]
   assert i not in uses1 and e['rawBox'][0]==l and h[4]<=3195 and h[5]<=3195 and l[6]>=3740 and h[6]<=3785
   h0=h[:];h0[4]=3108 if r['shape']==12 else 3188
   assert e['rawBox'][1]==h0
   if r['shape']==12: assert l[2]>=3013 and h[2]<=3195
   uses1.add(i);refs.append(['late',i])
 S.append(dict(index=ri,chart=[inner,outer],target=refs))
assert len(uses0)==62 and len(uses1)==14
def nums(xs):return '['+','.join(map(str,xs))+']'
def lean():
 src=['namespace A023393OriginalKinkRoots\nopen Set A023393KinkCover A023393LiteralCover A023393LiteralChartOrders\nopen A023393UnifiedArcDispatch A023393RealCirculation']
 ns=[]
 for H in S:
  k=H['index']
  R=f'root{k}';n='source'+str(k);ns.append(n)
  l,u=map(nums,H['chart']);d='['+','.join(f'.{t} {i}' for t,i in H['target'])+']'
  src.append(f'def {n} : Source := ⟨A023393KinkCover.{R},⟨{l},{u}⟩,{d}⟩')
  src.append(f'private theorem {n}_checked : sourceReady {n}=true := by decide +kernel')
 src.append("def readyRoots : List Source := ["+','.join(ns)+"]")
 src.append("theorem all_ready : readyRoots.all sourceReady=true := by\n  simp only [readyRoots,List.all_cons,List.all_nil,Bool.and_self,"+','.join(n+"_checked" for n in ns)+"]")
 src.append(r"""
theorem exact_source_inventory : readyRoots.map Source.root=sourceRoots := rfl

/-- These 19 starting normalized boxes wait for no extra medium fences or
numeric assumptions: the real signed separations and chronological chart suffice. -/
theorem nineteen_normalized_original_boxes_infeasible {R : Source} (E : R∈readyRoots)
    {m θ : Nat→ℝ} (box : InBox R.root.b (fun i=>m i.val))
    (P : ∀ i,0<m i) (T : ∀ i,θ i∈Icc 0 Real.pi) (F : ∀ i, 7 ≤ i → m i=5013)
    (O : Monotone m)
    (N : ∀ i j,i<14 → j<14 → i≠j → sep (radius m i) (radius m j) (θ j-θ i))
    (I : R.chart.innerOrder.Pairwise (fun i j=>θ i≤θ j))
    (J : R.chart.outerOrder.Pairwise (fun i j=>θ i≤θ j)) : False := by
  have rr : R.root∈sourceRoots := by
    rw [←exact_source_inventory]
    exact List.mem_map_of_mem (f:=Source.root) E
  have Order : Monotone (fun i : Fin 7=>m i.val) := fun _ _ h=>O h
  obtain ⟨k,hk,B,hB,RB⟩ := exact_defined_prefix_coverage rr box Order
  have S := List.all_eq_true.mp (List.all_eq_true.mp all_ready R E) k (List.mem_range.mpr hk)
  unfold partReady at S
  rw [hB] at S
  cases h : R.targets[k]? with
  | none => simp [h] at S
  | some d =>
    simp only [h] at S
    exact actual_route_sound S RB P T F O N I J

end A023393OriginalKinkRoots
#print axioms A023393OriginalKinkRoots.all_ready
#print axioms A023393OriginalKinkRoots.exact_source_inventory
#print axioms A023393OriginalKinkRoots.nineteen_normalized_original_boxes_infeasible
""")
 return '\n\n'.join(src)+'\n'
if '--lean' in sys.argv:print(lean(),end='')
elif '--json' in sys.argv:print(json.dumps(S,sort_keys=True,separators=(',',':')))
else:print(json.dumps(dict(early=len(uses0),late=len(uses1),roots=len(S),pins={str(f):hashlib.sha256(f.read_bytes()).hexdigest()for f in (A,B,C,F)})))
