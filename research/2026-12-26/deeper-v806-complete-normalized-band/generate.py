
from pathlib import Path
import hashlib,json,re
from collections import Counter
P=Path('lts-research-recovery'); B=P/'20261225-deeper-v656-paper'; F=P/'20261226-deeper-v805-refit'
D=P/'20261226-deeper-v806-complete-normalized-band'
D.mkdir(exist_ok=True)
def read(p,h=None):
 x=p.read_bytes()
 if h:assert hashlib.sha256(x).hexdigest()==h
 return json.loads(x)
p=read(P/'20261226-deeper-v803-exact-coarse-cover/MANIFEST.json','56a84667d30b75da1dac0e1a3515ae86c5e28f4c31b55ceb49b008e63c87feee')
q=read(P/'20261226-deeper-v799-nineteen-original-roots/MANIFEST.json','279f45eab490f614845f82ad523a60d3a52a59dd1c959c1f5e0936dc69972f2c')
R=read(P/'20261226-deeper-v803-exact-coarse-cover/exact-coarse-routes.json',p['artifacts']['exact-coarse-routes.json']['sha256'])['terminal']
G=read(B/'v720r1-first-band-ordered-acute-fixed-cycle-certificate.json','06ef5f20b649f8bfd60fb14914a567547d9b94117ed9991e05520d8ec711b175')
Y=read(B/'v716-first-band-wrap-endpoint-fence-certificate.json','da6ac821d8eb5c9efa93bcaa4c6f90e3d6b2ead59cef2f225d8eb0f92e7f1a14')
f=read(F/'flat-refits.json')
idx={(r['source'],tuple(r['key'])):i for i,r in enumerate(f)}
Z=read(P/'20261226-deeper-v799-nineteen-original-roots/exact-source-routing.json',q['artifacts']['exact-source-routing.json']['sha256'])
h0=(P/'20261226-deeper-v795-exact-kink-boundary/V795KinkCover.lean').read_bytes()
assert hashlib.sha256(h0).hexdigest()=='84b26dea46eedaa25a04f670bc38efde36be770390b4da9ecb06a736c836416a'
LAST={}
for ii,b,s,g,l,u in re.findall(r'^def root([0-9]+) : Root := ⟨(\d+),(\d+),(\d+),\(fromArrays #(\[[0-9, ]*\]) #(\[[0-9, ]*\])\),',h0.decode(),re.M):
 i=int(ii);k=(int(b),int(s),int(g));assert k not in LAST
 LAST[k]=(i,json.loads(l),json.loads(u),Z[i]['chart'])
assert len(LAST)==19 and len(f)==16 and len(R)==31
ext={(r['box'],*r['mode']):r for r in G['rows']}
assert len(ext)==25
used=set(); lasts=set(); record=[]
for r in R:
 k=tuple(r['key']); b,s,g=k; L=r['lo'][:];U=r['hi'][:]
 i=r['idx']; pro=[f"theorem residue_closed{i} {{m θ : Nat→ℝ}} (p : Pose (residueAt {i}).box (residueAt {i}).chart m θ) : False := by"]
 if ('V665',k) in idx:
  j=idx['V665',k];rft=f[j]
  assert (rft['L'],rft['U'])==(L,U)
  used.add(j)
  pro.append(f"  exact close{j} (matched_pose p (by decide +kernel))")
  record.append(dict(residue=i,key=k,refit=j,target='V665',code=pro))
  continue
 assert k in ext
 cr=ext.pop(k)
 fence=None
 for aa in f:
  if aa['source']!='V719' or aa['key'][:2]!=[s,g]:continue
  ff=aa['key'][2]
  yy=[y for y in Y['positive'] if y['mode']==[s,g] and y['baseLo']==L and y['baseHi']==U and y['rule'][2]==ff]
  if not yy:continue
  [y]=yy; tg,ax,c=y['rule']
  j=idx['V719',tuple(aa['key'])];assert j not in used
  assert (aa['L'],aa['U'])==(y['lo'],y['hi'])
  used.add(j);fence=[j,tg,ax,c]
  if tg=='end_lower_strict':
   assert L==y['lo'] and U[:ax]+[c]+U[ax+1:]==y['hi']
   L[ax]=c
   pro.append(f"  have cut := keep_high p {ax} {c} (fun q=>close{j} (matched_pose q (by decide +kernel)))")
  else:
   assert tg=='end_upper_strict' and U==y['hi'] and L[:ax]+[c]+L[ax+1:]==y['lo']
   U[ax]=c
   pro.append(f"  have cut := keep_low p {ax} {c} (fun q=>close{j} (matched_pose q (by decide +kernel)))")
  break
 ln=[max(L[:i+1])for i in range(7)];un=[min(U[i:])for i in range(7)]
 assert (ln,un)==(cr['lo'],cr['hi'])
 pro.append(f"  have root := ordered_pose {'cut' if fence else 'p'}")
 if cr['closure']:
  j=idx['V721',k];rft=f[j]
  assert (rft['L'],rft['U'])==(ln,un)
  used.add(j)
  pro.append(f"  exact close{j} (matched_pose root (by decide +kernel))")
  record.append(dict(residue=i,key=k,refit=j,fence=fence,target='V721',code=pro))
 else:
  j,l,u,C=LAST[k];assert (l,u,C)==(ln,un,r['chart'])
  lasts.add(j)
  mem="(by unfold A023393OriginalKinkRoots.readyRoots; exact "+("List.mem_cons_of_mem _ ("*j)+"List.mem_cons_self"+(")"*j)+")"
  pro.append(f"  exact last_case A023393OriginalKinkRoots.source{j} {mem} (by decide +kernel) root")
  record.append(dict(residue=i,key=k,root=j,fence=fence,target='V799',code=pro))
assert len(record)==31 and used==set(range(16)) and not ext and lasts==set(range(19))
assert Counter(r['target']for r in record)=={'V665':6,'V721':6,'V799':19}
assert sum(bool(r.get('fence'))for r in record)==4
(D/'exact-residual-routing.json').write_text(json.dumps([{k:v for k,v in t.items()if k!='code'}for t in record],separators=(',',':'),sort_keys=True)+'\n')
for j in range(4):
 out=['import V806CoarseCore',*['import V805Refit%02d'%i for i in range(16)],'namespace A023393CoarseComplete',
 'open A023393LiteralCover A023393CoarseCycles A023393CoarseRefinement A023393CoarseInventory A023393CoarseRefits','']
 rs=record[8*j:8*(j+1)]
 for r in rs:out.extend(r['code']+[''])
 out.extend(['end A023393CoarseComplete',f"#print axioms A023393CoarseComplete.residue_closed{rs[0]['residue']}",f"#print axioms A023393CoarseComplete.residue_closed{rs[-1]['residue']}",''])
 (D/f'V806Residual{j}.lean').write_text('\n'.join(out))
slabs=[(1000,1200),(1200,1420)]
sub=[(1414,1550),(1550,1700),(1700,1850)]
main=[f'import V806Residual{i}' for i in range(4)]+['import Mathlib.Tactic.IntervalCases','namespace A023393CoarseComplete',
 'open A023393LiteralCover A023393CoarseCycles A023393CoarseRefinement A023393CoarseInventory','',
 'theorem all_31_closed {m θ : Nat→ℝ} : Handler m θ := by',
 '  intro i e E P',
 '  have ilt : i < 31 := by',
 '    by_contra! h',
 '    have Z : residuals[i]?=none := Array.getElem?_eq_none_iff.mpr (by simpa only [inventory_sizes.2.2] using h)',
 '    rw [Z] at E',
 '    contradiction',
 '  interval_cases i']
for i in range(31):
 main.extend([f'  · change some (residueAt {i})=some e at E',
   '    have M := Option.some.inj E',
   f'    exact residue_closed{i} (M.symm ▸ P)'])
main+=['',
 'theorem normalized_first_band_all_charts {m θ : Nat→ℝ} (b : Fin 6) (q : Fin 36)',
 '    (p : Pose (rawAt b) (phaseAt q) m θ) : False := initial_216_cover all_31_closed b q p','',
 'def broadFirst : RadiusBox := fromArrays #[1000,1414,2193,2635,2828,3113,3740] #[1420,1850,3034,3107,3195,3195,3785]',
 'theorem broad_first_cover {m θ : Nat→ℝ} (q : Fin 36) (p : Pose broadFirst (phaseAt q) m θ) : False := by',
 '  rcases closed_pose_split p 0 1200 with A | B',
 '  · rcases closed_pose_split A 1 1550 with A₀ | A₁',
 '    · exact normalized_first_band_all_charts 0 q (pose_box A₀ (in_same_box (by decide +kernel) A₀.box))',
 '    · rcases closed_pose_split A₁ 1 1700 with A₁₀ | A₁₁',
 '      · exact normalized_first_band_all_charts 1 q (pose_box A₁₀ (in_same_box (by decide +kernel) A₁₀.box))',
 '      · exact normalized_first_band_all_charts 2 q (pose_box A₁₁ (in_same_box (by decide +kernel) A₁₁.box))',
 '  · rcases closed_pose_split B 1 1550 with B₀ | B₁',
 '    · exact normalized_first_band_all_charts 3 q (pose_box B₀ (in_same_box (by decide +kernel) B₀.box))',
 '    · rcases closed_pose_split B₁ 1 1700 with B₁₀ | B₁₁',
 '      · exact normalized_first_band_all_charts 4 q (pose_box B₁₀ (in_same_box (by decide +kernel) B₁₀.box))',
 '      · exact normalized_first_band_all_charts 5 q (pose_box B₁₁ (in_same_box (by decide +kernel) B₁₁.box))',
 '',
 'end A023393CoarseComplete','#print axioms A023393CoarseComplete.all_31_closed',
 '#print axioms A023393CoarseComplete.normalized_first_band_all_charts','#print axioms A023393CoarseComplete.broad_first_cover','']
(D/'V806CompleteNormalizedBand.lean').write_text('\n'.join(main))
(D/'V806CoarseCore.lean').write_text("import V804CoarseAll\nimport V799AllOriginalKinkRoots\nnamespace A023393CoarseComplete\nopen A023393LiteralCover A023393CoarseCycles A023393CoarseRefinement A023393CoarseInventory\nopen A023393KinkCover (norm ordered_box_normalization)\n\ntheorem ordered_pose {B C m θ} (p : Pose B C m θ) : Pose (norm B) C m θ :=\n  pose_box p (ordered_box_normalization p.box (fun _ _ h=>p.increasing h))\n\ntheorem keep_low {B C m θ} (P : Pose B C m θ) (i : Fin 7) (k : Nat)\n    (bad : Pose (rightBox B i k) C m θ→False) : Pose (leftBox B i k) C m θ := by\n  rcases closed_pose_split P i k with l | r\n  · exact l\n  · exact (bad r).elim\n\ntheorem keep_high {B C m θ} (P : Pose B C m θ) (i : Fin 7) (k : Nat)\n    (bad : Pose (leftBox B i k) C m θ→False) : Pose (rightBox B i k) C m θ := by\n  rcases closed_pose_split P i k with l | r\n  · exact (bad l).elim\n  · exact r\n\ntheorem last_case {B C m θ} (s : A023393OriginalKinkRoots.Source)\n    (S : s∈A023393OriginalKinkRoots.readyRoots) (M : cellEqual B C ⟨s.root.b,s.chart⟩=true)\n    (P : Pose B C m θ) : False := by\n  have Q := matched_pose P M\n  exact A023393OriginalKinkRoots.nineteen_normalized_original_boxes_infeasible S\n    Q.box Q.positive Q.range Q.outer Q.increasing Q.separated Q.innerSorted Q.outerSorted\n\ndef residueAt (i : Nat) : Cell :=\n  residuals[i]?.getD ⟨fromArrays #[] #[],⟨[],[]⟩⟩\n\nend A023393CoarseComplete\n#print axioms A023393CoarseComplete.last_case\n")
print('all exact final routing aligned',len(record),'old closures',len(used),'nineteen normalized',len(lasts),flush=True)
