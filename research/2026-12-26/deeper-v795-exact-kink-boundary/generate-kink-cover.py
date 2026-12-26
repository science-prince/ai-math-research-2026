
from pathlib import Path
import json,hashlib,sys
P=Path('lts-research-recovery')
f=P/'20261225-deeper-v656-paper/v722-first-band-certificate.json';bs=f.read_bytes()
assert hashlib.sha256(bs).hexdigest()=='178c5d83a5e11b0278d980f83b5e49cc5117b850f743224dd754e8e88c53aa81'
M=json.loads(bs)
assert M['parts']==76 and len(M['rows'])==19
pre=[]; tbl=[]
for row in M['rows']:
  L,U=row['oldLo'],row['oldHi'];assert L[5]>=3113
  ps=[]
  for k,part in enumerate(row['parts']):
    assert k==part['k'] and 0<=k<4
    a,b=L[:],U[:]
    for i in range(2,6):
     if i<2+k:b[i]=min(b[i],3013)
     else:a[i]=max(a[i],3013)
    a0=[max(a[:i+1])for i in range(7)];b0=[min(b[i:])for i in range(7)]
    assert part['lo']==a0 and part['hi']==b0 and all(x<=y for x,y in zip(a0,b0))
    ps.append([a0,b0])
  assert len(ps)==4
  tbl.append(dict(index=row['box'],shape=row['mode'][0],seam=row['mode'][1],orig=[L,U],parts=ps))
def ar(a):return '#['+','.join(map(str,a))+']'
def B(p):return '(fromArrays '+ar(p[0])+' '+ar(p[1])+')'
def record(x):
 return '⟨'+','.join(map(str,[x['index'],x['shape'],x['seam']]))+','+B(x['orig'])+',['+','.join(B(a)for a in x['parts'])+']⟩'
def out():
 S=['namespace A023393KinkCover\nopen A023393LiteralCover']
 ns=[]
 for k,b in enumerate(tbl):
   n='root'+str(k);ns.append(n)
   S.append(f'def {n} : Root := '+record(b))
   S.append(f'private theorem {n}_checked : rootOK {n}=true := by decide +kernel')
 S.append('def sourceRoots : List Root := ['+','.join(ns)+']')
 S.append("private theorem all_roots_ok : sourceRoots.all rootOK=true := by\n  simp only [sourceRoots,List.all_cons,List.all_nil,Bool.and_self,"+','.join(f'{n}_checked' for n in ns)+']')
 S.append(r"""
theorem exact_defined_prefix_coverage {R : Root} {r : Fin 7→ℝ}
    (Rsource : R∈sourceRoots) (B : InBox R.b r) (O : Monotone r) :
    ∃ k<4, ∃ b, R.parts[k]?=some b ∧ InBox b r :=
  literal_part_sound (List.all_eq_true.mp all_roots_ok R Rsource) B O

theorem exact_kink_census : sourceRoots.length=19 ∧ (sourceRoots.flatMap (·.parts)).length=76 :=
  by decide +kernel

end A023393KinkCover
#print axioms A023393KinkCover.four_closed_prefixes
#print axioms A023393KinkCover.common_boundary_allowed
#print axioms A023393KinkCover.exact_defined_prefix_coverage
#print axioms A023393KinkCover.exact_kink_census
""")
 return '\n\n'.join(S)+'\n'
if '--lean' in sys.argv:print(out(),end='')
elif '--json' in sys.argv:print(json.dumps(tbl,sort_keys=True,separators=(',',':')))
else:print(json.dumps(dict(roots=len(tbl),prefixes=sum(len(x['parts'])for x in tbl),kink=3013,generatedBytes=len(out().encode()))))
