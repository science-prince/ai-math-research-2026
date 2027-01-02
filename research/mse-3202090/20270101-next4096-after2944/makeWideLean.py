import json
from pathlib import Path
a=json.loads(Path('post2944-4096.json').read_text())
assert a['J']==2944 and a['width']==4096 and not a['remaining']
rs=a['pack']; buckets=[[] for i in range(7)]
for z in sorted(rs,key=lambda z:len(z['groups'])+z['ell']//5,reverse=True):
    min(buckets,key=lambda b:sum(len(x['groups'])+x['ell']//5 for x in b)).append(z)
for i,arr in enumerate(buckets):
    s=['import GridRefineSparse','namespace CubicGridPost2944',
       'open CubicForbiddenGroupBit CubicForbiddenBatch',
       'set_option maxRecDepth 25000','set_option maxHeartbeats 22000000']
    for z in sorted(arr,key=lambda x:x['ell']):
        l,gs,ys=z['ell'],z['groups'],z['marks']
        data=json.dumps(ys,separators=(",",":"))
        marks=".bits "+hex(sum(1<<x for x in ys)) if len(ys)>=3 else ".listed "+data
        groups=",\n".join("⟨"+",".join([str(x),str(d),str(t),json.dumps(rr,separators=(',',':'))])+"⟩" for x,d,t,rr in gs)
        s += [f"def pack{l} : CompactPack := ⟨{l},{marks},[{groups}]⟩",
              f"theorem verified{l} : verifyGrouped pack{l}=true := by decide +kernel",
              f"def item{l} : CheckedPeriod := checked pack{l} verified{l}",
              f"#print axioms verified{l}"]
    Path(f'WidePack{i}.lean').write_text('\n'.join(s+['end CubicGridPost2944','']))
factor=",".join(f"⟨{d},{r}⟩" for d,r in a['seed_factors'])
p=[f'import WidePack{i}' for i in range(len(buckets))]
p+=["namespace CubicGridPost2944","open CubicPeriodicComposite CubicForbiddenBatch CubicGridRefineSparse",
    "set_option maxRecDepth 60000","set_option maxHeartbeats 85000000",
    "def factorSeeds : List FactorSeed := ["+factor+"]",
    "def periods : List CheckedPeriod := ["+",".join('item'+str(z['ell']) for z in rs)+"]",
    "theorem actual_candidates : lastCandidates 2944 12 factorSeeds periods=[] := by decide +kernel",
    "#print axioms actual_candidates","end CubicGridPost2944",""]
Path('WideCandidates.lean').write_text('\n'.join(p))
Path('WideTerminal.lean').write_text("""import WideCandidates
namespace CubicGridPost2944
open CubicGridRefineSparse CubicInitPhaseBlock
theorem closed_block (p m j : Nat) (hj : j<4096)
    (he : m%6=2∨m%6=4) (hp : NoFactors (qAt 2944 j)) :
    p^3+qAt 2944 j≠(qAt 2944 j)^m+p := by
  apply verified_block 2944 12 p m j factorSeeds periods hj he hp
  intro e a h
  rw [actual_candidates] at h
  simp at h

theorem absolute_range (p m j : Nat) (lo : 2944≤j) (hi : j<7040)
    (he : m%6=2∨m%6=4) (hp : NoFactors (25+24*j)) :
    p^3+(25+24*j)≠(25+24*j)^m+p := by
  let a := j-2944
  have ja : 2944+a=j := by omega
  have q : qAt 2944 a=25+24*j := by unfold qAt; rw [ja]
  have hp' : NoFactors (qAt 2944 a) := q.symm ▸ hp
  rw [←q]
  exact closed_block p m a (by omega) he hp'
#print axioms closed_block
#print axioms absolute_range
end CubicGridPost2944
""")
