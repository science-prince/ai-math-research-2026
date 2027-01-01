import json
from pathlib import Path
P=Path('.')
a=json.loads(Path('../post1920-1024.json').read_text())
assert a["J"]==1920 and a["width"]==1024 and a["remaining"]==[[2169,52081,1928]]
rs=a['pack']; buckets=[[] for _ in range(5)]
for z in sorted(rs,key=lambda z:len(z['groups'])+z['ell']//5,reverse=True):
    min(buckets,key=lambda b:sum(len(x['groups'])+x['ell']//5 for x in b)).append(z)
for i,arr in enumerate(buckets):
    s=['import GridRefineSparse','namespace CubicGridPost1920',
       'open CubicForbiddenGroupBit CubicForbiddenBatch',
       'set_option maxRecDepth 22000','set_option maxHeartbeats 15000000']
    for z in sorted(arr,key=lambda x:x['ell']):
        l,gs,ys=z['ell'],z['groups'],z['marks']
        assert len(ys)>0 and len(gs)>0
        data=json.dumps(ys,separators=(",",":"))
        marks=".bits "+hex(sum(1<<x for x in ys)) if len(ys)>=3 else ".listed "+data
        groups=",\n".join("⟨"+",".join([str(x),str(d),str(t),json.dumps(rr,separators=(',',':'))])+"⟩" for x,d,t,rr in gs)
        s += [f"def pack{l} : CompactPack := ⟨{l},{marks},[{groups}]⟩",
              f"theorem verified{l} : verifyGrouped pack{l}=true := by decide +kernel",
              f"def item{l} : CheckedPeriod := checked pack{l} verified{l}",
              f"#print axioms verified{l}"]
    (P/f'PostPack{i}.lean').write_text('\n'.join(s+['end CubicGridPost1920','']))
factor=",".join(f"⟨{d},{r}⟩" for d,r in a['seed_factors'])
s=[f'import PostPack{i}' for i in range(len(buckets))]
s+=["namespace CubicGridPost1920","open CubicPeriodicComposite CubicForbiddenBatch CubicGridRefineSparse",
    "set_option maxRecDepth 40000","set_option maxHeartbeats 60000000",
    "def factorSeeds : List FactorSeed := ["+factor+"]",
    "def periods : List CheckedPeriod := ["+",".join('item'+str(z['ell']) for z in rs)+"]",
    "theorem actual_candidates : lastCandidates 1920 10 factorSeeds periods=[(1928,249)] := by decide +kernel",
    "#print axioms actual_candidates","end CubicGridPost1920",""]
(P/'PostCandidates.lean').write_text('\n'.join(s))
(P/'PostTerminal.lean').write_text("""import PostCandidates
namespace CubicGridPost1920
open CubicGridRefineSparse CubicInitPhaseBlock CubicGridBitGate CubicGlobalTails
theorem closed_block (p m j : Nat) (hj : j<1024)
    (he : m%6=2∨m%6=4) (hp : NoFactors (qAt 1920 j)) :
    p^3+qAt 1920 j≠(qAt 1920 j)^m+p := by
  apply verified_block 1920 10 p m j factorSeeds periods hj he hp
  intro e a h
  rw [actual_candidates] at h
  have eq := List.mem_singleton.mp h
  cases eq
  exact first_actual_tail_exists

theorem absolute_range (p m j : Nat) (lo : 1920≤j) (hi : j<2944)
    (he : m%6=2∨m%6=4) (hp : NoFactors (25+24*j)) :
    p^3+(25+24*j)≠(25+24*j)^m+p := by
  let a := j-1920
  have ja : 1920+a=j := by omega
  have q : qAt 1920 a=25+24*j := by unfold qAt; rw [ja]
  have hp' : NoFactors (qAt 1920 a) := q.symm ▸ hp
  rw [←q]
  exact closed_block p m a (by omega) he hp'
#print axioms closed_block
#print axioms absolute_range
end CubicGridPost1920
""")
