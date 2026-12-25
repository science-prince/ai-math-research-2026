"""Prepare all exact low-memory wheel slices and typed original comparison for n11570."""
from pathlib import Path
from hashlib import sha256
import json,os,resource
os.nice(19);os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(100*2**20,)*2);resource.setrlimit(resource.RLIMIT_CPU,(5,5))
P=Path(__file__).resolve().parent;D=P/'h2-cached-segments-v79'
sha=lambda b:sha256(b).hexdigest()
raw=(P/'hard-n11570-modular-wheel-v1.static.json').read_bytes()
assert sha(raw)=='296e4c552859a6b86f3ad77b730936a06c04b8b3f3bf54800eb7c3f59f7e6241'
w=json.loads(raw);assert w['source'][2]==sha((D/w['source'][0]).read_bytes())
assert w['caseIndex']==11570 and w['lowerIndex']==11571 and w['cutoff']==751805
st=w['originalStreams']
assert [[v['rank'],v['a'],v['s']] for v in st]==[[r,a,4*r] for r in w['eligibleRankOrder'] for a in (1,2*r-1)]
for v in st:
    assert [z[0] for z in v['modularSlices']]==list(range(v['lo'],v['hi'],v['width']))
    assert v['width']==2**v['depth'] and v['cells']==v['hi']-v['lo']
assert w['originalStreamTotals']==dict(admissibleCells=4838,rawCells=9669,slices=80)
text="""import WiderHardData11570V19

namespace WiderHardWheel11570V20
open WiderResidualData WiderModularStripGenericV4 WiderWheelSlices29204V11
open WiderRankAPWheel WiderRankCutoffWheel WiderHardData11570V19

def piece (a s h lo i : Nat) :=
  apWheelTree 30030 1001 751805 s a h (lo+2^h*i)

def test (a s h lo i : Nat) : Bool :=
  decide (smallBlock 11571 (powers factors) (piece a s h lo i))

def Claim (a s h lo l u : Nat) : Prop :=
  ∀ i, l ≤ i → i < u → smallBlock 11571 (powers factors) (piece a s h lo i)

theorem pack {a s h lo l k : Nat}
    (H : (List.range k).all (fun i => test a s h lo (l+i)) = true) :
    Claim a s h lo l (l+k) := by
  intro i hl hu
  have hi : i-l < k := by omega
  have T := (List.all_eq_true.mp H) (i-l) (List.mem_range.mpr hi)
  change test a s h lo (l+(i-l)) = true at T
  have e : l+(i-l)=i := Nat.add_sub_of_le hl
  rw [e] at T
  exact of_decide_eq_true T

theorem join {a s h lo l k u : Nat} (L : Claim a s h lo l k) (R : Claim a s h lo k u) :
    Claim a s h lo l u := by
  intro i hl hu
  by_cases hs : i < k
  · exact L i hl hs
  · exact R i (Nat.le_of_not_gt hs) hu

"""
checks=['pack','join']
d=['set_option maxRecDepth 60000 in','set_option maxHeartbeats 8000000 in']
ls=[text]
def join(xs):
    if len(xs)==1:return xs[0]
    k=len(xs)//2
    return f'(join {join(xs[:k])} {join(xs[k:])})'
for i,v in enumerate(st):
    a,s,h,lo=[v[k] for k in ('a','s','depth','lo')]
    c=len(v['modularSlices']);parts=[];sfx=f'{a} {s} {h} {lo}'
    for j,h0 in enumerate(range(0,c,4)):
        k=min(4,c-h0);nm=f'checked{i}_{j}'
        ls+=d+[f'theorem {nm} : (List.range {k}).all (fun z => test {sfx} ({h0}+z)) = true := by',
                '  decide +kernel',f'#print axioms {nm}','',
                f'theorem part{i}_{j} : Claim {sfx} {h0} {h0+k} := @pack {sfx} {h0} {k} {nm}','']
        checks.append(nm);parts.append(f'part{i}_{j}')
    ls += [f'theorem stream{i} : Claim {sfx} 0 {c} := {join(parts)}',
           f'theorem original{i} : checkProgression C 30030 1001 751805 {a} {s} = true :=',
           f'  @exactOldProgressionBySlices 11571 (powers factors) 30030 1001 751805 {a} {s} {h} {c}',
           '    (by decide) (by decide) (by decide) (by decide)',
           f'    (fun z hz => stream{i} z (Nat.zero_le z) hz)',f'#print axioms original{i}','']
    checks.append(f'original{i}')
ls+=["theorem originalWheel : WiderResidualBatch.wheeled r11570 = true := by",
     "  unfold WiderResidualBatch.wheeled WiderRankFastCutoff.checks",
     "  rw [oldEligible,oldCofactor]","  apply List.all_eq_true.mpr","  intro q hq",
     "  simp only [ranks11570,List.mem_cons,List.not_mem_nil,or_false] at hq",
     "  rcases hq with rfl | rfl | rfl | rfl"]
for i in [0,2,4,6]:
    ls+=[f'  · exact Bool.and_eq_true_iff.mpr ⟨original{i},original{i+1}⟩']
ls+=['#print axioms originalWheel','',
     'theorem actualComparison : (Nat.fib 11570).totient ≠ (Nat.fib 11571).totient :=',
     '  WiderResidualBatch.certifiedRow r11570 (by decide) (by decide) (by decide)',
     '    oldPrimes oldSmallGate originalWheel oldGap',
     '#print axioms actualComparison','#print axioms pack','#print axioms join','',
     'end WiderHardWheel11570V20','']
checks.extend(['originalWheel','actualComparison'])
src='\n'.join(ls).encode()
p=D/'WiderHardWheel11570V20.lean';p.open('xb').write(src)
print(json.dumps(dict(scope='Exact staged full row source only; none of the V19/V20 sources compiled.',caseIndex=11570,
    prerequisiteSource=w['source'],exactArithmeticReplaySHA256=sha(raw),source=[p.name,len(src),sha(src)],
    eightOriginalStreamShapes=[[v['rank'],v['a'],v['s'],v['lo'],v['hi'],v['depth'],len(v['modularSlices']),v['admissible']] for v in st],
    slices=80,admissible=4838,expectedAudits=sorted(checks),newH2Cases=0),sort_keys=True,indent=2))
