"""Stage an exact bounded full stream of 47 existing width-128 slices, no Lean."""
from pathlib import Path
from hashlib import sha256
from math import gcd,prod
import json,os,resource
os.nice(19);os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(100*2**20,)*2)
resource.setrlimit(resource.RLIMIT_CPU,(5,5))
P=Path(__file__).resolve().parent
D=P/'h2-cached-segments-v79'
sha=lambda b:sha256(b).hexdigest()
wa=(P/'hard-n29204-wheel-slices-v11-static.raw.log').read_bytes()
assert sha(wa)=='28d410740ab9f18eecdf2444553ad6058d6fb29d62670c898ecf9f76f518aa98'
wb=next(a for a in json.loads(wa)['results'] if a['sliceCells']==128)
assert wb['streamBounds'][2]==[149,298,1,4,6018,13,47,2307,1187]
old=(P/'hard-n29204-v1-static.raw.log').read_bytes()
assert sha(old)=='e6ffa80b70912a3798c1201708abc69f46acfd7f367a7051de99ab76ac7fb54e'
n,B,m,L,U,_=json.loads(old)['exactRow'];assert (n,B,m)==(29204,1793133,29204)
A=prod(L);F,F1=0,1
for _ in range(n):F,F1=F1,F+F1
assert F%A==0 and gcd(F//A,A)==1
s,anchor,start,stop,h,count=298,1,4,6018,7,47
assert (1001-anchor)//s+1==start and (B-anchor)//s+1==stop
assert (stop-start+(1<<h)-1)//(1<<h)==count
records=[]
for i in range(count):
    at=start+(i<<h)
    qx=[x for j in range(at,at+(1<<h)) if 1001<(x:=s*j+anchor)<=B and gcd(x,30030)==1]
    Q=prod(qx)
    R=F%(A*Q)
    assert R%A==0 and R//A==(F//A)%Q and gcd(R//A,Q)==1
    records.append([i,at,len(qx),(A*Q).bit_length(),sha(str(Q).encode()),sha(str(R).encode())])
assert sum(x[2] for x in records)==2307
assert [r[1] for r in records]==list(range(start,stop,1<<h))
assert sum(min(stop,r[1]+(1<<h))-r[1] for r in records)==stop-start
assert max(x[3] for x in records)==1187
head=r'''import WiderWheelEligible29204V13

namespace WiderWheelStream149PlusV14
open WiderModularStripGenericV4 WiderModularData29204V7 WiderWheelSlices29204V11
open WiderRankAPWheel WiderRankCutoffWheel

def block149Plus (i : Nat) : Nat := apWheelTree 30030 1001 1793133 298 1 7 (4+128*i)

def check149Plus (i : Nat) : Bool :=
  decide (smallBlock 29204 (powers ex) (block149Plus i))

def Claim (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → smallBlock 29204 (powers ex) (block149Plus i)

theorem pack {lo width : Nat}
    (H : (List.range width).all (fun i => check149Plus (lo+i)) = true) :
    Claim lo (lo+width) := by
  intro i hl hu
  have hi : i-lo < width := by omega
  have T := (List.all_eq_true.mp H) (i-lo) (List.mem_range.mpr hi)
  change check149Plus (lo+(i-lo)) = true at T
  have e : lo+(i-lo)=i := Nat.add_sub_of_le hl
  rw [e] at T
  exact of_decide_eq_true T

theorem join {a b c : Nat} (L : Claim a b) (R : Claim b c) : Claim a c := by
  intro i hl hh
  by_cases h : i < b
  · exact L i hl h
  · exact R i (Nat.le_of_not_gt h) hh

'''
group=[(lo,min(4,47-lo)) for lo in range(0,47,4)]
t=[]
for i,(lo,w) in enumerate(group):
    t.append(f'''set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase{i} : (List.range {w}).all (fun j => check149Plus ({lo}+j)) = true := by
  decide +kernel
#print axioms phase{i}

theorem piece{i} : Claim {lo} {lo+w} := @pack {lo} {w} phase{i}
''')
def j(i,k):
 if i==k:return f'piece{i}'
 h=(i+k)//2
 return '(join '+j(i,h)+' '+j(h+1,k)+')'
tail=f'''
theorem all47 : Claim 0 47 := {j(0,len(group)-1)}
#print axioms all47

theorem original149Plus :
    checkProgression c29204 30030 1001 1793133 1 298 = true :=
  @exactOldProgressionBySlices 29204 (powers ex) 30030 1001 1793133 1 298 7 47
    (by decide) (by decide) (by decide) (by decide)
    (fun i hi => all47 i (Nat.zero_le i) hi)
#print axioms original149Plus
end WiderWheelStream149PlusV14
'''
o=D/'WiderWheelStream149PlusV14.lean';o.open('x').write(head+'\n'.join(t)+tail)
b=o.read_bytes()
res={'scope':'standalone exact source for first complete (r149,+) progression; independent arithmetic not Lean verdict',
     'source':[o.name,len(b),sha(b)],'stream':[149,s,anchor,start,stop,h,count],
     'groups':group,'expectedNumericDeclCount':len(group),'exactWheelCells':2307,
     'wheelReplaySHA':sha(wa),'exactModularSlices':records,'fullWheel':False,'fullRow':False}
jbytes=(json.dumps(res,sort_keys=True,indent=2)+'\n').encode()
(P/'hard-n29204-wheel-stream149plus-v14-static.json').open('xb').write(jbytes)
print('source',len(b),sha(b),'static',len(jbytes),sha(jbytes))
