# Deterministically transport the exact V775 arcs and chart orders extracted from pinned V638.
from pathlib import Path
import hashlib,json,subprocess,sys,runpy
P=Path("lts-research-recovery")
C=P/"20261226-deeper-v775-strict-literal-circulation-corpus"
V=P/"20261226-deeper-v760-first-band-closure/first-band-exact-replay.py"
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
assert sha(C/"MANIFEST.json")=="aef4297a3b29f66f2dc6b3743b0b9cd8c9c4b6780836be3480b4e066d058203c"
for n,d in json.loads((C/"MANIFEST.json").read_bytes())["artifacts"].items():assert sha(C/n)==d["sha256"]
base=runpy.run_path(str(V))
records=json.loads(subprocess.check_output(["python3",str(C/"generate-literal-corpus.py"),"--json"]))["records"]
keys=sorted({tuple(q["key"][:2]) for q in records});assert len(keys)==6
indices=[keys.index(tuple(q["key"][:2])) for q in records]
order=[]
for s,g in keys:
 m,slots=base["atlas"][s]
 inner=[6,1,*m[:2],0,*m[2:]] if g==0 else [6,*m[:2],0,*m[2:],1]
 outer=[6]
 for j in range(7):
  outer.append(j+7)
  outer+= [v for v,k in zip(m,slots) if k==j]
 order.append([inner,outer])
steps=0
for j,c in enumerate(records):
 inner,outer=order[indices[j]]
 for w,es in c["walks"]:
  for i,k,wrap,_v,_t in es:
   steps+=1
   a,b=(k,i) if wrap else (i,k)
   assert any(a in u and b in u and u.index(a)<u.index(b) for u in (inner,outer))
   assert all(not(a in u and b in u and u.index(a)>u.index(b)) for u in (inner,outer))
assert steps==940
fmt=lambda s:"["+",".join(map(str,s))+"]"
o="def pairs : Array ChartPair := #["+ ",".join("⟨"+fmt(a)+","+fmt(b)+"⟩" for a,b in order)+"]\n"
o+="def classes : Array Nat := #"+fmt(indices)+"\n"
o+=r"""
def chartAt (n : Nat) : ChartPair := pairs[(classes[n]?).getD 0]?.getD ⟨[],[]⟩
def literalAt (n : Nat) : LiteralLeaf := (table[n]?).getD ⟨⟨#[],0,1,[]⟩,[]⟩
def chartCertified (n : Nat) : Bool :=
  (literalAt n).arcs.all (fun w => w.steps.all (orderOK (chartAt n)))

"""
names=[]
for a in range(0,55,5):
 name=f"block{a//5}";names.append(name)
 o+=f"def {name} : List Nat := "+fmt(range(a,a+5))+"\n"
 o+=f"set_option maxRecDepth 20000 in\nset_option maxHeartbeats 2300000 in\nprivate theorem {name}_yes : {name}.all chartCertified = true := by decide +kernel\n"
o+="def allRows : List Nat := "+" ++ ".join(names)+"\n"
o+="private theorem allRows_eq : allRows=List.range 55 := by decide +kernel\n"
o+="private theorem every_row : allRows.all chartCertified = true := by\n"
o+="  simp only [allRows,List.all_append,"+",".join(s+"_yes" for s in names)+",Bool.and_self]\n"
o+=r"""
theorem all_chart_data (n : Nat) (N : n<55) :
    (literalAt n).arcs.all (fun w => w.steps.all (orderOK (chartAt n))) = true := by
  have Hn : n∈allRows := by rw [allRows_eq]; exact List.mem_range.mpr N
  exact List.all_eq_true.mp every_row n Hn
"""
h=hashlib.sha256(o.encode()).hexdigest()
info=dict(keys=keys,charts=order,recordClassIndices=indices,records=len(records),directedStepOccurrences=steps,tailBytes=len(o.encode()),tailSHA256=h)
if len(sys.argv)>1 and sys.argv[1]=="--emit":print(o,end="")
else:print(json.dumps(info,sort_keys=True))
