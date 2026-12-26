from pathlib import Path
import hashlib,json
R=Path("lts-research-recovery")
Q=R/"20261226-deeper-v842-kernel-tapes";D=R/"20261226-deeper-v820-kernel-compact-trees"
x=json.loads((Q/"V848-MATRIX-DOMINANCE-PLAN.json").read_bytes())
raw=(Q/"prepare-tape-lean-samples.py").read_text().split("keys=sorted(tapes")[0]
ns={};exec(compile(raw,"chart source","exec"),ns)
def make_group(rec):
 g=rec["id"];m=[rec["matrix"][8*i:8*i+8]for i in range(8)];x0=f"A023393LowSharedG{g}"
 a=f"V856AngularG{g}"
 base=f"""import V848TapeDominance

namespace {x0}
open A023393LowTape V815A023393PriorTrace
def M : List (List Nat) := {m}
theorem angular : Part (matrixZ M) 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  apply compactCheck_sound (matrixZ M) 1000000 0 8 [7,0,0,0,0,0,0] [6,5,4,3,2,1]
    {[ord(c)-65 for c in rec["tape"]]} []
  decide +kernel
end {x0}
#print axioms {x0}.angular
"""
 out=[(a,base,[])]
 cells=[tuple(p)for p in rec["cells"]]
 for j in range(0,len(cells),5):
  ids=cells[j:j+5];parts=[]
  for k in ids:
   s=ns["make"](k)
   s1=s.split("def tape",1)[0].replace("(M.getD i []).getD j 0","A023393LowTape.matrixN M i j").replace("def W (i j : Nat) : ℤ := WN i j","def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M")
   parts.append(s1+f"""theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:={x0}.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p {x0}.angular

"""+s[s.index("theorem terminal"):])
  z=ns["HEAD"].replace("import V842BoxFourteen","import "+a)+"\n".join(parts)+"\nend A023393LowCert14\n"
  z+="".join(f"#print axioms A023393LowCert14.Leaf{v}N{n}.terminal\n"for v,n in ids)
  out.append((f"V856PhysicalG{g}P{j//5}",z,ids))
 return out
def group_cmp(z):
 t=len(z["tape"]); n=len(z["cells"])
 return (-n/(2+t/170),t,z["id"])
plan=[]
ids=[]
cc=[r for r in x["certificates"]if r["id"]!=27 and len(r["tape"])<=600]
for rec in sorted(cc,key=group_cmp):
 for n,s,keys in make_group(rec):
  p=D/(n+".lean")
  if p.exists():assert p.read_text()==s,p
  else:p.write_text(s)
  plan.append({"module":n,"bytes":p.stat().st_size,"sha256":hashlib.sha256(p.read_bytes()).hexdigest(),
               "leaves":keys,"group":rec["id"],"tapeChars":len(rec["tape"])})
  ids+=keys
assert len(set(ids))==len(ids)==67
p=Q/"V856-LOW-COMPLEXITY-PLAN.json"
s=json.dumps({"modules":plan,"leaves":len(ids),"groups":len(cc),"status":"source only until exact run receipts"},sort_keys=True,indent=2)+"\n"
if p.exists():assert p.read_text()==s,p
else:p.write_text(s)
print("V856 source only",len(plan),"modules",len(cc),"angular groups",len(ids),"distinct physical cells")

