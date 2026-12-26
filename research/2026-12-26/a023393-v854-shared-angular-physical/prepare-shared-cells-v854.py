from pathlib import Path
R=Path("lts-research-recovery");D=R/"20261226-deeper-v820-kernel-compact-trees"
for a,b,x,y in [
 ("V852SelectedNumeralTape","V852SelectedNumeralTapeV2","V851FastTapeArithmetic","V851FastTapeArithmeticV2"),
 ("V853SelectedListTape","V853SelectedListTapeV2","V851FastTapeArithmetic","V851FastTapeArithmeticV2"),
 ("V853SelectedListSample","V853SelectedListSampleV2","V853SelectedListTape","V853SelectedListTapeV2")]:
 p=D/(b+".lean");s=(D/(a+".lean")).read_text().replace("import "+x,"import "+y)
 if p.exists():assert p.read_text()==s,p
 else:p.write_text(s)
import json,hashlib
Q=R/"20261226-deeper-v842-kernel-tapes"
x=json.loads((Q/"V848-MATRIX-DOMINANCE-PLAN.json").read_bytes())
s=(Q/"prepare-tape-lean-samples.py").read_text().split("keys=sorted(tapes")[0]
ns={};exec(compile(s,"chart generator","exec"),ns)
rec=x["certificates"][27];assert rec["id"]==27 and len(rec["cells"])==18 and len(rec["tape"])==53
m=[rec["matrix"][8*i:8*i+8] for i in range(8)]
cells=[tuple(a)for a in rec["cells"]]
ns0="A023393LowCommon"
base=f"""import V848TapeDominance

namespace {ns0}
open A023393LowTape V815A023393PriorTrace

def M : List (List Nat) := {m}

theorem angular : Part (matrixZ M) 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  apply compactCheck_sound (matrixZ M) 1000000 0 8 [7,0,0,0,0,0,0] [6,5,4,3,2,1]
    {[ord(c)-65 for c in rec["tape"]]} []
  decide +kernel
end {ns0}
#print axioms {ns0}.angular
"""
plan=[]
def save(n,z,ids):
 p=D/(n+".lean")
 if p.exists():assert p.read_text()==z,p
 else:p.write_text(z)
 plan.append(dict(module=n,leaves=ids,sha256=hashlib.sha256(p.read_bytes()).hexdigest(),bytes=p.stat().st_size))
save("V854SharedDominanceAngular",base,[])
for j in range(0,len(cells),3):
 ids=cells[j:j+3]
 parts=[]
 for a in ids:
  v,n=a;s=ns["make"](a)
  ss=s.split("def tape",1)[0]
  ss=ss.replace("(M.getD i []).getD j 0","A023393LowTape.matrixN M i j")
  ss=ss.replace("def W (i j : Nat) : ℤ := WN i j","def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M")
  ss+="""theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:={ns}.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p {ns}.angular

""".format(ns=ns0)+s[s.index("theorem terminal"):]
  parts.append(ss)
 head=ns["HEAD"].replace("import V842BoxFourteen","import V854SharedDominanceAngular")
 z=head+"\n".join(parts)+"\nend A023393LowCert14\n"
 z+="".join(f"#print axioms A023393LowCert14.Leaf{v}N{n}.terminal\n"for v,n in ids)
 save("V854SharedDominancePhysical"+str(j//3),z,ids)
(Q/"V854-SHARED-CELL-PLAN.json").write_text(json.dumps(plan,sort_keys=True,indent=2)+"\n")
print("wrote",len(plan),"modules, one angular certificate -> 18 cells")

