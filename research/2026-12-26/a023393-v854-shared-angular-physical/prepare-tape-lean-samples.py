from pathlib import Path
import hashlib,json,re,sys
R=Path("lts-research-recovery");D=R/"20261226-deeper-v820-kernel-compact-trees"
Q=R/"20261226-deeper-v842-kernel-tapes";F=R/"20261226-deeper-v841-independent-mixed-replay"
r=F/"GATE-MATRICES-AND-EXACT-COVER.json"
assert hashlib.sha256(r.read_bytes()).hexdigest()=="29057951edbc1505ad6e64c38d4acf99b8309fe59f1d024dbb05ccbbdb4c5a29"
cells={(x["band"][0],x["path"]):x for x in json.loads(r.read_bytes())["cells"]}
tapes={}
total_length=0
for l in (Q/"tapes647.txt").read_text().splitlines():
 a,p,test,cut,kid,t=l.split()
 ids=(int(a),int(p))
 assert ids in cells and ids not in tapes and re.fullmatch("[A-P]+",t)
 tapes[ids]=(t,int(test),int(cut),int(kid))
 total_length+=len(t)
assert set(tapes)==set(cells)
print("tapes",len(tapes),"chars",total_length,"longest",max(len(x[0])for x in tapes.values()),flush=True)
def mkB(a,b):return f"(mkBox {a} {b})"
def make(key,with_quote=True):
 v,n=key; c=cells[key]; tape,_,_,_=tapes[key]
 a,b=map(list,zip(*c["raw"]+[[5013,5013]]*7));lo,hi=map(list,zip(*c["normalized"]+[[5013,5013]]*7))
 perm=[7,0,1,2,3,4,5,6]
 W=[[c["gate"][i][j] for j in perm] for i in perm]
 assert all(W[i][j]==W[j][i]for i in range(8)for j in range(8))
 tag=[1,2,3,4,5,6,7]+[0]*7
 q=f"Leaf{v}N{n}"
 header=[f"namespace {q}",
  f"def M : List (List Nat) := {W}",
  "def WN (i j : Nat) : Nat := (M.getD i []).getD j 0",
  "def W (i j : Nat) : ℤ := WN i j",
  f"def C : Chart 14 := fromTables 14 {lo} {hi} {tag} WN",
  f"def tape : List String := {json.dumps([tape[j:j+320] for j in range(0,len(tape),320)])}",
  "theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by",
  "  apply A023393LowTape.compactCheck_sound W 1000000 0 8 [7,0,0,0,0,0,0] [6,5,4,3,2,1]",
  "    (tape.flatMap decode) []",
  "  decide +kernel",
  f"theorem terminal {{r θ : Fin 14 → ℝ}} (P : Rays r θ) (H : Within {mkB(a,b)} r) : False := by"]
 for i in range(7):
  j=min(range(i,7),key=lambda j:b[j]);assert b[j]==hi[i]
  rhs=f"(H {i}).2" if j==i else f"(P.ru (by decide : ({i}:Fin 14) ≤ {j})).trans ((H {j}).2)"
  header.append(f"  have u{i} : r {i} ≤ rad {hi[i]} := {rhs}")
 for i in range(7):
  if lo[i]==a[i]:rhs=f"(H {i}).1"
  elif i>0 and lo[i]==lo[i-1]:rhs=f"ell{i-1}.trans (P.ru (by decide : ({i-1}:Fin 14) ≤ {i}))"
  else:
   assert i<2 and lo[i]**2+hi[1-i]**2<=4_000_000,(i,lo,hi)
   rhs=f"pair_lowers P (i:={i}) (j:={1-i}) (by decide) u{1-i} (by norm_num [rad])"
  header.append(f"  have ell{i} : rad {lo[i]} ≤ r {i} := {rhs}")
 header+=["  apply chart_excludes C ?_ ?_ P ?_","  · unfold MatrixOK","    decide +kernel","  · intro l h",
    "    exact anchored_outer_seed W 1000000 0 7 6 [6,5,4,3,2,1] l (by decide)",
    "      ((by decide : (0::(7::List.replicate 6 0)++[6,5,4,3,2,1]).Perm (List.ofFn C.tag)).trans h) part",
    "  · intro i","    fin_cases i"]
 header += [f"    · exact ⟨ell{i},u{i}⟩" if i<7 else f"    · exact H {i}" for i in range(14)]
 header += [f"end {q}",""]
 return "\n".join(header)
HEAD="""import V842BoxFourteen

namespace A023393LowCert14
open V815A023393PriorProjectionSmall V815A023393PriorM5 V815A023393PriorTrace V815A023393PriorOrders

"""
def write(name,keys):
 s=HEAD+"\n".join(make(a)for a in keys)+"\nend A023393LowCert14\n"
 if len(keys)<=2:
  s+="\n".join(f"#print axioms A023393LowCert14.Leaf{k[0]}N{k[1]}.terminal" for k in keys)+"\n"
 p=D/(name+".lean")
 if p.exists():assert p.read_text()==s,p
 else:p.write_text(s)
 return {"name":name,"paths":keys,"bytes":len(s.encode()),"sha256":hashlib.sha256(s.encode()).hexdigest(),"tapeBytes":sum(len(tapes[k][0])for k in keys)}
keys=sorted(tapes,key=lambda k:len(tapes[k][0]))
out=[write("V842TapeSmallStreamSample",[keys[0]]),write("V842TapeBigStreamSample",[keys[-1]])]
(Q/"SAMPLE-STREAM-STATIC-PLAN.json").write_text(json.dumps(out,indent=2,sort_keys=True)+"\n")
print(json.dumps(out,sort_keys=True))

