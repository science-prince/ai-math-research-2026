from pathlib import Path
import hashlib,json,math
R=Path("lts-research-recovery")
D=R/"20261226-deeper-v820-kernel-compact-trees"
P=R/"20261226-deeper-v835-lower-shell-order-probe"
x=P/"V837-INDEPENDENT-EXACT-REPLAY.json"
ledger=json.loads(x.read_bytes())
assert hashlib.sha256(x.read_bytes()).hexdigest()=="a884cb1c7c5c74d59951469a95ec8083e9b1251a46da3c978fb3d68264e136e4"
assert ledger["counts"]=={"closedBoxes":31,"minMargin":251,"orders":690}
def B(box,v):
 ext=box+[[v,v]]*(7-len(box))
 a,b=[list(o) for o in zip(*ext)]
 return f"(mkBox {a} {b})"
def writes(name,s):
 p=D/(name+".lean")
 if p.exists():assert p.read_text()==s,p
 else:p.write_text(s)
 return dict(name=name,bytes=len(s.encode()),sha256=hashlib.sha256(s.encode()).hexdigest())
opens="open V815A023393PriorProjectionSmall V815A023393PriorM5 V815A023393PriorOrders V815A023393PriorTrace\n"
def cert(row,k):
 def solve(p):
  if len(p)==k-1:return ".cut "+str(next(x["cycle"] for x in row["orders"] if x["insert"]==p))
  children=sorted(set(x["insert"][len(p)] for x in row["orders"] if x["insert"][:len(p)]==p))
  assert children==list(range(8-k+len(p))),(p,children)
  return ".split "+str(len(p)+1)+" [] ["+",".join(f"({j}, {solve(p+[j])})" for j in children)+"]"
 return solve([])
def leaf(g,n,z):
 k,v=g["low"],g["v"];q=f"L{v}K{k}N{n}"; name=f"close_{v}_{k}_{n}"
 seed=[k]+[0]*(6-k);todo=list(range(1,k));tag=list(range(1,k+1))+[0]*(7-k)
 vnorm=z["normal"]+[[v,v]]*(7-k)
 lo,hi=map(list,zip(*vnorm));raw=z["raw"]
 a=[f"namespace {q}",
 f"def data : List (List Nat) := {z['weights']}",
 "def WN (i j : Nat) : Nat := (data.getD i []).getD j 0",
 "def W (i j : Nat) : ℤ := WN i j",
 f"def C : Chart 7 := fromTables 7 {lo} {hi} {tag} WN",
 f"theorem part : Part W 1000000 0 {todo} {seed} := by",
 f"  apply V815A023393PriorGapCert.check_sound W 1000000 0 {k+1} {seed} {todo}",
 f"    ({cert(z,k)})",
 "  decide +kernel",
 "",
 f"theorem {name} {{r θ : Fin 7 → ℝ}} (P : Rays r θ) (H : Within {B(raw,v)} r) : False := by"]
 for i in range(k):
  j=min(range(i,k),key=lambda j:raw[j][1])
  assert raw[j][1]==hi[i]
  rhs=f"(H {i}).2" if j==i else f"(P.ru (by decide : ({i}:Fin 7) ≤ {j})).trans ((H {j}).2)"
  a.append(f"  have u{i} : r {i} ≤ rad {hi[i]} := {rhs}")
 for i in range(k):
  if lo[i]==raw[i][0]:rhs=f"(H {i}).1"
  elif i>0 and lo[i]==lo[i-1]:rhs=f"ell{i-1}.trans (P.ru (by decide : ({i-1}:Fin 7) ≤ {i}))"
  else:
   assert i<2 and lo[i]**2+hi[1-i]**2<=4_000_000,(i,lo,hi)
   rhs=f"pair_lowers P (i:={i}) (j:={1-i}) (by decide) u{1-i} (by norm_num [rad])"
  a.append(f"  have ell{i} : rad {lo[i]} ≤ r {i} := {rhs}")
 a+=["  apply chart_excludes C ?_ ?_ P ?_","  · unfold MatrixOK","    decide +kernel","  · intro l h"]
 a += [f"    exact anchored_outer_seed W 1000000 0 {k} {6-k} {todo} l (by decide)",
        f"      ((by decide : (0::({k}::List.replicate {6-k} 0)++{todo}).Perm (List.ofFn C.tag)).trans h) part"]
 a+=["  · intro i","    fin_cases i"]
 for i in range(7):a.append("    · "+(f"exact ⟨ell{i},u{i}⟩" if i<k else f"exact H {i}"))
 a+=[f"end {q}",""]
 return "\n".join(a)
outputs=[]
for g in ledger["verified"]:
 v,k=g["v"],g["low"]
 allC=[(int(n),z) for n,z in g["nodes"].items() if z["type"]=="C"]
 chunks=[];all_names=[]
 for i in range(0,len(allC),4):
  name=f"V837Leaves{v}K{k}P{i//4}";chunks.append(name)
  s=f"import V837EarlyBase\n\nnamespace A023393EarlyTrace\n{opens}\n"
  for n,z in allC[i:i+4]:
   s+=leaf(g,n,z)+"\n";all_names.append(f"L{v}K{k}N{n}.close_{v}_{k}_{n}")
  s+="end A023393EarlyTrace\n"
  outputs.append(writes(name,s))
 def tree(p,h,spaces):
  z=g["nodes"][str(p)]
  if z["type"]=="C":
   return [spaces+f"exact L{v}K{k}N{p}.close_{v}_{k}_{p} P {h}"]
  assert z["type"]=="S"
  i,c=divmod(z["arg"],10000)
  a=2*p;b=a+1
  aa=B(g["nodes"][str(a)]["raw"],v);bb=B(g["nodes"][str(b)]["raw"],v)
  msg=[spaces+f"rcases split_cover {h} ({i}:Fin 7) {c} with xa{p}|xb{p}",
       spaces+f"· have q{a} : Within {aa} r := transfer_box (by decide +kernel) xa{p}"]
  msg+=tree(a,f"q{a}",spaces+"  ")
  msg+=[spaces+f"· have q{b} : Within {bb} r := transfer_box (by decide +kernel) xb{p}"]
  msg+=tree(b,f"q{b}",spaces+"  ")
  return msg
 name=f"V837Cover{v}K{k}"
 s="\n".join(f"import {n}" for n in chunks)+"\n\nnamespace A023393EarlyTrace\n"+opens+"\n"
 s+=f"theorem whole_{v}_{k} {{r θ : Fin 7 → ℝ}} (P : Rays r θ) (H : Within {B(g['nodes']['1']['raw'],v)} r) : False := by\n"
 s+="\n".join(tree(1,"H","  "))+"\nend A023393EarlyTrace\n"
 s+=f"#print axioms A023393EarlyTrace.whole_{v}_{k}\n"
 outputs.append(writes(name,s))
m={"sourceOnly":True,"modules":[dict(name="V837EarlyBase",sha256=hashlib.sha256((D/"V837EarlyBase.lean").read_bytes()).hexdigest())]+outputs,"independentReplaySHA256":hashlib.sha256(x.read_bytes()).hexdigest()}
(P/"V837-LEAN-SOURCE-PLAN.json").write_text(json.dumps(m,indent=2,sort_keys=True)+"\n")
print("SOURCE_ONLY modules",len(m["modules"]),*[x["name"] for x in m["modules"]])

