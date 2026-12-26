# A023393 V778: independent combination of the 3 exact split forests.
from pathlib import Path
import collections,hashlib,json,sys
P=Path("lts-research-recovery")
R=P/"20261226-deeper-v771-log-tangent-complete"
C=P/"20261226-deeper-v760-first-band-closure"
D=P/"20261226-deeper-v766-complete-affine-bridge"
E=P/"20261226-deeper-v777-eight-acute-empty-leaves"
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
assert sha(R/"MANIFEST.json")=="ccf3f3fb0b7d53ba35b1ce1bcc7498ab635cd3989770e6f1e20bc6ff694206c4"
manifest=json.loads((R/"MANIFEST.json").read_bytes())
for n,d in manifest["artifacts"].items():assert sha(R/n)==d["sha256"]
for n,d in manifest["dependencies"].items():assert sha(Path(n))==d["sha256"]
assert sha(E/"MANIFEST.json")=="2b7e0dce96ae306bd407a547beb4578d95af8740e2035130bbb36b79c501208a"
for n,d in json.loads((E/"MANIFEST.json").read_bytes())["artifacts"].items():assert sha(E/n)==d["sha256"]
read=lambda f:json.loads(f.read_bytes())
baseTree=read(C/"first-band-certificates.json")
affine=read(D/"affine-candidates.json")
finalTree=read(R/"scouted-refits.json")
result=read(R/"independent-log-tangent-actual.json")["results"]
empty={(tuple(q["key"]),q["path"],q["leaf"]):q for q in read(E/"extracted-empty-leaves.json")}
assert len(empty)==8
mapkey=lambda q:(tuple(q["key"]),q["path"],q["leaf"],q.get("logSubleaf"))
positive=[q for q in result if q["status"]=="closed"]
pos={mapkey(q):(i,q["result"]["fitLo"],q["result"]["fitHi"]) for i,q in enumerate(positive)}
assert len(pos)==55
aMap={(tuple(q["key"]),q["path"]):(tag,q) for tag,qs in affine.items() for q in qs}
rMap={(tuple(q["key"]),q["path"],q["originalLeaf"]):q for q in finalTree}
parts=collections.Counter()
def box(t):
 return t["lo"],t["hi"]
def pbox(L,U):
 assert len(L)==len(U)==7
 return [list(L),list(U)]
def checked_branches(b,i,p):
 L,U=b
 assert L[i]<p<U[i]
 u=U.copy();l=L.copy();u[i]=l[i]=p
 return pbox(L,u),pbox(l,U)
def effective_transition(old,new,tree):
 if old==new:return tree
 L,U=old; l,h=new
 W=[];Witness=[]
 for j in range(7):
  m=next((i for i in range(j+1) if L[i]>=l[j]),None)
  assert m is not None
  W.append(m)
  z=next((i for i in range(j,7) if U[i]<=h[j]),None)
  if z is not None: Witness.append(["raw",z])
  elif j<=4 and 3188<=h[j]:Witness.append(["half"])
  else:
   z=next((i for i in range(5) if 6376<=h[j]+L[i]),None)
   assert j<=5 and z is not None
   Witness.append(["cap",z])
 parts["tighten"]+=1
 return ["tighten",new,W,Witness,tree]
def attach(ky,path,n,sub,L,U):
 j,l,h=pos.pop((ky,path,n,sub))
 return effective_transition(pbox(L,U),pbox(l,h),["cert",j])
def scan(t,L,U,leaf):
 assert tuple(box(t))==(L,U)
 if "cut" in t:
  i,k=t["cut"];a,c=checked_branches(pbox(L,U),i,k)
  parts["split"]+=1
  return ["cut",i,k,scan(t["left"],*a,leaf),scan(t["right"],*c,leaf)]
 return leaf(t,L,U)
def run_v766(ky,path,old,b):
 tag,p=aMap.pop((ky,path));target=pbox(*box(old))
 def on_late(t,L,U):
  q=t["fit"]
  if q["status"]=="empty":
   j=count[0];count[0]+=1
   g=empty.pop((ky,path,j))
   assert L==g["rawLo"] and U==g["rawHi"] and U[0]**2+U[1]**2<4000000
   parts["empty"]+=1
   return ["empty"]
  j=count[0];count[0]+=1
  stage=rMap.pop((ky,path,j),None)
  if stage is None:return attach(ky,path,j,None,L,U)
  else:
   C=stage["tree"]
   s=[0]
   def rec(t,l,u):
    i=s[0];s[0]+=1;assert t["fit"]["status"]=="closed"
    return attach(ky,path,j,i,l,u)
   res=scan(C,*box(C),rec)
   return effective_transition(pbox(L,U),pbox(*box(C)),res)
 count=[0]
 if tag=="split":
  t=p["tree"];res=scan(t,*target,on_late)
 else:
  assert tag in ("fixed","flex") and p["status"]=="closed"
  res=on_late(dict(fit=p),*target)
 return effective_transition(b,target,res)
def run_v760(z):
 ky=tuple(z["key"])
 def walk(t,b,path):
  assert pbox(*box(t))==b
  if t["status"]=="split":
   i,k=t["i"],t["x"];a,c=checked_branches(b,i,k)
   parts["split"]+=1
   return ["cut",i,k,walk(t["left"],a,path+"L"),walk(t["right"],c,path+"R")]
  assert t["status"]=="closed"
  return run_v766(ky,path,t["c"],b)
 if "tree" in z:
  b=pbox(*box(z["tree"]));s=walk(z["tree"],b,"")
 else:
  b=pbox(*box(z["certificate"]));s=run_v766(ky,"",z["certificate"],b)
 return dict(key=ky,rawBox=b,root=s)

roots=[run_v760(z) for z in baseTree]
assert not any((aMap,rMap,pos,empty))
assert len(roots)==14 and parts["empty"]==8 and parts["split"]==49
assert len(set(tuple(x["key"]) for x in roots))==14
rBoxes=[pbox(q["result"]["fitLo"],q["result"]["fitHi"]) for q in positive]
arr=lambda L:"#["+",".join(map(str,L))+"]"
def lb(b):
 return f"(fromArrays {arr(b[0])} {arr(b[1])})"
def tree_lean(t):
 typ,*o=t
 if typ=="cert":return f"(.cell {o[0]})"
 if typ=="empty":return ".emptyAcute"
 if typ=="cut":
  i,k,a,b=o;return f"(.cut {i} {k} {tree_lean(a)} {tree_lean(b)})"
 newer,idx,upper,t=o
 u=["(.prior "+str(v[1])+")" if v[0]=="raw" else ".halfCap" if v[0]=="half" else "(.capMinus "+str(v[1])+")" for v in upper]
 return f"(.tighten {lb(newer)} (proofArrays {arr(idx)} {arr(u)}) {tree_lean(t)})"

def lean():
 out=["namespace A023393LiteralCover",
      "def bases : Nat→RadiusBox := fun j=> (#[\n  "+",\n  ".join(lb(b) for b in rBoxes)+"] : Array RadiusBox)[j]?.getD (fromArrays #[] #[])",
      "structure Entry where\n  mode : Nat\n  style : Nat\n  part : Nat\n  box : RadiusBox\n  tree : Tree"]
 for i,r in enumerate(roots):
  out.append(f"def entry{i} : Entry := ⟨"+",".join(map(str,r["key"]))+","+lb(r["rawBox"])+","+tree_lean(r["root"])+"⟩")
  out.append(f"set_option maxRecDepth 8000 in\nset_option maxHeartbeats 1250000 in\nprivate theorem entry{i}_checked : runs bases entry{i}.box entry{i}.tree = true := by decide +kernel")
 vals=[f"entry{i}" for i in range(14)]
 out.append("def entries : List Entry := ["+", ".join(vals)+"]")
 out.append("theorem every_entry_checked (e : Entry) (h : e∈entries) : runs bases e.box e.tree=true := by\n"+
      "  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at h\n"+
      "  rcases h with "+" | ".join(["rfl"]*14)+"\n"+"\n".join(f"  · exact entry{i}_checked" for i in range(14)))
 out.append(r"""
theorem exact_piece_cover {e : Entry} (h : e∈entries) {r : Fin 7→ℝ}
    (inside : InBox e.box r) (ord : Monotone r) (cap : r 4+r 5≤6376)
    (r0 : 0≤r 0) (r1 : 0≤r 1) (acute : 4000000≤r 0^2+r 1^2) :
    ∃ n<55, InBox (bases n) r :=
  cover_sound (every_entry_checked e h) inside ord cap r0 r1 acute

theorem count_roots : entries.length=14 := by decide +kernel

end A023393LiteralCover
#print axioms A023393LiteralCover.every_entry_checked
#print axioms A023393LiteralCover.exact_piece_cover
#print axioms A023393LiteralCover.count_roots
""")
 return "\n\n".join(out)
out=lean()
info=dict(roots=len(roots),rawSplits=parts["split"],tightenings=parts["tighten"],empty=parts["empty"],positive=len(rBoxes),
    tailBytes=len(out.encode()),tailSHA256=hashlib.sha256(out.encode()).hexdigest())
if len(sys.argv)>1 and sys.argv[1]=="--emit":print(out,end="")
elif len(sys.argv)>1 and sys.argv[1]=="--json":print(json.dumps(dict(info=info,roots=roots,positiveBoxes=rBoxes),separators=(",",":")))
else:print(json.dumps(info,sort_keys=True))
