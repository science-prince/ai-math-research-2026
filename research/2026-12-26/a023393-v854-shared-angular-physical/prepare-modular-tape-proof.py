from pathlib import Path
import hashlib,json,re
from collections import defaultdict
R=Path("lts-research-recovery")
Q=R/"20261226-deeper-v842-kernel-tapes"
D=R/"20261226-deeper-v820-kernel-compact-trees"
source=(Q/"prepare-tape-splitting.py").read_text().split("def write(name,keys):")[0]
ns={"__name__":"splitgen"};exec(compile(source,"split-source","exec"),ns)
keys=sorted(ns["tapes"],key=lambda k:len(ns["tapes"][k][0]))
tapes=ns["tapes"]; cells=ns["cells"]; B=ns["mkB"]
H=ns["HEAD"].splitlines()[2:]
priority=[keys[-1],keys[len(keys)*9//10]]
band_keys=sorted(set(keys)-set(priority))
nodes=[*priority,*band_keys]
leaf_locations={}; artifacts=[]; queue=[]; plist=[]
seen={}; chunk=[]; w=0
# Weight is a source budgeting heuristic, not proof evidence.
CAP=4000
def hit(name,s,extra):
 p=D/(name+".lean")
 if p.exists():assert p.read_text()==s,p
 else:p.write_text(s)
 rec=dict(module=name,bytes=len(s.encode()),sha256=hashlib.sha256(s.encode()).hexdigest(),**extra)
 artifacts.append(rec);queue.append(name)
 return rec
def add(box,name,s,cost=60,refs=()):
 global w
 if chunk and w+cost>CAP: flush()
 chunk.append((box,name,s,cost,tuple(refs)));w+=cost
def flush():
 global w
 if not chunk:return
 name=f"V846TapeProof{len(queue):04}"
 deps=sorted({seen[(box,ref)] for box,_,_,_,rr in chunk for ref in rr if (box,ref)in seen})
 es=[]
 old=None
 for box,k,s,_,refs in chunk:
  assert (box,k) not in seen,(box,k)
  assert all((box,x) in seen for x in refs),(box,k,refs)
  if box!=old:
   if old is not None:es.append(f"end {old}")
   es.append("namespace "+box);old=box
  es.append(s);seen[box,k]=name
  if k=="terminal": 
   raw=re.fullmatch("Leaf([0-9]+)N([0-9]+)",box)
   leaf_locations[tuple(map(int,raw.groups()))]=name
 if old is not None:es.append(f"end {old}")
 head="\n".join("import "+n for n in ["V845TapeSplitJoin",*deps])
 text=head+"\n\n"+"\n".join(H+es)+"\nend A023393LowCert14\n"
 extra=[(box,k) for box,k,_,_,_ in chunk if k=="terminal"]
 text+="".join(f"#print axioms A023393LowCert14.{box}.{k}\n" for box,k in extra)
 hit(name,text,dict(deps=deps,cost=w,checks=len(chunk),leaves=[b for b,k in extra]))
 chunk.clear();w=0
cut_plan=[]
for j,k in enumerate(nodes):
 box=f"Leaf{k[0]}N{k[1]}"; raw=ns["new_make"](k)
 prefix=f"namespace {box}\n"
 assert raw.startswith(prefix) and raw.endswith(f"\nend {box}\n"),k
 raw=raw[len(prefix):-(len(box)+6)]
 aa=re.split(r"(?m)^(?=(?:private )?theorem (?:part|terminal))",raw)
 assert len(aa)>=3,k
 defs=aa.pop(0).strip()
 if "\ndef tape " in defs:
  a,b=defs.split("\ndef tape "); defs=a
  # The small single check still refers to its transparent tape declaration.
  aa[0]="def tape "+b+"\n"+aa[0]
 add(box,"Data",defs+"\n",130)
 for x in aa:
  x=x.replace("private theorem part","theorem part")
  name=re.findall(r"(?m)^theorem ((?:part[A-Za-z0-9]*)|terminal)\b",x)
  assert len(name)==1,(box,x[:80])
  name=name[0]
  if name=="terminal":
   rr=("Data","part");co=450
  else:
   rr=("Data",*re.findall(r"(?m)^  · exact (partN[0-9N]+)$",x))
   if "compactCheck_sound" in x:co=sum(len(z) for z in re.findall(r'"([A-P]+)"',x))+75
   else:co=100 if len(rr)==1 else 160
  assert co<=max(CAP,2400)
  add(box,name,x.strip()+"\n",co,rr)
 # Two separate pilot chains, fast report; final flush at every band boundary.
 if j<2 or j+1==len(nodes) or nodes[j+1][0]!=k[0]:
  flush()
  if j<2:plist.append(dict(key=k,through=len(queue),terminal=leaf_locations[k]))
for k in nodes:assert k in leaf_locations
assert len(leaf_locations)==647
leaf_queue=queue[:]
P=R/"20261226-deeper-v839-mixed-outer-probe"
U=R/"20261226-deeper-v840-mixed-frontier-resume"
p=(P/"ledger-v839-mode0.txt").read_bytes()
assert hashlib.sha256(p).hexdigest()=="e61c1bbd48666c796f3e33345ad42576eca9cc363a2f84f4b09918550b8aef22"
def parses(s,off):
 for line in s.decode().splitlines():
  a,v,k,p,j,*_ = line.split()
  t=list(map(int,line.split()[7+off:21+off]));assert len(t)==14
  yield int(a),int(v),k,int(p),int(j),list(zip(t[::2],t[1::2]))
old=defaultdict(dict)
for a,v,k,p,j,q in parses(p,0):old[a][p]=(v,k,j,q)
binfo={}
for a,b in [(3330,3360),(3360,3400),(3400,3440),(3440,3470),(3470,3500)]:
 ledger=U/f"frontier{a}-run1.ledger"
 actual=json.loads((U/f"frontier{a}-run1-actual.json").read_bytes())
 assert hashlib.sha256(ledger.read_bytes()).hexdigest()==actual["actualLedger"]["sha256"] and actual["exit"]==0
 more={}
 for u,z,k,p,j,q in parses(ledger.read_bytes(),1):
  assert (u,z)==(a,b);more[p]=(z,k,j,q)
 for p,q in old[a].items():
  if q[1] in ("U","N"):assert more[p][3]==q[3]
 tree={**old[a],**more}
 assert all(x[1] in ("S","C") for x in tree.values()) and len(tree)%2==1
 ids=sorted(x for x,q in tree.items() if q[1]=="C")
 assert set(ids)=={p for e,p in tapes if e==a}
 def box(path):
  lo,hi=[list(y)for y in zip(*tree[path][3]+[(5013,5013)]*7)]
  return B(lo,hi)
 def sz(path):
  if tree[path][1]=="C":return 1
  return sz(2*path)+sz(2*path+1)
 covers={}
 def cover(path):
  # Split the already checked identities to avoid high elaboration memory in the
  # root of deeply steered, numerous disjoint cases. Each exact branch still
  # calls split_cover at its original shared endpoint.
  tname=f"cover_{a}" if path==1 else f"cover_{a}_n{path}"
  def visit(p,h,indent):
   _,kind,n,_=tree[p]
   if kind=="C":
    deps.add(leaf_locations[a,p])
    return [indent+f"exact Leaf{a}N{p}.terminal P {h}"]
   if p!=path and sz(p)>22:
    a1,b1=cover(p);deps.add(a1)
    return [indent+f"exact {b1} P {h}"]
   k,d=divmod(n,10000);u,v=2*p,2*p+1
   assert k<7 and tree[u][3][k][1]==tree[v][3][k][0]==d
   z=[indent+f"rcases split_cover {h} ({k}:Fin 14) {d} with l{p}|r{p}",
      indent+f"· have h{u} : Within {box(u)} r := transfer_box (by decide +kernel) l{p}"]
   z+=visit(u,f"h{u}",indent+"  ")
   z+=[indent+f"· have h{v} : Within {box(v)} r := transfer_box (by decide +kernel) r{p}"]
   z+=visit(v,f"h{v}",indent+"  ")
   return z
  deps=set()
  proof=visit(path,"H","  ")
  n=f"V846Whole{a}" if path==1 else f"V846Cover{a}N{path}"
  s="\n".join(f"import {x}"for x in sorted(deps))+"\n\nnamespace A023393LowCert14\nopen V815A023393PriorProjectionSmall\n\n"
  s+=f"theorem {tname} {{r θ : Fin 14 → ℝ}} (P : Rays r θ) (H : Within {box(path)} r) : False := by\n"
  s+="\n".join(proof)+"\n\nend A023393LowCert14\n"
  s+=f"#print axioms A023393LowCert14.{tname}\n"
  hit(n,s,dict(deps=sorted(deps),subtree=sz(path),scope=[a,b,path])); covers[path]=n
  return n,tname
 nm,th=cover(1)
 cmods=[x for x in queue if x==nm or re.match(f"V846Cover{a}N",x)]
 binfo[a]={"lo":a,"hi":b,"physicalLeaves":len(ids),"boundaryCuts":len(ids)-1,
           "module":nm,"coverModules":cmods,
           "leafModules":sorted({leaf_locations[a,p] for p in ids})}
name="V847OriginalLowestH1"
s=(D/"V844OriginalLowestH1.lean").read_text().replace("import V843Whole","import V846Whole")
hit(name,s,{"deps":[binfo[b]["module"] for b in binfo], "target":"exact_registered_lowest_H1"})
record={"queue":queue,"pilot":plist,"leafQueueLength":len(leaf_queue),"literalLeaves":647,"boundaryCuts":642,
        "modules":artifacts,"bands":binfo,"leafLocations":[[a,p,n] for (a,p),n in sorted(leaf_locations.items())],
        "stage":"SOURCE ONLY until pinned actual receipts pass"}
(Q/"V846-FULL-MODULE-PLAN.json").write_text(json.dumps(record,sort_keys=True,indent=2)+"\n")
print("planned",len(queue),"modules",len(leaf_queue),"tape modules",sum(x["bytes"] for x in artifacts),"B",plist)

