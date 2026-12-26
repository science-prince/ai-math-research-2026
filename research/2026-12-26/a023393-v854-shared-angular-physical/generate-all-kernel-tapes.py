from pathlib import Path
import json,hashlib
from collections import defaultdict
R=Path("lts-research-recovery")
Q=R/"20261226-deeper-v842-kernel-tapes";F=R/"20261226-deeper-v841-independent-mixed-replay"
D=R/"20261226-deeper-v820-kernel-compact-trees"
P=R/"20261226-deeper-v839-mixed-outer-probe"
U=R/"20261226-deeper-v840-mixed-frontier-resume"
# Reuse the exact same generated physical leaf proof text as the benchmark.
c=(Q/"prepare-tape-lean-samples.py").read_text().split("keys=sorted(tapes")[0]
env={};exec(compile(c,"sample-generator-prefix","exec"),env)
tapes=env["tapes"]
write=env["write"]; B=env["mkB"]
bands=[(3330,3360),(3360,3400),(3400,3440),(3440,3470),(3470,3500)]
p=(P/"ledger-v839-mode0.txt").read_bytes()
assert hashlib.sha256(p).hexdigest()=="e61c1bbd48666c796f3e33345ad42576eca9cc363a2f84f4b09918550b8aef22"
def parses(s,off):
 for line in s.decode().splitlines():
  a,v,k,p,j,*_ = line.split()
  t=list(map(int,line.split()[7+off:21+off]));assert len(t)==14
  yield int(a),int(v),k,int(p),int(j),list(zip(t[::2],t[1::2]))
old=defaultdict(dict)
for a,v,k,p,j,q in parses(p,0):old[a][p]=(v,k,j,q)
records=[]
queue=[]
for a,v in bands:
 ledger=U/f"frontier{a}-run1.ledger"
 actual=json.loads((U/f"frontier{a}-run1-actual.json").read_bytes())
 assert hashlib.sha256(ledger.read_bytes()).hexdigest()==actual["actualLedger"]["sha256"] and actual["exit"]==0
 more={}
 for b,z,k,p,j,q in parses(ledger.read_bytes(),1):
  assert (b,z)==(a,v);more[p]=(z,k,j,q)
 for p,q in old[a].items():
  if q[1] in ("U","N"):assert more[p][3]==q[3]
 tree={**old[a],**more}
 assert all(x[1] in ("S","C") for x in tree.values())
 assert len(tree)%2==1
 keys=sorted((a,x) for x,q in tree.items() if q[1]=="C")
 assert len(keys)==sum(x[0]==a for x in tapes)
 chunks=[];xs=[];sz=0
 for key in keys:
  k=len(tapes[key][0])
  if xs and (sz+k>18000 or len(xs)>=7):
   chunks.append(xs);xs=[];sz=0
  xs.append(key);sz+=k
 if xs:chunks.append(xs)
 names=[]
 for i,ch in enumerate(chunks):
  key=f"V843Leaves{a}P{i}"
  rec=write(key,ch)
  records.append(rec);names.append(key);queue.append(key)
 def box(path):
  lo,hi=[list(y)for y in zip(*tree[path][3]+[(5013,5013)]*7)]
  return B(lo,hi)
 def visit(path,h,indent):
  _,kind,n,_=tree[path]
  if kind=="C":return [indent+f"exact Leaf{a}N{path}.terminal P {h}"]
  k,d=divmod(n,10000);p=2*path;q=p+1
  assert k<7 and tree[p][3][k][1]==tree[q][3][k][0]==d
  a1=[indent+f"rcases split_cover {h} ({k}:Fin 14) {d} with l{path}|r{path}",
      indent+f"· have h{p} : Within {box(p)} r := transfer_box (by decide +kernel) l{path}"]
  a1+=visit(p,f"h{p}",indent+"  ")
  a1+=[indent+f"· have h{q} : Within {box(q)} r := transfer_box (by decide +kernel) r{path}"]
  a1+=visit(q,f"h{q}",indent+"  ")
  return a1
 name=f"V843Whole{a}"
 s="\n".join(f"import {n}" for n in names)+"\n\nnamespace A023393LowCert14\nopen V815A023393PriorProjectionSmall\n\n"
 s+=f"theorem cover_{a} {{r θ : Fin 14 → ℝ}} (P : Rays r θ) (H : Within {box(1)} r) : False := by\n"
 s+="\n".join(visit(1,"H","  "))+"\nend A023393LowCert14\n"
 s+=f"#print axioms A023393LowCert14.cover_{a}\n"
 q=D/(name+".lean")
 if q.exists():assert q.read_text()==s,q
 else:q.write_text(s)
 records.append({"name":name,"leaves":len(keys),"bytes":len(s.encode()),"sha256":hashlib.sha256(s.encode()).hexdigest()});queue.append(name)
record={"queue":queue,"modules":records,"stage":"source only, until each local receipt passes"}
(Q/"V843-ALL-KERNEL-SOURCE-PLAN.json").write_text(json.dumps(record,indent=2,sort_keys=True)+"\n")
print("generated",len(queue),"modules; bytes",sum(x["bytes"]for x in records))

