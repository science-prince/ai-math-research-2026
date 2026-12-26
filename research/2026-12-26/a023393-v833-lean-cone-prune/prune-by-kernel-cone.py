from pathlib import Path
from collections import defaultdict,Counter,deque
import hashlib,json,re
R=Path("lts-research-recovery")
D=R/"20261226-deeper-v820-kernel-compact-trees"
O=R/"20261226-deeper-v833-lean-cone-prune"
F=R/"20261226-deeper-v815-physical-extraction/V815PhysicalRailLibrary.lean"
O.mkdir(exist_ok=True)
def digest(z):return hashlib.sha256(z).hexdigest()
def J(o):return (json.dumps(o,indent=2,sort_keys=True)+"\n").encode()
def put(n,z):
 p=O/n
 if p.exists():assert p.read_bytes()==z,p
 else:p.write_bytes(z)
raw=F.read_text()
lines=raw.splitlines(keepends=True); offsets=[0]
for s in lines:offsets.append(offsets[-1]+len(s))
assert offsets[-1]==len(raw)
r=json.loads((D/"V833DeclarationRanges-strict.json").read_bytes())
z=json.loads((D/"V831DependencyAudit-strict.json").read_bytes())
assert r["exit"]==z["exit"]==0 and r["stderr"]==z["stderr"]==""
assert r["stdout"].strip().splitlines()[-1]=="RANGES 587 / 587"
required=set()
roots=[]
for l in z["stdout"].splitlines():
 if l.startswith("ROOT "):
  a=l.split(); assert a[-2:]==["MISSING","0"];roots.append(a[1])
 if l.startswith("NEED V815PhysicalRailLibrary "):
  _,_,id=l.split(maxsplit=2)
  parts=id.split(".")
  assert len(parts)>=2
  required.add(".".join(parts[:2]))
assert len(roots)==2
spans={}
opaque=set()
for l in r["stdout"].splitlines():
 if not l.startswith("SPAN "):continue
 vals=l.split();a,b,c,d,e,f=map(int,vals[1:7]);n=vals[7]
 lo=offsets[a-1]+b; hi=offsets[c-1]+d
 name=n.split(".")[1]
 # Only remove a context-free, top-level plain declaration with exactly matched identifier.
 block=raw[lo:hi]
 prefix=re.match(r"\A(?:private |protected |noncomputable )*(theorem|def|abbrev) ([A-Za-z0-9_']+)\b",block)
 pos=offsets[e-1]+f
 if (not prefix or prefix[2]!=name or raw[pos:pos+len(name)]!=name
     or b!=0 or not block or re.search(r"(?m)^(namespace |end(?: |$)|open |section$|variable |local (?:notation|instance)|attribute |set_option )",block)):
  opaque.add(n)
  continue
 assert n not in spans
 spans[n]=(lo,hi)
assert len(spans)>400
# Guard against editing anything other than exact, disjoint positions identified by Lean.
st=sorted((i,j,n) for n,(i,j) in spans.items())
assert all(st[i][1]<=st[i+1][0] for i in range(len(st)-1))
frags=[]; after=0
for i,j,_ in st:frags.append(raw[after:i]);after=j
frags.append(raw[after:])
frags.extend(["\n".join(". "+x for x in opaque),"\n".join(". "+x for x in required)])
S=[]
for app,gen in [("20261226-deeper-v828-compact-standalone","assemble-middle.py"),
                ("20261226-deeper-v830-compact-first-standalone","assemble-first.py")]:
 p=R/app/gen;s=p.read_text().split('text=mli+core+literal')[0]
 env={};exec(compile(s,str(p),"exec"),env)
 # The full physical support enters exactly once as one dedicated source fragment.
 i=[i for i,c in enumerate(env["S"]) if "namespace V815A023393ClippedCorner" in c and "namespace V815A023393ActualRailGate" in c]
 assert len(i)==1,i
 S.extend(f for j,f in enumerate(env["S"]) if j!=i[0])
 frags.extend([env["literal"],env["proof"]])
frags.extend(S)
pattern=re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
by_tail=defaultdict(set);by_ns=defaultdict(set)
for n in spans:
 pre,t=n.split(".");by_tail[t].add(n);by_ns[pre].add(n)
def refer(src):
 names=set(pattern.findall(src))
 return set(n for a in names for n in by_tail.get(a,()))
keep=required&spans.keys()
mark=set(keep)
for s in frags:mark.update(refer(s))
todo=deque(mark)
while todo:
 n=todo.popleft()
 lo,hi=spans[n]
 for m in refer(raw[lo:hi])-mark:
  mark.add(m);todo.append(m)
for ns,opts in by_ns.items():
 # Keep at least one declaration wherever the existing namespace/open surface requires it.
 if not (opts&mark):
  n=min(opts,key=lambda n:spans[n][1]-spans[n][0])
  mark.add(n);todo.append(n)
while todo:
 n=todo.popleft()
 lo,hi=spans[n]
 for m in refer(raw[lo:hi])-mark:
  mark.add(m);todo.append(m)
remove=sorted([(i,j,n) for n,(i,j) in spans.items() if n not in mark])
assert not ({n for _,_,n in remove}&required)
segments=[];stop=0
entries=[]
for i,j,n in remove:
 segments.append(raw[stop:i]);stop=j
 entries.append({"name":n,"firstChar":i,"lastCharExclusive":j,"bytes":len(raw[i:j].encode()),"originalSpanSHA256":digest(raw[i:j].encode()),"kernelDecideCount":raw[i:j].count("decide +kernel")})
segments.append(raw[stop:])
out=''.join(segments)
assert len(out.encode())==len(raw.encode())-sum(a["bytes"] for a in entries)
assert len(out.encode())<len(raw.encode()) and len(entries)>=3
put("V833PrunedRail.lean",out.encode())
meta={"scope":"Static dead-declaration pruning only; seed = exact checked H1/H2 Lean dependency cones + external source declarations + lexically conservative closure. Not a proof result until strict recheck.","sourceBytes":len(raw.encode()),"prunedBytes":len(out.encode()),"sourceSHA256":digest(raw.encode()),"prunedSHA256":digest(out.encode()),"rootTheorems":roots,"semanticV815Names":len(required),"countExactLeanSpans":len(spans)+len(opaque),"countEligibleSpans":len(spans),"countKeptEligibleSpans":len(mark),"countRemovedSpans":len(entries),"keptPrivateOrOtherCommands":len(opaque),"removedKernelDecideCount":sum(a["kernelDecideCount"] for a in entries),"removed":entries}
put("STATIC-PRUNING-LEDGER.json",J(meta))
print(json.dumps({k:v for k,v in meta.items() if k!="removed"},sort_keys=True))
print("largest",[(x["name"],x["bytes"])for x in sorted(entries,key=lambda a:-a['bytes'])[:12]])

