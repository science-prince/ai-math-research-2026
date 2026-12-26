from pathlib import Path
import difflib, hashlib, json, os, re,resource,subprocess,sys,time
P=Path("lts-research-recovery")
path=P/"20261225-deeper-v602-split/V601.official.lean"
s=path.read_bytes()
sha=lambda b:hashlib.sha256(b).hexdigest()
assert len(s)==519297 and sha(s)=="992aab69d712c2ec93d93061a901aa94afdc739c43829c29d65718190c5394aa"
assert len(re.findall(rb"\bover\b",s))==2
assert s.count(b"(over :")==s.count(b"exact over (slot i)")==1
n=s.replace(b"(over :",b"(hOver :").replace(b"exact over (slot i)",b"exact hOver (slot i)")
assert n.replace(b"(hOver :",b"(over :").replace(b"exact hOver (slot i)",b"exact over (slot i)")==s
assert n.count(b"\n")==s.count(b"\n")
a=s.decode();b=n.decode()
delta="".join(difflib.unified_diff(a.splitlines(keepends=True),b.splitlines(keepends=True),fromfile="V601.official.lean",tofile="V601a.official.lean",n=2))
name="proofs/oeis-a023393.R1.H2.R2.H1.R1.H4.R1.H4.R1.H3.lean"
info=dict(oldBytes=len(s),oldSHA256=sha(s),newBytes=len(n),newSHA256=sha(n),newBlob=hashlib.sha1(b"blob "+str(len(n)).encode()+b"\0"+n).hexdigest(),expectedRelativePath=name,scope="two binder alpha-renames; not full stock pass")
intro="""import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

syntax "over" term : term

"""
lemma=b.split("theorem no_four_of_three_asym",1)[1].split("end A023393HighestSimpleGates",1)[0]
block=b[b.index("namespace A023393ThreeLowFourHighCapacity"):].split("namespace A023393R2LowerFiniteCertified",1)[0]
slice= (intro+"namespace A023393HighestSimpleGates\ntheorem no_four_of_three_asym"+lemma+
  "end A023393HighestSimpleGates\n\n"+block+
  "#print axioms A023393HighestSimpleGates.no_four_of_three_asym\n"
  "#print axioms A023393ThreeLowFourHighCapacity.capacity_contradiction\n").encode()
info.update(localSliceBytes=len(slice),localSliceSHA256=sha(slice))
if len(sys.argv)>1:
 mode=sys.argv[1]
 if mode=="--emit":sys.stdout.buffer.write(n);sys.exit()
 if mode=="--slice":sys.stdout.buffer.write(slice);sys.exit()
 if mode=="--diff":print(delta,end="");sys.exit()
 if mode=="--report":print(json.dumps(info,sort_keys=True));sys.exit()
F=P/"toolchain/formal-conjectures";M=F/".lake/packages/mathlib";L=P/"toolchain/lean-4.33.1-linux/bin/lean"
assert sha(L.read_bytes())=="e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550"
h=lambda x:subprocess.check_output(["git","--no-optional-locks","-C",str(x),"rev-parse","HEAD"],text=True).strip()
assert h(F)=="9097e2f90e66d2f6244209cb1c07f7120d17ec53" and h(M)=="0df444a360eaa60ab8c11dca51a86af692955474"
W=[F]
for r in json.loads((F/"lake-manifest.json").read_text())["packages"]:
 if r["type"]=="git":
  k=F/".lake/packages"/r["name"];assert h(k)==r["rev"];W.append(k)
available=next(int(x.split()[1]) for x in Path("/proc/meminfo").read_text().splitlines() if x.startswith("MemAvailable:"))
assert available>=6000000
active=subprocess.check_output(["ps","-eo","comm="],text=True).splitlines()
assert not any(x.strip() in {"lean","lake"} for x in active),"other local Lean active"
e={"PATH":str(L.resolve().parent)+":/usr/bin:/bin","LEAN_PATH":":".join(str((x/".lake/build/lib/lean").resolve()) for x in W),"LANG":"C.UTF-8","GIT_CONFIG_NOSYSTEM":"1","GIT_TERMINAL_PROMPT":"0"}
t=time.perf_counter()
res=subprocess.run(["nice","-n","19","taskset","-c",str(min(os.sched_getaffinity(0))),"timeout","20s",str(L),"-j","1","--trust=0","-M","2420","-DwarningAsError=true","--stdin"],input=slice,env=e,capture_output=True,timeout=24)
print(json.dumps(dict(info,elapsed=round(time.perf_counter()-t,6),preflightKiB=available,exit=res.returncode,stdout=res.stdout.decode(),stderr=res.stderr.decode(),peakKiB=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss),sort_keys=True))
sys.exit(res.returncode)
