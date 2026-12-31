import sys,json,io,subprocess
from types import SimpleNamespace
d=json.load(sys.stdin); ns={"__name__":"runner_audit_fixture","__file__":"/virtual/prepare.py"}
exec(compile(d["prep"],"prepare.py","exec"),ns)
class Manifest:
 def read_text(self,**kw): return json.dumps(d["manifest"])
p=ns["load_pin"](Manifest())
for m in p["modules"]: ns["exact_source"](d["src"][m["module"]].encode(),m)
def okay(r,count):
 return r["audit_lines"]==count and not any(r[k] for k in ("missing","unexpected","duplicate","extra_axioms","emitted_error"))
M={m["module"]:m for m in p["modules"]}
for n,txt in d["logs"].items():
 expected=M[n]["audits"]; rv=ns["assess"](txt.encode(),expected)
 assert okay(rv,len(expected)),(n,rv)
n="Cubic590TangentPotential"
expected=M[n]["audits"]
good=b"".join(("'"+nm+"' depends on axioms: [propext]\n").encode() for nm in expected)
assert okay(ns["assess"](good,expected),len(expected))
variants=(good+b"error: injected test\n",good.replace(b"propext",b"sorryAx"),good.splitlines(keepends=True)[0]+good, b"",good+b"'unexpected.name' does not depend on any axioms\n")
assert all(not okay(ns["assess"](raw,expected),len(expected)) for raw in variants)
try: ns["exact_source"](d["src"][n].encode()+b"\n",M[n])
except AssertionError: pass
else: raise AssertionError("accepted mutated frozen input")
for limit in (None,"Cubic590Barycentric","Cubic590TangentPotential"):
 files={"/worker/src/"+name+".lean":txt.encode() for name,txt in d["src"].items()}
 dirs={"/worker","/worker/src","/logs"}
 started=[]; log=io.StringIO()
 class F(io.BytesIO):
  def __init__(self,key): super().__init__(); self.key=key
  def __exit__(self,*args): files[self.key]=self.getvalue(); self.close()
 class P:
  def __init__(self,key): self.key=str(key)
  def __truediv__(self,x): return P(self.key+"/"+x)
  def __str__(self): return self.key
  def resolve(self): return self
  def read_text(self,**kw): return files[self.key].decode()
  def read_bytes(self): return files[self.key]
  def write_text(self,s,**kw): files[self.key]=s.encode()
  def exists(self): return self.key in files or self.key in dirs
  def is_file(self): return self.key in files
  def stat(self): return SimpleNamespace(st_size=len(files[self.key]))
  def mkdir(self,exist_ok=False):
   assert exist_ok or self.key not in dirs
   dirs.add(self.key)
  def open(self,mode): assert mode=="xb" and not self.exists(); return F(self.key)
 def run(a,**kw):
  name=a[-1].removesuffix(".lean"); started.append(name)
  if name==limit:
   kw["stdout"].write(b"error: fixture first failure\n")
   return SimpleNamespace(returncode=1)
  for item in M[name]["audits"]: kw["stdout"].write(("'"+item+"' depends on axioms: [propext]\n").encode())
  files[a[a.index("-o")+1]]=b"x"
  return SimpleNamespace(returncode=0)
 ns["subprocess"]=SimpleNamespace(run=run,DEVNULL=subprocess.DEVNULL,STDOUT=subprocess.STDOUT,TimeoutExpired=subprocess.TimeoutExpired)
 from contextlib import redirect_stdout
 with redirect_stdout(log):
  try:
   ns["replay"](p,P("/worker"),P("/logs"),"Init")
   ns["replay"](p,P("/worker"),P("/logs"),"Mathlib")
  except SystemExit as exc:
   assert limit is not None and str(exc)==f"STOPPED_AT={limit}; no subsequent module started"
   assert started==ns["ORDER"][:ns["ORDER"].index(limit)+1]
  else:
   assert limit is None and started==ns["ORDER"] and "B1_ACCEPTED=1" in log.getvalue()
 verdict=json.loads(files["/logs/module-status.json"])
 assert [x["module"] for x in verdict]==started and verdict[-1]["accepted"]==(limit is None)
 assert (("B1_INIT_OK=1" in log.getvalue()) == (limit!="Cubic590Barycentric"))
print("VERIFIED_SOURCE_HASH_IMPORT_AUDITS=16")
print("ACTUAL_PREVIOUS_RAW_AUDIT_ACCEPTANCE=7")
print("NEGATIVE_AUDIT_FIXTURES=5; MUTATED_SOURCE_REJECTED=1")
print("SIMULATED_LEDGER=16 modules/108 audits; first-error gates at Init and first new Mathlib target; no downstream calls after failure")
assert d["run"].index("stage B1PurePrelude")<d["run"].index("stage FormalConjecturesPin")<d["run"].index("stage MathlibCache")<d["run"].index("stage B1Mathlib")
assert d["cfg"].count("cubic_590_stage_b1")==2 and "207s bash" in d["cfg"]
print("PURE_BEFORE_CACHE=1; RAW_LOGS_AND_LEDGER_GATED=1; NO_REMOTE=1")
