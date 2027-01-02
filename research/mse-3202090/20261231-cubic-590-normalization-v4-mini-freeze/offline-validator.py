import sys,json,io,contextlib,hashlib,os
from types import SimpleNamespace
d=json.load(sys.stdin)
ns={"__name__":"local_offline_gate","__file__":"/virtual/prepare.py"}
exec(compile(d["prep"],"prepare.py","exec"),ns)
p=d["p"];ns["validate_plan"](p)
m={r["module"]:r for r in p["modules"]}
for n,s in d["samples"].items():
 assert ns["exact_source"](m[n],s.encode())
rows=d["rows"]; real={r["module"]:r for r in rows}
for r in rows:
 n=r["module"]; raw=d["raw"][n].encode(); names=m[n]["expected_names"]
 assert hashlib.sha256(raw).hexdigest()==r["raw_sha256"]
 assess=ns["assess"](raw,names,names)
 assert all(r[k]==v for k,v in assess.items()),(n,assess)
 assert ns["gate"](r)==r["accepted"]
assert sum(r["audit_lines"] for r in rows if r["accepted"])==125
assert [r["accepted"] for r in rows] == [True]*15+[False]
assert "sorryAx" in rows[-1]["extra_axioms"]
final=p["modules"][-1]["expected_names"]; last=p["target"]
assert len(final)==7 and last==final[-1]
wrong=final[:-1]+["Wrong.ordered_column_penalty"]
assert not ns["gate"](dict(exit=0,olean_bytes=1,**ns["assess"]("".join(f"'{n}' depends on axioms: [propext]\n" for n in wrong).encode(),final,final)))
for good in (False,True):
 files={};visited=[];out=io.StringIO()
 class P:
  def __init__(self,k): self.k=str(k)
  def __str__(self): return self.k
  def __truediv__(self,x): return P(self.k+"/"+x)
  def resolve(self): return self
  def is_file(self): return self.k in files
  def stat(self): return SimpleNamespace(st_size=files[self.k])
  def read_text(self,**kwargs):return files[self.k]
  def write_text(self,s,**kwargs): files[self.k]=s
 def one(spec,s,o,l,env,bound):
  n=spec["module"];visited.append(n);r=real[n].copy(); assert bound>0
  if n==p["modules"][-1]["module"] and good:
   names=spec["expected_names"];raw="".join(f"'{i}' depends on axioms: [propext]\n" for i in names).encode()
   r.update(exit=0,olean_bytes=1,**ns["assess"](raw,names,names)); r["accepted"]=ns["gate"](r)
  if r["accepted"]: files[str(o/(n+".olean"))]=r["olean_bytes"]
  files[str(l/(n+".actual.log"))]=d["raw"][n]
  return r
 ns["run_one"]=one
 with contextlib.redirect_stdout(out):
  try:
   os.environ.pop("LEAN_PATH",None)
   ns["replay"](p,P("/w"),P("/l"),"pure")
   os.environ["LEAN_PATH"]="/fixture"
   ns["replay"](p,P("/w"),P("/l"),"mathlib")
  except SystemExit as e:
   assert not good and str(e).startswith("STOPPED_AT=Cubic590NormalizedBudget ")
   assert "ACTUAL_NORMALIZATION_V4=1" not in out.getvalue()
  else:
   assert good and "ACTUAL_NORMALIZATION_V4=1" in out.getvalue()
 assert visited==[m["module"] for m in p["modules"]]
print("EXACT_PLAN=16/132; ACTUAL_762_RAW=16; ACCEPTED_PREREQ_AUDITS=125; FROZEN_SAMPLE_CONTENT=3")
print("ACTUAL_762_FAILURE_STOPS=1; WRONG_FINAL_NAME_REJECTED=1; SYNTHETIC_PASS_ONLY=1; NO_AGGREGATE=1")
