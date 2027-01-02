import sys,json,io,contextlib
from types import SimpleNamespace
d=json.load(sys.stdin)
ns={"__name__":"simulated_readonly_validation","__file__":"/virtual/prepare.py"}
exec(compile(d["prep"], "prepare.py", "exec"),ns)
p=d["p"]; ns["validate_plan"](p)
mods={m["module"]:m for m in p["modules"]}
for name,src in d["sample"].items(): ns["exact_source"](mods[name],src.encode())
from hashlib import sha256
assert len(d["actual"])==16 and sum(r["audit_lines"] for r in d["ledger"])==132
for old in d["ledger"]:
 name=old["module"]; txt=d["actual"][name]; raw=txt.encode()
 assert sha256(raw).hexdigest()==old["raw_sha256"] and len(raw)==old["raw_bytes"]
 cmds=d["commands"][name]; r=ns["assess"](raw,cmds,mods[name]["expected_names"])
 assert ns["gate"](dict(exit=old["exit"],olean_bytes=old["olean_bytes"],**r)),(name,r)
 assert all(old[k]==v for k,v in r.items())
rej=ns["assess"](d["old_failure"].encode(),d["commands"]["Cubic590NormalizedBudget"],mods["Cubic590NormalizedBudget"]["expected_names"])
assert not ns["gate"](dict(exit=1,olean_bytes=0,**rej)) and rej["extra_axioms"]==["sorryAx"]
print("ACTUAL_764_RAW_HASH_AND_LEDGER=16/132; V4_SEVEN_STANDARD=1; V3_FAILURE_STILL_REJECTED=1")
candidate="Cubic590FullAnalytic.q_upper_even_590"
assert not ns["gate"](dict(exit=0,olean_bytes=1,**ns["assess"](("'"+candidate+"' depends on axioms: [sorryAx]\n").encode(),[candidate],[candidate])))
assert not ns["gate"](dict(exit=0,olean_bytes=1,**ns["assess"](b"'Wrong.q_upper_even_590' depends on axioms: [propext]\n",[candidate],[candidate])))
for failure in (None,"Cubic590NormalizedBudget","Cubic590QuantileLaurentNorm"):
 files={}; outputs=[]; buf=io.StringIO()
 class P:
  def __init__(self,k): self.k=str(k)
  def __str__(self): return self.k
  def __truediv__(self,x): return P(self.k+"/"+x)
  def resolve(self): return self
  def read_text(self,**kw): return files[self.k]
  def write_text(self,s,**kw): files[self.k]=s
  def is_file(self): return self.k in files
  def stat(self): return SimpleNamespace(st_size=1)
 def mock_run(m,s,o,logs,env,bound):
  n=m["module"]; outputs.append(n)
  assert 0<bound<=m["max_s"]
  if n!=failure:
   files[str(o/(n+".olean"))]="x"
  files[str(logs/(n+".actual.log"))]="synthetic validation only"
  short=[n+"."+str(k) for k in range(m["count"]-len(m["expected_names"]))]
  names=m["expected_names"]+short
  return dict(module=n,exit=0 if n!=failure else 1,timed_out=False,nanoseconds=1,raw_bytes=0,raw_sha256="fixture",
   olean_bytes=1 if n!=failure else 0,audit_lines=m["count"],audit_names=names,
   missing_named_targets=[],command_count_matches=True,mismatch=[],duplicate=False,extra_axioms=[],
   emitted_error=(n==failure),accepted=(n!=failure))
 ns["run_one"]=mock_run
 import os
 with contextlib.redirect_stdout(buf):
  try:
   os.environ.pop("LEAN_PATH",None)
   ns["replay"](p,P("/w"),P("/logs"),"pure")
   os.environ["LEAN_PATH"]="/authorized-mathlib-fixture"
   ns["replay"](p,P("/w"),P("/logs"),"mathlib")
  except SystemExit as e:
   assert failure and str(e).startswith("STOPPED_AT="+failure)
   ordered=[m["module"] for m in p["modules"]]
   assert outputs==ordered[:ordered.index(failure)+1]
   if failure=="Cubic590NormalizedBudget": assert "CubicVerifiedRoots" not in outputs
   assert "ACTUAL_CLOSED_LEAN_590=1" not in buf.getvalue()
  else:
   assert failure is None and "ACTUAL_CLOSED_LEAN_590=1" in buf.getvalue()
   assert len(outputs)==49 and outputs.count("CubicVerifiedRoots")==1
print("DAG_EXACT=49; AUDIT_COMMANDS=768; FIRST_REAL=NormalizedBudget; AGGREGATE_AFTER=1")
print("SAMPLE_FROZEN_BYTES_VALID=3; ACTUAL_ACCEPTED_764_RAW_GATES=16; FINAL_SORRY_OR_WRONG_NAME_REJECTED=2")
print("SIMULATED_FIRST_ERROR_STOPS=2; SYNTHETIC_SUCCESS_49=1; NO_NETWORK_OR_NEW_CHECKER_CLAIM=1")
