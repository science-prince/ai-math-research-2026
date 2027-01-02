import contextlib,copy,hashlib,io,json,os,subprocess,sys,yaml
fdef=json.load(sys.stdin); f=fdef["f"]; p=json.loads(f["freeze.json"]); c=p["job"]
ns={"__name__":"check","__file__":"/manifest/prepare.py"}
exec(compile(f["prepare.py"],"prepare.py","exec"),ns); ns["validate_plan"](p)
cfg=yaml.safe_load(f["config.CANDIDATE.yml"])
assert list(cfg["jobs"])==[c] and cfg["jobs"][c]["resource_class"]=="large"
assert cfg["workflows"]["deeper-645-geometry-first-oneoff"]["jobs"]==[{c:{"filters":{"branches":{"only":p["branch"]},"tags":{"ignore":"/.*/"}}}}]
assert "443s bash ci/deeper-645-geometry-first-20261231/run.sh" in cfg["jobs"][c]["steps"][1]["run"]["command"]
assert f["run.sh"].index("stage PureGeometryFoundation")<f["run.sh"].index("stage MathlibCache")<f["run.sh"].index("stage MathlibLazySuffix")
assert "save_cache" not in f["config.CANDIDATE.yml"] and "save_cache" not in f["run.sh"]
subprocess.run(["bash","-n"],input=f["run.sh"].encode(),check=True)
old={m["module"]:m for m in fdef["old"]}; assert fdef["aggregate_equal"]
src_changes=[]
for m in p["modules"]:
   n=m["module"]; o=old[n]
   for k in ("count","imports","max_s"):
      assert m[k]==o[k],(n,k)
   if n != "Cubic645GeometryBudget": assert m["expected_names"]==o["expected_names"]
   else: assert not o["expected_names"] and len(m["expected_names"])==5
   if (m["source"],m["sha256"])!=(o["source"],o["sha256"]): src_changes.append(n)
assert src_changes==["Cubic645GeometryBudget"]
assert len(p["modules"])==41 and sum(m["count"] for m in p["modules"])==707
print("EXACT_OLD_MANIFEST=40_UNCHANGED_SOURCES|41_UNCHANGED_IMPORT_LISTS_AND_AUDIT_COUNTS|FIVE_EXPLICIT_GEOMETRY_NAMES|ONLY_GEOMETRY_SOURCE_CHANGED")
def rejects(patch,label):
   test=copy.deepcopy(p);patch(test)
   try: ns["validate_plan"](test)
   except AssertionError: print(label+"=REJECTED")
   else: raise AssertionError(label)
rejects(lambda q:q["cache_imports"].append("Mathlib.All"),"EXTRA_MATHLIB_ROOT")
rejects(lambda q:q["patches"][0].update(revision="0"*64),"PATCH_SHA_DRIFT")
b=open(fdef["fix"],"rb").read(); assert len(b)==30319
assert hashlib.sha256(b).hexdigest()=="82eaf39e46a399a0854871ba254bebc82760b3382546ff56994f465b791e234c"
rows=[json.loads(l) for l in b.decode().splitlines() if l.startswith('{"module":')]
assert len(rows)==30 and all(ns["gate"](r) for r in rows[:29]) and not ns["gate"](rows[-1])
assert rows[-1]["module"]=="Cubic645GeometryBudget" and rows[-1]["exit"]==1
assert sum(r["audit_lines"] for r in rows[:29])==654
print("ACTUAL_755_TRANSCRIPT=30 ATTEMPTED|29 GATE_PASS|654 STANDARD_AUDITS|FIRST_REJECT=GeometryBudget")
index={r["module"]:r for r in rows}
mods={m["module"]:m for m in p["modules"]}
for n,raw in fdef["raws"].items():
   r=index[n]; z=raw.encode()
   assert hashlib.sha256(z).hexdigest()==r["raw_sha256"]
   qb=[m.group(1).rsplit(".",1)[-1] for m in ns["AUDIT"].finditer(raw)]
   aa=ns["assess"](z,qb,mods[n]["expected_names"])
   assert ns["gate"](dict(exit=r["exit"],olean_bytes=r["olean_bytes"],**aa))==r["accepted"]
print("KEY_ACTUAL_755_RAW_LOGS_REPARSED=Growth:PASS,WeightedUpper:PASS,GeometryBudget:FAIL")
names=ns["exact_source"](mods["Cubic645GeometryBudget"],fdef["geom"].encode())
assert names==[n.rsplit(".",1)[-1] for n in mods["Cubic645GeometryBudget"]["expected_names"]]
print("GEOMETRY_V3_GITHUB_READBACK_EXACT_SHA_AND_FIVE_SOURCE_AUDITS=True")
mem={}; mark=[]; work0="/old-run-fixture"; log0="/old-logs-fixture"
class P:
    def __init__(self,s): self.s=s
    def __truediv__(self,x): return P(self.s+"/"+x)
    def __str__(self): return self.s
    def resolve(self): return self
    def is_file(self): return self.s in mem
    def read_text(self,**kw): return mem[self.s]
    def write_text(self,t,**kw): mem[self.s]=t
    def stat(self):
       return __import__("types").SimpleNamespace(st_size=len(mem[self.s]))
def replay_old_result(m,s,o,l,e,b):
   n=m["module"]; mark.append(n)
   r=dict(index[n]); r["audit_names"]=[f"counter_{j}" for j in range(r["audit_lines"])]
   if r["accepted"]: mem[str(o/(n+".olean"))]="test-only"
   else: mem[str(l/(n+".actual.log"))]=fdef["raws"][n]
   return r
ns["run_one"]=replay_old_result
os.environ.pop("LEAN_PATH",None)
work,logs=P(work0),P(log0)
with contextlib.redirect_stdout(io.StringIO()) as history:
   ns["replay"](p,work,logs,"pure")
assert mark==p["stages"][0]["modules"]
assert "LAZY_GEOMETRY_16_PURE_DEPS_ACCEPTED=1" in history.getvalue()
os.environ["LEAN_PATH"]="/in-memory-mathlib-path"
k=str(work/"compiled"/"CubicVerifiedRoots.olean"); saved=mem.pop(k); before=mark[:]
try: ns["replay"](p,work,logs,"mathlib")
except AssertionError: assert before==mark
else: raise AssertionError("accepted missing same-worker .olean")
mem[k]=saved
print("MISSING_SAME_WORKER_PRECACHE_OLEAN=REJECTED_BEFORE_NEW_MODULE")
try:
   with contextlib.redirect_stdout(io.StringIO()):
      ns["replay"](p,work,logs,"mathlib")
except SystemExit as e:
   assert "STOPPED_AT=Cubic645GeometryBudget" in str(e)
else: raise AssertionError("did not stop")
assert len(mark)==28 and mark==p["stages"][0]["modules"]+p["stages"][1]["modules"]
assert not ({"Cubic645Growth","Cubic645GrowthAlgebra","Cubic645Terminal","Cubic645RootScales","Cubic645Gamma","Cubic645FullAnalytic"}&set(mark))
print("GEOMETRY_FIRST_GATE_OLD_ACTUAL_FIXTURE=28_ATTEMPTED|27_REPLAYED|FIRST_GEOMETRY_EXIT1|NO_GROWTH_TERMINAL_ROOTSCALES_GAMMA_FULL")
def synthetic(m,s,o,l,e,b):
    n=m["module"]; names=[*m["expected_names"],*[f"sim_{n}_{i}" for i in range(m["count"]-len(m["expected_names"]))]]
    assert len(names)==m["count"]
    z=("\n".join(f"'{j}' depends on axioms: [propext, Classical.choice, Quot.sound]" for j in names)+"\n").encode()
    data=dict(module=n,exit=0,olean_bytes=13,**ns["assess"](z,names,m["expected_names"])); data["accepted"]=ns["gate"](data)
    mem[str(o/(n+".olean"))]="X"*(12 if corrupt==n else 13)
    return data
ns["run_one"]=synthetic
for corrupt in ("", "Cubic645WeightedUpper"):
    mem.clear(); os.environ.pop("LEAN_PATH",None); captured=io.StringIO()
    with contextlib.redirect_stdout(captured):
        ns["replay"](p,work,logs,"pure")
        os.environ["LEAN_PATH"]="/in-memory-mathlib-path"
        try: ns["replay"](p,work,logs,"mathlib")
        except AssertionError:
           assert corrupt
        else: assert not corrupt
    assert ("ACTUAL_CLOSED_LEAN_645=1 TARGET=Cubic645FullAnalytic.q_upper_even_645 MODULES=41 STANDARD_AUDITS=707" in captured.getvalue())==(not bool(corrupt))
print("SYNTHETIC_TEST_ONLY=COMPLETE_41_707_TERMINAL_ACCEPTED|CHANGED_OLEAN_SIZE_REJECTED")
for k,v in f.items():
    print("SHA256",k,hashlib.sha256(v.encode()).hexdigest(),"BYTES",len(v.encode()))
