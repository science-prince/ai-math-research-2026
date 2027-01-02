import sys,json,subprocess,yaml,difflib,re,hashlib
d=json.load(sys.stdin); o=d["old"]; n=d["new"]; p=d["prefix"]
assert "<<" in o[".circleci/config.yml"] and "<<" not in n[".circleci/config.yml"]
a=yaml.safe_load(n[".circleci/config.yml"]); j=a["jobs"]["cubic_590_normalization_v4"]
assert [list(x) for x in j["steps"]]==[["run"],["store_artifacts"]]
shell=j["steps"][0]["run"]["command"]
subprocess.run(["bash","-n"],input=shell,text=True,check=True)
matches=re.findall(r"(?ms)^(bootstrap=.*?)\ntimeout --signal",shell); assert len(matches)==1
worker=subprocess.check_output(["bash","-c",matches[0]+"\nprintf %s \"$bootstrap\""],text=True)
assert worker==d["expected_body"]
subprocess.run(["bash","-n"],input=worker,text=True,check=True)
assert worker.count("fetch ")==4 and "GIT_CHECKOUT=0" in worker and "LATER_C_SOURCE_DOWNLOAD=0" in worker
for k in [p+"/freeze.json",p+"/prepare.py",p+"/run.sh"]:
 h=hashlib.sha256(n[k].encode()).hexdigest()
 assert h+"  "+k in worker
a,b=(json.loads(x[p+"/freeze.json"]) for x in (o,n))
assert a["modules"]==b["modules"] and len(b["modules"])==16 and b["expected_standard_audit_count"]==132
assert b["parent"]==d["expected_parent"] and b["max_credits"]==80 and b["cancel_at_s"]==225
assert a["stages"]==b["stages"] and a["cache_imports"]==b["cache_imports"] and o[p+"/run.sh"]==n[p+"/run.sh"]
ns={"__name__":"cfg_fix_fixture","__file__":"/virtual/prepare.py"}
exec(compile(n[p+"/prepare.py"],"prepare.py","exec"),ns); ns["validate_plan"](b)
for k in n:print(hashlib.sha256(n[k].encode()).hexdigest()+"  "+k)
print("CHECKOUT_FREE=1; LEAN_INPUT_BYTES_UNCHANGED=16; YAML_PARSE=1; CIRCLECI_NO_TAG_TOKEN=1; BASH_EXTRACTION_BYTE_EQUAL=1; BOOTSTRAP_SHELL_PARSE=1; EXACT_PARENT_UPDATE=1; NO_WORKER_RUN=1")
print("-----BEGIN_DIFF-----")
for k in n:
 print("".join(difflib.unified_diff(o[k].splitlines(keepends=True),n[k].splitlines(keepends=True),fromfile="prior/"+k,tofile="candidate/"+k)),end="")
