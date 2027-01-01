#!/usr/bin/env python3
"""Continue the exact 590 analytic proof from an actually accepted V3 prefix."""
import concurrent.futures
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import sys
import time

D=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("realjoint",D/"prepare.py")
v=importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)

def load():
    p=json.loads((D/"freeze.json").read_text(encoding="utf-8"))
    v.validate_plan(p)
    after=json.loads((D/"continuation.json").read_text(encoding="utf-8"))
    assert len(after["modules"])==27 and sum(m["count"] for m in after["modules"])==134
    assert [s["id"] for s in after["stages"]]==["SameMinorWeighted","Terminal","FullAnalytic"]
    assert [len(s["modules"]) for s in after["stages"]]==[12,5,10]
    assert [s["terminal_module"] for s in after["stages"]]==["Cubic590WeightedUpper","Cubic590Terminal","Cubic590FullAnalytic"]
    assert [m["module"] for m in after["modules"]]==[n for s in after["stages"] for n in s["modules"]]
    allmods=p["modules"]+after["modules"]
    internal={}
    for m in allmods:
        n=m["module"]
        assert n not in internal
        internal[n]=[i for i in m["imports"] if not i.startswith(("Mathlib.","Init","Lean."))]
        assert all(i in internal and i!=n for i in internal[n])
    def closed(n,seen):
        if n in seen: return
        seen.add(n)
        for i in internal[n]: closed(i,seen)
    scope=set()
    closed("Cubic590FullAnalytic",scope)
    assert set(internal)==scope
    assert after["modules"][-1]["expected_names"]==["Cubic590FullAnalytic.q_upper_even_590"]
    return p,after

def fetch(after):
    src=D/"work/src"
    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
        tasks=[pool.submit(v.get_source,m,src) for m in after["modules"]]
        for t in concurrent.futures.as_completed(tasks): t.result()
    print("LOCAL_CONTINUATION_SOURCES=27 AUDIT_COMMANDS=134",flush=True)

def check_row(m,row):
    n=m["module"]
    assert n==row["module"] and row["accepted"] and v.gate(row)
    out=D/"logs"/(n+".actual.log")
    source=D/"work/src"/(n+".lean")
    obj=D/"work/compiled"/(n+".olean")
    raw=out.read_bytes()
    commands=v.exact_source(m,source.read_bytes())
    assert hashlib.sha256(raw).hexdigest()==row["raw_sha256"]
    assert obj.is_file() and obj.stat().st_size==row["olean_bytes"]
    result=v.assess(raw,commands,m["expected_names"])
    assert all(row[k]==w for k,w in result.items())

def replay(p,after):
    source,obj,logs=D/"work/src",D/"work/compiled",D/"logs"
    mods=p["modules"]+after["modules"]
    rows=json.loads((logs/"module-status.json").read_text(encoding="utf-8"))
    status=logs/"all-49-module-status.json"
    if status.exists():
        rows=json.loads(status.read_text(encoding="utf-8"))
    assert 22<=len(rows)<=49 and sum(r["audit_lines"] for r in rows[:22])==634
    for m,row in zip(mods,rows,strict=False): check_row(m,row)
    assert rows[21]["module"]=="Cubic590RealJoint" and rows[21]["audit_names"]==p["modules"][-1]["expected_names"]
    print(f"VERIFIED_EXISTING_PREFIX={len(rows)} AUDITS={sum(r['audit_lines'] for r in rows)}",flush=True)
    env=os.environ.copy()
    lake_paths=env.get("LEAN_PATH","")
    assert lake_paths
    env["LEAN_PATH"]=os.pathsep.join([str(obj)]+[os.path.abspath(x) for x in lake_paths.split(os.pathsep) if x])
    mby={m["module"]:m for m in mods}
    for s in after["stages"]:
        stop=time.monotonic()+s["budget_s"]
        for n in s["modules"]:
            if any(r["module"]==n for r in rows): continue
            m=mby[n]
            passed={r["module"] for r in rows}
            assert all(i not in mby or i in passed for i in m["imports"])
            bound=min(m["max_s"],stop-time.monotonic())
            if bound<=0: raise SystemExit(f"CONTINUATION_STOPPED_AT={n} REASON=budget")
            row=v.run_one(m,source,obj,logs,env,bound)
            row["stage"]=s["id"]
            print(json.dumps({k:x for k,x in row.items() if k!="audit_names"}),flush=True)
            saved=rows+[row]
            (logs/"continuation-attempt-status.json").write_text(json.dumps(saved,indent=2)+"\n",encoding="utf-8")
            if not row["accepted"]:
                print((logs/(n+".actual.log")).read_text(encoding="utf-8",errors="replace"),end="",flush=True)
                raise SystemExit(f"CONTINUATION_STOPPED_AT={n} REASON=actual-Lean-or-audit-gate")
            rows.append(row)
            status.write_text(json.dumps(rows,indent=2)+"\n",encoding="utf-8")
        print("ACTUAL_LOCAL_CONTINUATION_STAGE="+s["id"],flush=True)
    assert len(rows)==49 and sum(r["audit_lines"] for r in rows)==768
    assert [r["module"] for r in rows]==[m["module"] for m in mods]
    assert rows[-1]["audit_names"]==["Cubic590FullAnalytic.q_upper_even_590"]
    for m,row in zip(mods,rows,strict=True): check_row(m,row)
    print("ACTUAL_CLOSED_LEAN_590=1 TARGET=Cubic590FullAnalytic.q_upper_even_590 MODULES=49 STANDARD_AUDITS=768; finite/official unchanged",flush=True)

if __name__=="__main__":
    p,a=load()
    if sys.argv[1:]==["sources"]: fetch(a)
    elif sys.argv[1:]==["run"]: replay(p,a)
    else: assert sys.argv[1:]==["validate"]
