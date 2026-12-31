#!/usr/bin/env python3
"""One prospective B-D trial, with exact source, build and axiom gates."""
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import urllib.request
from urllib.parse import quote

if not __debug__:
    raise RuntimeError("audit gate requires Python assertions enabled")

ROOT = Path(__file__).resolve().parent
REPO = "science-prince/ai-math-research-2026"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
STAGES = ["PureRealJointDeps","RealJoint","Growth","WeightedUpper","GeometryBudget","Terminal","RootScales","Gamma","FullAnalytic"]
TERMINAL = "Cubic645FullAnalytic.q_upper_even_645"
CMD = re.compile(r"(?m)^[ \t]*#print[ \t]+axioms[ \t]+([^\s]+)[ \t]*$")
AUDIT = re.compile(r"(?m)^'([^\r\n]+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms[.]?)[ \t]*$")
IMPORT = re.compile(r"(?m)^import ([A-Za-z0-9_.]+)$")

def ishex(x,n):
    return re.fullmatch(f"[0-9a-f]{{{n}}}",x) is not None

def validate_plan(p):
    assert p["repo"] == REPO
    assert p["branch"] == "ci/deeper-mathlib-20261230"
    assert p["parent"] == "0d501f6a4f7ca319d3975b870ef57841fd893897"
    assert p["job"] == "cubic_645_post753_lazy"
    assert (p["tier"],p["resource_class"],p["credits_per_minute"]) == ("Free","large",20)
    assert (p["max_job_wall_s"],p["max_credits"],p["outer_runner_s"],p["kill_grace_s"],p["cancel_at_s"]) == (480,160,443,2,460)
    assert p["lean_version"] == "4.33.1" and ishex(p["lean_release_sha256"],64)
    assert all(ishex(p[k],40) for k in ["lean","fc","mathlib","plausible"])
    assert p["target"] == TERMINAL and set(p["allowed_axioms"]) == AXIOMS
    assert [s["id"] for s in p["stages"]] == STAGES
    assert [s["budget_s"] for s in p["stages"]] == [140,76,58,80,54,49,61,68,52]
    assert [len(s["modules"]) for s in p["stages"]] == [11,8,3,6,2,2,3,3,3]
    assert [s["terminal_module"] for s in p["stages"]] == [None]+["Cubic645"+s for s in STAGES[1:]]
    assert all(s["terminal_module"] == s["modules"][-1] for s in p["stages"][1:])
    assert [m["module"] for m in p["modules"]] == [n for s in p["stages"] for n in s["modules"]]
    assert len(p["modules"]) == 41 and sum(m["count"] for m in p["modules"]) == 707
    assert p["modules"][-1]["expected_names"] == [TERMINAL] and p["modules"][-1]["count"] == 1
    assert sum("staged" in m["source"] for m in p["modules"]) == 1
    assert sum(m["previous_evidence"]=="independently_accepted_at_753_exact_rebuild_required" for m in p["modules"])==33
    allowed_changes={
      "Cubic645RealJoint":("c688605b46960110c58ad510b4f05af72ab2be95bc213f1c9f9cf996aa05b366",
                          "56260011fe6f3cbb42ebf263c2938f68e7dd0a1e430abb8fe2c51cf6acde7b6b"),
      "Cubic645FullAnalytic":("a54df28db08224e58970c74e5c1d383a94fa545e6aad57afd643c9c99a608623",
                             "4ece86b8c43f25ddf468ae6d63e1caf52c034507af3ca7fdf6522198542eff03")
    }
    assert [(r["module"],r["baseline"],r["revision"],r["proof_statements_changed"]) for r in p["patches"]] == [
      (n,h0,h1,False) for n,(h0,h1) in allowed_changes.items()]
    seen, pure, external = set(), set(), []
    internal={}
    for m in p["modules"]:
        n,src=m["module"],m["source"]
        assert n not in seen and re.fullmatch("[A-Za-z0-9_]+",n), n
        assert ishex(m["sha256"],64) and 1 <= m["count"] <= 479
        assert len(m["expected_names"]) == len(set(m["expected_names"]))
        assert 0 < m["max_s"] <= (135 if n=="CubicVerifiedRoots" else 38)
        if n in allowed_changes:
            assert (m["baseline_sha256"],m["sha256"]) == allowed_changes[n]
            assert src["ref"] == "4aa776d4ec4b1ddea7ae6088394887bd2b589f12"
        else:
            assert "baseline_sha256" not in m
        if "staged" in src:
            assert n == "CubicVerifiedRoots" and src["staged"] == "CubicVerifiedRoots.EXACT.lean.txt"
            assert m["sha256"] == "1d99b86bf6301ec54966de1c09c4b15c691f72a422d457cdb27e3bb37a379778"
            assert src["assembled_provenance"]["expected_aggregate_sha256"] == m["sha256"]
        else:
            assert ishex(src["ref"],40) and src["path"].startswith("research/mse-3202090/")
            assert all(k not in ("",".","..") for k in src["path"].split("/"))
        core_or_pure = True
        internal[n]=[]
        for dep in m["imports"]:
            if dep.startswith("Mathlib."):
                if dep not in external:
                    external.append(dep)
                core_or_pure = False
            elif dep=="Init" or dep.startswith(("Init.","Lean.")):
                continue
            else:
                assert dep in seen, (n,dep)
                internal[n].append(dep)
                core_or_pure &= dep in pure
        if core_or_pure:
            pure.add(n)
        seen.add(n)
    assert len(pure)==22 and external==p["cache_imports"] and len(external)==6
    def closure(n):
        done={n}
        for ancestor in internal[n]:
            done |= closure(ancestor)
        return done
    first=set(p["stages"][0]["modules"])
    assert first == pure & closure("Cubic645RealJoint")
    compiled, needed = first.copy(), set()
    for stage in p["stages"][1:]:
        needed |= closure(stage["terminal_module"])
        assert set(stage["modules"]) == needed-compiled, stage["id"]
        compiled |= set(stage["modules"])
    assert compiled==seen and len(seen)==len(closure("Cubic645FullAnalytic"))

def exact_source(m,data):
    got = hashlib.sha256(data).hexdigest()
    assert got == m["sha256"], (m["module"],got,m["sha256"])
    src = data.decode("utf-8")
    assert IMPORT.findall(src) == m["imports"], (m["module"],"import mismatch")
    names=CMD.findall(src)
    assert len(names) == m["count"], (m["module"],"source audit count",len(names))
    return names

def get_source(m,dst):
    s=m["source"]
    if "staged" in s:
        data=(ROOT/s["staged"]).read_bytes()
    else:
        url=f"https://raw.githubusercontent.com/{REPO}/{s['ref']}/{quote(s['path'],safe='/._-')}"
        with urllib.request.urlopen(url,timeout=9) as r:
            assert r.geturl() == url, "source redirect"
            data=r.read(500001)
    assert len(data) <= 500000
    names=exact_source(m,data)
    (dst/(m["module"]+".lean")).write_bytes(data)
    print(f"FROZEN_SOURCE {m['module']} {m['sha256']} BYTES={len(data)} AUDIT_COMMANDS={len(names)}",flush=True)

def sources(p,w):
    s=w/"src"
    s.mkdir()
    w.joinpath("compiled").mkdir()
    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
        futures=[pool.submit(get_source,m,s) for m in p["modules"]]
        try:
            for future in concurrent.futures.as_completed(futures):
                future.result()
        except BaseException:
            for future in futures:
                future.cancel()
            raise
    print("FROZEN_SOURCE_COUNT=41 AUDIT_COMMAND_COUNT=707",flush=True)

def pins(p,fc,installed=False):
    manifest=json.loads((fc/"lake-manifest.json").read_text(encoding="utf-8"))
    packages={r["name"]:r["rev"] for r in manifest["packages"]}
    assert packages["mathlib"] == p["mathlib"] and packages["plausible"] == p["plausible"]
    if installed:
        for name,rev in packages.items():
            loc=fc/".lake"/"packages"/name
            got=subprocess.check_output(["git","-C",str(loc),"rev-parse","HEAD"],text=True).strip()
            assert got==rev,(name,rev,got)
            print(f"PACKAGE {name} {got}",flush=True)

def assess(raw,commands,required):
    t=raw.decode("utf-8",errors="strict")
    rows=AUDIT.findall(t)
    names=[n for n,_ in rows]
    ax={a.strip() for _,args in rows for a in args.split(",") if a.strip()}
    mismatch=[dict(command=x,observed=y) for x,y in zip(commands,names)
              if y!=x and not y.endswith("."+x)]
    return dict(audit_lines=len(names), audit_names=names,
                missing_named_targets=sorted(set(required)-set(names)),
                command_count_matches=len(names)==len(commands), mismatch=mismatch,
                duplicate=(len(set(names))!=len(names)),extra_axioms=sorted(ax-AXIOMS),
                emitted_error=bool(re.search(r"\berror:|\bdeclaration uses ['\x60]sorry",t)))

def gate(row):
    return bool(row["exit"]==0 and row["olean_bytes"]>0 and row["command_count_matches"] and
      not any(row[k] for k in ["missing_named_targets","mismatch","duplicate","extra_axioms","emitted_error"]))

def run_one(m,s,o,logs,env,bound):
    n=m["module"]
    source=s/(n+".lean")
    cmd=exact_source(m,source.read_bytes())
    out,obj=logs/(n+".actual.log"),o/(n+".olean")
    assert not obj.exists()
    clock=time.monotonic_ns()
    print(f"START_LEAN_MODULE={n} TIME_CAP={bound:.3f}s EXPECTED_AUDITS={len(cmd)}",flush=True)
    did_timeout=False
    with out.open("xb") as fh:
        try:
            rc=subprocess.run(["lean","--threads=1","-o",str(obj),source.name],cwd=s,env=env,
                stdin=subprocess.DEVNULL,stdout=fh,stderr=subprocess.STDOUT,timeout=bound).returncode
        except subprocess.TimeoutExpired:
            rc,did_timeout=124,True
    raw=out.read_bytes()
    row=dict(module=n,exit=rc,timed_out=did_timeout,nanoseconds=time.monotonic_ns()-clock,
        raw_bytes=len(raw),raw_sha256=hashlib.sha256(raw).hexdigest(),
        olean_bytes=obj.stat().st_size if obj.is_file() else 0,
        **assess(raw,cmd,m["expected_names"]))
    row["accepted"]=gate(row)
    return row

def replay(p,w,logs,phase):
    s,o=(w/"src").resolve(),(w/"compiled").resolve()
    env=os.environ.copy()
    lake_paths=env.get("LEAN_PATH","")
    if phase=="pure":
        assert not lake_paths
    else:
        assert lake_paths
    env["LEAN_PATH"]=os.pathsep.join([str(o)]+[os.path.abspath(x) for x in lake_paths.split(os.pathsep) if x])
    rows=[]
    status=logs/"module-status.json"
    if phase=="mathlib":
        rows=json.loads(status.read_text(encoding="utf-8"))
        assert [r["module"] for r in rows] == p["stages"][0]["modules"]
        assert all(r["accepted"] and gate(r) for r in rows)
        assert all((o/(r["module"]+".olean")).is_file() for r in rows)
    ids=p["stages"][:1] if phase=="pure" else p["stages"][1:]
    modules={m["module"]:m for m in p["modules"]}
    for stage in ids:
        deadline=time.monotonic()+stage["budget_s"]
        for n in stage["modules"]:
            m=modules[n]
            accepted_names={r["module"] for r in rows if r["accepted"]}
            for dependency in m["imports"]:
                if dependency in modules:
                    assert dependency in accepted_names and (o/(dependency+".olean")).is_file(), (n,dependency)
            bound=min(m["max_s"],deadline-time.monotonic())
            if bound<=0:
                raise SystemExit(f"STOPPED_AT={n} STAGE={stage['id']} REASON=stage-wall-budget module_not_started=1")
            row=run_one(m,s,o,logs,env,bound)
            row["stage"]=stage["id"]
            rows.append(row)
            status.write_text(json.dumps(rows,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
            # Full names are in module-status.json and raw module logs; console holds compact gate evidence.
            print(json.dumps({k:v for k,v in row.items() if k!="audit_names"},ensure_ascii=False),flush=True)
            if not row["accepted"]:
                print((logs/(n+".actual.log")).read_text(encoding="utf-8",errors="replace"),end="",flush=True)
                raise SystemExit(f"STOPPED_AT={n} STAGE={stage['id']} REASON=real-Lean-or-audit-gate no_following_module=1")
        marker=dict(id=stage["id"],actual_pass=True,modules=stage["modules"],
                    count=sum(len(r["audit_names"]) for r in rows if r["stage"]==stage["id"]))
        print("ACTUAL_STAGE_ACCEPTED "+json.dumps(marker),flush=True)
        (logs/("stage-"+stage["id"]+".json")).write_text(json.dumps(marker)+"\n",encoding="utf-8")
    if phase=="pure":
        print("LAZY_REALJOINT_11_PURE_DEPS_ACCEPTED=1; Mathlib not yet started",flush=True)
    else:
        assert [r["module"] for r in rows] == [m["module"] for m in p["modules"]]
        assert len(rows)==41 and all(r["accepted"] and gate(r) for r in rows)
        assert sum(r["audit_lines"] for r in rows)==707
        assert rows[-1]["audit_names"]==[TERMINAL]
        print(f"ACTUAL_CLOSED_LEAN_645=1 TARGET={TERMINAL} MODULES=41 STANDARD_AUDITS=707; no finite/H1/official-stock claim",flush=True)

def main():
    p=json.loads((ROOT/"freeze.json").read_text(encoding="utf-8"))
    validate_plan(p)
    op,*a=sys.argv[1:]
    if op=="sources" and len(a)==1:
        sources(p,Path(a[0]))
    elif op=="value" and len(a)==1 and not isinstance(p[a[0]],(dict,list)):
        print(p[a[0]])
    elif op=="cache-args" and not a:
        print("\n".join(p["cache_imports"]))
    elif op=="pins" and len(a) in (1,2):
        pins(p,Path(a[0]),len(a)==2 and a[1]=="actual")
    elif op=="replay" and len(a)==3 and a[2] in ("pure","mathlib"):
        replay(p,Path(a[0]).resolve(),Path(a[1]).resolve(),a[2])
    else:
        raise ValueError("unsupported command")

if __name__=="__main__":
    main()
