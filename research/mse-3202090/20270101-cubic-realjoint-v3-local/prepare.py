#!/usr/bin/env python3
"""Exact RealJoint V3 replay with pinned dependency, source, build and axiom gates."""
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
STAGES = ["PureNormalizationDependencies","Normalization","ActualJoint"]
TERMINAL = "Cubic590RealJoint.actual_joint_product"
CMD = re.compile(r"(?m)^[ \t]*#print[ \t]+axioms[ \t]+([^\s]+)[ \t]*$")
AUDIT = re.compile(r"(?m)^'([^\r\n]+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms[.]?)[ \t]*$")
IMPORT = re.compile(r"(?m)^import ([A-Za-z0-9_.]+)$")

def ishex(x,n):
    return re.fullmatch(f"[0-9a-f]{{{n}}}",x) is not None

def validate_plan(p):
    assert p["repo"] == REPO and p["branch"] == "ci/deeper-mathlib-20261230"
    assert p["parent"] == "171508dd5fda558bf65af3bd87fde343f576c505"
    assert p["job"] == "cubic_590_realjoint_v3"
    assert (p["tier"],p["resource_class"],p["credits_per_minute"]) == ("Free","large",20)
    assert (p["max_job_wall_s"],p["max_credits"],p["outer_runner_s"],p["kill_grace_s"],p["cancel_at_s"]) == (330,110,275,2,310)
    assert p["lean_version"] == "4.33.1" and ishex(p["lean_release_sha256"],64)
    assert all(ishex(p[key],40) for key in ("lean","fc","mathlib","plausible"))
    assert (p["lean"],p["fc"],p["mathlib"],p["plausible"]) == ("819816b2e0a3bf405af45ae5c7af2491d8f5bee6","9097e2f90e66d2f6244209cb1c07f7120d17ec53","0df444a360eaa60ab8c11dca51a86af692955474","b7eb3304aeae834b12dda98993a37f6a41f6f0bb")
    assert p["target"] == TERMINAL and set(p["allowed_axioms"]) == AXIOMS
    assert [s["id"] for s in p["stages"]] == STAGES
    assert [s["budget_s"] for s in p["stages"]] == [52,70,155]
    assert [len(s["modules"]) for s in p["stages"]] == [10,6,6]
    targets = [None,"Cubic590NormalizedBudget","Cubic590RealJoint"]
    assert [s["terminal_module"] for s in p["stages"]] == targets
    assert all(s["terminal_module"] == s["modules"][-1] for s in p["stages"][1:])
    assert [m["module"] for m in p["modules"]] == [n for s in p["stages"] for n in s["modules"]]
    assert len(p["modules"]) == 22 and sum(m["count"] for m in p["modules"]) == 634
    assert p["expected_standard_audit_count"] == 634
    assert p["modules"][-1]["expected_names"] == ["Cubic590RealJoint.tau_norm","Cubic590RealJoint.point_joint_factor","Cubic590RealJoint.exact_selected_coordinate","Cubic590RealJoint.actual_joint_product"] and p["modules"][-1]["count"] == 4
    assert p["modules"][-1]["sha256"] == "ba271c6d66b531e602508d5125ecfb481daf3b30730d1c4fdd7884d2269d566e"
    assert p["modules"][-1]["source"] == {"ref":"9e8765331d065793c842d9aa1fb84757855f5175","path":"research/mse-3202090/20261231-cubic-590-realjoint-v3-checkpoint/Cubic590RealJoint.V3.lean.txt"}
    from collections import Counter
    assert dict(Counter(m["evidence"] for m in p["modules"])) == p["stage_counts"] == {"accepted_B1_rebuild":11,"accepted_645_shared_rebuild":5,"local_body_passed_split_unrun":4,"accepted_764_normalization_rebuild":1,"new_exact_v3":1}
    inherited = {m["module"]:m for m in p["modules"]}
    repaired=inherited["Cubic590NormalizedBudget"]
    assert repaired["sha256"] == "68c92055d4c61266e6b1b3ffd48dfaafe89b52fd5c5a37841fc8791e725e9f9c"
    assert repaired["source"] == {"ref":"0ef56b5997c476518c49a994956fdb0f59ae8d31","path":"research/mse-3202090/20261231-cubic-590-normalization-v4-circleci-764/accepted-source/Cubic590NormalizedBudget.V4.lean.txt"}
    assert repaired["evidence"] == "accepted_764_normalization_rebuild" and repaired["count"]==7
    assert inherited["Cubic590TangentPotential"]["sha256"] == "e9f41b5a905d26bede4149d9c86d3835f6e28f4bbe093c5a1f49d396438f9ab6"
    seen, pure, external, internal = set(),set(),[],{}
    for m in p["modules"]:
        n,src=m["module"],m["source"]
        assert n not in seen and re.fullmatch(r"[A-Za-z0-9_]+",n), n
        assert ishex(m["sha256"],64) and 1 <= m["count"] <= 479
        assert len(m["expected_names"]) == len(set(m["expected_names"])) <= m["count"]
        assert set(src) == {"ref","path"} and ishex(src["ref"],40)
        assert all(seg not in ("",".","..") for seg in src["path"].split("/"))
        assert 0 < m["max_s"] <= (135 if n=="CubicVerifiedRoots" else 38)
        if n=="CubicVerifiedRoots":
            assert src=={"ref":"ab3d872f3b7cd544334dac17505f263f185b9afa","path":"ci/deeper-645-geometry-first-20261231/CubicVerifiedRoots.EXACT.lean.txt"}
            assert m["sha256"] == "1d99b86bf6301ec54966de1c09c4b15c691f72a422d457cdb27e3bb37a379778"
        else:
            assert src["path"].startswith("research/mse-3202090/")
        is_pure = True
        internal[n]=[]
        for dep in m["imports"]:
            if dep.startswith("Mathlib."):
                if dep not in external:
                    external.append(dep)
                is_pure = False
            elif dep=="Init" or dep.startswith(("Init.","Lean.")):
                continue
            else:
                assert dep in seen, (n,dep)
                internal[n].append(dep)
                is_pure &= dep in pure
        if is_pure:
            pure.add(n)
        seen.add(n)
    assert external==p["cache_imports"] and len(external)==5
    from functools import lru_cache
    @lru_cache(None)
    def closure(n):
        return {n}.union(*(closure(dep) for dep in internal[n]))
    pure_start=set(p["stages"][0]["modules"])
    assert pure_start == pure & closure(targets[1])
    assert "CubicVerifiedRoots" not in closure(targets[1])
    assert "CubicVerifiedRoots" in set(p["stages"][2]["modules"])
    compiled,needed=pure_start.copy(),set()
    for stage in p["stages"][1:]:
        needed |= closure(stage["terminal_module"])
        assert set(stage["modules"]) == needed-compiled, stage["id"]
        compiled |= set(stage["modules"])
    assert compiled==seen==closure("Cubic590RealJoint")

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
    url=f"https://raw.githubusercontent.com/{REPO}/{s['ref']}/{quote(s['path'],safe='/._-')}"
    with urllib.request.urlopen(url,timeout=9) as r:
        assert r.geturl() == url, "source redirect"
        data=r.read(500001)
    if m["module"]=="CubicVerifiedRoots":
        assert len(data)==399231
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
    print(f"FROZEN_SOURCE_COUNT={len(p['modules'])} AUDIT_COMMAND_COUNT={p['expected_standard_audit_count']}",flush=True)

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
        print("C_PURE_NORMALIZATION_DEPS=1; ten Init prerequisites accepted, no aggregate or Mathlib yet",flush=True)
    else:
        assert [r["module"] for r in rows] == [m["module"] for m in p["modules"]]
        assert len(rows)==22 and all(r["accepted"] and gate(r) for r in rows)
        assert all((o/(r["module"]+".olean")).is_file() and
                   (o/(r["module"]+".olean")).stat().st_size == r["olean_bytes"] for r in rows)
        assert sum(r["audit_lines"] for r in rows)==634
        assert rows[-1]["audit_names"]==p["modules"][-1]["expected_names"]
        print(f"ACTUAL_REALJOINT_V3=1 TARGET={TERMINAL} MODULES=22 STANDARD_AUDITS=634; no closed 590 analytic, finite, H1, or official-stock claim",flush=True)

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
