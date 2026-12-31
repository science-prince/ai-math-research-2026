#!/usr/bin/env python3
"""Exact public source pinning and stop-first Lean verification; no CI trigger."""
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from urllib.parse import quote
import urllib.request

ROOT = Path(__file__).resolve().parent
REPO = "science-prince/ai-math-research-2026"
ORDER = [
  "ConcreteTaylor",
  "ConcreteLogEndpoint",
  "Cubic645EndpointNumerics",
  "Cubic645SymbolicTaylor",
  "Cubic645RealScalars",
  "Cubic645SymbolicTangent",
  "Cubic645Barycentric",
  "Cubic645PortablePotential",
  "Cubic645TangentPotential",
  "Cubic645TailScalingAlgebra",
  "Cubic645ErrorScale",
  "Cubic645Geometry"
]
COUNTS = [7,4,25,2,14,1,5,3,3,4,4,1]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AUDIT = re.compile(r"(?m)^'([A-Za-z0-9_.]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms[.]?)[ \t]*$")
TARGETS = ["Cubic645TangentPotential.potential_at_index","Cubic645ErrorScale.uniform_error_term","Cubic645Geometry.exact_parameter_geometry"]
INITS = {"Init"}

def load_pin(path):
    p = json.loads(path.read_text(encoding="utf-8"))
    assert p["repository"] == REPO and p["branch"] == "ci/deeper-mathlib-20261230"
    assert p["plan"] == "Free" and p["resource_class"] == "large" and p["job"] == "cubic_645_stage_a"
    assert (p["max_wall_s"], p["max_credits"], p["outer_runner_s"], p["kill_grace_s"]) == (240, 80, 205, 2)
    assert 0 < p["compile_budget_s"] <= 98 and p["targets"] == TARGETS
    assert set(p["allowed_axioms"]) == AXIOMS
    for k in ("parent","lean","fc","mathlib","plausible"):
        assert re.fullmatch(r"[0-9a-f]{40}", p[k]), k
    assert re.fullmatch(r"[0-9a-f]{64}", p["lean_release_sha256"])
    assert [m["module"] for m in p["modules"]] == ORDER
    assert [len(m["audits"]) for m in p["modules"]] == COUNTS
    new = [m for m in p["modules"] if m["status"] == "candidate_unrun"]
    assert [m["module"] for m in new] == [ORDER[8],ORDER[10],ORDER[11]]
    assert all(n in m["audits"] for n,m in zip(TARGETS,new))
    seen, cache = set(), []
    for m in p["modules"]:
        assert len(m["audits"]) == len(set(m["audits"]))
        assert 0 < m["max_seconds"] <= 36
        assert re.fullmatch(r"[0-9a-f]{40}", m["ref"]) and re.fullmatch(r"[0-9a-f]{64}", m["sha256"])
        assert m["path"].startswith("research/mse-3202090/")
        assert all(s not in ("", ".", "..") for s in m["path"].split("/"))
        for dep in m["imports"]:
            if dep.startswith("Mathlib."):
                if dep not in cache:
                    cache.append(dep)
            else:
                assert dep in INITS | seen, (m["module"],dep)
        seen.add(m["module"])
    assert cache == p["cache_imports"]
    return p

def exact_source(data, m):
    got = hashlib.sha256(data).hexdigest()
    assert got == m["sha256"], (m["module"], got, m["sha256"])
    txt = data.decode("utf-8")
    assert re.findall(r"(?m)^import ([A-Za-z0-9_.]+)$", txt) == m["imports"], m["module"]
    ns, names = "", []
    for l in txt.splitlines():
        if l.startswith("namespace "):
            ns = l.removeprefix("namespace ")
        elif l.startswith("#print axioms "):
            names.append(ns+"."+l.removeprefix("#print axioms "))
    assert names == m["audits"], (m["module"], names)
    return got

def fetch(m,s):
    url = f"https://raw.githubusercontent.com/{REPO}/{m['ref']}/{quote(m['path'], safe='/._-')}"
    with urllib.request.urlopen(url, timeout=9) as rr:
        assert rr.geturl() == url, "unexpected source redirect"
        data = rr.read(120001)
    assert len(data) <= 120000
    got = exact_source(data,m)
    (s/(m["module"]+".lean")).write_bytes(data)
    print(f"{m['module']} SHA256={got} BYTES={len(data)}",flush=True)

def sources(p,w):
    s=w/"src"
    s.mkdir(exist_ok=False)
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as executor:
        fs=[executor.submit(fetch,m,s) for m in p["modules"]]
        try:
            for future in concurrent.futures.as_completed(fs):
                future.result()
        except BaseException:
            for future in fs:
                future.cancel()
            raise

def pins(p, fc, actual=False):
    manifest = json.loads((fc/"lake-manifest.json").read_text(encoding="utf-8"))
    packages = {r["name"]:r["rev"] for r in manifest["packages"]}
    assert packages["mathlib"] == p["mathlib"] and packages["plausible"] == p["plausible"]
    if actual:
        for name,rev in packages.items():
            loc = fc/".lake"/"packages"/name
            git = subprocess.check_output(["git","-C",str(loc),"rev-parse","HEAD"],text=True).strip()
            assert rev == git, (name,rev,git)
            print(f"PACKAGE {name} {git}",flush=True)

def assess(raw, expected):
    txt=raw.decode("utf-8", errors="replace")
    rows=AUDIT.findall(txt)
    names=[n for n,_ in rows]
    axioms={a.strip() for _,xs in rows for a in xs.split(",") if a.strip()}
    return dict(audit_lines=len(rows), missing=sorted(set(expected)-set(names)),
           unexpected=sorted(set(names)-set(expected)), duplicate=(len(set(names)) != len(names)),
           extra_axioms=sorted(axioms-AXIOMS),
           emitted_error=bool(re.search(r"\berror:|\bdeclaration uses ['\x60]sorry",txt)))

def replay(p, w, logs):
    s=(w/"src").resolve()
    objs=w/"compiled"
    objs.mkdir()
    env=os.environ.copy()
    env["LEAN_PATH"]=os.pathsep.join([str(objs.resolve())] +
        [os.path.abspath(d) for d in env.get("LEAN_PATH","").split(os.pathsep) if d])
    env["LC_ALL"]="C.UTF-8"
    for m in p["modules"]:
        exact_source((s/(m["module"]+".lean")).read_bytes(),m)
    stop=time.monotonic()+p["compile_budget_s"]
    verdict=[]
    for m in p["modules"]:
        n=m["module"]
        start=time.monotonic()
        bound=min(m["max_seconds"],stop-start)
        if bound<=0:
            raise SystemExit(f"COMPILE_TOTAL_TIMEOUT before {n}; module not started")
        out=logs/(n+".actual.log")
        obj=objs/(n+".olean")
        print(f"START_LEAN_MODULE={n} TIME_CAP={bound:.3f}s",flush=True)
        with out.open("xb") as fh:
            try:
                code=subprocess.run(["lean","--threads=1","-o",str(obj),n+".lean"],
                    cwd=s,env=env,stdin=subprocess.DEVNULL,stdout=fh,stderr=subprocess.STDOUT,
                    timeout=bound).returncode
            except subprocess.TimeoutExpired:
                code=124
        verdict_row=dict(module=n, exit=code, seconds=round(time.monotonic()-start,6),
                         **assess(out.read_bytes(),m["audits"]))
        verdict_row["accepted"]=(code==0 and obj.is_file() and
            verdict_row["audit_lines"]==len(m["audits"]) and not any(verdict_row[k] for k in
            ("missing","unexpected","duplicate","extra_axioms","emitted_error")))
        verdict.append(verdict_row)
        (logs/"module-status.json").write_text(json.dumps(verdict,indent=2)+"\n",encoding="utf-8")
        print(json.dumps(verdict_row),flush=True)
        if not verdict_row["accepted"]:
            print(out.read_text(encoding="utf-8",errors="replace"),end="",flush=True)
            raise SystemExit(f"STOPPED_AT={n}; no subsequent module started")
    print("STAGE_A_THREE_INTERFACES_ACCEPTED=1; B–D not run; no cutoff, finite range or official stock claim.",flush=True)

def main():
    p=load_pin(ROOT/"freeze.json")
    op,*a=sys.argv[1:]
    if op=="sources" and len(a)==1:
        sources(p,Path(a[0]))
    elif op=="value" and len(a)==1 and not isinstance(p[a[0]],(dict,list)):
        print(p[a[0]])
    elif op=="cache-args" and not a:
        print("\n".join(p["cache_imports"]))
    elif op=="pins" and len(a) in (1,2):
        pins(p,Path(a[0]),len(a)==2 and a[1]=="actual")
    elif op=="replay" and len(a)==2:
        replay(p,Path(a[0]).resolve(),Path(a[1]).resolve())
    else:
        raise ValueError("unsupported command")

if __name__ == "__main__":
    main()
