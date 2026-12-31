#!/usr/bin/env python3
"""Hydrate only pinned, public source bytes; no retry, no job trigger."""
import concurrent.futures
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import quote
import urllib.request

root = Path(__file__).resolve().parent
pin = json.loads((root / "freeze.json").read_text(encoding="utf-8"))
repo = "science-prince/ai-math-research-2026"
assert pin["repository"] == repo
release = "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"
assert pin["branch"] == "ci/deeper-mathlib-20261230"

def digest(b, h, label):
    found = hashlib.sha256(b).hexdigest()
    if found != h:
        raise ValueError(f"{label}: expected {h}, got {found}")
    return found

def fetch(label, meta, dest):
    ref, path = meta["ref"], meta["path"]
    assert re.fullmatch(r"[0-9a-f]{40}", ref), ref
    assert not path.startswith("/") and all(p not in ("", ".", "..") for p in path.split("/")), path
    assert path.startswith(("research/mse-3202090/", "ci/deeper-mathlib-20261230/")), path
    url = f"https://raw.githubusercontent.com/{repo}/{ref}/{quote(path, safe='/._-')}"
    with urllib.request.urlopen(url, timeout=25) as r:
        assert r.geturl() == url, "unexpected public-source redirect"
        b = r.read(1_500_001)
    assert len(b) <= 1_500_000, (label, "frozen source larger than expected")
    print(f"{label} SHA256={digest(b, meta['sha256'], label)} BYTES={len(b)}", flush=True)
    dest.write_bytes(b)
    return b

def hydrate(w):
    s = w/"src"
    s.mkdir(exist_ok=False)
    man = json.loads(fetch("StageManifest", pin["candidate_manifest"], w/"stage-manifest.json"))
    front = pin["initial_module_order"]
    mods, order = man["modules"], man["order"]
    assert order[:len(front)] == front
    assert order[-1] == "Cubic645FullAnalytic" and man["target"] == pin["candidate_target"]
    assert man["lean"] == {"version":pin["lean_version"], "sha":pin["lean"]}
    assert man["dependencies"] == {k:pin[p] for k,p in
        [("formal_conjectures","fc"),("mathlib","mathlib"),("plausible","plausible")]}
    assert mods["CubicVerifiedRoots"]["sha256"] == pin["aggregate_sha256"]
    assert mods["CubicVerifiedRoots"]["archive_checkout"] == pin["archive_checkout"]
    assert all(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", n) for n in order)
    assert set(order) == set(mods) and len(order) == len(set(order)) == 31
    already = set()
    for n in order:
        for need in mods[n]["imports"]:
            if not re.match(r"^(Init|Lean|Mathlib)(\.|$)", need) and need not in already:
                raise ValueError(f"out of order: {n} needs {need}")
        already.add(n)

    needs = [
        ("ReplayModules", pin["module_replay"], w/"replay_modules.py"),
        ("Composer", pin["composer"], w/"compose_shared.py"),
        ("OriginalRoot", pin["original"], w/"OriginalRoot.lean"),
    ]
    for n in order:
        if n == "CubicVerifiedRoots":
            continue
        m = mods[n]
        if "file" in m:
            meta = {"ref":pin["candidate_ref"], "path":pin["candidate_dir"]+"/"+m["file"],
                    "sha256":m["sha256"]}
        else:
            meta = m
        needs.append((n, meta, s/(n+".lean")))
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        fs = [pool.submit(fetch, *need) for need in needs]
        try:
            for f in concurrent.futures.as_completed(fs):
                f.result()
        except BaseException:
            for f in fs:
                f.cancel()
            raise

def pins(fc, actual=False):
    manifest = json.loads((fc/"lake-manifest.json").read_text(encoding="utf-8"))
    p = {r["name"]:r for r in manifest["packages"]}
    assert p["mathlib"]["rev"] == pin["mathlib"] and p["plausible"]["rev"] == pin["plausible"]
    if actual:
        for n,row in p.items():
            checkout = fc/".lake"/"packages"/n
            h = subprocess.check_output(["git","-C",str(checkout),"rev-parse","HEAD"],text=True).strip()
            assert h == row["rev"], (n, h, row["rev"])
            print(f"PACKAGE {n} {h}",flush=True)

op,*args = sys.argv[1:]
if op == "sources" and len(args)==1:
    hydrate(Path(args[0]))
elif op=="value" and len(args)==1:
    v=pin[args[0]]
    assert not isinstance(v,(dict,list)),op
    print(v)
elif op=="pins" and len(args) in (1,2):
    pins(Path(args[0]), len(args)==2 and args[1]=="actual")
else:
    raise ValueError("bad runner subcommand")
