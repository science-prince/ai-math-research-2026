#!/usr/bin/env python3
import concurrent.futures
import hashlib
import json
import pathlib
import re
import sys
import urllib.request

root = pathlib.Path(__file__).resolve().parent
manifest = json.loads((root / "freeze.json").read_text())
allowed = {"propext", "Classical.choice", "Quot.sound"}

def exact(b, digest, label):
    actual = hashlib.sha256(b).hexdigest()
    if actual != digest:
        raise ValueError(f"{label}: expected {digest}, got {actual}")
    return actual

def get(name, record, out):
    url = "https://raw.githubusercontent.com/{}/{}/{}".format(
        manifest["repository"], record["ref"], record["path"])
    with urllib.request.urlopen(url, timeout=35) as r:
        b = r.read(2_000_001)
    if len(b) > 2_000_000:
        raise ValueError(f"{name}: unexpectedly large frozen input")
    old = exact(b, record["sha256"], name)
    patch = record.get("patch")
    if patch is not None:
        a = patch["before"].encode()
        if b.count(a) != 1:
            raise ValueError(f"{name}: replacement is not at one exact site")
        b = b.replace(a, patch["after"].encode())
        exact(b, patch["effective_sha256"], name + " patched")
    out.write_bytes(b)
    print(f"{name} ORIGINAL_SHA={old} EFFECTIVE_SHA={hashlib.sha256(b).hexdigest()} BYTES={len(b)}", flush=True)

def source_batch(out):
    src = out / "src"
    src.mkdir(parents=True, exist_ok=True)
    items = [
        (n, row, src / (n + ".lean"))
        for n, row in manifest["sources"].items()
    ] + [
        ("Composer", manifest["composer"], out / "compose_shared.py"),
        ("OriginalRoot", manifest["original"], out / "OriginalRoot.lean"),
    ]
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        tasks = [pool.submit(get, *item) for item in items]
        try:
            for task in concurrent.futures.as_completed(tasks):
                task.result()
        except BaseException:
            for task in tasks:
                task.cancel()
            raise

def pins(fc, check_actual=False):
    rows = json.loads((fc / "lake-manifest.json").read_text())["packages"]
    by_name = {row["name"]: row for row in rows}
    for n in ("mathlib", "plausible"):
        if by_name[n]["rev"] != manifest[n]:
            raise ValueError(f"{n} manifest pin differs")
    if check_actual:
        import subprocess
        for row in rows:
            n = row["name"]
            path = fc / ".lake" / "packages" / n
            actual = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
            if actual != row["rev"]:
                raise ValueError(f"{n}: wrong checkout {actual}, expected {row['rev']}")
            print(f"PACKAGE {n} {actual}")

def audit(name, path, expected):
    s = path.read_text()
    hits = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", s)
    free = s.count("does not depend on any axioms")
    extra = {a.strip() for hit in hits for a in hit.split(",") if a.strip()} - allowed
    if "sorryAx" in s or "uses 'sorry'" in s or re.search(r"\berror(\(|:)", s):
        raise ValueError(f"{name}: Lean reported a forbidden axiom or diagnostic")
    count = len(hits) + free
    print(f"{name} AXIOM_AUDITS={count} NO_AXIOMS={free} EXTRA_AXIOMS={sorted(extra)}")
    if extra or (count != expected and not (name == "CubicVerifiedRoots" and count >= expected)):
        raise ValueError(f"{name}: forbidden axioms or unexpected audit count")
    required = {
        "Cubic750YoungProduct": [
            "Cubic750YoungProduct.pointwise", "Cubic750YoungProduct.weighted_second",
            "Cubic750YoungProduct.exp_endpoint", "Cubic750YoungProduct.product_discount"],
        "Cubic750RealMoments": [
            "Cubic750RealMoments.column_moments", "Cubic750RealMoments.row_moments"],
        "CubicPlain750Endpoint": [
            "CubicPlain840Geometry.first_cost750", "CubicPlain840SameMinorGlue.argument_debt750",
            "CubicPlain840RootScales.actual_root_parameter750",
            "CubicPlain840Terminal.terminal_contradiction750"],
    }
    for theorem in required.get(name, []):
        if not re.search("'" + re.escape(theorem) + "' (?:depends on axioms:|does not depend on any axioms)", s):
            raise ValueError(f"{theorem}: named audit was not observed")


op, *args = sys.argv[1:]
if op == "sources":
    source_batch(pathlib.Path(args[0]))
elif op == "value":
    print(manifest[args[0]])
elif op == "stage-list":
    for r in manifest["stages"]:
        print(r["name"], r["audits"], r["limit"], r["mode"])
elif op == "pins":
    pins(pathlib.Path(args[0]), len(args) > 1 and args[1] == "actual")
elif op == "audit":
    audit(args[0], pathlib.Path(args[1]), int(args[2]))
else:
    raise ValueError("bad runner subcommand")
