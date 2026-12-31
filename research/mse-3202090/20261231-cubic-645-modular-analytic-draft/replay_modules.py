#!/usr/bin/env python3
"""Replay already hydrated, checksum-pinned stages. This does not start CI.

Prepare MODULE_DIR/<module-name>.lean according to stage-manifest.json, set
LEAN_PATH with the pinned Mathlib Lake environment, and use a fresh output
directory. No packages are fetched by this script. An outer job timer must
also include setup time; see README.md. Stop completely at the first error.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

def audit(buf):
    txt = buf.decode("utf-8", errors="replace")
    ax = re.findall(r"(?ms)^'([^\r\n]+)' depends on axioms:\s*\[([^\]]*)\]", txt)
    no = re.findall(r"(?m)^'([^\r\n]+)' does not depend on any axioms", txt)
    axioms = {n: sorted(t.strip() for t in a.split(",") if t.strip()) for n, a in ax}
    axioms.update({n: [] for n in no})
    return len(ax)+len(no), axioms

def run():
    p = argparse.ArgumentParser()
    p.add_argument("manifest", type=Path)
    p.add_argument("module_dir", type=Path)
    p.add_argument("run_dir", type=Path)
    p.add_argument("--lean", default="lean")
    p.add_argument("--compile-budget", type=int, default=390)
    a = p.parse_args()
    pin = json.loads(a.manifest.read_text(encoding="utf-8"))
    order, mods = pin["order"], pin["modules"]
    assert len(order) == len(set(order)) == len(mods)
    assert 0 < a.compile_budget <= 390
    seen = set()
    for m in order:
        assert re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", m), m
        for d in mods[m]["imports"]:
            if not re.match(r"^(Init|Lean|Mathlib)(\.|$)", d):
                assert d in seen, (m, d)
        raw = (a.module_dir / (m + ".lean")).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == mods[m]["sha256"], (m, "source SHA mismatch")
        seen.add(m)

    version = subprocess.run([a.lean, "--version"], check=True, capture_output=True, timeout=10).stdout
    v = version.decode("utf-8", errors="replace")
    assert pin["lean"]["version"] in v and pin["lean"]["sha"][:12] in v, v
    a.run_dir.mkdir(parents=True, exist_ok=False)
    compiled = a.run_dir.resolve() / "compiled"
    compiled.mkdir()
    env = os.environ.copy()
    env["LEAN_PATH"] = str(compiled) + (os.pathsep + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")
    end = time.monotonic() + a.compile_budget
    (a.run_dir / "lean-version.txt").write_bytes(version)
    status = []
    for m in order:
        started = time.monotonic()
        remaining = min(float(mods[m]["max_seconds"]), end-started)
        if remaining <= 0:
            raise SystemExit(f"Compile budget expired before {m}")
        with (a.run_dir / (m + ".actual.log")).open("wb+") as f:
            try:
                cmd = [a.lean, "--threads=1", "-o", str(compiled / (m + ".olean")),
                       m + ".lean"]
                cp = subprocess.run(cmd, stdin=subprocess.DEVNULL, stdout=f, stderr=subprocess.STDOUT,
                                    timeout=remaining, env=env, cwd=a.module_dir.resolve())
                code = cp.returncode
            except subprocess.TimeoutExpired:
                code = 124
            f.seek(0)
            count, names = audit(f.read())
        extra = set(sum(names.values(), [])) - set(pin["axioms"])
        elapsed = time.monotonic()-started
        r = {"module": m, "exit": code, "seconds": round(elapsed, 6),
             "audit_lines": count, "extra_axioms": sorted(extra)}
        if m == order[-1]:
            r["final_target_reported"] = pin["target"] in names
        status.append(r)
        (a.run_dir / "status.json").write_text(json.dumps(status, indent=2)+"\n",encoding="utf-8")
        print(json.dumps(r), flush=True)
        if (code != 0 or extra or count < mods[m]["min_audits"] or
            (m == order[-1] and not r["final_target_reported"])):
            raise SystemExit(f"Stopped at exact stage {m}; no later theorem verified")
    print("All staged modules and q_upper_even_645 passed the required axiom audit.")
    print("No finite range or official stock PR check is part of this replay.")

if __name__ == "__main__":
    run()
