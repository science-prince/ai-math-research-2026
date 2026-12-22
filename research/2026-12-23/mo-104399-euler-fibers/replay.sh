#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lean="${1:-../toolchain/lean-4.33.1-linux/bin/lean}"
sha256sum -c SHA256SUMS
"$lean" --version | grep -F 'version 4.33.1'
"$lean" --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean | diff - LEAN.log
python3 -I -B replay.py | diff - REPLAY.log
python3 -I -B - <<'PY'
from pathlib import Path
allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = set()
for line in Path("LEAN.log").read_text().splitlines():
    assert line.startswith("'EulerFibers.")
    _, declaration, remainder = line.split("'", 2)
    assert declaration not in seen
    seen.add(declaration)
    if remainder == " does not depend on any axioms":
        continue
    assert remainder.startswith(" depends on axioms: [") and remainder.endswith("]")
    assert set(remainder.split("[", 1)[1][:-1].split(", ")) <= allowed
assert len(seen) == 30
PY
echo 'pinned strict Lean and independent exact Euler fiber replay match'
