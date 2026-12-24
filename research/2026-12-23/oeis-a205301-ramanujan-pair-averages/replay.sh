#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
if [ "$#" -gt 0 ]; then
    lean="$1"
else
    lean="../toolchain/lean-4.33.1-linux/bin/lean"
fi
sha256sum -c SHA256SUMS
"$lean" --version | grep -F 'version 4.33.1'
"$lean" --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean | diff - LEAN.log
python3 -I -B replay.py | diff - REPLAY.log
python3 -I -B - <<'PY'
from pathlib import Path
prefix = "'RamanujanPairAverage."
allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = set()
for line in Path("LEAN.log").read_text().splitlines():
    assert line.startswith(prefix)
    decl = line.split("'")[1]
    assert decl not in seen
    seen.add(decl)
    if line.endswith(" does not depend on any axioms"):
        continue
    assert " depends on axioms: [" in line and line.endswith("]")
    assert set(line.split(" depends on axioms: [")[1][:-1].split(", ")) <= allowed
assert len(seen) == 24
PY
echo 'exact replay and 24 pinned standard-only Lean audits match'
