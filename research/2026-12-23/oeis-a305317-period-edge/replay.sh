#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lean=../toolchain/lean-4.33.1-linux/bin/lean
if [ "$#" -gt 0 ]; then lean="$1"; fi
sha256sum -c SHA256SUMS
"$lean" --version | grep -F 'version 4.33.1'
"$lean" --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean | diff - LEAN.log
python3 -I -B replay.py | diff - REPLAY.log
python3 -I -B - <<'PY'
from pathlib import Path
allowed={"propext","Classical.choice","Quot.sound"}
seen=set()
for l in Path("LEAN.log").read_text().splitlines():
    assert l.startswith("'MarkoffPeriodEdge.")
    decl=l.split("'")[1]
    assert decl not in seen
    seen.add(decl)
    if l.endswith(" does not depend on any axioms"):continue
    assert " depends on axioms: [" in l and l.endswith("]")
    assert set(l.split(" depends on axioms: [")[1][:-1].split(", "))<=allowed
assert len(seen)==23
PY
echo '23 standard-only Lean audits and independent exact replay match'
