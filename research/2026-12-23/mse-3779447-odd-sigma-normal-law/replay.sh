#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
if [ "$#" != 1 ]; then echo "usage: bash replay.sh /absolute/path/to/Lean-4.33.1/bin/lean" >&2; exit 2; fi
lean="$1"
sha256sum -c SHA256SUMS
"$lean" --version | grep -F 'version 4.33.1'
"$lean" --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean | diff - LEAN.log
python3 -I -B replay.py | diff - REPLAY.log
python3 -I -B - <<'PY'
from pathlib import Path
lines=Path('LEAN.log').read_text().splitlines()
assert len(lines)==28
seen=set()
for line in lines:
    assert line.startswith("'OddSigmaSquare.")
    _,name,suffix=line.split("'",2)
    assert name not in seen
    seen.add(name)
    if suffix==" does not depend on any axioms": continue
    assert suffix.startswith(" depends on axioms: [") and suffix.endswith("]")
    assert set(suffix[len(" depends on axioms: ["):-1].split(", "))<={"propext","Classical.choice","Quot.sound"}
PY
echo 'pinned strict Lean and independent exact finite replay match'
