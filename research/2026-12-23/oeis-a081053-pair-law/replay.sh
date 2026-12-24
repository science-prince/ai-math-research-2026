#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lean="${1:?usage: bash replay.sh /absolute/lean}"
sha256sum -c SHA256SUMS
"$lean" --version | grep -F 'version 4.33.1'
"$lean" --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean | diff - LEAN.log
python3 -I -B replay.py | diff - REPLAY.log
python3 -I -B - <<'PY'
from pathlib import Path
allowed={"propext","Classical.choice","Quot.sound"}
seen=set()
for line in Path("LEAN.log").read_text().splitlines():
    assert line.startswith("'PrimeSquareLaw.")
    _, name, tail=line.split("'",2)
    assert name not in seen
    seen.add(name)
    if tail==" does not depend on any axioms":
        continue
    prefix=" depends on axioms: ["
    assert tail.startswith(prefix) and tail.endswith("]")
    assert set(tail[len(prefix):-1].split(", "))<=allowed
assert len(seen)==34
PY
echo 'pinned strict Lean and independent exact prime-square replay match'
