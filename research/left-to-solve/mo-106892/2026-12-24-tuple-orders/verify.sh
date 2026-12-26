#!/usr/bin/env bash
set -euo pipefail
if [[ $# -ne 1 ]]; then echo "usage: bash verify.sh /path/to/lean-4.33.1"; exit 2; fi
lean=$(command -v "$1")
lean=$(realpath "$lean")
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
"$lean" --version | grep -F 'version 4.33.1'
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"$lean" --trust=0 TupleOrders.lean >"$tmp/LEAN.log"
python3 replay.py >"$tmp/REPLAY.log"
diff -u LEAN.log "$tmp/LEAN.log"
diff -u REPLAY.log "$tmp/REPLAY.log"
python3 - "$tmp/LEAN.log" <<'PY'
from pathlib import Path
import sys
lines = Path(sys.argv[1]).read_text().splitlines()
assert len(lines) == 43
allowed = {"propext", "Classical.choice", "Quot.sound"}
for row in lines:
    if row.endswith(" does not depend on any axioms"):
        continue
    assert " depends on axioms: [" in row and row.endswith("]"), row
    axioms = row.rsplit("[", 1)[1][:-1].split(", ")
    assert set(axioms) <= allowed, row
print("43 Lean declarations audited, standard axioms only")
PY
cat "$tmp/REPLAY.log"
