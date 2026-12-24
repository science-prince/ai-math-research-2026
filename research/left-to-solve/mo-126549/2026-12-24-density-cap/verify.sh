#!/bin/bash
set -euo pipefail
lean="${1:-lean}"
sha256sum -c SHA256SUMS
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|sorryAx|native_decide|axiom)([^[:alnum:]_]|$)' Capacity.lean; then
  echo 'Forbidden source token' >&2; exit 1
fi
"$lean" --version
"$lean" --trust=0 -DautoImplicit=false -DwarningAsError=true Capacity.lean > "$dir/lean"
python3 - "$dir/lean" <<'PY'
from pathlib import Path
from sys import argv
rows=Path(argv[1]).read_text().splitlines()
assert len(rows)==19
std={'propext','Quot.sound','Classical.choice'}
for row in rows:
    if row.endswith(' does not depend on any axioms'):continue
    assert ' depends on axioms: [' in row and row.endswith(']')
    actual=set(row.split(' depends on axioms: [',1)[1][:-1].split(', '))
    assert actual<=std
print(f'{len(rows)} Lean declarations audited, only standard axioms')
PY
diff -u LEAN.log "$dir/lean"
python3 replay.py | tee "$dir/replay"
diff -u REPLAY.log "$dir/replay"
