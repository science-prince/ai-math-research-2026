#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lean="${1:?usage: bash replay.sh /absolute/path/to/Lean-4.33.1/bin/lean}"
sha256sum -c SHA256SUMS
"$lean" --version | grep -F 'version 4.33.1'
"$lean" --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean | diff - LEAN.log
python3 -I -B replay.py | diff - REPLAY.log
python3 -I -B - <<'PY'
from pathlib import Path
import re
allowed={'propext','Classical.choice','Quot.sound'}
decl={}
for l in Path('LEAN.log').read_text().splitlines():
    m=re.fullmatch(r"'(AffineGolf\.[A-Za-z0-9_]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",l)
    assert m and m[1] not in decl
    decl[m[1]]=set(m[2].split(', ')) if m[2] else set()
    assert decl[m[1]] <= allowed
assert len(decl)==23
PY
echo '23 standard-only Lean audits and exact finite replay match'
