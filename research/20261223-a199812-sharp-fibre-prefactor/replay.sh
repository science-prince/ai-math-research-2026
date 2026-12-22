#!/usr/bin/env bash
set -euo pipefail
lean_bin="${1:-lean}"
version=$("$lean_bin" --version)
printf '%s\n' "$version"
grep -Fq 'Lean (version 4.33.1,' <<< "$version"
grep -Fq 'commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6,' <<< "$version"
sha256sum -c SHA256SUMS
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
"$lean_bin" --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean > "$work/LEAN.log" 2>&1
diff -u LEAN.log "$work/LEAN.log"
python3 -I -B replay.py > "$work/REPLAY.log"
diff -u REPLAY.log "$work/REPLAY.log"
python3 -I -B - "$work/LEAN.log" <<'PY'
import re, sys
lines=open(sys.argv[1], encoding='utf-8').read().splitlines()
assert len(lines)==14
for line in lines:
    m=re.search(r'depends on axioms: \[(.*)\]$',line)
    if m:
        assert set(m[1].split(', ')) <= {'propext','Classical.choice','Quot.sound'}
    else:
        assert 'does not depend on any axioms' in line
print("14 standard-only Lean audits; exact replay and frozen logs match.")
PY
