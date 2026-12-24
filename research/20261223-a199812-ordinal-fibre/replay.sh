#!/usr/bin/env bash
set -euo pipefail
lean_bin=${1:-lean}
sha256sum -c SHA256SUMS
"$lean_bin" --version
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
"$lean_bin" --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean > "$work/LEAN.log" 2>&1
diff -u LEAN.log "$work/LEAN.log"
python3 -I -B replay.py > "$work/REPLAY.log"
diff -u REPLAY.log "$work/REPLAY.log"
python3 -I -B max-census.py > "$work/MAX.log"
diff -u MAX.log "$work/MAX.log"
if grep -E '^.*depends on axioms:' "$work/LEAN.log" | grep -Eq '(sorryAx|Lean.ofReduceBool)'; then
  printf '%s\n' 'Unexpected axiom' >&2
  exit 1
fi
printf '%s\n' 'Strict Lean and both independent Python replays matched.'
