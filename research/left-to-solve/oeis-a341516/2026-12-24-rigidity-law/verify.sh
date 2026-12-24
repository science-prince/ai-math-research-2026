#!/bin/bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lean="${1:-lean}"
sha256sum -c SHA256SUMS
log="$(mktemp)"
trap 'rm -f -- "$log"' EXIT
cat Upper.lean Rigidity.lean.part | "$lean" --stdin --trust=0 --threads=1 -DautoImplicit=false -DwarningAsError=true | tee "$log"
test "$(grep -Ec "depends? on" "$log")" -eq 23
if grep -E 'depends on axioms:' "$log" | grep -Ev 'depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]$'; then exit 1; fi
python3 replay.py
