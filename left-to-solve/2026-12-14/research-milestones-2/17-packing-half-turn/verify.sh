#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
v=$(mktemp -d)
trap 'rm -rf "$v"' EXIT
python3 -B constants.py
bash replay.sh | tee "$v/runs"
cmp "$v/runs" runs.log
L=${LEAN:-lean}
"$L" --version
for f in Polar Upper Midpoints; do
 "$L" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$v/$f.olean" "$f.lean" 2>&1 | tee "$v/$f.log"
 cmp "$v/$f.log" "$f.log"
done
echo 'PASS both searches, coordinate construction, integer midpoint transform and abstract arc lemmas.'
