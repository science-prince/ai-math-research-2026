#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
D=$(mktemp -d)
trap 'rm -f "$D"/{independent,direct.log,independent.log,Polar.olean,Weights.olean,Polar.log,Weights.log}; rmdir "$D"' EXIT
python3 -B constants.py
bash replay.sh | tee "$D/direct.log"
diff -u direct.log "$D/direct.log"
${CXX:-g++} -std=c++17 -O3 independent.cpp -lgmpxx -lgmp -o "$D/independent"
"$D/independent" | tee "$D/independent.log"
diff -u independent.log "$D/independent.log"
L=${LEAN:-lean}
"$L" --version
for f in Polar Weights; do
 "$L" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$D/$f.olean" "$f.lean" 2>&1 | tee "$D/$f.log"
 diff -u "$f.log" "$D/$f.log"
done
echo 'Both exclusion searches and stand-alone Lean lemmas: replayed.'
