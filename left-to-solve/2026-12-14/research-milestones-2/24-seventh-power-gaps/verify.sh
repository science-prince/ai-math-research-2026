#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
cp *.cpp classify.py finite.py rays_compare.py Gaps.lean Height.lean TwoGaps.lean "$w/"
cp reduce24/Core.lean "$w/"
orig=$PWD
L=$(realpath "$(command -v "${LEAN:-lean}")")
(
  cd "$w"
  python3 -B finite.py | tee finite.log
  cmp finite.log "$orig/finite.log"
  for p in independent rays second_rays; do
    g++ -O3 -std=c++17 "$p.cpp" -o "$p"
    "./$p" | tee "$p.log"
    cmp "$p.log" "$orig/$p.log"
  done
  python3 -B rays_compare.py
  "$L" --version
  export LEAN_PATH=$w
  for f in Gaps Height TwoGaps Core; do
    "$L" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$f.olean" "$f.lean" 2>&1 | tee "$f.log"
    if [ "$f" = Core ]; then
      cmp "$f.log" "$orig/reduce24/evidence/Core.log"
    else
      cmp "$f.log" "$orig/$f.log"
    fi
  done
)
python3 -B - <<'PY'
from pathlib import Path as P
from hashlib import sha256
assert __debug__
body=P("reduce24/reductions/oeis-a230563.R2.H1.R1.lean").read_text()
assert sha256(body.encode()).hexdigest()=="dbad61190b2b380a2ab58367a8c44936f188ac09d0f4fbe7581c614ee92c8923"
assert body.startswith("import OMAReductions.R_oeis_a230563_R2\n\n")
assert body.split("-- Credit:")[1]==P("reduce24/Core.lean").read_text().split("-- Credit:")[1].replace("#print axioms main\n","")
print("PASS reduction body identical except for the parent signature import and the final diagnostic")
PY
echo 'PASS local integer and standalone Lean replays. Full OMA status is not established by this script.'
