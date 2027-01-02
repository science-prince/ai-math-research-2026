#!/usr/bin/env bash
set -eu
: "${LEAN:=lean}"
for e in 38 296 128 332 92 182 248 76; do
  for src in "data$e.json" "flat$e.tsv"; do base64 -d "$src.gz.b64" | gzip -dc > "$src"; done
done
run(){
  local n="$1" a
  a="$(date +%s%N)"
  "$LEAN" -o "$n.olean" "$n.lean" > "$n.actual.log" 2>&1
  printf '%s EXIT=0 NANOSEC=%s OLEAN=%s\n' "$n" "$(( $(date +%s%N)-a ))" "$(wc -c < "$n.olean")" >> timing.log
}
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
: > timing.log
c++ -std=c++17 -Wall -Wextra -Werror -O3 independent_greedy.cpp -o independent_greedy
for e in 38 296 128 332 92 182 248 76; do ./independent_greedy "$e" > "independent$e.actual.log"; done
run FactorBands
run AugmentedCover
run BandsData
run BandTest104
run BandMaskEquality
run GreedyBands
for i in $(seq 0 11); do run "GreedyMarks$i"; done
run GreedyUnionMarks
for e in 38 296 128 332 92 182 248 76; do
  run "GreedyCover$e"
  for f in GreedyCert"${e}"_*.lean; do run "${f%.lean}"; done
  run "GreedyEnd$e"
done
run GreedyCombined
run Receipt92
python verify_greedy.py
