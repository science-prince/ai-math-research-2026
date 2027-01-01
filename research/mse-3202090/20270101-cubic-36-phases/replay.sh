#!/usr/bin/env bash
set -eu
: "${LEAN:=lean}"
for e in 344 260 80 206; do
  base64 -d "data$e.json.gz.b64" | gzip -dc > "data$e.json"
done
run(){
  local n="$1" a
  a="$(date +%s%N)"
  "$LEAN" -o "$n.olean" "$n.lean" > "$n.actual.log" 2>&1
  printf '%s EXIT=0 NANOSEC=%s OLEAN=%s\n' "$n" "$(( $(date +%s%N)-a ))" "$(wc -c < "$n.olean")" >> timing.log
}
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
: > timing.log
c++ -std=c++17 -Wall -Wextra -Werror -O3 independent_multi.cpp -o independent_multi
for e in 344 260 80 206; do ./independent_multi "$e" > "independent$e.actual.log"; done
run CoverWord
run BalancedBench104
for i in $(seq 0 7); do run "MultiMarks$i"; done
run UnionMarks
for e in 344 260 80 206; do
  run "MultiCover$e"
  for f in MultiCert"${e}"_*.lean; do run "${f%.lean}"; done
  run "MultiEnd$e"
done
run MultiCombined
run Receipt36
python verify_receipt.py
