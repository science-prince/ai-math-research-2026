#!/usr/bin/env bash
set -eu
: "${LEAN:=lean}"
for e in 224 212 200 320 8; do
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
c++ -std=c++17 -Wall -Wextra -Werror -O3 independent_group.cpp -o independent_group
for e in 224 212 200 320 8; do ./independent_group "$e" > "independent$e.actual.log"; done
run Triple120
run GroupBands
for i in $(seq 0 5); do run "GroupMarks$i"; done
run GroupUnionMarks
for e in 224 212 200 320 8; do
  run "GroupCover$e"
  for f in GroupCert"${e}"_*.lean; do
    case "$f" in *.v1.lean) continue;; esac
    run "${f%.lean}"
  done
  run "GroupEnd$e"
done
run GroupCombined
run Receipt126
python verify_group.py
