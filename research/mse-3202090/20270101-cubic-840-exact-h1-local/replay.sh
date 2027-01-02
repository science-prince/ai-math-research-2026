#!/usr/bin/env bash
set -eu
: "${LEAN:=lean}"
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
readarray -t waves < <(python -c 'import json; x=json.load(open("batch-generation.actual.log")); print(*x["scope_mod360"],sep="\n")')
run(){
  local n="$1" a
  a="$(date +%s%N)"
  "$LEAN" -o "$n.olean" "$n.lean" > "$n.actual.log" 2>&1
  printf '%s EXIT=0 NANOSEC=%s OLEAN=%s\n' "$n" "$(( $(date +%s%N)-a ))" "$(wc -c < "$n.olean")" >> timing.log
}
: > timing.log
c++ -std=c++17 -O3 -Wall -Wextra -Werror independent_final.cpp -o external-check
for e in "${waves[@]}"; do ./external-check "$e" > "independent$e.actual.log"; done
for i in $(seq 0 11); do run "LastMarks$i"; done
run LastUnionMarks
for e in "${waves[@]}"; do
  run "LastCover$e"
  for f in LastCert"${e}"_*.lean; do run "${f%.lean}"; done
  run "LastEnd$e"
done
run LastCombined
run Receipt840
python verify_wave.py Last 840
