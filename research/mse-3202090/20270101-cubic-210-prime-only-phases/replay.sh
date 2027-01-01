#!/usr/bin/env bash
set -eu
: "${LEAN:=lean}"
E="20 140 86 326 158 278 56 176 62 302 196 316"
for e in $E; do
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
c++ -std=c++17 -Wall -Wextra -Werror -O3 independent_prime_phase.cpp -o independent_prime_phase
for e in $E; do ./independent_prime_phase "$e" > "independent$e.actual.log"; done
run DirectCertificate
for i in $(seq 0 5); do run "PrimeMarks$i"; done
run PrimeUnionMarks
for e in $E; do
  run "PrimeCover$e"
  for f in PrimeCert"${e}"_*.lean; do run "${f%.lean}"; done
  run "PrimeEnd$e"
done
run PrimeCombined
run Receipt210
python verify_prime_phase.py
