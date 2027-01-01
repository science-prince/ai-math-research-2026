#!/usr/bin/env bash
set -eu
: "${LEAN:=lean}"
python generate_full.py all > generate-all.actual.log
python generate_full.py 0 > generate0.actual.log
run(){
  local n="$1" t
  t="$(date +%s%N)"
  "$LEAN" -o "$n.olean" "$n.lean" > "$n.actual.log" 2>&1
  printf '%s EXIT=0 NANOSEC=%s OLEAN=%s\n' "$n" "$(( $(date +%s%N)-t ))" "$(wc -c < "$n.olean")" >> timing.log
}
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
: > timing.log
c++ -std=c++17 -Wall -Wextra -Werror -O3 independent_primes.cpp -o independent_primes
./independent_primes > independent.actual.log
run SavedPrimeScreen
run ScreenJoin
run AllScreenBands
for i in $(seq 0 16); do run "ScreenBlock$i"; done
run FullPrimeScreen
run PrimeTypedReceipt
