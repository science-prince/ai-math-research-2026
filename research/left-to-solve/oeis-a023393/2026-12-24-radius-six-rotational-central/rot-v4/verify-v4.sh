#!/usr/bin/env bash
set -euo pipefail
lean=${1:-lean}
python3 -B orbit-bounds.py
"$lean" --stdin --threads=1 --trust=0 < Orbit.lean
for mode in plain direct; do
  for q in 2 3 7; do
    n=$((28/q)); if ((q==3)); then n=9; fi
    angular=100; stride=50
    if [[ $mode == direct ]]; then angular=90; stride=40; fi
    for ((m=0;m<=15/q;m++)); do
      GRAPH_BUDGET=50000 node prime-rotation.js "$((n-m))" 2000000 1 "$angular" 30000000 0 1000 4200 "$stride" 600000 T.txt "$mode" "$q"
    done
  done
done
