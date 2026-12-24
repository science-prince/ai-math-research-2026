#!/usr/bin/env bash
set -euo pipefail
lean=${1:-lean}
python3 -B orbit-bounds.py
python3 -B witness-stress.py
for f in Witness.lean Approximate.lean StressNumbers.lean; do "$lean" --stdin --threads=1 --trust=0 < "$f"; done
for mode in plain alternate; do
  a=100; s=30
  if [[ $mode == alternate ]]; then a=95; s=37; fi
  for q in 2 3 7; do
    n=$((28/q))
    for ((m=0;m<=15/q;m++)); do
      GRAPH_BUDGET=50000 node quantitative-rotation.js "$((n-m))" 2500000 1 "$a" 120000000 0 1000 4216 "$s" 240000 T.txt "$mode" "$q" 5013
    done
  done
done
