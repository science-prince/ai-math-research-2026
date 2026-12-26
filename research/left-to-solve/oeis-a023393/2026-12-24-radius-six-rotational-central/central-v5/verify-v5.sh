#!/usr/bin/env bash
set -euo pipefail
python3 -B hull.py
python3 -B -c "from Intervals import I,rho; assert rho(602032)<I('3.523')"
for mode in 1 2; do
  for ((m=0;m<=15;m++)); do
    node radial-central.js "$((28-m))" 5000000 "$mode" T.txt 5 160000
  done
done
node markers.js 2 1685
