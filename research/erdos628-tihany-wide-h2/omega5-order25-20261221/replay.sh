#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
g++ -O3 -std=c++17 -Wall -Wextra -Wpedantic exclusive3.cpp -o "$scratch/exclusive3"
g++ -O3 -std=c++17 -Wall -Wextra -Wpedantic fast.cpp -o "$scratch/fast"
for n in $(seq 12 24); do "$scratch/exclusive3" "$n" 2; done > "$scratch/main.log"
for n in 23 24; do "$scratch/fast" "$n" 3; done > "$scratch/row_first.log"
OPENBLAS_NUM_THREADS=1 python3 rowreplay.py 20 21 22 23 > "$scratch/python.log"
diff -u <(tail -n +2 cpp-through24.log) "$scratch/main.log"
diff -u <(tail -n +2 cpp-row-first.log) "$scratch/row_first.log"
diff -u <(tail -n +2 python-through23.log) "$scratch/python.log"
echo "All recorded exact inventories matched."
