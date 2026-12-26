#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
LEAN=${LEAN:-../toolchain/lean-4.33.1-linux/bin/lean}
"$LEAN" --version
"$LEAN" --threads=1 --trust=0 Wall.lean
build="$(mktemp -d)"
trap 'rm -rf -- "$build"' EXIT
g++ -std=c++20 -O3 grid.cpp -o "$build/grid"
"$build/grid" 8192
python3 experiments.py
python3 moving.py
python3 bitwindow.py
