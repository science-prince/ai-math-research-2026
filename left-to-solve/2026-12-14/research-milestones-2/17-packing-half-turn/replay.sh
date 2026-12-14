#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -O3 -std=c++17 direct.cpp -o "$tmp/d"
"$tmp/d" | tee "$tmp/direct"
cmp "$tmp/direct" direct.log
g++ -O3 -std=c++17 independent.cpp -lgmpxx -lgmp -o "$tmp/i"
"$tmp/i" | tee "$tmp/independent"
cmp "$tmp/independent" independent.log
echo 'PASS both independent runs matched all 16 saved output lines'
