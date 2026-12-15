#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
DIR=$(mktemp -d)
trap 'rm -f "$DIR/bin"; rmdir "$DIR"' EXIT
for m in 6 7 8 9 10 11 12 13; do
  ${CXX:-g++} -std=c++17 -O3 ${FLAGS:-} -DM1=$m check.cpp -o "$DIR/bin"
  "$DIR/bin"
done
