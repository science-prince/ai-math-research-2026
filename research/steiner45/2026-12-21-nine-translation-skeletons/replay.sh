#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
python3 verify_skeleton.py "$tmp/skeletons.txt" | diff -u PYTHON-REPLAY.log -
python3 full_five_fibers.py | diff -u FIBERS-REPLAY.log -
"${CXX:-g++}" -std=c++17 -O3 -Wall -Wextra -pedantic local_support.cpp -o "$tmp/test"
"$tmp/test" "$tmp/skeletons.txt" | diff -u LOCAL-REPLAY.log -
"${LEAN:-lean}" QuotientSkeleton.lean | diff -u LEAN-REPLAY.log -
sha256sum -c SHA256SUMS
