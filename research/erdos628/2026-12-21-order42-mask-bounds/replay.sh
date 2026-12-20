#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
"${CXX:-g++}" -std=c++17 -O3 -Wall -Wextra -pedantic caps.cpp -o "$tmp/caps"
"$tmp/caps" | diff -u CAPS-REPLAY.log -
python3 -B verify.py | diff -u PYTHON-REPLAY.log -
"${LEAN:-../lts-research-recovery/toolchain/lean-4.33.1-linux/bin/lean}" Order42.lean | diff -u LEAN-REPLAY.log -
