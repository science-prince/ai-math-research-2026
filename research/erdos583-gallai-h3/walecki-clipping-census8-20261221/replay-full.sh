#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lean_bin="$(realpath "$(command -v "${LEAN_BIN:-lean}")")"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
"$lean_bin" --version
for f in WaleckiCore StarRows StarCover StarTheorem TerminalClip; do
  "$lean_bin" -o "$tmp/$f.olean" "$f.lean"
done
python3 verify.py
"${CXX:-g++}" -std=c++20 -O3 -Wall -Wextra finite8/enumerate.cpp -o "$tmp/enumerate"
"$tmp/enumerate" > "$tmp/witnesses.tsv"
cmp "$tmp/witnesses.tsv" finite8/witnesses.tsv
python3 finite8/check_witnesses.py "$tmp/witnesses.tsv"
