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
expected=$(awk '$2 == "finite8/witnesses.tsv" { print $1 }' FULL-SHA256SUMS)
actual=$(sha256sum "$tmp/witnesses.tsv" | awk '{ print $1 }')
[[ -n "$expected" && "$actual" == "$expected" ]]
printf 'Regenerated witness table matches frozen SHA-256: %s\n' "$actual"
python3 finite8/check_witnesses.py "$tmp/witnesses.tsv"
